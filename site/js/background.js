/* math0 · background.js — one full-screen fragment shader, five mathematical worlds.
 * Scroll position picks the world (uniform S), the pointer moves a zero of f / the Möbius
 * centre / the Julia parameter (uniform M). */
(function () {
  "use strict";
  const canvas = document.getElementById("bg");
  const reduce = window.matchMedia("(prefers-reduced-motion: reduce)").matches;
  const FIX = window.M0BG_FIXED || null; // {scale, time, scene, dim, mouse, still} for still renders; still: draw once, and again on resize. No scale: the screen's own
  const gl = canvas && (canvas.getContext("webgl", { antialias: false, alpha: false, powerPreference: "high-performance" }) ||
    canvas.getContext("experimental-webgl"));
  if (!gl) { document.documentElement.classList.add("no-webgl"); return; }

  const VERT = "attribute vec2 a;void main(){gl_Position=vec4(a,0.,1.);}";
  // screen-space derivatives give every hard edge in the shader a one-pixel soft step
  const AA = !!gl.getExtension("OES_standard_derivatives");
  const FRAG = `${AA ? "#extension GL_OES_standard_derivatives : enable\n#define FW(x) fwidth(x)" : "#define FW(x) ((x)*0.)"}
precision highp float;
uniform vec2 R; uniform float T; uniform vec2 M; uniform float S; uniform float D;
#define TAU 6.28318530718
#define PI 3.14159265359
vec2 cmul(vec2 a, vec2 b){return vec2(a.x*b.x-a.y*b.y, a.x*b.y+a.y*b.x);}
vec2 cdiv(vec2 a, vec2 b){return vec2(a.x*b.x+a.y*b.y, a.y*b.x-a.x*b.y)/max(dot(b,b),1e-12);}
vec3 pal(float t){return .5+.5*cos(TAU*(t+vec3(0.,.33,.67)));}
vec3 hue(float h){return clamp(abs(mod(h*6.+vec3(0.,4.,2.),6.)-3.)-1.,0.,1.);}
/* a sawtooth whose drop from 1 to 0 takes w (one pixel) instead of being a hard step */
float saw(float x,float w){float f=fract(x);w=clamp(w,1e-4,.5);return f<1.-w?f/(1.-w):(1.-f)/w;}
mat2 rot(float a){float c=cos(a),s=sin(a);return mat2(c,-s,s,c);}

/* 0 · enhanced phase portrait of f(z) = (z^3-1)(z-m) / (z^2+a(t)) */
vec3 domain(vec2 z){
  z*=2.1;
  vec2 a=.85*vec2(cos(T*.19),sin(T*.13));
  vec2 z2=cmul(z,z);
  vec2 f=cdiv(cmul(cmul(z2,z)-vec2(1.,0.), z-M*2.1), z2+a);
  float ph=atan(f.y,f.x)/TAU;
  float lm=log(length(f)+1e-9);
  float lr=lm/log(2.);
  float wr=FW(lr), wp=min(FW(ph),FW(fract(ph+.5)))*12.;
  float rings=mix(saw(lr-T*.08,wr*1.5),.5,smoothstep(.35,1.2,wr));
  float iso=mix(saw(ph*12.,wp*1.5),.5,smoothstep(.35,1.2,wp));
  vec3 c=hue(ph+T*.01);
  c=mix(vec3(.08),c,.9);
  c*=.55+.45*pow(rings,.6);
  c*=.75+.25*pow(iso,.5);
  return c;
}

/* 1 · {7,3} tiling of the Poincare disk, drifting under a disk automorphism */
vec3 hyper(vec2 p){
  float r0=dot(p,p);
  float outside=step(1.,r0);
  if(r0>1.) p/=r0;
  vec2 a=.42*vec2(cos(T*.11),sin(T*.083))+.35*M;
  a*=min(1.,.8/max(length(a),1e-4));
  p=cdiv(p-a, vec2(1.,0.)-cmul(vec2(a.x,-a.y),p));
  p*=rot(T*.03);
  float al=PI/7., be=PI/3.;
  float cb=cos(be), sa=sin(al);
  float d=cb/sqrt(cb*cb-sa*sa), rr=sqrt(d*d-1.);
  vec2 C=vec2(d,0.), n=vec2(-sin(al),cos(al));
  float flips=0., inv=0.;
  for(int i=0;i<48;i++){
    float done=1.;
    if(p.y<0.){p.y=-p.y;flips++;done=0.;}
    float k=dot(p,n); if(k>0.){p-=2.*k*n;flips++;done=0.;}
    vec2 q=p-C; float l2=dot(q,q);
    if(l2<rr*rr){p=C+q*(rr*rr/l2);inv++;flips++;done=0.;}
    if(done>.5) break;
  }
  float e=abs(length(p-C)-rr);
  float spoke=min(abs(p.y),abs(dot(p,n)));
  vec3 c=pal(inv*.11+T*.015+.6);
  float px=length(FW(p))*.75+1e-5;
  float par=mix(.5,mod(flips,2.),smoothstep(0.,px*1.2,min(spoke,e)));
  c*=mix(.55,1.,par);
  float fade=smoothstep(1.,.86,r0<1.?r0:1./r0);
  c+=vec3(1.,.95,.85)*smoothstep(max(.022,px*1.5),0.,e)*.9;
  c+=vec3(.6,.8,1.)*smoothstep(max(.008,px*1.5),0.,spoke)*.25;
  c*=mix(1.,.0,1.-fade);
  return c*mix(1.,.32,outside);
}

/* 2 · flight through a thickened gyroid  sin x cos y + sin y cos z + sin z cos x = 0 */
float gyr(vec3 p){return abs(dot(sin(p),cos(p.yzx)))-.22;}
vec3 gyroid(vec2 uv){
  vec3 ro=vec3(.4,.2,T*.55);
  vec3 rd=normalize(vec3(uv,1.3));
  rd.xy*=rot(T*.05);
  rd.xz*=rot(M.x*.5); rd.yz*=rot(-M.y*.4);
  float t=.05;
  for(int i=0;i<72;i++){
    float g=gyr(ro+rd*t)*.55;
    if(g<.002||t>16.) break;
    t+=g;
  }
  vec3 p=ro+rd*t;
  vec2 e=vec2(.01,0.);
  vec3 nn=normalize(vec3(gyr(p+e.xyy)-gyr(p-e.xyy),gyr(p+e.yxy)-gyr(p-e.yxy),gyr(p+e.yyx)-gyr(p-e.yyx)));
  float dif=.35+.65*max(0.,dot(nn,normalize(vec3(.4,.7,-.5))));
  float rim=pow(1.-abs(dot(nn,rd)),3.);
  vec3 c=pal(p.z*.045+dot(nn,vec3(.15))+.1)*dif+rim*vec3(.7,.9,1.)*.6;
  float cell=smoothstep(.06,0.,abs(fract(dot(p,vec3(1.))*.5)-.5)-.47);
  c+=cell*.15;
  return c*exp(-t*.16);
}

/* 3 · seven-fold quasicrystal: sum of seven plane waves */
vec3 quasi(vec2 p){
  p=p*15.+M*4.;
  float s=0.;
  for(int k=0;k<7;k++){
    float a=float(k)*PI/7.;
    s+=cos(dot(p,vec2(cos(a),sin(a)))+T*.5);
  }
  float b=.5+.5*cos(PI*s)*(1.-smoothstep(.5,1.4,FW(s)));
  return pal(s*.05+T*.02+length(p)*.004)*(.25+.75*b);
}

/* 4 · Julia set z -> z^2 + c, c on a circle near the main cardioid */
vec3 julia(vec2 p){
  vec2 z=p*1.45*rot(T*.02);
  vec2 c=.7885*vec2(cos(T*.07+M.x*.35),sin(T*.07+M.y*.35));
  float n=0., m2=0.;
  for(int i=0;i<120;i++){
    z=vec2(z.x*z.x-z.y*z.y,2.*z.x*z.y)+c;
    m2=dot(z,z);
    if(m2>256.) break;
    n++;
  }
  float in0=step(m2,256.);
  float sn=in0>.5?120.:n-log2(log2(m2))+4.;
  float w=FW(sn);                       /* bands finer than a pixel fade to their mean instead of sparkling */
  vec3 col=mix(pal(sn*.022+T*.015+.15),vec3(.5),smoothstep(6.,26.,w))*pow(clamp(sn/40.,0.,1.),.7);
  return in0>.5?vec3(.03,.01,.06):col;
}

vec3 world(float i, vec2 p){
  if(i<.5) return domain(p);
  if(i<1.5) return hyper(p);
  if(i<2.5) return gyroid(p);
  if(i<3.5) return quasi(p);
  if(i<4.5) return julia(p);
  return domain(p*rot(PI*.5));
}

void main(){
  vec2 p=(gl_FragCoord.xy-.5*R)/min(R.x,R.y)*2.;
  float i=floor(S), f=smoothstep(0.,1.,fract(S));
  vec3 c=world(i,p);
  if(f>.002) c=mix(c,world(i+1.,p),f);
  float v=1.-.35*dot(p*.6,p*.6);
  /* half a grey level of noise, so slow gradients do not band on a dark page */
  float g=fract(sin(dot(gl_FragCoord.xy,vec2(12.9898,78.233)))*43758.5453)-.5;
  gl_FragColor=vec4(pow(max(c,0.),vec3(.95))*D*v+g/255.,1.);
}`;

  function shader(type, src) {
    const s = gl.createShader(type);
    gl.shaderSource(s, src);
    gl.compileShader(s);
    if (!gl.getShaderParameter(s, gl.COMPILE_STATUS)) throw new Error(gl.getShaderInfoLog(s));
    return s;
  }
  let prog;
  try {
    prog = gl.createProgram();
    gl.attachShader(prog, shader(gl.VERTEX_SHADER, VERT));
    gl.attachShader(prog, shader(gl.FRAGMENT_SHADER, FRAG));
    gl.linkProgram(prog);
    if (!gl.getProgramParameter(prog, gl.LINK_STATUS)) throw new Error(gl.getProgramInfoLog(prog));
  } catch (e) {
    console.warn("math0 background disabled:", e);
    document.documentElement.classList.add("no-webgl");
    return;
  }
  gl.useProgram(prog);
  const buf = gl.createBuffer();
  gl.bindBuffer(gl.ARRAY_BUFFER, buf);
  gl.bufferData(gl.ARRAY_BUFFER, new Float32Array([-1, -1, 3, -1, -1, 3]), gl.STATIC_DRAW);
  const loc = gl.getAttribLocation(prog, "a");
  gl.enableVertexAttribArray(loc);
  gl.vertexAttribPointer(loc, 2, gl.FLOAT, false, 0, 0);
  const U = {};
  ["R", "T", "M", "S", "D"].forEach((k) => (U[k] = gl.getUniformLocation(prog, k)));

  // ---------------------------------------------------------------- state shared with main.js
  const state = (window.M0BG = {
    scene: 0, target: 0, dim: 0.72, dimTarget: 0.72,
    mouse: [0.3, 0.2], mouseTarget: [0.3, 0.2], scale: 1,
    names: [
      ["phase portrait", "f(z) = (z³−1)(z−m) / (z²+a)"],
      ["Poincaré disk {7,3}", "z ↦ (z−a)/(1−āz)"],
      ["gyroid", "sin x cos y + sin y cos z + sin z cos x = 0"],
      ["7-fold quasicrystal", "Σₖ cos(⟨x, eₖ⟩ + t),  eₖ = e^{iπk/7}"],
      ["Julia set", "z ↦ z² + c,  |c| = 0.7885"],
      ["phase portrait", "f(z) = (z³−1)(z−m) / (z²+a)"],
    ],
  });

  // Canvas pixels per CSS pixel. The aim is the screen's own density (up to 2), inside a pixel budget.
  // Each world starts at 1 and steps up while frames stay fast; the first slow stretch steps back down
  // and that world keeps the size it can hold, because the five worlds cost very different amounts.
  const FLOOR = 0.6, BUDGET = 6.5e6;
  const best = () => Math.min(2, Math.max(1, window.devicePixelRatio || 1), Math.sqrt(BUDGET / Math.max(1, window.innerWidth * window.innerHeight)));
  const held = {}; // world -> {scale, done}
  // two worlds are drawn at once during a crossfade, so that has a size of its own
  const world = () => { const n = Math.round(state.scene), k = Math.abs(state.scene - n) > 0.02 ? "mix" : n % 5; return held[k] || (held[k] = { scale: Math.min(1, best()), done: false }); };
  function resize() {
    const s = FIX ? FIX.scale || best() : Math.min(state.scale, best());
    const w = Math.max(2, Math.round(window.innerWidth * s)), h = Math.max(2, Math.round(window.innerHeight * s));
    if (canvas.width !== w || canvas.height !== h) { canvas.width = w; canvas.height = h; gl.viewport(0, 0, w, h); }
    if (FIX && FIX.still) queue();
  }
  // the reader can turn the background off (plain.js): nothing is drawn until it is back on
  const off = () => document.documentElement.classList.contains("plain");
  let queued = 0;
  function queue() { if (!queued && !off()) queued = requestAnimationFrame(frame); }
  window.addEventListener("m0plain", () => { last = performance.now(); queue(); });
  window.addEventListener("resize", resize);

  window.addEventListener("pointermove", (e) => {
    const m = Math.min(window.innerWidth, window.innerHeight);
    state.mouseTarget = [((e.clientX - window.innerWidth / 2) / m) * 2, (-(e.clientY - window.innerHeight / 2) / m) * 2];
  }, { passive: true });

  let t0 = performance.now(), frames = 0, acc = 0, last = t0, time = FIX && FIX.time != null ? FIX.time : 7.0;
  if (FIX) {
    if (FIX.scene != null) state.scene = state.target = FIX.scene;
    if (FIX.dim != null) state.dim = state.dimTarget = FIX.dim;
    if (FIX.mouse) state.mouse = state.mouseTarget = FIX.mouse.slice();
  }
  // one decision every 30 frames; raw frame times, so a hidden tab's long gap is left out
  function tune(dt) {
    if (dt >= 0.05 && ++slow < 4) return;
    slow = dt >= 0.05 ? slow : 0;
    frames++; acc += dt;
    if (frames < 30) return;
    const avg = acc / frames, w = world();
    frames = 0; acc = 0;
    if (avg > 1 / 42 && w.scale > FLOOR) { w.scale = Math.max(FLOOR, w.scale / 1.3); w.done = true; }
    else if (!w.done && avg < 1 / 52 && w.scale < best()) w.scale = Math.min(best(), w.scale * 1.3);
  }
  let slow = 0;
  function frame(now) {
    queued = 0;
    if (off()) return;
    const dt = Math.min(0.05, (now - last) / 1000);
    last = now;
    if (!reduce && !FIX) time += dt;
    state.scene += (state.target - state.scene) * Math.min(1, dt * 2.2);
    state.dim += (state.dimTarget - state.dim) * Math.min(1, dt * 2);
    // a page that dims to near black for reading holds its last frame: no work until it brightens
    if (!FIX && state.rest && state.dimTarget <= state.rest && Math.abs(state.dim - state.dimTarget) < 0.004) { queue(); return; }
    if (!FIX && state.scale !== world().scale) { state.scale = world().scale; resize(); }
    state.mouse[0] += (state.mouseTarget[0] - state.mouse[0]) * Math.min(1, dt * 3);
    state.mouse[1] += (state.mouseTarget[1] - state.mouse[1]) * Math.min(1, dt * 3);
    gl.uniform2f(U.R, canvas.width, canvas.height);
    gl.uniform1f(U.T, time);
    gl.uniform2f(U.M, state.mouse[0], state.mouse[1]);
    gl.uniform1f(U.S, state.scene);
    gl.uniform1f(U.D, state.dim);
    gl.drawArrays(gl.TRIANGLES, 0, 3);

    if (!FIX) tune(dt);
    if (FIX && FIX.still) return;
    queue();
  }
  resize();
  queue();
})();
