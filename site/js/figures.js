/* math0 · one small animated figure per headline result (site/records.json "featured").
   M0F.draw(name, canvas, t, colour, big) paints figure `name` at time t (seconds) inside a
   circular disc. Each figure is a picture of its own result; nothing here is data. */
window.M0F = (() => {
  "use strict";
  const TAU = Math.PI * 2;
  const INK = "245,241,232", RED = "#ff6b8b", BLUE = "#7aa2ff";
  const rgba = (hex, a) => {
    if (hex[0] !== "#") return `rgba(${hex},${a})`;
    const n = parseInt(hex.slice(1), 16);
    return `rgba(${n >> 16},${(n >> 8) & 255},${n & 255},${a})`;
  };
  const rng = (seed) => () => { // mulberry32
    seed |= 0; seed = (seed + 0x6d2b79f5) | 0;
    let x = Math.imul(seed ^ (seed >>> 15), 1 | seed);
    x = (x + Math.imul(x ^ (x >>> 7), 61 | x)) ^ x;
    return ((x ^ (x >>> 14)) >>> 0) / 4294967296;
  };
  const ease = (x) => (x < 0.5 ? 4 * x * x * x : 1 - Math.pow(-2 * x + 2, 3) / 2);
  const dot = (c, x, y, r) => { c.beginPath(); c.arc(x, y, r, 0, TAU); c.fill(); };
  const ring = (c, x, y, r) => { c.beginPath(); c.arc(x, y, r, 0, TAU); c.stroke(); };
  const seg = (c, a, b) => { c.beginPath(); c.moveTo(a[0], a[1]); c.lineTo(b[0], b[1]); c.stroke(); };
  const memo = {};
  const once = (k, f) => (k in memo ? memo[k] : (memo[k] = f()));

  const figs = {
    // Erdős–Ulam: rational points z = w² on the unit circle have rational pairwise distances; a
    // would-be dense cloud is pulled onto the curve, since every such set lies on one.
    ulam(c, s, t, col, big) {
      const m = s / 2, R = s * 0.33, rot = t * 0.1;
      const qs = [0, 1 / 3, 1 / 2, 2 / 3, 1, 3 / 2, 2, 3, -1 / 3, -1 / 2, -1, -2, -3, 1 / 5, -5 / 2, 4];
      const P = qs.map((q) => { const a = 4 * Math.atan(q) + rot; return [m + R * Math.cos(a), m + R * Math.sin(a)]; });
      const r = rng(7), ph = (t % 7) / 7, e = ease(Math.min(1, ph * 1.5)), fade = ph < 0.82 ? 1 : (1 - ph) / 0.18;
      c.fillStyle = `rgba(${INK},${0.55 * fade})`;
      for (let i = 0; i < (big ? 90 : 46); i++) {
        const a0 = r() * TAU, r0 = Math.sqrt(r()) * s * 0.45, x0 = m + r0 * Math.cos(a0), y0 = m + r0 * Math.sin(a0);
        const a1 = Math.atan2(y0 - m, x0 - m), x1 = m + R * Math.cos(a1), y1 = m + R * Math.sin(a1);
        dot(c, x0 + (x1 - x0) * e, y0 + (y1 - y0) * e, s / 170);
      }
      c.lineWidth = s / 320; c.strokeStyle = rgba(col, 0.3); ring(c, m, m, R);
      const n = P.length, hot = Math.floor(t * 1.4) % ((n * (n - 1)) / 2);
      let k = 0;
      for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++, k++) {
        c.strokeStyle = k === hot ? col : rgba(col, 0.13); c.lineWidth = k === hot ? s / 150 : s / 400; seg(c, P[i], P[j]);
      }
      c.fillStyle = col; P.forEach(([x, y]) => dot(c, x, y, s / 75));
    },

    // Erdős #782: a Hilbert cube a₀ + {Σ bᵢ} is a projected cube; the squares hold none of high dimension.
    cube(c, s, t, col, big) {
      const m = s / 2, V = [], E = [];
      for (let i = 0; i < 16; i++) V.push([0, 1, 2, 3].map((b) => ((i >> b) & 1 ? 1 : -1)));
      for (let i = 0; i < 16; i++) for (let b = 0; b < 4; b++) if (!((i >> b) & 1)) E.push([i, i | (1 << b)]);
      const rot = (v, i, j, a) => { const x = v[i], y = v[j]; v[i] = x * Math.cos(a) - y * Math.sin(a); v[j] = x * Math.sin(a) + y * Math.cos(a); };
      const P = V.map((v0) => {
        const v = v0.slice(); rot(v, 0, 3, t * 0.45); rot(v, 1, 2, t * 0.27); rot(v, 0, 1, t * 0.13);
        const k = 1 / (2.7 - v[3]), x = v[0] * k, y = v[1] * k, z = v[2] * k, q = 1 / (2.4 - z);
        return [m + x * q * s * 0.62, m + y * q * s * 0.62, z];
      });
      c.lineWidth = s / 260;
      E.forEach(([i, j]) => { const z = (P[i][2] + P[j][2]) / 2; c.strokeStyle = rgba(col, 0.25 + 0.5 * (z + 0.7) / 1.4); seg(c, P[i], P[j]); });
      P.forEach(([x, y, z]) => { c.fillStyle = `rgba(${INK},${0.45 + 0.45 * (z + 0.7) / 1.4})`; dot(c, x, y, s / 95); });
      // the squares, as ticks around the rim
      c.strokeStyle = rgba(col, 0.45); c.lineWidth = s / 300;
      for (let j = 0; j <= 10; j++) { const a = -Math.PI / 2 + (TAU * j * j) / 101 + t * 0.05; seg(c, [m + s * 0.43 * Math.cos(a), m + s * 0.43 * Math.sin(a)], [m + s * 0.47 * Math.cos(a), m + s * 0.47 * Math.sin(a)]); }
    },

    // Erdős #324: a Sidon set; the arcs over all pairs have distinct midpoints, so all pair sums differ.
    sidon(c, s, t, col, big) {
      const M = [0, 1, 4, 10, 18, 23, 25], x0 = s * 0.13, x1 = s * 0.87, y = s * 0.64;
      const X = (v) => x0 + ((x1 - x0) * v) / 25;
      const pairs = [];
      for (let i = 0; i < M.length; i++) for (let j = i; j < M.length; j++) pairs.push([M[i], M[j]]);
      const shown = Math.min(pairs.length, Math.floor((t * 2.2) % (pairs.length + 8)));
      c.lineWidth = s / 300; c.strokeStyle = `rgba(${INK},.35)`; seg(c, [x0 - s * 0.03, y], [x1 + s * 0.03, y]);
      for (let k = 0; k < shown; k++) {
        const [a, b] = pairs[k], cx = (X(a) + X(b)) / 2, r = (X(b) - X(a)) / 2, last = k === shown - 1;
        c.strokeStyle = last ? col : rgba(col, 0.42); c.lineWidth = last ? s / 140 : s / 320;
        if (r > 0) { c.beginPath(); c.arc(cx, y, r, Math.PI, TAU); c.stroke(); }
        c.fillStyle = last ? col : rgba(col, 0.7); dot(c, cx, y + s * 0.045, last ? s / 80 : s / 150);
      }
      c.fillStyle = `rgba(${INK},.95)`; M.forEach((v) => dot(c, X(v), y, s / 70));
    },

    // Erdős #208: integers on a Sacks spiral; the squares of primes sieve out the non-squarefree ones.
    squarefree(c, s, t, col, big) {
      const N = big ? 1500 : 700, m = s / 2, R = s * 0.45, rot = t * 0.04;
      const sq = once("sqf" + N, () => {
        const f = new Uint16Array(N + 1);
        for (let p = 2; p * p <= N; p++) for (let q = p * p; q <= N; q += p * p) if (!f[q]) f[q] = p;
        return f;
      });
      const ps = [2, 3, 5, 7], cur = ps[Math.floor(t / 1.8) % ps.length], ph = (t / 1.8) % 1;
      for (let n = 1; n <= N; n++) {
        const r = R * Math.sqrt(n / N), a = TAU * Math.sqrt(n) + rot, x = m + r * Math.cos(a), y = m + r * Math.sin(a);
        if (!sq[n]) { c.fillStyle = rgba(col, 0.85); dot(c, x, y, s / (big ? 260 : 210)); }
        else if (n % (cur * cur) === 0) { c.fillStyle = rgba(RED, 0.9 * (1 - ph)); dot(c, x, y, s / 150); }
        else { c.fillStyle = `rgba(${INK},.14)`; dot(c, x, y, s / 420); }
      }
    },

    // Erdős #364: the powerful numbers as a sunflower; a triple u_k < u_{k+1} < u_{k+2} and its spread.
    powerful(c, s, t, col, big) {
      const U = big ? 4000 : 1600, m = s / 2, R = s * 0.45;
      const P = once("pow" + U, () => {
        const out = [];
        for (let n = 1; n <= U; n++) {
          let x = n, ok = true;
          for (let p = 2; p * p <= x && ok; p++) if (x % p === 0) { if (x % (p * p)) ok = false; while (x % p === 0) x /= p; }
          if (ok && x === 1) out.push(n);
        }
        return out;
      });
      const r = (u) => R * Math.sqrt(u / U);
      const k = Math.floor(t * 0.8) % (P.length - 2), sweep = -Math.PI / 2 + t * 0.35;
      c.lineWidth = s / 230;
      for (let j = k; j < k + 3; j++) { c.strokeStyle = rgba(col, j === k + 1 ? 0.45 : 0.85); ring(c, m, m, r(P[j])); }
      P.forEach((u, i) => {
        const a = u * 2.399963 + t * 0.03, on = i >= k && i < k + 3;
        c.fillStyle = on ? col : `rgba(${INK},.5)`; dot(c, m + r(u) * Math.cos(a), m + r(u) * Math.sin(a), on ? s / 70 : s / 170);
      });
      c.strokeStyle = col; c.lineWidth = s / 160;
      seg(c, [m + r(P[k]) * Math.cos(sweep), m + r(P[k]) * Math.sin(sweep)], [m + r(P[k + 2]) * Math.cos(sweep), m + r(P[k + 2]) * Math.sin(sweep)]);
    },

    // Towell's fourth conjecture: 1..27 two-coloured with no one-colour x+y=z+8w (distinct); 28 forces one.
    rado(c, s, t, col, big) {
      const k = 8, N = 28, m = s / 2, R = s * 0.36;
      const S = once("rado", () => {
        const sol = (C, n, need) => {
          for (let w = 1; w <= n; w++) for (let z = 1; z <= n; z++) {
            if (z === w) continue;
            const rhs = z + k * w;
            for (let x = 1; x < rhs - x; x++) {
              const y = rhs - x;
              if (y > n || x === z || x === w || y === z || y === w) continue;
              const q = [x, y, z, w];
              if (need && !q.includes(need)) continue;
              if (q.every((v) => C[v] === C[x])) return q;
            }
          }
          return null;
        };
        for (let r0 = 1; r0 <= 10; r0++) {
          const C = [0]; for (let v = 1; v <= N; v++) C.push(v <= r0 || v === k || v === 2 * k ? 1 : 0);
          if (sol(C, N - 1)) continue;
          for (const last of [0, 1]) { C[N] = last; const q = sol(C, N, N); if (q) return { C, q }; }
        }
        const C = [0], g = rng(3); for (let v = 1; v <= N; v++) C.push(g() < 0.5 ? 1 : 0);
        return { C, q: sol(C, N) || [1, 2, 3, 4] };
      });
      const T = 9, p = t % T, shownN = Math.min(N - 1, 1 + Math.floor(p / 0.1)) + (p > 3.4 ? 1 : 0), lit = p > 4 && p < 8.6;
      const pos = (v) => { const a = -Math.PI / 2 + (TAU * (v - 1)) / N; return [m + R * Math.cos(a), m + R * Math.sin(a)]; };
      c.lineWidth = s / 320; c.strokeStyle = `rgba(${INK},.2)`; ring(c, m, m, R);
      if (lit) {
        const Q = S.q.map(pos);
        c.strokeStyle = col; c.lineWidth = s / 130; seg(c, Q[0], Q[1]); seg(c, Q[2], Q[3]);
        c.setLineDash([s / 70, s / 90]); c.lineWidth = s / 260; seg(c, Q[0], Q[2]); seg(c, Q[1], Q[3]); c.setLineDash([]);
      }
      for (let v = 1; v <= N; v++) {
        const [x, y] = pos(v), inQ = lit && S.q.includes(v);
        if (v > shownN) { c.fillStyle = `rgba(${INK},.3)`; dot(c, x, y, s / 110); continue; }
        c.fillStyle = S.C[v] ? RED : BLUE; dot(c, x, y, inQ ? s / 48 : s / 72);
        if (v === N) { c.strokeStyle = col; c.lineWidth = s / 200; ring(c, x, y, s / 40 + (s / 120) * Math.sin(t * 6)); }
      }
    },

    // K₇ Ramsey multiplicity: a red/blue complete graph with one monochromatic seven-clique.
    ramsey(c, s, t, col, big) {
      const n = big ? 11 : 10, m = s / 2, R = s * 0.38, rot = t * 0.08;
      const G = once("ram" + n, () => {
        const g = rng(11), S = new Set([0, 1, 3, 4, 6, 7, 8]), E = [];
        for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) E.push([i, j, S.has(i) && S.has(j) ? 2 : g() < 0.5 ? 1 : 0]);
        return { S, E };
      });
      const P = []; for (let i = 0; i < n; i++) { const a = rot + (TAU * i) / n - Math.PI / 2; P.push([m + R * Math.cos(a), m + R * Math.sin(a)]); }
      const glow = 0.45 + 0.45 * (0.5 + 0.5 * Math.sin(t * 1.8));
      G.E.forEach(([i, j, k]) => {
        if (k === 2) { c.strokeStyle = rgba(RED, glow); c.lineWidth = s / 170; }
        else { c.strokeStyle = rgba(k ? RED : BLUE, 0.22); c.lineWidth = s / 420; }
        seg(c, P[i], P[j]);
      });
      P.forEach(([x, y], i) => {
        c.fillStyle = G.S.has(i) ? col : `rgba(${INK},.7)`; dot(c, x, y, G.S.has(i) ? s / 55 : s / 85);
      });
    },

    // Curvature–rigidity: in a cone, the squared distance from ζ_b to ζ_c ∔ tI(Z) is a parabola in t.
    cone(c, s, t, col, big) {
      const A = [s * 0.2, s * 0.8], L = s * 0.75, a1 = -0.28, a2 = -1.3;
      const E1 = [A[0] + L * Math.cos(a1), A[1] + L * Math.sin(a1)], E2 = [A[0] + L * Math.cos(a2), A[1] + L * Math.sin(a2)];
      c.fillStyle = rgba(col, 0.09); c.beginPath(); c.moveTo(...A); c.lineTo(...E1); c.lineTo(...E2); c.closePath(); c.fill();
      c.strokeStyle = rgba(col, 0.6); c.lineWidth = s / 260; seg(c, A, E1); seg(c, A, E2);
      const B = [s * 0.43, s * 0.42], Cc = [s * 0.36, s * 0.66], v = [0.95, -0.42];
      const tt = 0.5 + 0.5 * Math.sin(t * 0.7), tau = tt * s * 0.34, Q = [Cc[0] + v[0] * tau, Cc[1] + v[1] * tau];
      c.setLineDash([s / 90, s / 110]); c.strokeStyle = `rgba(${INK},.35)`; seg(c, Cc, [Cc[0] + v[0] * s * 0.36, Cc[1] + v[1] * s * 0.36]); c.setLineDash([]);
      c.strokeStyle = col; c.lineWidth = s / 140; seg(c, B, Q);
      c.fillStyle = `rgba(${INK},.95)`; dot(c, B[0], B[1], s / 60); dot(c, Cc[0], Cc[1], s / 75);
      c.fillStyle = col; dot(c, Q[0], Q[1], s / 55);
      // d²(t): the parabola, with the current t marked
      const ox = s * 0.6, oy = s * 0.82, w = s * 0.26, h = s * 0.17, d2 = (u) => { const x = Cc[0] + v[0] * u * s * 0.34 - B[0], y = Cc[1] + v[1] * u * s * 0.34 - B[1]; return (x * x + y * y) / (s * s * 0.12); };
      c.strokeStyle = `rgba(${INK},.3)`; c.lineWidth = s / 400; seg(c, [ox, oy], [ox + w, oy]); seg(c, [ox, oy], [ox, oy - h]);
      c.strokeStyle = rgba(col, 0.8); c.lineWidth = s / 260; c.beginPath();
      for (let i = 0; i <= 40; i++) { const u = i / 40, x = ox + u * w, y = oy - Math.min(1, d2(u)) * h; i ? c.lineTo(x, y) : c.moveTo(x, y); }
      c.stroke(); c.fillStyle = col; dot(c, ox + tt * w, oy - Math.min(1, d2(tt)) * h, s / 90);
    },
  };

  // The hub before anything is picked: a star polygon through the n directions of the ring.
  function star(c, s, t, n, cols) {
    const m = s / 2, R = s * 0.42, step = n > 4 ? Math.floor((n - 1) / 2) : 1, rot = -Math.PI / 2 + t * 0.03;
    c.lineWidth = s / 400;
    for (let i = 0; i < n; i++) {
      const a = rot + (TAU * i) / n, b = rot + (TAU * ((i + step) % n)) / n;
      c.strokeStyle = rgba(cols[i] || "#ffd166", 0.35); seg(c, [m + R * Math.cos(a), m + R * Math.sin(a)], [m + R * Math.cos(b), m + R * Math.sin(b)]);
    }
  }

  function prep(cv) {
    const c = cv.getContext("2d"), s = cv.width;
    c.setTransform(1, 0, 0, 1, 0, 0); c.clearRect(0, 0, s, s);
    c.save(); c.beginPath(); c.arc(s / 2, s / 2, s / 2, 0, TAU); c.clip(); c.lineCap = "round";
    return [c, s];
  }
  function draw(name, cv, t, col, big) {
    if (!figs[name] || !cv.width) return;
    const [c, s] = prep(cv);
    figs[name](c, s, t, col, !!big);
    c.restore();
  }
  function idle(cv, t, n, cols) {
    if (!cv.width) return;
    const [c, s] = prep(cv);
    star(c, s, t, n, cols);
    c.restore();
  }
  return { draw, idle, names: Object.keys(figs) };
})();
