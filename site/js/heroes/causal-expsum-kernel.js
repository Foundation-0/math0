/* Post 7. A slow power law kept by a few fading terms. The weights c and factors λ are the certified fits of the linked
   study with the least relative error over lags 1 to 4096, as whole numbers over 2^64. Each term needs one stored number
   that is multiplied by λ at every step, so the past itself is never kept. */
{
  const LAGS = 4096, SPAN = 240;
  const RAW = {
    one4: ["25100974123921980 234314265999884171 2229243141884134725 13841162464548641347",
      "18438457628108594188 18345801522704788532 17455004804307606123 10547769980632436563"],
    one8: ["11373853289066289 36970790394980764 110271676623280332 340330289195128471 1035761271262239453 2928888586530907984 6581046134176407191 7361733054359449561",
      "18442460535680622842 18420104371813242129 18353323100876143536 18149308106822051062 17522560610673591698 15682645548037176427 11028878173331123495 3363157872800294912"],
    one12: ["7473862423099855 19750962057720584 40091371682871416 80829065444553485 166597051567494914 345138835946971002 707012810239242541 1405018108207264403 2616354514614501364 4256952212820359024 5267493779190361504 3533543481430753033",
      "18443871863309613879 18430631763976097871 18401757351609504432 18343779692956089356 18225331957205061750 17980130127288223186 17474683449541184550 16454616441635901510 14491402339753258058 11067818450522678208 6170943398124833980 1463782664466707410"],
    half4: ["649507797559557765 1552954330390489986 4826106211028980473 10603418171536139327",
      "18442881117722578681 18376614412679048660 17698611116601135226 11818010127015837997"],
    half8: ["433144341531385222 530619157962187562 815290845639892784 1401703342378664150 2423682528348879141 3940959527352914730 5229045962580418458 3661498785368827901",
      "18444806695142092269 18426801856752632300 18370598655093339036 18197826616333552737 17659150267438774979 16040079646601370095 11769285767467431113 4082756787578474185"],
    half12: ["348437989051775021 376468916924403734 447002483570058040 585600850452548967 816998188388592687 1163424109407755227 1647680304590244287 2272563803308670246 2953282227209475429 3386219550549260245 2995218467331588560 1453741365691813541",
      "18445467454960898349 18434651753733092496 18409101320409484568 18357200486191510080 18250996429212780585 18030203258609339617 17571755746786643463 16637202216312265674 14812643694908711540 11558966390207276464 6728421799255234609 1775773969217506095"],
  };
  const FITS = Object.fromEntries(Object.entries(RAW).map(([k, v]) => { const [c, l] = v.map((s) => s.split(" ").map((x) => Number(x) / 2 ** 64)); return [k, c.map((x, i) => ({ c: x, l: l[i] })).sort((a, b) => a.l - b.l)]; }));
  const target = (beta, j) => (beta === "one" ? 1 / j : 1 / Math.sqrt(j)), sum = (terms, j) => terms.reduce((s, { c, l }) => s + c * l ** (j - 1), 0);
  const worst = (beta, terms) => { let w = 0, at = 1; const v = terms.map(({ c }) => c); for (let j = 1; j <= LAGS; j++) { let s = 0; for (let i = 0; i < v.length; i++) { s += v[i]; v[i] *= terms[i].l; } const e = Math.abs(s / target(beta, j) - 1); if (e > w) { w = e; at = j; } } return [w, at]; };
  const lag = (x) => Math.max(1, Math.min(LAGS, Math.round(2 ** ((12 * x) / SPAN)))), half = ({ l }) => Math.log(2) / -Math.log(l);

  M0H.figure("causal-expsum-kernel", {
    shape: [1.8, 0.72],
    controls: {
      beta: { type: "choice", label: "Target", options: [["one", "1/j"], ["half", "1/√j"]], value: "one" },
      m: { type: "choice", label: "Terms", options: [["4", "4 terms"], ["8", "8 terms"], ["12", "12 terms"]], value: "8" },
      at: { type: "range", label: "Lag", min: 0, max: SPAN, value: 140, show: (v) => String(lag(v)) },
      all: { type: "button", label: "All terms on" },
    },
    data: { RAW, FITS, target, sum, worst, lag, half },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, RED, VIOLET, rgba, clamp, near, line, dot, box, text } = M0H, JS = Array.from({ length: 193 }, (_, i) => 2 ** (i / 16)), WHOLE = [...new Set(Array.from({ length: 481 }, (_, i) => Math.round(2 ** (i / 40))))];
      let off, over = -1, plot = null, chips = [], terms, bad, shown = [];
      const redo = () => { bad = worst(ui.v.beta, terms.filter((_, i) => !off.has(i))); }, load = () => { terms = FITS[ui.v.beta + ui.v.m]; off = new Set(); over = -1; shown = []; redo(); };
      const flip = (i) => { if (off.has(i)) off.delete(i); else off.add(i); redo(); ui.settle(); };
      const chip = (x, y) => chips.findIndex((r) => x >= r[0] && x <= r[0] + r[2] && y >= r[1] && y <= r[1] + r[3]), inside = (x, y) => plot && x >= plot[0] && x <= plot[0] + plot[2] && y >= plot[1] && y <= plot[1] + plot[3];
      load();
      return {
        change(k) { if (k !== "at") load(); },
        press() { off.clear(); redo(); ui.settle(); },
        hover(x, y) { over = x === null ? -1 : chip(x, y); return over >= 0 || (x !== null && !!inside(x, y)); },
        tap(x, y) { const i = chip(x, y); if (i >= 0) flip(i); else if (inside(x, y)) ui.set("at", Math.round((SPAN * (x - plot[0])) / plot[2])); },
        key(k) {
          if (k === "ArrowRight" || k === "ArrowLeft") ui.set("at", clamp(ui.v.at + (k === "ArrowRight" ? 5 : -5), 0, SPAN)); else if (k === "ArrowDown") over = (over + 1) % terms.length; else if (k === "ArrowUp") over = (Math.max(over, 0) + terms.length - 1) % terms.length;
          else if ((k === "Enter" || k === " ") && over >= 0) flip(over); else return false;
          return true;
        },
        frame(c, w, h, t, dt) {
          const wide = w > 620, fs = clamp(w / 50, 13, 16), { beta } = ui.v, J = lag(ui.v.at), low = beta === "one" ? -4.2 : -2.4, live = terms.map((_, i) => (shown[i] = near(shown[i], off.has(i) ? 0 : 1, dt))), now = terms.map((q, i) => ({ c: q.c * live[i], l: q.l }));
          const gx = wide ? w * 0.085 : w * 0.14, gw = wide ? w * 0.5 : w * 0.8, gy = wide ? h * 0.1 : h * 0.05, gh = wide ? h * 0.56 : h * 0.4, ey = gy + gh + fs * 2.9, eh = wide ? h * 0.13 : h * 0.07; plot = [gx, gy, gw, ey + eh - gy];
          const X = (j) => gx + (gw * Math.log2(j)) / 12, Y = (v) => gy + (gh * (0.15 - clamp(Math.log10(Math.max(v, 1e-12)), low - 1, 0.15))) / (0.15 - low), pow = ["1", "10⁻¹", "10⁻²", "10⁻³", "10⁻⁴"];
          for (let e = 0; e >= low; e--) { c.lineWidth = 1; c.strokeStyle = "rgba(245,241,232,.12)"; line(c, [gx, Y(10 ** e)], [gx + gw, Y(10 ** e)]); text(c, pow[-e], gx - 7, Y(10 ** e), fs * 0.82, rgba(INK, 0.65), { align: "right" }); }
          for (const j of [1, 8, 64, 512, 4096]) text(c, String(j), X(j), gy + gh + fs * 0.95, fs * 0.82, rgba(INK, 0.65));
          c.save(); c.beginPath(); c.rect(gx, gy, gw, gh); c.clip();
          const curve = (f) => { c.beginPath(); JS.forEach((j, i) => c[i ? "lineTo" : "moveTo"](X(j), Y(f(j)))); c.stroke(); };
          now.forEach((q, i) => { c.lineWidth = i === over ? 2.6 : 1.2; c.strokeStyle = off.has(i) ? rgba(RED, 0.35) : rgba(VIOLET, i === over ? 1 : 0.6); if (off.has(i)) c.setLineDash([3, 5]); curve((j) => terms[i].c * q.l ** (j - 1)); c.setLineDash([]); });
          c.lineWidth = 7; c.strokeStyle = rgba(GOLD, 0.45); curve((j) => target(beta, j)); c.lineWidth = 2.2; c.strokeStyle = CYAN; curve((j) => sum(now, j)); c.restore();

          // how far the sum is from the target, as a share of the target
          const E = off.size ? 1 : bad[0] * 1.15, EY = (v) => ey + (eh * (1 - clamp(v / E, -1, 1))) / 2; c.lineWidth = 1; c.strokeStyle = "rgba(245,241,232,.25)"; line(c, [gx, EY(0)], [gx + gw, EY(0)]);
          c.lineWidth = 1.8; c.strokeStyle = CYAN; c.beginPath(); WHOLE.forEach((j, i) => c[i ? "lineTo" : "moveTo"](X(j), EY(sum(now, j) / target(beta, j) - 1))); c.stroke();
          text(c, "error, as a share of the target", gx, ey - fs * 0.45, fs * 0.88, rgba(INK, 0.8), { align: "left" }); text(c, "lag j", gx + gw, ey - fs * 0.45, fs * 0.88, rgba(INK, 0.8), { align: "right" });
          c.lineWidth = 1; c.strokeStyle = rgba(INK, 0.5); line(c, [X(J), gy], [X(J), ey + eh]); const v = sum(now, J), aim = target(beta, J); c.fillStyle = "#07060f"; dot(c, X(J), Y(v), 7); c.fillStyle = CYAN; dot(c, X(J), Y(v), 5);
          const ky = gy + fs * 0.9, kx = gx + gw; text(c, "target", kx, ky, fs * 0.92, INK, { align: "right" }); text(c, "sum of the terms", kx, ky + fs * 1.35, fs * 0.92, INK, { align: "right" }); const dash = (y, hue, width, name) => { c.lineWidth = width; c.strokeStyle = hue; const l = c.measureText(name).width; line(c, [kx - l - 24, y], [kx - l - 9, y]); }; dash(ky, rgba(GOLD, 0.6), 6, "target"); dash(ky + fs * 1.35, CYAN, 2.4, "sum of the terms");

          // the terms, each a switch
          const n = terms.length, cols = wide ? 1 : 3, x0 = wide ? w * 0.655 : w * 0.05, cw = wide ? w * 0.29 : (w * 0.9) / 3, y0 = wide ? h * 0.13 : ey + eh + fs * 2.4, rh = wide ? Math.min((h * 0.8) / n, fs * 2.6) : Math.min(((h - y0) / Math.ceil(n / 3)) * 0.96, fs * 2.6);
          text(c, "terms, and steps to halve each", x0, y0 - fs * (wide ? 0.9 : 0.75), fs * 0.9, rgba(INK, 0.85), { align: "left" });
          chips = terms.map((q, i) => {
            const x = x0 + cw * (i % cols), y = y0 + rh * Math.floor(i / cols), on = !off.has(i), hl = half(q), mid = y + rh / 2; c.lineWidth = i === over ? 2 : 1; c.fillStyle = rgba(VIOLET, on ? 0.2 : 0.02); c.strokeStyle = i === over ? INK : rgba(on ? VIOLET : RED, 0.55); box(c, x + 2, y + 2, cw - 4, rh - 4, 6); c.fill(); c.stroke();
            c.fillStyle = on ? VIOLET : "#07060f"; dot(c, x + 13, mid, 4.5); if (!on) { c.lineWidth = 1.4; c.strokeStyle = RED; M0H.ring(c, x + 13, mid, 4.5); } text(c, `${hl < 10 ? hl.toFixed(1) : Math.round(hl)}`, x + 24, mid, fs * 0.95, on ? INK : rgba(INK, 0.55), { align: "left" });
            if (wide) { c.fillStyle = rgba(VIOLET, on ? 0.8 : 0.2); box(c, x + cw * 0.36, mid - 3, (cw * 0.58 * Math.log2(1 + hl)) / 13, 6, 3); c.fill(); }
            return [x, y, cw, rh];
          });
          const pc = (x) => `${(100 * x).toFixed(x < 1e-4 ? 5 : x < 0.01 ? 3 : 1)}%`, exact = aim && terms.reduce((s, q, i) => s + (off.has(i) ? 0 : q.c * q.l ** (J - 1)), 0);
          ui.read(`Lag ${J}: the target is ${aim.toPrecision(4)} and ${n - off.size} term${n - off.size === 1 ? "" : "s"} add up to ${exact.toPrecision(4)}. ${off.size ? `${off.size} off: the worst error is ${pc(bad[0])}, at lag ${bad[1]}` : `Over all lags to 4096 the error is never above ${pc(bad[0])}`}`);
        },
      };
    },
  });
}
