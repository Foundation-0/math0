/* Post 5. Dual-cone excision in the 17-person pair graphs and Galois independence across the archive.
   In Ring and Kiss, two universal hubs (Clothes and Voice) cone off the same 5-cycle from opposite sides.
   Intersecting the two graphs deletes both sets of apex chords and leaves an unfilled circle C_5 (beta_1 = 1, 0 torsion).
   In Galois mode, the four recurrence fields split into disjoint blocks C_2 x C_2 x S_3 x S_4 (order 576, degree 48). */
{
  const C5_VERTS = ["Clothes", "Feather", "White", "Older Sister", "Voice"];
  const C5_EDGES = [[0, 1], [1, 2], [2, 3], [3, 4], [4, 0]];
  const RING_CHORDS = [[0, 2], [0, 3]];   // Clothes-White, Clothes-Older Sister (in Ring only)
  const KISS_CHORDS = [[4, 1], [4, 2]];   // Voice-Feather, Voice-White (in Kiss only)
  const ABSENT_CHORDS = [[1, 3]];         // Feather-Older Sister (in neither)

  const GALOIS_BLOCKS = [
    { name: "phi (clock / wheel)", poly: "x² − x − 1", group: "C₂", gOrder: 2, stab: 1, disc: 5, ram: "{5}", deg: 2, note: "real quadratic" },
    { name: "1 + √2 (burst / Pell)", poly: "x² − 2x − 1", group: "C₂", gOrder: 2, stab: 1, disc: 8, ram: "{2}", deg: 2, note: "Dirichlet unit" },
    { name: "beta_3 (3-letter)", poly: "x³ − x² − x − 1", group: "S₃", gOrder: 6, stab: 2, disc: -44, ram: "{2, 11}", deg: 3, note: "Q(√−11) non-real" },
    { name: "beta_4 (4-buffer)", poly: "x⁴ − x³ − x² − x − 1", group: "S₄", gOrder: 24, stab: 6, disc: -563, ram: "{563}", deg: 4, note: "563 prime" },
  ];

  const bettiOf = (mode) => (
    mode === "ring" ? { v: 5, e: 7, t: 3, b0: 1, b1: 0, chi: 1, chords: RING_CHORDS, label: "Ring (Clothes cone)" }
    : mode === "kiss" ? { v: 5, e: 7, t: 3, b0: 1, b1: 0, chi: 1, chords: KISS_CHORDS, label: "Kiss (Voice cone)" }
    : { v: 5, e: 5, t: 0, b0: 1, b1: 1, chi: 0, chords: [], label: "Ring ∩ Kiss (C₅ spine)" }
  );

  const galoisOrder = () => GALOIS_BLOCKS.reduce((a, b) => a * b.gOrder, 1);
  const stabilizerOrder = () => GALOIS_BLOCKS.reduce((a, b) => a * b.stab, 1);
  const compositumDegree = () => galoisOrder() / stabilizerOrder();
  const zSqrt2Mul = ([a, b], [c, d]) => [a * c + 2 * b * d, a * d + b * c];

  M0H.figure("dual-cone-galois", {
    shape: [1.75, 0.84],
    controls: {
      view: { type: "choice", label: "View", options: [["cone", "Dual-cone C₅"], ["galois", "Galois deg 48"]], value: "cone" },
      graph: { type: "choice", label: "Graph", options: [["inter", "Ring ∩ Kiss"], ["ring", "Ring"], ["kiss", "Kiss"]], value: "inter" },
    },
    data: { C5_VERTS, C5_EDGES, RING_CHORDS, KISS_CHORDS, ABSENT_CHORDS, GALOIS_BLOCKS, bettiOf, galoisOrder, stabilizerOrder, compositumDegree, zSqrt2Mul },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, VIOLET, rgba, line, dot, box, text, clamp } = M0H;
      const BLOCK_COLS = [GOLD, CYAN, VIOLET, INK];
      return {
        change() {},
        frame(c, w, h) {
          const { view, graph } = ui.v, big = w > 620, fs = clamp(w / 52, 11, 14.5);

          if (view === "cone") {
            const st = bettiOf(graph);
            const cx = big ? w * 0.29 : w * 0.5, cy = big ? h * 0.51 : h * 0.35;
            const R = big ? Math.min(w * 0.19, h * 0.34) : Math.min(w * 0.3, h * 0.22);
            const pts = C5_VERTS.map((_, i) => {
              const th = -Math.PI / 2 + (i * 2 * Math.PI) / 5;
              return [cx + R * Math.cos(th), cy + R * Math.sin(th)];
            });

            // shaded triangles when coned off by Ring or Kiss
            if (graph === "ring" || graph === "kiss") {
              const apex = graph === "ring" ? 0 : 4;
              const col = graph === "ring" ? GOLD : CYAN;
              const tris = graph === "ring" ? [[0, 1, 2], [0, 2, 3], [0, 3, 4]] : [[4, 0, 1], [4, 1, 2], [4, 2, 3]];
              c.fillStyle = rgba(col, 0.16);
              for (const [a, b, d] of tris) {
                c.beginPath();
                c.moveTo(pts[a][0], pts[a][1]); c.lineTo(pts[b][0], pts[b][1]); c.lineTo(pts[d][0], pts[d][1]);
                c.closePath(); c.fill();
              }
              c.strokeStyle = rgba(col, 0.88); c.lineWidth = 2.2;
              for (const [u, v] of st.chords) line(c, pts[u], pts[v]);
              // draw the absent opposite chords faintly dashed
              const opp = graph === "ring" ? KISS_CHORDS : RING_CHORDS;
              c.strokeStyle = rgba(INK, 0.18); c.lineWidth = 1; c.setLineDash([4, 4]);
              for (const [u, v] of opp) line(c, pts[u], pts[v]);
              c.setLineDash([]);
              text(c, `apex: ${C5_VERTS[apex]}`, cx, cy, fs * 0.78, col, { italic: true });
            } else {
              // intersection: draw deleted Ring and Kiss chords as faint dashed crosses
              c.setLineDash([4, 4]); c.lineWidth = 1.2;
              c.strokeStyle = rgba(GOLD, 0.35);
              for (const [u, v] of RING_CHORDS) line(c, pts[u], pts[v]);
              c.strokeStyle = rgba(CYAN, 0.35);
              for (const [u, v] of KISS_CHORDS) line(c, pts[u], pts[v]);
              c.setLineDash([]);
              text(c, "H₁ = ℤ", cx, cy - fs * 0.25, fs * 1.0, VIOLET);
              text(c, "0 torsion", cx, cy + fs * 0.72, fs * 0.74, rgba(INK, 0.7), { italic: true });
            }

            // rim edges of C_5 (present in both Ring and Kiss)
            c.strokeStyle = graph === "inter" ? VIOLET : INK;
            c.lineWidth = graph === "inter" ? 2.8 : 2.1;
            for (const [u, v] of C5_EDGES) line(c, pts[u], pts[v]);

            // vertices and labels
            for (let i = 0; i < 5; i++) {
              const [px, py] = pts[i];
              const col = i === 0 ? GOLD : i === 4 ? CYAN : INK;
              c.fillStyle = col; dot(c, px, py, i === 0 || i === 4 ? 5.2 : 4.0);
              const th = -Math.PI / 2 + (i * 2 * Math.PI) / 5;
              const lx = cx + (R + fs * 1.45) * Math.cos(th);
              const ly = cy + (R + fs * 1.25) * Math.sin(th);
              text(c, C5_VERTS[i], lx, ly, fs * 0.78, col);
            }

            // right (or bottom): chord partition & exact homology ledger
            const bx = big ? w * 0.56 : w * 0.08, by = big ? h * 0.14 : h * 0.65;
            const bw = big ? w * 0.40 : w * 0.84;
            text(c, st.label, bx, by + fs * 0.4, fs * 1.02, INK, { align: "left" });
            text(c, `f = [${st.v}, ${st.e}, ${st.t}]   beta = [${st.b0}, ${st.b1}, 0]   chi = ${st.chi}`, bx, by + fs * 1.65, fs * 0.82, graph === "inter" ? VIOLET : rgba(INK, 0.78), { align: "left" });

            const rows = [
              { label: "5 rim edges (both graphs)", col: VIOLET, active: true, count: 5 },
              { label: "2 Ring-only chords (Clothes)", col: GOLD, active: graph === "ring", count: 2 },
              { label: "2 Kiss-only chords (Voice)", col: CYAN, active: graph === "kiss", count: 2 },
              { label: "1 absent chord (Feather-Sister)", col: INK, active: false, count: 1 },
            ];
            const rowTop = by + fs * 2.9, step = big ? fs * 2.35 : fs * 1.75;
            for (let i = 0; i < rows.length; i++) {
              const r = rows[i], ry = rowTop + i * step;
              box(c, bx, ry, bw, step * 0.78, 4);
              c.fillStyle = rgba(r.col, r.active ? 0.14 : 0.04); c.fill();
              c.strokeStyle = rgba(r.col, r.active ? 0.65 : 0.18); c.lineWidth = 1; c.stroke();
              text(c, r.label, bx + 8, ry + step * 0.43, fs * 0.76, r.active ? r.col : rgba(INK, 0.45), { align: "left" });
              text(c, r.active ? "in" : "out", bx + bw - 8, ry + step * 0.43, fs * 0.74, r.active ? r.col : rgba(INK, 0.35), { align: "right", italic: true });
            }
            text(c, "5 + 2 + 2 + 1 = 10 pairs on 5 vertices", bx, rowTop + 4 * step + fs * 0.55, fs * 0.74, rgba(INK, 0.65), { align: "left", italic: true });

            ui.read(
              graph === "inter"
                ? "Ring ∩ Kiss deletes all 4 apex chords (2 from Clothes, 2 from Voice) and leaves an unfilled 5-cycle C₅ with beta = [1, 1, 0], chi = 0 and zero Z-torsion"
                : `${st.label} fills the 5-cycle with 2 apex chords into 3 triangles: f = [5, 7, 3], beta = [1, 0, 0], chi = 1 (contractible)`
            );
          } else {
            // Galois ramification decomposition view
            const padX = w * 0.06, topY = h * 0.12;
            const bw = w - 2 * padX;
            text(c, "Four disjoint Galois blocks: C₂ × C₂ × S₃ × S₄  (order 576, compositum degree 48)", padX, topY, fs * 0.96, INK, { align: "left" });
            text(c, "All 6 recurrence eigenvalues are Pisot (0 Salem), yet no low-degree number field contains them.", padX, topY + fs * 1.35, fs * 0.78, rgba(INK, 0.72), { align: "left", italic: true });

            const cardY = topY + fs * 2.5, gap = 10;
            const cols = big ? 4 : 2, cardW = (bw - gap * (cols - 1)) / cols;
            const cardH = big ? h * 0.46 : h * 0.28;
            for (let i = 0; i < GALOIS_BLOCKS.length; i++) {
              const b = GALOIS_BLOCKS[i], col = BLOCK_COLS[i];
              const gx = padX + (i % cols) * (cardW + gap);
              const gy = cardY + Math.floor(i / cols) * (cardH + gap);
              box(c, gx, gy, cardW, cardH, 6);
              c.fillStyle = rgba(col, 0.08); c.fill();
              c.strokeStyle = rgba(col, 0.6); c.lineWidth = 1.4; c.stroke();
              text(c, `${b.group}  (|G| = ${b.gOrder})`, gx + cardW * 0.5, gy + fs * 1.25, fs * 0.92, col);
              text(c, b.name, gx + cardW * 0.5, gy + fs * 2.45, fs * 0.74, INK);
              text(c, b.poly, gx + cardW * 0.5, gy + fs * 3.65, fs * 0.74, rgba(INK, 0.8));
              text(c, `Δ = ${b.disc}   ram ${b.ram}`, gx + cardW * 0.5, gy + fs * 4.85, fs * 0.74, col);
              text(c, b.note, gx + cardW * 0.5, gy + fs * 6.0, fs * 0.70, rgba(INK, 0.65), { italic: true });
            }

            const footY = big ? cardY + cardH + fs * 1.7 : cardY + 2 * (cardH + gap) + fs * 0.8;
            text(c, `Full Galois order = 2 × 2 × 6 × 24 = ${galoisOrder()}   |   root stabilizer = 1 × 1 × 2 × 6 = ${stabilizerOrder()}   |   [K : Q] = ${compositumDegree()}`, w * 0.5, footY, fs * 0.82, INK);
            text(c, "2-adic overlap resolved: Q(√−11) is imaginary while Q(√5, √2) is totally real; prime 563 is unramified in L₁L₂L₃.", w * 0.5, footY + fs * 1.35, fs * 0.74, rgba(INK, 0.68), { italic: true });

            ui.read(
              `Galois closures C₂ × C₂ × S₃ × S₄ have order ${galoisOrder()} and stabilizer ${stabilizerOrder()}, giving compositum degree ${compositumDegree()} across ramification sets {5}, {2}, {2,11} and {563}`
            );
          }
        },
      };
    },
  });
}
