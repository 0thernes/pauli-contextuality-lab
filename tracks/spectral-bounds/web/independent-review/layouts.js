/* Geometric layouts & subgeometry overlays for Pauli Contextuality Lab (Track 1).
 *
 * Implements Metod Saniga's three geometric figure plates with exact finite-geometry fidelity:
 *   1. Plate 1 (ppig_bw.pdf): 15-fold Singer-cycle Point-Plane Incidence Graph (PPIG)
 *      of Q+(7,2) (`4h` & `4oct`, 135/134 observables):
 *        - 30 main vertices alternating pure-Z (15) and pure-X (15) around a 30-gon
 *          with YYYY = ZZZZ·XXXX centered at 12 o'clock;
 *        - 30 outer rim nodes (offsets d=0, d=14; |delta|=1) strictly OUTSIDE the 30-gon;
 *        - 75 interior chord nodes (offsets d=13, 2, 3, 8, 6) placed LITERALLY ON their
 *          exact Euclidean straight chords Z[i]--X[j], framing the tangent-chord central
 *          void (radius cos(13*pi/30) = 0.2079 * R30) with zero overlaps.
 *   2. Plate 2 (linear-troily-heptad.pdf): 7-fold rotational Conwell heptad model of W(5,2)
 *      (`3f`, 63 observables; optional isomorphic 4-qubit Plate-2 labels YZIX..IYXX):
 *        - Central III/IIII hexagon;
 *        - 7 Conwell heptad vertices on a regular heptagon;
 *        - 21 outer pairwise-product nodes (3 radial spokes per heptad vertex, offsets 2, 4, 6);
 *        - 35 interior triple-product nodes in 5 color-coded 7-rings (cyan, red, purple,
 *          yellow, green) + 5 canonical colored triangles & indicator dots obeying
 *          H_a · H_b · H_c = dotted observable of matching color.
 *   3. Plate 3 (octad-of-troilies2.pdf): 8-around-1 Octagon of 9 synchronized PPIG diagrams
 *      (central bold octagon framing YZYZ [71 collinear pts] surrounded by the 8 off-quadric
 *      poles IIIY, ZZYZ, XZYZ, IYZX, IYXX, IXYZ, IYIZ, IIYX [63 pts each]), plus interactive
 *      single-PPIG troily overlays and Theorem 26(b) bipartite U(210)+D(45) ovoid layout (`4q9`).
 */
(function (root) {
  'use strict';

  function popcount(x) {
    let n = 0;
    while (x) {
      x &= x - 1;
      n++;
    }
    return n;
  }

  function symp(N, u, v) {
    const mask = (1 << N) - 1;
    const xu = u & mask;
    const zu = u >> N;
    const xv = v & mask;
    const zv = v >> N;
    return popcount((xu & zv) ^ (zu & xv)) & 1;
  }

  function qform(N, u) {
    const mask = (1 << N) - 1;
    return popcount((u & mask) & (u >> N)) & 1;
  }

  function pauliToCode(s) {
    const N = s.length;
    let x = 0;
    let z = 0;
    for (let i = 0; i < N; i++) {
      const bit = 1 << (N - 1 - i);
      const ch = s[i];
      if (ch === 'X' || ch === 'Y') x |= bit;
      if (ch === 'Z' || ch === 'Y') z |= bit;
    }
    return x | (z << N);
  }

  function codeToPauli(N, code) {
    const mask = (1 << N) - 1;
    const x = code & mask;
    const z = code >> N;
    let s = '';
    for (let i = 0; i < N; i++) {
      const bit = 1 << (N - 1 - i);
      s += 'IXZY'[((x & bit) ? 1 : 0) + ((z & bit) ? 2 : 0)];
    }
    return s;
  }

  // ---------------------------------------------------------------------------
  // 1. Plate 2 (linear-troily-heptad.pdf): 7-Fold Conwell Heptad Model of W(5,2)
  // ---------------------------------------------------------------------------
  const HEPTAD_3Q_LABELS = ['XII', 'YII', 'ZXI', 'ZYI', 'ZZX', 'ZZY', 'ZZZ'];
  const HEPTAD_3Q_CODES = HEPTAD_3Q_LABELS.map(pauliToCode); // [4, 36, 34, 50, 49, 57, 56]

  // Exact 4-qubit Conwell heptad from M. Saniga's linear-troily-heptad.pdf (symplectically isomorphic to 3f)
  const HEPTAD_4Q_LABELS = ['YZIX', 'YXII', 'IZYZ', 'XIYX', 'YYYI', 'ZXZY', 'IYXX'];
  const HEPTAD_4Q_CODES = HEPTAD_4Q_LABELS.map(pauliToCode);

  // Build exact linear symplectic isomorphism map: 3Q W(5,2) code -> 4Q linear troily code & label
  const ISO_3Q_TO_4Q_CODE = new Map();
  const ISO_3Q_TO_4Q_LABEL = new Map();
  for (let mask = 1; mask < 64; mask++) {
    let c3 = 0;
    let c4 = 0;
    for (let b = 0; b < 6; b++) {
      if ((mask >> b) & 1) {
        c3 ^= HEPTAD_3Q_CODES[b];
        c4 ^= HEPTAD_4Q_CODES[b];
      }
    }
    ISO_3Q_TO_4Q_CODE.set(c3, c4);
    ISO_3Q_TO_4Q_LABEL.set(c3, codeToPauli(4, c4));
  }

  // 5 cyclic triple orbits matching Plate 2 colors & exact canonical triangle+dot representatives
  // Each canonicalTriangle = [a, b, c] satisfies dotSlot -> triple(dotSlot) == [a, b, c] mod 7
  const HEPTAD_ORBITS = [
    { id: 'cyan',   name: 'Cyan (0,1,6)',   triple: [0, 1, 6], dotSlot: 0, tri: [6, 0, 1], r: 0.51, dth: 0.0,         color: '#38bdf8' },
    { id: 'red',    name: 'Red (0,2,3)',    triple: [0, 2, 3], dotSlot: 3, tri: [3, 5, 6], r: 0.43, dth: 0.24,        color: '#fb7185' },
    { id: 'purple', name: 'Purple (0,4,5)', triple: [0, 4, 5], dotSlot: 4, tri: [1, 2, 4], r: 0.43, dth: -0.24,       color: '#a78bfa' },
    { id: 'yellow', name: 'Yellow (0,1,4)', triple: [0, 1, 4], dotSlot: 3, tri: [0, 3, 4], r: 0.29, dth: Math.PI / 7, color: '#facc15' },
    { id: 'green',  name: 'Green (0,2,5)',  triple: [0, 2, 5], dotSlot: 0, tri: [0, 2, 5], r: 0.17, dth: 0.0,         color: '#4ade80' },
  ];

  function buildHeptadLayout(points, w, h, opts) {
    const options = opts || {};
    const use4Q = Boolean(options.use4Q);
    const heptCodes = use4Q ? HEPTAD_4Q_CODES : HEPTAD_3Q_CODES;
    const heptLabels = use4Q ? HEPTAD_4Q_LABELS : HEPTAD_3Q_LABELS;
    const nQ = use4Q ? 4 : 3;

    const cx = w / 2;
    const cy = h / 2;
    const R = Math.min(w, h) * 0.44;
    const R_HEPT = 0.67;
    const meta = new Map();
    const heptVerts = [];
    const spokes = [];
    const canonicalTriangles = [];

    for (let k = 0; k < 7; k++) {
      const th = -Math.PI / 2 + (2 * Math.PI * k) / 7;
      const vx = cx + R * R_HEPT * Math.cos(th);
      const vy = cy + R * R_HEPT * Math.sin(th);
      const v = heptCodes[k];
      const lbl = heptLabels[k];
      heptVerts.push({ v, label: lbl, x: vx, y: vy, k });
      meta.set(v, {
        v, x: vx, y: vy, role: 'heptad', k, parents: [k],
        ringColor: '#eef4ed', radius: 7.4,
        label3: HEPTAD_3Q_LABELS[k],
        label4: HEPTAD_4Q_LABELS[k],
        note: `Conwell heptad H${k} = ${lbl}`,
      });
      // Exact Plate 2 radial outer pair spokes: offsets (2, 4, 6) from H_k
      const branches = [
        { off: 2, dth: -0.17, rb: 0.90 },
        { off: 4, dth: 0.0,   rb: 0.96 },
        { off: 6, dth: 0.17,  rb: 0.90 },
      ];
      for (const br of branches) {
        const k2 = (k + br.off) % 7;
        const c = heptCodes[k] ^ heptCodes[k2];
        const px = cx + R * br.rb * Math.cos(th + br.dth);
        const py = cy + R * br.rb * Math.sin(th + br.dth);
        spokes.push({ x1: vx, y1: vy, x2: px, y2: py, v: c });
        meta.set(c, {
          v: c, x: px, y: py, role: 'pair', k, parents: [k, k2],
          ringColor: '#94a3b8', radius: 5.0,
          label3: codeToPauli(3, HEPTAD_3Q_CODES[k] ^ HEPTAD_3Q_CODES[k2]),
          label4: codeToPauli(4, HEPTAD_4Q_CODES[k] ^ HEPTAD_4Q_CODES[k2]),
          note: `Pair H${k} · H${k2} (${heptLabels[k]} · ${heptLabels[k2]})`,
        });
      }
    }

    for (const orb of HEPTAD_ORBITS) {
      for (let k = 0; k < 7; k++) {
        const a = (k + orb.triple[0]) % 7;
        const b = (k + orb.triple[1]) % 7;
        const cIdx = (k + orb.triple[2]) % 7;
        const code = heptCodes[a] ^ heptCodes[b] ^ heptCodes[cIdx];
        const th = -Math.PI / 2 + (2 * Math.PI * k) / 7 + orb.dth;
        const px = cx + R * orb.r * Math.cos(th);
        const py = cy + R * orb.r * Math.sin(th);
        const isDotted = k === orb.dotSlot;
        const node = {
          v: code, x: px, y: py, role: 'triple', orbit: orb.id, parents: [a, b, cIdx],
          ringColor: orb.color, radius: 5.1, dotted: isDotted,
          label3: codeToPauli(3, HEPTAD_3Q_CODES[a] ^ HEPTAD_3Q_CODES[b] ^ HEPTAD_3Q_CODES[cIdx]),
          label4: codeToPauli(4, HEPTAD_4Q_CODES[a] ^ HEPTAD_4Q_CODES[b] ^ HEPTAD_4Q_CODES[cIdx]),
          note: `${orb.name}: H${a}·H${b}·H${cIdx}` + (isDotted ? ' [● dotted triangle product]' : ''),
        };
        meta.set(code, node);
        if (isDotted) {
          canonicalTriangles.push({
            orbit: orb.id,
            color: orb.color,
            verts: [a, b, cIdx],
            dotCode: code,
            dotX: px,
            dotY: py,
          });
        }
      }
    }

    const positions = points.map((v) => meta.get(v));
    return {
      kind: 'saniga-heptad',
      title: 'Saniga 7-fold Conwell Heptad (Plate 2)',
      credit: '7-fold Conwell heptad model of W(5,2) after M. Saniga (linear-troily-heptad.pdf: 7 heptad + 21 pairs + 35 colored triples & 5 dotted triangles)',
      positions,
      byCode: meta,
      centerHex: { x: cx, y: cy, r: R * 0.075, label: nQ === 4 ? 'IIII' : 'III' },
      heptVerts,
      spokes,
      orbits: HEPTAD_ORBITS,
      canonicalTriangles,
    };
  }

  function buildHeptad3QLayout(points, w, h) {
    return buildHeptadLayout(points, w, h, { use4Q: false });
  }

  function getHeptadOverlaySet(profile, mode) {
    if (!mode || mode === 'all') return null;
    const is4Q = profile.qubits === 4;
    const heptCodes = is4Q ? HEPTAD_4Q_CODES : HEPTAD_3Q_CODES;
    const pts = new Set();
    if (mode === 'klein35') {
      // Exact 35 interior triple products (in 4Q linear troily = Klein quadric Q+(5,2) = W(5,2) cap Q+(7,2))
      for (const orb of HEPTAD_ORBITS) {
        for (let k = 0; k < 7; k++) {
          const a = (k + orb.triple[0]) % 7;
          const b = (k + orb.triple[1]) % 7;
          const c = (k + orb.triple[2]) % 7;
          pts.add(heptCodes[a] ^ heptCodes[b] ^ heptCodes[c]);
        }
      }
      return {
        mode,
        label: '35 Interior Triples (Klein Quadric Q⁺(5,2) in 4Q Plate 2, 105 lines)',
        points: pts,
        lineFilter: (L) => pts.has(L[0]) && pts.has(L[1]) && pts.has(L[2]),
      };
    }
    if (mode === 'heptad28') {
      for (let k = 0; k < 7; k++) {
        pts.add(heptCodes[k]);
        for (const off of [2, 4, 6]) pts.add(heptCodes[k] ^ heptCodes[(k + off) % 7]);
      }
      return {
        mode,
        label: '7 Conwell Heptad + 21 Outer Pairs (28 skew-symmetric pts)',
        points: pts,
        lineFilter: (L) => pts.has(L[0]) || pts.has(L[1]) || pts.has(L[2]),
      };
    }
    const orb = HEPTAD_ORBITS.find((o) => o.id === mode);
    if (!orb) return null;
    for (let k = 0; k < 7; k++) {
      const a = (k + orb.triple[0]) % 7;
      const b = (k + orb.triple[1]) % 7;
      const c = (k + orb.triple[2]) % 7;
      pts.add(heptCodes[a] ^ heptCodes[b] ^ heptCodes[c]);
    }
    return {
      mode,
      label: `Heptad Triple Orbit ${orb.name} (7 interior pts)`,
      points: pts,
      lineFilter: (L) => pts.has(L[0]) || pts.has(L[1]) || pts.has(L[2]),
    };
  }

  // ---------------------------------------------------------------------------
  // 2. Plate 1 (ppig_bw.pdf): 15-Fold Singer-Cycle PPIG Layout of Q+(7,2)
  //    30 main Z/X circles + 30 OUTER rim circles + 75 EXACT CHORD-ALIGNED circles
  // ---------------------------------------------------------------------------
  const PPIG_Z15_LABELS = [
    'ZZZZ', 'ZZII', 'IZZI', 'IIIZ', 'ZZZI',
    'IIZI', 'IZII', 'IZIZ', 'ZIZZ', 'ZIIZ',
    'ZZIZ', 'ZIII', 'IIZZ', 'ZIZI', 'IZZZ',
  ];
  const PPIG_X15_LABELS = [
    'XXXX', 'XXXI', 'IXXI', 'XXII', 'IIIX',
    'XIII', 'XIXI', 'XXIX', 'XIIX', 'IIXI',
    'IXXX', 'IXII', 'XIXX', 'IXIX', 'IIXX',
  ];
  const PPIG_Z15 = PPIG_Z15_LABELS.map(pauliToCode);
  const PPIG_X15 = PPIG_X15_LABELS.map(pauliToCode);

  // Outer rim products (|delta|=1) sit STRICTLY OUTSIDE the 30-gon (R = 1.10 * R30), matching ppig_bw.pdf.
  // Interior chord products sit LITERALLY ON the straight chord Z[i]--X[i+d]:
  //   d=13 (delta=-3), d=2 (delta=+5), d=3 (delta=+7) at exact midpoint t=0.50;
  //   d=8  (delta=-13) at t=0.19 (r=0.641*R30); d=6 (delta=+13) at t=0.24 (r=0.549*R30).
  const PPIG_OUTER_OFFSETS = [
    { d: 0,  halfStep: +0.5, label: 'outer rim d=0 (+1)' },
    { d: 14, halfStep: -0.5, label: 'outer rim d=14 (−1)' },
  ];
  const PPIG_INTERIOR_OFFSETS = [
    { d: 13, t: 0.50, span: -3,  label: 'chord d=13 (−3, mid)' },
    { d: 2,  t: 0.50, span: +5,  label: 'chord d=2 (+5, mid)' },
    { d: 3,  t: 0.50, span: +7,  label: 'chord d=3 (+7, mid)' },
    { d: 8,  t: 0.19, span: -13, label: 'chord d=8 (−13, t=0.19)' },
    { d: 6,  t: 0.24, span: +13, label: 'chord d=6 (+13, t=0.24)' },
  ];
  const PPIG_OFFSETS = [...PPIG_OUTER_OFFSETS, ...PPIG_INTERIOR_OFFSETS];

  // Plate 3 (octad-of-troilies2.pdf): 8 off-quadric poles in exact clockwise order from 12 o'clock + center YZYZ
  const OCTAD_POLES = [
    { label: 'IIIY', code: pauliToCode('IIIY') },
    { label: 'ZZYZ', code: pauliToCode('ZZYZ') },
    { label: 'XZYZ', code: pauliToCode('XZYZ') },
    { label: 'IYZX', code: pauliToCode('IYZX') },
    { label: 'IYXX', code: pauliToCode('IYXX') },
    { label: 'IXYZ', code: pauliToCode('IXYZ') },
    { label: 'IYIZ', code: pauliToCode('IYIZ') },
    { label: 'IIYX', code: pauliToCode('IIYX') },
  ];
  const OCTAD_CENTER = { label: 'YZYZ', code: pauliToCode('YZYZ') };

  function buildPpig4HLayout(points, w, h, opts) {
    const options = opts || {};
    const cx = options.cx !== undefined ? options.cx : w / 2;
    const cy = options.cy !== undefined ? options.cy : h / 2;
    const R = options.R !== undefined ? options.R : Math.min(w, h) * 0.44;
    const R30 = R * 0.89;
    const R_RIM = R30 * 1.10;
    const scale = R / 230;
    const meta = new Map();
    const outerRing = [];
    const outerRimNodes = [];
    const chords = [];
    const interiorChords = [];

    // Align YYYY = Z[0]*X[0] dead-top (12 o'clock): Z[0] at slot -0.5 (-6 deg), X[0] at slot +0.5 (+6 deg)
    for (let i = 0; i < 15; i++) {
      const az = -Math.PI / 2 + (2 * Math.PI * (2 * i - 0.5)) / 30;
      const ax = -Math.PI / 2 + (2 * Math.PI * (2 * i + 0.5)) / 30;
      const zx = cx + R30 * Math.cos(az);
      const zy = cy + R30 * Math.sin(az);
      const xx = cx + R30 * Math.cos(ax);
      const xy = cy + R30 * Math.sin(ax);
      const zv = PPIG_Z15[i];
      const xv = PPIG_X15[i];
      outerRing.push({ v: zv, x: zx, y: zy, kind: 'Z', idx: i, ang: az });
      outerRing.push({ v: xv, x: xx, y: xy, kind: 'X', idx: i, ang: ax });
      meta.set(zv, {
        v: zv, x: zx, y: zy, role: 'Z-solid', idx: i, ang: az,
        ringColor: '#38bdf8', radius: Math.max(1.8, 4.6 * scale),
        note: `Pure-Z solid Z[${i}] = ${PPIG_Z15_LABELS[i]}`,
      });
      meta.set(xv, {
        v: xv, x: xx, y: xy, role: 'X-solid', idx: i, ang: ax,
        ringColor: '#fbbf24', radius: Math.max(1.8, 4.6 * scale),
        note: `Pure-X solid X[${i}] = ${PPIG_X15_LABELS[i]}`,
      });
    }

    // 30 outer rim nodes (d=0 and d=14) placed STRICTLY OUTSIDE the 30-gon (radius R_RIM = 1.10 * R30)
    for (const cfg of PPIG_OUTER_OFFSETS) {
      for (let i = 0; i < 15; i++) {
        const j = (i + cfg.d) % 15;
        const zv = PPIG_Z15[i];
        const xv = PPIG_X15[j];
        const wv = zv ^ xv;
        const slot = 2 * i - 0.5 + cfg.halfStep;
        const ang = -Math.PI / 2 + (2 * Math.PI * slot) / 30;
        const px = cx + R_RIM * Math.cos(ang);
        const py = cy + R_RIM * Math.sin(ang);
        const zp = meta.get(zv);
        const xp = meta.get(xv);
        const ch = { v: wv, z: zv, x: xv, x1: zp.x, y1: zp.y, x2: xp.x, y2: xp.y, d: cfg.d, outer: true };
        chords.push(ch);
        outerRimNodes.push({ v: wv, x: px, y: py, d: cfg.d, ang });
        meta.set(wv, {
          v: wv, x: px, y: py, role: 'outer-rim', d: cfg.d, idx: i, z: zv, xEnd: xv, ang,
          ringColor: '#94a3b8', radius: Math.max(1.3, 3.1 * scale),
          note: `PPIG ${cfg.label}: ${PPIG_Z15_LABELS[i]} · ${PPIG_X15_LABELS[j]}`,
        });
      }
    }

    // 75 interior chord nodes placed LITERALLY ON the straight chord Z[i]--X[j]: P = (1-t)*Z[i] + t*X[j]
    for (const cfg of PPIG_INTERIOR_OFFSETS) {
      for (let i = 0; i < 15; i++) {
        const j = (i + cfg.d) % 15;
        const zv = PPIG_Z15[i];
        const xv = PPIG_X15[j];
        const wv = zv ^ xv;
        const zp = meta.get(zv);
        const xp = meta.get(xv);
        const px = (1 - cfg.t) * zp.x + cfg.t * xp.x;
        const py = (1 - cfg.t) * zp.y + cfg.t * xp.y;
        const ch = { v: wv, z: zv, x: xv, x1: zp.x, y1: zp.y, x2: xp.x, y2: xp.y, d: cfg.d, outer: false, t: cfg.t };
        chords.push(ch);
        interiorChords.push(ch);
        meta.set(wv, {
          v: wv, x: px, y: py, role: 'chord', d: cfg.d, idx: i, z: zv, xEnd: xv, t: cfg.t,
          ringColor: '#64748b', radius: Math.max(1.3, 3.0 * scale),
          note: `PPIG ${cfg.label}: ${PPIG_Z15_LABELS[i]} · ${PPIG_X15_LABELS[j]}`,
        });
      }
    }

    const pointSet = new Set(points);
    const positions = points.map((v) => meta.get(v));
    const missingCenter = !pointSet.has(OCTAD_CENTER.code) ? meta.get(OCTAD_CENTER.code) : null;
    return {
      kind: 'saniga-ppig',
      title: 'Saniga 15-fold Singer-Cycle PPIG (Plate 1)',
      credit: '15-fold Singer-cycle PPIG of Q+(7,2) after M. Saniga (ppig_bw.pdf: 30 outer rim + 30 Z/X big + 75 exact chord-aligned interior nodes)',
      cx,
      cy,
      R,
      R30,
      R_RIM,
      voidRadius: R30 * Math.cos((13 * Math.PI) / 30),
      positions,
      byCode: meta,
      outerRing,
      outerRimNodes,
      chords,
      interiorChords,
      missingCenter,
      octadPoles: OCTAD_POLES,
      octadCenter: OCTAD_CENTER,
    };
  }

  // ---------------------------------------------------------------------------
  // 3. Plate 3 (octad-of-troilies2.pdf): 8-Around-1 Octagon of 9 Synchronized PPIGs
  // ---------------------------------------------------------------------------
  function buildOctadNinePpigLayout(points, w, h) {
    const cx = w / 2;
    const cy = h / 2;
    const dim = Math.min(w, h);
    const ringR = dim * 0.355;
    const miniR = dim * 0.125;
    const centerR = dim * 0.145;
    const octR = dim * 0.215;

    // Precompute all 135 Q+(7,2) points so even on 4oct (134 pts) the 9-PPIG plate shows YZYZ accurately
    const allQ135 = [];
    for (let v = 1; v < 256; v++) {
      if (qform(4, v) === 0) allQ135.push(v);
    }

    // Troily membership per observable across the 8 poles
    const membership = new Map();
    for (const v of allQ135) {
      const poles = [];
      for (const p of OCTAD_POLES) {
        if (symp(4, p.code, v) === 0) poles.push(p.label);
      }
      membership.set(v, poles);
    }

    const panels = [];
    // Center panel: YZYZ inside bold octagon (71 collinear points filled)
    const centerBlack = new Set(allQ135.filter((v) => symp(4, OCTAD_CENTER.code, v) === 0));
    panels.push({
      id: 'center',
      label: OCTAD_CENTER.label,
      code: OCTAD_CENTER.code,
      isCenter: true,
      cx,
      cy,
      R: centerR,
      blackSet: centerBlack,
      layout: buildPpig4HLayout(allQ135, w, h, { cx, cy, R: centerR }),
    });

    // 8 outer panels clockwise starting at 12 o'clock: IIIY, ZZYZ, XZYZ, IYZX, IYXX, IXYZ, IYIZ, IIYX
    for (let k = 0; k < 8; k++) {
      const pole = OCTAD_POLES[k];
      const ang = -Math.PI / 2 + (2 * Math.PI * k) / 8;
      const px = cx + ringR * Math.cos(ang);
      const py = cy + ringR * Math.sin(ang);
      const blackSet = new Set(allQ135.filter((v) => symp(4, pole.code, v) === 0));
      panels.push({
        id: pole.label,
        label: pole.label,
        code: pole.code,
        isCenter: false,
        index: k,
        cx: px,
        cy: py,
        R: miniR,
        blackSet,
        layout: buildPpig4HLayout(allQ135, w, h, { cx: px, cy: py, R: miniR }),
      });
    }

    // Octagon vertices framing central YZYZ panel (vertex-up octagon matching Plate 3)
    const octagonVerts = [];
    for (let k = 0; k < 8; k++) {
      const ang = -Math.PI / 2 + (2 * Math.PI * k) / 8;
      octagonVerts.push({ x: cx + octR * Math.cos(ang), y: cy + octR * Math.sin(ang) });
    }

    // Flatten clickable positions from center panel so hit-testing works smoothly across all 9 panels
    const centerLayout = panels[0].layout;
    return {
      kind: 'saniga-octad-plate',
      title: 'Saniga 9-PPIG Octad of 8 Troilies (Plate 3)',
      credit: 'Octad of 8 quadratic W(5,2) troilies around YZYZ after M. Saniga (octad-of-troilies2.pdf: click any PPIG to focus; hover any point to synchronize across all 9)',
      cx,
      cy,
      octR,
      octagonVerts,
      panels,
      membership,
      positions: centerLayout.positions,
      byCode: centerLayout.byCode,
    };
  }

  function getOctadOverlaySet(profile, mode) {
    if (!mode || mode === 'all') return null;
    const pts = new Set();
    if (mode === 'octad') {
      for (const v of profile.points) {
        if (v !== OCTAD_CENTER.code) pts.add(v);
      }
      return {
        mode,
        label: 'Octad of 8 Troilies (= Q+(7,2) \\ {YZYZ})',
        points: pts,
        lineFilter: (L) => !L.slice(0, 3).includes(OCTAD_CENTER.code),
      };
    }
    if (mode === 'center') {
      pts.add(OCTAD_CENTER.code);
      for (const v of profile.points) {
        if (v !== OCTAD_CENTER.code && symp(4, OCTAD_CENTER.code, v) === 0) pts.add(v);
      }
      return {
        mode,
        label: 'Center Pole YZYZ (35 missed lines, 71 collinear pts)',
        points: pts,
        centerCode: OCTAD_CENTER.code,
        lineFilter: (L) => L.slice(0, 3).includes(OCTAD_CENTER.code),
      };
    }
    if (mode === 'mult1' || mode === 'mult2' || mode === 'mult3') {
      const targetMult = Number(mode.slice(4));
      const multOfLine = (L) => {
        let m = 0;
        for (const p of OCTAD_POLES) {
          if (symp(4, p.code, L[0]) === 0 && symp(4, p.code, L[1]) === 0) m++;
        }
        return m;
      };
      for (const v of profile.points) {
        if (v !== OCTAD_CENTER.code) pts.add(v);
      }
      return {
        mode,
        label: `Octad Lines of Troily Multiplicity ×${targetMult} (${targetMult === 1 ? 840 : targetMult === 2 ? 420 : 280} contexts)`,
        points: pts,
        lineFilter: (L) => !L.slice(0, 3).includes(OCTAD_CENTER.code) && multOfLine(L) === targetMult,
      };
    }
    const pole = OCTAD_POLES.find((p) => p.label === mode);
    if (!pole) return null;
    for (const v of profile.points) {
      if (symp(4, pole.code, v) === 0) pts.add(v);
    }
    return {
      mode,
      label: `Quadratic W(5,2) Troily ${pole.label}⊥ ∩ Q+(7,2)`,
      poleCode: pole.code,
      points: pts,
      lineFilter: (L) => pts.has(L[0]) && pts.has(L[1]) && pts.has(L[2]),
    };
  }

  // ---------------------------------------------------------------------------
  // 4. Bipartite (U, D) Clifford-Ovoid Layout for 9 Ovoid-Indexed Q+(7,2)s (`4q9`)
  // ---------------------------------------------------------------------------
  const OVOID_4Q_LABELS = ['IIIZ', 'IIIX', 'IIYY', 'IYZY', 'ZYXY', 'YZZY', 'YIXY', 'YXZY', 'XYXY'];
  const OVOID_4Q_CODES = OVOID_4Q_LABELS.map(pauliToCode);

  function buildBipartite4Q9Layout(points, w, h) {
    const cx = w / 2;
    const cy = h / 2;
    const R = Math.min(w, h) * 0.45;
    const oSet = new Set(OVOID_4Q_CODES);
    const pairCodes = [];
    const pairParents = new Map();
    for (let i = 0; i < 9; i++) {
      for (let j = i + 1; j < 9; j++) {
        const c = OVOID_4Q_CODES[i] ^ OVOID_4Q_CODES[j];
        pairCodes.push(c);
        pairParents.set(c, [i, j]);
      }
    }
    const pairSet = new Set(pairCodes);
    const u6 = [];
    const u4 = [];
    for (const v of points) {
      if (oSet.has(v) || pairSet.has(v)) continue;
      if (qform(4, v) === 1) u6.push(v);
      else u4.push(v);
    }

    const meta = new Map();
    OVOID_4Q_CODES.forEach((v, idx) => {
      const ang = -Math.PI / 2 + (2 * Math.PI * idx) / 9;
      meta.set(v, {
        v, x: cx + R * 0.24 * Math.cos(ang), y: cy + R * 0.24 * Math.sin(ang),
        role: 'ovoid', ringColor: '#fbbf24', radius: 4.5,
        note: `Ovoid O*[${idx}] = ${OVOID_4Q_LABELS[idx]} (in D, deg 28 in complement)`,
      });
    });
    pairCodes.forEach((v, idx) => {
      const ang = -Math.PI / 2 + (2 * Math.PI * idx) / 36;
      const [i, j] = pairParents.get(v);
      meta.set(v, {
        v, x: cx + R * 0.45 * Math.cos(ang), y: cy + R * 0.45 * Math.sin(ang),
        role: 'pairD', ringColor: '#c084fc', radius: 3.1,
        note: `Clifford pair O*[${i}]·O*[${j}] (in D, deg 28 in complement)`,
      });
    });
    u6.forEach((v, idx) => {
      const ang = -Math.PI / 2 + (2 * Math.PI * idx) / u6.length;
      meta.set(v, {
        v, x: cx + R * 0.71 * Math.cos(ang), y: cy + R * 0.71 * Math.sin(ang),
        role: 'U6', ringColor: '#38bdf8', radius: 2.3,
        note: 'Core U₆ (odd-Y, 6 ovoid quadrics)',
      });
    });
    u4.forEach((v, idx) => {
      const ang = -Math.PI / 2 + (2 * Math.PI * idx) / u4.length;
      meta.set(v, {
        v, x: cx + R * 0.94 * Math.cos(ang), y: cy + R * 0.94 * Math.sin(ang),
        role: 'U4', ringColor: '#34d399', radius: 2.1,
        note: 'Core U₄ (even-Y, in Q₀⁺ + 5 ovoid quadrics)',
      });
    });

    const positions = points.map((v) => meta.get(v));
    return {
      kind: 'saniga-bipartite',
      title: 'Bipartite U(210) + D(45) Ovoid Rings',
      credit: 'Theorem 26(b) bipartite decomposition around M. Saniga’s ovoid O* (9 inner O* + 36 Pair(O*) = D; 84 U₆ + 126 U₄ = U)',
      positions,
      byCode: meta,
      dSet: new Set([...OVOID_4Q_CODES, ...pairCodes]),
      ovoidCodes: OVOID_4Q_CODES,
      ovoidLabels: OVOID_4Q_LABELS,
    };
  }

  function getQ9OverlaySet(profile, mode) {
    if (!mode || mode === 'all') return null;
    const dSet = new Set(OVOID_4Q_CODES);
    for (let i = 0; i < 9; i++) {
      for (let j = i + 1; j < 9; j++) dSet.add(OVOID_4Q_CODES[i] ^ OVOID_4Q_CODES[j]);
    }
    if (mode === 'L30') {
      const pts = new Set(profile.points.filter((v) => !dSet.has(v)));
      return {
        mode,
        label: 'Induced Core L_{3,0} = Lines(U) (210 pts, 3,150 contexts)',
        points: pts,
        lineFilter: (L) => !dSet.has(L[0]) && !dSet.has(L[1]) && !dSet.has(L[2]),
      };
    }
    if (mode === 'L21') {
      return {
        mode,
        label: 'Bipartite Bridge L_{2,1} (2 pts in U, 1 pt in D; 1,575 contexts)',
        points: new Set(profile.points),
        lineFilter: (L) => (dSet.has(L[0]) ? 1 : 0) + (dSet.has(L[1]) ? 1 : 0) + (dSet.has(L[2]) ? 1 : 0) === 1,
      };
    }
    if (mode === 'Q0') {
      const pts = new Set(profile.points.filter((v) => qform(4, v) === 0));
      return {
        mode,
        label: 'Automatic 10th Quadric Q₀⁺(7,2) (135 pts, 1,575 contexts)',
        points: pts,
        lineFilter: (L) => pts.has(L[0]) && pts.has(L[1]) && pts.has(L[2]),
      };
    }
    const idx = OVOID_4Q_LABELS.indexOf(mode);
    if (idx >= 0) {
      const v0 = OVOID_4Q_CODES[idx];
      const pts = new Set(profile.points.filter((x) => qform(4, x) === symp(4, v0, x)));
      return {
        mode,
        label: `Hyperbolic Quadric Q⁺_${mode}(7,2) (135 pts, 1,575 contexts)`,
        points: pts,
        lineFilter: (L) => pts.has(L[0]) && pts.has(L[1]) && pts.has(L[2]),
      };
    }
    return null;
  }

  // ---------------------------------------------------------------------------
  // 4b. Plate 4 (Dec 5, 2026: 4qb-ovoid-{12+34,13+24,14+23}-comp.pdf):
  //     All 8 Triple-Grid Ovoids (O0..O7; O4 = Metod PDF ovoid) & AG(2,3) Splits
  //     synchronized side-by-side with Plate 1 PPIG of Q+(7,2) (`4ov-ag23`)
  // ---------------------------------------------------------------------------
  const TRIPLE_GRID_OVOIDS_4Q = [
    { id: 'O0', spread: 'A', metod: false, codes: [7, 26, 44, 73, 112, 148, 161, 194, 255] },
    { id: 'O1', spread: 'B', metod: false, codes: [7, 28, 41, 74, 112, 146, 164, 193, 255] },
    { id: 'O2', spread: 'B', metod: false, codes: [11, 22, 44, 88, 97, 133, 176, 194, 255] },
    { id: 'O3', spread: 'A', metod: false, codes: [11, 28, 37, 82, 104, 134, 176, 193, 255] },
    { id: 'O4', spread: 'A', metod: true,  codes: [13, 22, 56, 74, 97, 131, 164, 208, 255] },
    { id: 'O5', spread: 'B', metod: false, codes: [13, 26, 52, 67, 104, 134, 161, 208, 255] },
    { id: 'O6', spread: 'B', metod: false, codes: [14, 37, 56, 73, 82, 131, 148, 224, 255] },
    { id: 'O7', spread: 'A', metod: false, codes: [14, 41, 52, 67, 88, 133, 146, 224, 255] },
  ];
  const OVOID_AG23_SPLITS = [
    { id: '12|34', idx: 0, boldSlots: [0, 1], pdf: '4qb-ovoid-12+34-comp.pdf' },
    { id: '13|24', idx: 1, boldSlots: [0, 2], pdf: '4qb-ovoid-13+24-comp.pdf' },
    { id: '14|23', idx: 2, boldSlots: [0, 3], pdf: '4qb-ovoid-14+23-comp.pdf' },
  ];
  const AG23_Q3_CELL = {
    2: [0, 0], 1: [0, 2], 3: [0, 1],
    4: [2, 0], 8: [2, 2], 12: [2, 1],
    6: [1, 0], 9: [1, 2], 15: [1, 1],
  };

  function splitCode4Pair(u, sIdx) {
    const bitX = (s) => (u >> (3 - s)) & 1;
    const bitZ = (s) => (u >> (7 - s)) & 1;
    const pack = (a, b) => (bitX(a) << 1) | bitX(b) | (bitZ(a) << 3) | (bitZ(b) << 2);
    if (sIdx === 0) return [pack(0, 1), pack(2, 3)];
    if (sIdx === 1) return [pack(0, 2), pack(1, 3)];
    return [pack(0, 3), pack(1, 2)];
  }

  function negSign2Code(u, v) {
    const ux = u & 3, uz = (u >> 2) & 3;
    const vx = v & 3, vz = (v >> 2) & 3;
    const wx = ux ^ vx, wz = uz ^ vz;
    const ph = (popcount(ux & uz) + popcount(vx & vz) + 2 * popcount(uz & vx) + 4 - popcount(wx & wz)) % 4;
    return ph === 2 ? -1 : 1;
  }

  function projLines2Q(pts9) {
    const out = [];
    for (let i = 0; i < 9; i++) {
      if (pts9[i] === 0) continue;
      for (let j = i + 1; j < 9; j++) {
        if (pts9[j] === 0 || pts9[i] === pts9[j] || symp(2, pts9[i], pts9[j]) !== 0) continue;
        const x = pts9[i] ^ pts9[j];
        for (let k = j + 1; k < 9; k++) if (pts9[k] === x) out.push([i, j, k]);
      }
    }
    return out;
  }

  function buildOvoidAg23Layout(points, w, h, opts) {
    const options = opts || {};
    const ovoidIdx = typeof options.ovoidIdx === 'number' ? options.ovoidIdx : 4; // Default O4 (Metod PDF)
    const splitIdx = typeof options.splitIdx === 'number' ? options.splitIdx : 0; // Default 12|34
    const ov = TRIPLE_GRID_OVOIDS_4Q[ovoidIdx] || TRIPLE_GRID_OVOIDS_4Q[4];
    const sp = OVOID_AG23_SPLITS[splitIdx] || OVOID_AG23_SPLITS[0];

    const ls = ov.codes.map((u) => splitCode4Pair(u, sp.idx)[0]);
    const rs = ov.codes.map((u) => splitCode4Pair(u, sp.idx)[1]);
    const boldLines = projLines2Q(ls).map(([i, j, k]) => ({
      half: 'bold',
      idx: [i, j, k],
      codes: [ov.codes[i], ov.codes[j], ov.codes[k]],
      words2: [codeToPauli(2, ls[i]), codeToPauli(2, ls[j]), codeToPauli(2, ls[k])],
      sign: negSign2Code(ls[i], ls[j]),
    }));
    const thinLines = projLines2Q(rs).map(([i, j, k]) => ({
      half: 'thin',
      idx: [i, j, k],
      codes: [ov.codes[i], ov.codes[j], ov.codes[k]],
      words2: [codeToPauli(2, rs[i]), codeToPauli(2, rs[j]), codeToPauli(2, rs[k])],
      sign: negSign2Code(rs[i], rs[j]),
    }));

    // Compute exact 4-line YYYY-pencil across all 3 splits of ov
    const lineSets3 = [0, 1, 2].map((si) => {
      const aL = projLines2Q(ov.codes.map((u) => splitCode4Pair(u, si)[0]));
      const aR = projLines2Q(ov.codes.map((u) => splitCode4Pair(u, si)[1]));
      return new Set([...aL, ...aR].map(([i, j, k]) => [ov.codes[i], ov.codes[j], ov.codes[k]].sort((a, b) => a - b).join(',')));
    });
    const pencilKeys = new Set();
    for (const k of lineSets3[0]) if (lineSets3[1].has(k) && lineSets3[2].has(k)) pencilKeys.add(k);

    // Side-by-side layout: Left pane = 3x3 AG(2,3) plane; Right pane = synchronized Plate 1 PPIG of Q+(7,2)
    const leftW = w * 0.52;
    const padX = Math.max(36, leftW * 0.14);
    const padY = Math.max(48, h * 0.16);
    const stepX = (leftW - 2 * padX) / 2;
    const stepY = (h - 2 * padY) / 2;
    const agNodes = ov.codes.map((v, i) => {
      const rc = AG23_Q3_CELL[ls[i]] || [0, 0];
      return {
        v,
        label: codeToPauli(4, v),
        left2Q: codeToPauli(2, ls[i]),
        right2Q: codeToPauli(2, rs[i]),
        r: rc[0],
        c: rc[1],
        x: padX + rc[1] * stepX,
        y: padY + rc[0] * stepY,
        isYYYY: v === 255,
      };
    });

    const rightW = w - leftW;
    const ppigPane = buildPpig4HLayout(points, rightW, h);
    for (const p of ppigPane.positions) p.x += leftW;
    ppigPane.cx += leftW;
    for (const ch of ppigPane.chords) { ch.x1 += leftW; ch.x2 += leftW; }
    for (const rn of ppigPane.outerRimNodes) rn.x += leftW;
    for (const orPt of ppigPane.outerRing) orPt.x += leftW;

    const ovoidSet = new Set(ov.codes);
    const spreadOvoids = TRIPLE_GRID_OVOIDS_4Q.filter((o) => o.spread === ov.spread);
    const spreadUnionSet = new Set();
    for (const o of spreadOvoids) for (const c of o.codes) spreadUnionSet.add(c);

    const byCode = new Map(ppigPane.positions.map((p) => [p.v, p]));
    return {
      kind: 'saniga-ovoid-ag23',
      title: `Saniga AG(2,3) Ovoid Split (${ov.id} · ${sp.id}) + Synchronized PPIG`,
      credit: `M. Saniga (Dec 5, 2026: ${sp.pdf}) · 960 ovoids → [760, 192, 0, 8], 216 AG(2,3) splits, Spread ${ov.spread} (33 pts, 0 lines)`,
      ovoid: ov,
      split: sp,
      leftW,
      agNodes,
      boldLines,
      thinLines,
      pencilKeys,
      ovoidSet,
      spreadUnionSet,
      ppigPane,
      positions: ppigPane.positions,
      byCode,
    };
  }

  // ---------------------------------------------------------------------------
  // 5. Classic Circular Layout (Fallback & User Toggle)
  // ---------------------------------------------------------------------------
  function buildCircularLayout(points, w, h) {
    const n = points.length;
    const r = Math.min(w, h) * 0.41;
    const positions = points.map((v, i) => {
      const a = (2 * Math.PI * i) / n - Math.PI / 2;
      const ring = n <= 63 ? 1 : (i % 3 === 0 ? 0.63 : 1);
      return {
        v,
        x: w / 2 + r * ring * Math.cos(a),
        y: h / 2 + r * ring * Math.sin(a),
        role: 'circular',
        ringColor: null,
        radius: n <= 63 ? 4 : 2.4,
        note: '',
      };
    });
    const byCode = new Map(positions.map((p) => [p.v, p]));
    return {
      kind: 'circular',
      title: 'Circular',
      credit: 'Standard concentric circular ordering by Pauli bit-code',
      positions,
      byCode,
    };
  }

  function supportsSanigaLayout(profileId) {
    return profileId === '3f' || profileId === '4h' || profileId === '4oct' || profileId === '4q9';
  }

  function supportsOctadPlate(profileId) {
    return profileId === '4h' || profileId === '4oct';
  }

  function supportsOvoidAg23(profileId) {
    return profileId === '4h';
  }

  function computeLayout(profile, mode, w, h, opts) {
    if (mode === 'ovoid-ag23' && supportsOvoidAg23(profile.id)) {
      return buildOvoidAg23Layout(profile.points, w, h, opts);
    }
    if (mode === 'octad-plate' && supportsOctadPlate(profile.id)) {
      return buildOctadNinePpigLayout(profile.points, w, h);
    }
    const useSaniga = mode !== 'circular' && supportsSanigaLayout(profile.id);
    if (useSaniga) {
      if (profile.id === '3f') return buildHeptad3QLayout(profile.points, w, h);
      if (profile.id === '4h' || profile.id === '4oct') return buildPpig4HLayout(profile.points, w, h);
      if (profile.id === '4q9') return buildBipartite4Q9Layout(profile.points, w, h);
    }
    return buildCircularLayout(profile.points, w, h);
  }

  const api = {
    symp,
    qform,
    pauliToCode,
    codeToPauli,
    HEPTAD_3Q_LABELS,
    HEPTAD_3Q_CODES,
    HEPTAD_4Q_LABELS,
    HEPTAD_4Q_CODES,
    ISO_3Q_TO_4Q_CODE,
    ISO_3Q_TO_4Q_LABEL,
    HEPTAD_ORBITS,
    PPIG_Z15_LABELS,
    PPIG_X15_LABELS,
    PPIG_Z15,
    PPIG_X15,
    PPIG_OUTER_OFFSETS,
    PPIG_INTERIOR_OFFSETS,
    PPIG_OFFSETS,
    OCTAD_POLES,
    OCTAD_CENTER,
    OVOID_4Q_LABELS,
    OVOID_4Q_CODES,
    TRIPLE_GRID_OVOIDS_4Q,
    OVOID_AG23_SPLITS,
    supportsSanigaLayout,
    supportsOctadPlate,
    supportsOvoidAg23,
    computeLayout,
    buildHeptadLayout,
    buildHeptad3QLayout,
    buildPpig4HLayout,
    buildOctadNinePpigLayout,
    buildOvoidAg23Layout,
    buildBipartite4Q9Layout,
    buildCircularLayout,
    getHeptadOverlaySet,
    getOctadOverlaySet,
    getQ9OverlaySet,
  };

  root.SANIGA_LAYOUTS = api;
  if (typeof module !== 'undefined') module.exports = api;
})(globalThis);
