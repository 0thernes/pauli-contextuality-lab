/* Geometric layouts & subgeometry overlays for Pauli Contextuality Lab (Track 1).
 *
 * Implements Metod Saniga's geometric models:
 *   1. 7-fold symmetric Conwell heptad model of W(5,2) (`3f`, 63 observables;
 *      after M. Saniga, linear-troily-heptad construction: 7 heptad vertices +
 *      21 outer pair branches + 35 inner triple nodes in 5 color-coded 7-rings).
 *   2. 15-fold Singer-cycle Point-Plane Incidence Graph (PPIG) model of Q+(7,2)
 *      (`4h` & `4oct`, 135/134 observables; after M. Saniga, PPIG layout: 30 outer
 *      Z/X solid vertices + 105 Z*X chord nodes in 7 concentric 15-gons), together
 *      with the interactive Octad of 8 Quadratic W(5,2) ("Troilies") overlay.
 *   3. Bipartite (U, D) Clifford-ovoid layout for the union of 9 ovoid-indexed
 *      hyperbolic quadrics Q+(7,2) in W(7,2) (`4q9`, 255 observables = 9 ovoid
 *      points + 36 pairwise products + 84 weight-6 + 126 weight-4 core points).
 */
(function (root) {
  'use strict';

  // Symplectic inner product on N-qubit MaskConfig codes (low N bits = X, high N bits = Z).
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

  // ---------------------------------------------------------------------------
  // 1. 3-Qubit Conwell Heptad Model of W(5,2) (63 observables)
  // ---------------------------------------------------------------------------
  const HEPTAD_3Q_LABELS = ['XII', 'YII', 'ZXI', 'ZYI', 'ZZX', 'ZZY', 'ZZZ'];
  const HEPTAD_3Q_CODES = HEPTAD_3Q_LABELS.map(pauliToCode); // [4, 36, 34, 50, 49, 57, 56]

  const HEPTAD_ORBITS = [
    { id: 'cyan',   name: 'Orbit 1 (1-1-5)', triple: [0, 1, 6], r: 0.51, dth: 0.0,         color: '#38bdf8' },
    { id: 'purple', name: 'Orbit 2 (1-2-4)', triple: [0, 4, 5], r: 0.42, dth: -0.25,       color: '#c084fc' },
    { id: 'red',    name: 'Orbit 3 (1-4-2)', triple: [0, 2, 3], r: 0.42, dth: 0.25,        color: '#fb7185' },
    { id: 'yellow', name: 'Orbit 4 (1-3-3)', triple: [0, 1, 4], r: 0.28, dth: Math.PI / 7, color: '#fbbf24' },
    { id: 'green',  name: 'Orbit 5 (2-2-3)', triple: [0, 2, 5], r: 0.15, dth: 0.0,         color: '#34d399' },
  ];

  function buildHeptad3QLayout(points, w, h) {
    const cx = w / 2;
    const cy = h / 2;
    const R = Math.min(w, h) * 0.44;
    const R_HEPT = 0.68;
    const meta = new Map();
    const heptVerts = [];
    const spokes = [];

    for (let k = 0; k < 7; k++) {
      const th = -Math.PI / 2 + (2 * Math.PI * k) / 7;
      const vx = cx + R * R_HEPT * Math.cos(th);
      const vy = cy + R * R_HEPT * Math.sin(th);
      const v = HEPTAD_3Q_CODES[k];
      heptVerts.push({ v, x: vx, y: vy, k });
      meta.set(v, {
        v, x: vx, y: vy, role: 'heptad', k, parents: [k],
        ringColor: '#eef4ed', radius: 6.2,
        note: `Heptad generator H${k}`,
      });
      const branches = [
        { off: 2, dth: -0.145, rb: 0.90 },
        { off: 4, dth: 0.0,    rb: 0.94 },
        { off: 6, dth: 0.145,  rb: 0.90 },
      ];
      for (const br of branches) {
        const k2 = (k + br.off) % 7;
        const c = HEPTAD_3Q_CODES[k] ^ HEPTAD_3Q_CODES[k2];
        const px = cx + R * br.rb * Math.cos(th + br.dth);
        const py = cy + R * br.rb * Math.sin(th + br.dth);
        spokes.push({ x1: vx, y1: vy, x2: px, y2: py, v: c });
        meta.set(c, {
          v: c, x: px, y: py, role: 'pair', k, parents: [k, k2],
          ringColor: '#94a3b8', radius: 4.5,
          note: `Pair H${k} · H${k2}`,
        });
      }
    }

    for (const orb of HEPTAD_ORBITS) {
      for (let k = 0; k < 7; k++) {
        const a = (k + orb.triple[0]) % 7;
        const b = (k + orb.triple[1]) % 7;
        const cIdx = (k + orb.triple[2]) % 7;
        const code = HEPTAD_3Q_CODES[a] ^ HEPTAD_3Q_CODES[b] ^ HEPTAD_3Q_CODES[cIdx];
        const th = -Math.PI / 2 + (2 * Math.PI * k) / 7 + orb.dth;
        const px = cx + R * orb.r * Math.cos(th);
        const py = cy + R * orb.r * Math.sin(th);
        meta.set(code, {
          v: code, x: px, y: py, role: 'triple', orbit: orb.id, parents: [a, b, cIdx],
          ringColor: orb.color, radius: 4.6,
          note: `${orb.name}: H${a} · H${b} · H${cIdx}`,
        });
      }
    }

    const positions = points.map((v) => meta.get(v));
    return {
      kind: 'saniga-heptad',
      title: 'Saniga 7-fold Conwell Heptad',
      credit: '7-fold Conwell heptad model of W(5,2) after M. Saniga (7 vertices + 21 pairs + 35 color-coded triples)',
      positions,
      byCode: meta,
      heptVerts,
      spokes,
      orbits: HEPTAD_ORBITS,
    };
  }

  // ---------------------------------------------------------------------------
  // 2. 4-Qubit 15-Fold Singer-Cycle PPIG Layout of Q+(7,2) (135/134 pts)
  //    + Interactive Octad of 8 Quadratic W(5,2) ("Troilies") Overlay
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
  const PPIG_OFFSETS = [
    { d: 0,  r: 0.83, span: 1,   label: 'd=0 (+1)' },
    { d: 14, r: 0.74, span: -1,  label: 'd=14 (−1)' },
    { d: 13, r: 0.65, span: -3,  label: 'd=13 (−3)' },
    { d: 2,  r: 0.55, span: 5,   label: 'd=2 (+5)' },
    { d: 3,  r: 0.45, span: 7,   label: 'd=3 (+7)' },
    { d: 6,  r: 0.34, span: 13,  label: 'd=6 (+13)' },
    { d: 8,  r: 0.22, span: -13, label: 'd=8 (−13)' },
  ];

  // Octad of 8 off-quadric poles + center pole YZYZ (M. Saniga, octad-of-troilies2.pdf)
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

  function buildPpig4HLayout(points, w, h) {
    const cx = w / 2;
    const cy = h / 2;
    const R = Math.min(w, h) * 0.45;
    const R_OUT = 0.94;
    const meta = new Map();
    const outerRing = [];
    const chords = [];

    for (let i = 0; i < 15; i++) {
      const az = -Math.PI / 2 + (2 * Math.PI * (2 * i)) / 30;
      const ax = -Math.PI / 2 + (2 * Math.PI * (2 * i + 1)) / 30;
      const zx = cx + R * R_OUT * Math.cos(az);
      const zy = cy + R * R_OUT * Math.sin(az);
      const xx = cx + R * R_OUT * Math.cos(ax);
      const xy = cy + R * R_OUT * Math.sin(ax);
      const zv = PPIG_Z15[i];
      const xv = PPIG_X15[i];
      outerRing.push({ v: zv, x: zx, y: zy, kind: 'Z', idx: i });
      outerRing.push({ v: xv, x: xx, y: xy, kind: 'X', idx: i });
      meta.set(zv, {
        v: zv, x: zx, y: zy, role: 'Z-solid', idx: i,
        ringColor: '#38bdf8', radius: 4.3,
        note: `Pure-Z solid Z[${i}] = ${PPIG_Z15_LABELS[i]}`,
      });
      meta.set(xv, {
        v: xv, x: xx, y: xy, role: 'X-solid', idx: i,
        ringColor: '#fbbf24', radius: 4.3,
        note: `Pure-X solid X[${i}] = ${PPIG_X15_LABELS[i]}`,
      });
    }

    for (const cfg of PPIG_OFFSETS) {
      for (let i = 0; i < 15; i++) {
        const j = (i + cfg.d) % 15;
        const zv = PPIG_Z15[i];
        const xv = PPIG_X15[j];
        const wv = zv ^ xv;
        const midSlot = 2 * i + cfg.span / 2;
        const ang = -Math.PI / 2 + (2 * Math.PI * midSlot) / 30;
        const px = cx + R * cfg.r * Math.cos(ang);
        const py = cy + R * cfg.r * Math.sin(ang);
        const zp = meta.get(zv);
        const xp = meta.get(xv);
        chords.push({ v: wv, z: zv, x: xv, x1: zp.x, y1: zp.y, x2: xp.x, y2: xp.y, d: cfg.d });
        meta.set(wv, {
          v: wv, x: px, y: py, role: 'chord', d: cfg.d, idx: i, z: zv, xEnd: xv,
          ringColor: '#64748b', radius: 3.1,
          note: `PPIG chord (${cfg.label}): ${PPIG_Z15_LABELS[i]} · ${PPIG_X15_LABELS[j]}`,
        });
      }
    }

    const pointSet = new Set(points);
    const positions = points.map((v) => meta.get(v));
    const missingCenter = !pointSet.has(OCTAD_CENTER.code) ? meta.get(OCTAD_CENTER.code) : null;
    return {
      kind: 'saniga-ppig',
      title: 'Saniga 15-fold Singer-Cycle PPIG',
      credit: '15-fold Singer-cycle Point-Plane Incidence Graph (PPIG) of Q+(7,2) after M. Saniga (30 outer Z/X + 105 chord nodes in 7 rings)',
      positions,
      byCode: meta,
      outerRing,
      chords,
      missingCenter,
      octadPoles: OCTAD_POLES,
      octadCenter: OCTAD_CENTER,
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
  // 3. Bipartite (U, D) Clifford-Ovoid Layout for 9 Ovoid-Indexed Q+(7,2)s (`4q9`)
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
    const oSet = new Set(OVOID_4Q_CODES);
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
  // 4. Classic Circular Layout (Fallback & User Toggle for Any Profile)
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

  function computeLayout(profile, mode, w, h) {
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
    HEPTAD_3Q_LABELS,
    HEPTAD_3Q_CODES,
    HEPTAD_ORBITS,
    PPIG_Z15_LABELS,
    PPIG_X15_LABELS,
    PPIG_Z15,
    PPIG_X15,
    PPIG_OFFSETS,
    OCTAD_POLES,
    OCTAD_CENTER,
    OVOID_4Q_LABELS,
    OVOID_4Q_CODES,
    supportsSanigaLayout,
    computeLayout,
    buildHeptad3QLayout,
    buildPpig4HLayout,
    buildBipartite4Q9Layout,
    buildCircularLayout,
    getOctadOverlaySet,
    getQ9OverlaySet,
  };

  root.SANIGA_LAYOUTS = api;
  if (typeof module !== 'undefined') module.exports = api;
})(globalThis);
