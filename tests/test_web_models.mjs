import assert from 'node:assert/strict';
import fs from 'node:fs';
import { createRequire } from 'node:module';
import path from 'node:path';
import test from 'node:test';
import vm from 'node:vm';

import {
  contexts,
  observables,
  evaluate,
  family,
  normalizedMargin,
  verifySigns,
  exhaustive,
} from '../tracks/disjoint-mermin/web/lab.mjs';

import {
  enumerate as enumerateSquare,
  wins as squareWins,
  exactReplay,
} from '../tracks/sequential-evidence/web/model.mjs';

const require = createRequire(import.meta.url);
const { ContextModel } = require('../tracks/spectral-bounds/web/independent-review/model.js');
const SANIGA_LAYOUTS = require('../tracks/spectral-bounds/web/independent-review/layouts.js');

test('Track 2 web model: 4-qubit disjoint Mermin square exact enumeration & mutation rejection', () => {
  assert.equal(observables.length, 18);
  assert.equal(new Set(observables).size, 18);
  assert.equal(contexts.length, 48);
  assert.equal(contexts.filter((c) => c.indices.length === 3).length, 12);
  assert.equal(contexts.filter((c) => c.indices.length === 6).length, 36);
  assert.ok(verifySigns().every((x) => x.valid));

  // Negative control: flipping a single context sign must be detected
  const mutated = contexts.map((x) => ({ ...x }));
  mutated[47].sign *= -1;
  assert.deepEqual(
    verifySigns(mutated)
      .filter((x) => !x.valid)
      .map((x) => x.index),
    [47],
  );

  assert.equal(evaluate(0).score, 24);
  assert.equal(evaluate(0).violations, 12);
  for (let m = 0; m < 512; m++) {
    const r = evaluate(m | (m << 9));
    assert.equal(r.score, (1 + r.localScores[0]) * (1 + r.localScores[1]) - 1);
  }
  const exact = exhaustive();
  assert.equal(exact.assignments, 262144);
  assert.equal(exact.best, 24);
  assert.equal(exact.minimumViolations, 12);
  assert.equal(exact.minimizers, 9216);
  assert.equal(family('square', 2).d, 12n);
  assert.equal(family('pentagram', 2).d, 10n);
  for (const kind of ['square', 'pentagram']) {
    for (const k of [1, 2, 7, 24, 1000]) {
      const f = family(kind, k);
      assert.equal(f.L - f.B, 2n * f.d);
      assert.ok(Math.abs(normalizedMargin(kind, k, 0) - f.gap) < 1e-12);
      assert.ok(normalizedMargin(kind, k, f.threshold + 0.001) <= 0);
    }
  }
  assert.throws(() => family('square', 0));
  assert.throws(() => family('invalid', 2));
});

test('Track 3 web model: Peres-Mermin parity histogram & exact BigInt stopping replay', () => {
  assert.deepEqual(enumerateSquare(), { 1: 96, 3: 320, 5: 96 });
  assert.deepEqual(squareWins(0), [true, true, true, true, true, false]);
  assert.equal(exactReplay(Array(36).fill(true), 57n, 50n, 3n, 10n), 36);
  assert.equal(exactReplay(Array(36).fill(true), 57n, 55n, 3n, 5n), null);
  assert.equal(exactReplay(Array(600).fill(true), 57n, 55n, 3n, 5n), 129);
});

test('Track 1 web models: 7 profiles, Theorem 26 witnesses, and Metod Saniga geometric layouts', () => {
  const dataPath = path.resolve('tracks/spectral-bounds/web/independent-review/data.js');
  const sandbox = { globalThis: {} };
  vm.runInNewContext(fs.readFileSync(dataPath, 'utf8'), sandbox);
  const profiles = sandbox.globalThis.HOGGAR_DATA;
  assert.equal(profiles.length, 7);

  const byId = new Map(profiles.map((p) => [p.id, p]));
  for (const [id, pts, lines, lb, wit] of [
    ['3f', 63, 315, 63, 63],
    ['4h', 135, 1575, 315, 315],
    ['4oct', 134, 1540, 303, 308],
    ['4q9', 255, 4725, 1123, 1358],
    ['4f', 255, 5355, 1451, 1575],
    ['5h', 527, 23715, 6426, 6975],
    ['5f', 1023, 86955, 28786, 31479],
  ]) {
    const p = byId.get(id);
    assert.ok(p, `Missing profile ${id}`);
    assert.equal(p.points.length, pts);
    assert.equal(p.lines.length, lines);
    assert.equal(p.lowerBound, lb);
    assert.equal(p.witnessViolations, wit);
    const m = new ContextModel(p);
    assert.equal(m.violations, wit);
  }

  // Helper verifying 100% bijectivity + zero pixel collisions
  function assertZeroCollisions(layout, expectedCount, minPx) {
    assert.equal(layout.positions.length, expectedCount);
    const seen = new Set();
    let bestMin = Infinity;
    for (let i = 0; i < layout.positions.length; i++) {
      const a = layout.positions[i];
      assert.ok(a && Number.isFinite(a.x) && Number.isFinite(a.y));
      assert.ok(!seen.has(a.v), `Duplicate code ${a.v}`);
      seen.add(a.v);
      for (let j = i + 1; j < layout.positions.length; j++) {
        const b = layout.positions[j];
        const d = Math.hypot(a.x - b.x, a.y - b.y);
        if (d < bestMin) bestMin = d;
      }
    }
    assert.ok(bestMin >= minPx, `Collision in ${layout.kind}: min separation ${bestMin.toFixed(2)} < ${minPx}`);
  }

  // 1. Plate 2: 3-qubit Conwell Heptad layout (W(5,2), 63 pts) + exact 5 colored triangles & 4Q Plate-2 isomorphism
  const h3 = SANIGA_LAYOUTS.computeLayout(byId.get('3f'), 'saniga', 520, 520);
  assert.equal(h3.kind, 'saniga-heptad');
  assert.equal(h3.heptVerts.length, 7);
  assert.equal(h3.spokes.length, 21);
  assert.equal(h3.canonicalTriangles.length, 5);
  assert.equal(h3.centerHex.label, 'III');
  assertZeroCollisions(h3, 63, 18);
  // All 7 heptad generators pairwise anticommute (both 3Q and 4Q Plate-2)
  for (let i = 0; i < 7; i++) {
    for (let j = i + 1; j < 7; j++) {
      assert.equal(SANIGA_LAYOUTS.symp(3, SANIGA_LAYOUTS.HEPTAD_3Q_CODES[i], SANIGA_LAYOUTS.HEPTAD_3Q_CODES[j]), 1);
      assert.equal(SANIGA_LAYOUTS.symp(4, SANIGA_LAYOUTS.HEPTAD_4Q_CODES[i], SANIGA_LAYOUTS.HEPTAD_4Q_CODES[j]), 1);
    }
  }
  // Exact Plate-2 triangle product rule: H_a * H_b * H_c === dotted node of same color
  for (const tri of h3.canonicalTriangles) {
    const [a, b, c] = tri.verts;
    assert.equal(
      SANIGA_LAYOUTS.HEPTAD_3Q_CODES[a] ^ SANIGA_LAYOUTS.HEPTAD_3Q_CODES[b] ^ SANIGA_LAYOUTS.HEPTAD_3Q_CODES[c],
      tri.dotCode,
      `Triangle product mismatch on orbit ${tri.orbit}`,
    );
  }
  // Exact 4Q Plate-2 isomorphism: 63 unique codes, 35 interior triples on Q+(7,2) (Klein quadric Q+(5,2)), 28 off-quadric
  assert.equal(SANIGA_LAYOUTS.ISO_3Q_TO_4Q_CODE.size, 63);
  const ovKlein = SANIGA_LAYOUTS.getHeptadOverlaySet(byId.get('3f'), 'klein35');
  assert.equal(ovKlein.points.size, 35);
  assert.equal(byId.get('3f').lines.filter(ovKlein.lineFilter).length, 105);
  for (const c3 of ovKlein.points) {
    assert.equal(SANIGA_LAYOUTS.qform(4, SANIGA_LAYOUTS.ISO_3Q_TO_4Q_CODE.get(c3)), 0);
  }

  // 2. Plate 1: 4-qubit 15-fold Singer-cycle PPIG layout (Q+(7,2) = 135 pts, Octad = 134 pts)
  const p4h = byId.get('4h');
  const ppig = SANIGA_LAYOUTS.computeLayout(p4h, 'saniga', 540, 540);
  assert.equal(ppig.kind, 'saniga-ppig');
  assert.equal(ppig.outerRing.length, 30);
  assert.equal(ppig.outerRimNodes.length, 30);
  assert.equal(ppig.interiorChords.length, 75);
  assert.equal(ppig.chords.length, 105);
  assert.equal(ppig.missingCenter, null);
  assertZeroCollisions(ppig, 135, 16);
  // Strict geometric fidelity: all 30 outer-rim nodes strictly OUTSIDE 30-gon; all 75 interior nodes ON exact chord Z[i]--X[j]
  for (const rNode of ppig.outerRimNodes) {
    const r = Math.hypot(rNode.x - ppig.cx, rNode.y - ppig.cy);
    assert.ok(r > ppig.R30 * 1.05, `Outer rim node ${rNode.v} not outside 30-gon`);
  }
  for (const ch of ppig.interiorChords) {
    const pt = ppig.byCode.get(ch.v);
    const vx = ch.x2 - ch.x1, vy = ch.y2 - ch.y1;
    const len = Math.hypot(vx, vy);
    const perpDist = Math.abs((pt.x - ch.x1) * vy - (pt.y - ch.y1) * vx) / len;
    assert.ok(perpDist < 1e-9, `Interior PPIG node ${ch.v} deviates from straight chord by ${perpDist}`);
  }

  // 3. Plate 3: 8-around-1 Octagon of 9 synchronized PPIG diagrams (octad-of-troilies2.pdf)
  const octPlate = SANIGA_LAYOUTS.computeLayout(byId.get('4oct'), 'octad-plate', 560, 560);
  assert.equal(octPlate.kind, 'saniga-octad-plate');
  assert.equal(octPlate.panels.length, 9);
  assert.equal(octPlate.octagonVerts.length, 8);
  assert.equal(octPlate.panels[0].label, 'YZYZ');
  assert.equal(octPlate.panels[0].blackSet.size, 71);
  for (let k = 1; k <= 8; k++) {
    assert.equal(octPlate.panels[k].blackSet.size, 63);
    assert.ok(!octPlate.panels[k].blackSet.has(SANIGA_LAYOUTS.OCTAD_CENTER.code));
  }

  const p4oct = byId.get('4oct');
  const ppigOct = SANIGA_LAYOUTS.computeLayout(p4oct, 'saniga', 540, 540);
  assert.equal(ppigOct.kind, 'saniga-ppig');
  assert.ok(ppigOct.missingCenter && ppigOct.missingCenter.v === SANIGA_LAYOUTS.OCTAD_CENTER.code);
  assertZeroCollisions(ppigOct, 134, 16);

  // Octad overlays on 4h: Union = 134 pts / 1,540 lines; Mult {1:840, 2:420, 3:280}; Center = 35 lines; each troily = 63 pts / 315 lines
  const ovUnion = SANIGA_LAYOUTS.getOctadOverlaySet(p4h, 'octad');
  assert.equal(ovUnion.points.size, 134);
  assert.equal(p4h.lines.filter(ovUnion.lineFilter).length, 1540);
  assert.equal(p4h.lines.filter(SANIGA_LAYOUTS.getOctadOverlaySet(p4h, 'mult1').lineFilter).length, 840);
  assert.equal(p4h.lines.filter(SANIGA_LAYOUTS.getOctadOverlaySet(p4h, 'mult2').lineFilter).length, 420);
  assert.equal(p4h.lines.filter(SANIGA_LAYOUTS.getOctadOverlaySet(p4h, 'mult3').lineFilter).length, 280);
  const ovCenter = SANIGA_LAYOUTS.getOctadOverlaySet(p4h, 'center');
  assert.equal(p4h.lines.filter(ovCenter.lineFilter).length, 35);
  for (const pole of SANIGA_LAYOUTS.OCTAD_POLES) {
    const ov = SANIGA_LAYOUTS.getOctadOverlaySet(p4h, pole.label);
    assert.equal(ov.points.size, 63);
    assert.equal(p4h.lines.filter(ov.lineFilter).length, 315);
  }

  // 3. 4-qubit Bipartite U(210)+D(45) layout & overlays on 4q9
  const p4q9 = byId.get('4q9');
  const bip = SANIGA_LAYOUTS.computeLayout(p4q9, 'saniga', 560, 560);
  assert.equal(bip.kind, 'saniga-bipartite');
  assert.equal(bip.dSet.size, 45);
  assertZeroCollisions(bip, 255, 8);
  assert.equal(p4q9.lines.filter(SANIGA_LAYOUTS.getQ9OverlaySet(p4q9, 'L30').lineFilter).length, 3150);
  assert.equal(p4q9.lines.filter(SANIGA_LAYOUTS.getQ9OverlaySet(p4q9, 'L21').lineFilter).length, 1575);
  assert.equal(p4q9.lines.filter(SANIGA_LAYOUTS.getQ9OverlaySet(p4q9, 'Q0').lineFilter).length, 1575);
  for (const lbl of SANIGA_LAYOUTS.OVOID_4Q_LABELS) {
    const ov = SANIGA_LAYOUTS.getQ9OverlaySet(p4q9, lbl);
    assert.equal(ov.points.size, 135);
    assert.equal(p4q9.lines.filter(ov.lineFilter).length, 1575);
  }

  // 4. Theorem 27 (4ov-ag23): All 8 triple-grid ovoids x 3 splits = 24 AG(2,3) plates + synchronized Plate 1 PPIG
  assert.equal(SANIGA_LAYOUTS.supportsOvoidAg23('4h'), true);
  assert.equal(SANIGA_LAYOUTS.supportsOvoidAg23('3f'), false);
  assert.equal(SANIGA_LAYOUTS.TRIPLE_GRID_OVOIDS_4Q.length, 8);
  assert.equal(SANIGA_LAYOUTS.TRIPLE_GRID_OVOIDS_4Q[4].metod, true);
  assert.deepEqual(
    SANIGA_LAYOUTS.TRIPLE_GRID_OVOIDS_4Q[4].codes,
    [13, 22, 56, 74, 97, 131, 164, 208, 255],
  );
  for (let ovIdx = 0; ovIdx < 8; ovIdx++) {
    for (let sIdx = 0; sIdx < 3; sIdx++) {
      const ag = SANIGA_LAYOUTS.computeLayout(p4h, 'ovoid-ag23', 960, 520, { ovoidIdx: ovIdx, splitIdx: sIdx });
      assert.equal(ag.kind, 'saniga-ovoid-ag23');
      assert.equal(ag.agNodes.length, 9);
      assert.equal(ag.boldLines.length, 6);
      assert.equal(ag.thinLines.length, 6);
      assert.equal(ag.boldLines.filter((L) => L.sign === -1).length, 1);
      assert.equal(ag.thinLines.filter((L) => L.sign === -1).length, 1);
      assert.equal(ag.pencilKeys.size, 4);
      assert.equal(ag.spreadUnionSet.size, 33);
      // Verify 100% unique coverage of all 36 unordered pairs in AG(2,3)
      const pairs = new Set();
      for (const L of [...ag.boldLines, ...ag.thinLines]) {
        const [a, b, c] = L.idx;
        pairs.add(`${Math.min(a, b)},${Math.max(a, b)}`);
        pairs.add(`${Math.min(a, c)},${Math.max(a, c)}`);
        pairs.add(`${Math.min(b, c)},${Math.max(b, c)}`);
      }
      assert.equal(pairs.size, 36);
      // Zero pixel collisions on AG(2,3) 3x3 grid
      for (let i = 0; i < 9; i++) {
        for (let j = i + 1; j < 9; j++) {
          assert.ok(Math.hypot(ag.agNodes[i].x - ag.agNodes[j].x, ag.agNodes[i].y - ag.agNodes[j].y) >= 40);
        }
      }
    }
  }
});
