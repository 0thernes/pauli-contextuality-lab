# SPDX-FileCopyrightText: 2026 Alexander S. Donahue
# SPDX-License-Identifier: Apache-2.0
"""Independent verification, exact-rational SOS, and negative mutation tests for Theorem 26
(Octad of 8 quadratic W(5,2) troilies on Q+(7,2) and Union of 9 ovoid-indexed Q+(7,2)s in W(7,2)).
"""
from __future__ import annotations

import json
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = ROOT / "tracks" / "spectral-bounds" / "scripts"
RESULTS = ROOT / "tracks" / "spectral-bounds" / "results"


class SanigaTheorem26Tests(unittest.TestCase):
    def test_theorem_26_octad_and_nine_ovoid_quadrics_exact(self) -> None:
        res = subprocess.run(
            [sys.executable, str(SCRIPTS / "octad_ovoid_quadrics.py")],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=True,
        )
        self.assertIn("PASS  Part (a) Octad of 8 troilies = Q+(7,2) \\ {YZYZ}", res.stdout)
        self.assertIn("PASS  Part (b) 9 ovoid-indexed Q+(7,2)s: 255 pts, 4,725 lines", res.stdout)
        self.assertIn("Exact rational SOS identities verified (5/5) & 6,265 Kronecker signs checked", res.stdout)

        data = json.loads((RESULTS / "octad_ovoid_quadrics.json").read_text(encoding="utf-8"))
        self.assertEqual(data["status"], "pass")
        self.assertEqual(data["kronecker_matrix_contexts_checked"], 6265)

        pa = data["part_a_octad_of_8_troilies"]
        self.assertEqual(pa["observables"], 134)
        self.assertEqual(pa["contexts"], 1540)
        self.assertEqual(pa["center"], "YZYZ")
        self.assertEqual(pa["multiplicity_histogram"], {"1": 840, "2": 420, "3": 280})
        self.assertEqual(pa["universal_lower_bound"], 303)
        self.assertEqual(pa["witness_violations"], 308)
        self.assertEqual(pa["witness_full_q7plus_violations_center_neg"], 315)
        self.assertEqual(pa["witness_full_q7plus_violations_center_pos"], 336)

        pb = data["part_b_nine_ovoid_quadrics"]
        self.assertEqual(pb["observables"], 255)
        self.assertEqual(pb["contexts"], 4725)
        self.assertEqual(pb["complement_contexts"], 630)
        self.assertTrue(pb["automatic_10th_quadric_Q0_contained"])
        self.assertEqual(pb["bipartite_partition"], {"U_size": 210, "D_size": 45, "D_line_free": True})
        self.assertEqual(pb["line_partition"], {"L_3_0": 3150, "L_2_1": 1575, "L_1_2_complement": 630})
        self.assertEqual(pb["multiplicity_histogram"], {"1": 315, "2": 1260, "3": 1260, "4": 1890})
        self.assertEqual(pb["clifford_norm_universal_bound"], 15)
        self.assertLessEqual(pb["witness_op_norm_A_D"], 15.0)
        self.assertEqual(pb["universal_lower_bound"], 1123)
        self.assertEqual(pb["witness_violations"], 1358)
        self.assertEqual(pb["witness_full_w72_violations"], 1596)
        self.assertEqual(pb["witness_complement_violations"], 238)
        self.assertEqual(pb["sos_certificate"]["case2_sum_ceiling"], 238108)
        self.assertEqual(pb["sos_certificate"]["threshold_v_1122"], 238176)

    def test_theorem_26_negative_mutation_controls(self) -> None:
        sys.path.insert(0, str(SCRIPTS))
        import octad_ovoid_quadrics as t26  # type: ignore[import-not-found]

        q7p = [z for z in range(1, 256) if t26.qform(z) == 0]
        octad_lines = t26.build_lines_from_points([z for z in q7p if z != 250])
        self.assertEqual(t26.count_violations(octad_lines, t26.OCTAD_OPT_NEG), 308)

        # Negative control 1: flipping any single observable on Q+(7,2)\{YZYZ} cannot beat 308
        for u in q7p:
            if u == 250:
                continue
            v_mut = t26.count_violations(octad_lines, t26.OCTAD_OPT_NEG ^ (1 << u))
            self.assertGreaterEqual(v_mut, 308, f"Unexpected single-flip drop on {t26.fmt_pauli(u)}")

        # Negative control 2: flipping a single context sign changes violation count by +/- 1
        mut_lines = list(octad_lines)
        u0, v0, w0, s0 = mut_lines[0]
        mut_lines[0] = (u0, v0, w0, -s0)
        self.assertNotEqual(t26.count_violations(mut_lines, t26.OCTAD_OPT_NEG), 308)

        # Negative control 3: flipping any single observable on L_{9Q}(O*) cannot beat 1,358
        ovoid = [t26.parse_pauli(lbl) for lbl in t26.OVOID_LABELS]
        set_d = set(ovoid) | {ovoid[i] ^ ovoid[j] for i in range(9) for j in range(i + 1, 9)}
        all_lines = t26.build_lines_from_points(list(range(1, 256)))
        lines_9q = [L for L in all_lines if sum(x in set_d for x in L[:3]) <= 1]
        self.assertEqual(len(lines_9q), 4725)
        self.assertEqual(t26.count_violations(lines_9q, t26.NINE_Q_OPT_NEG), 1358)
        for u in range(1, 256):
            v_mut = t26.count_violations(lines_9q, t26.NINE_Q_OPT_NEG ^ (1 << u))
            self.assertGreaterEqual(v_mut, 1358, f"Unexpected single-flip drop on {t26.fmt_pauli(u)}")


if __name__ == "__main__":
    unittest.main()
