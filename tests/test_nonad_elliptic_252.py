"""Tests for Theorem 28: exact d(E') = 252 on the 945-line punctured elliptic quadric
and certified bracket 1,260 <= d(L_{9Q}(O)) <= 1,358 on the 4,725-line nonad."""
from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = ROOT / "tracks" / "spectral-bounds" / "scripts"
if str(SCRIPTS) not in sys.path:
    sys.path.insert(0, str(SCRIPTS))

import verify_nonad_elliptic_252 as v252  # noqa: E402


def test_cert_json_schema_and_hardened_metadata() -> None:
    cert_path = ROOT / "data" / "nonad_elliptic_252_certs.json"
    assert cert_path.is_file()
    data = json.loads(cert_path.read_text(encoding="utf-8"))
    assert data["schema"] == "0thernes.nonad_elliptic_252_certs.v1"
    assert data["den"] == 1024
    assert data["cholesky_scale"] == 1 << 20
    assert data["target_integer_bound"] == 252
    assert data["w52_orbits_cutoff"] == 89
    assert data["w52_orbits_count"] == 19
    assert data["summary"]["total_matrices_le89"] == 18240
    cg = data["canonical_geometry"]
    assert cg["e_pts_count"] == 119
    assert cg["e_d_count"] == 21
    assert cg["typeA_orbit_size"] == 288
    assert cg["typeB_orbit_size"] == 672
    certs = data["met_sdp_certs"]
    assert len(certs) == 10
    for c in certs:
        assert len(c["d_int"]) == 56
        assert len(c["mask_hex"]) == 30
        assert c["lhs_scaled"] > c["rhs_scaled"] == 1028096
        for tr in c["triangles"]:
            i, j, k, s1, s2, s3, w = tr
            assert 0 <= i < j < k < 56
            assert s1 in (-1, 1) and s2 in (-1, 1) and s3 in (-1, 1)
            assert s1 * s2 * s3 == -1
            assert w > 0


def test_theorem28_full_combinatorics_kronecker_css_barrier_and_bigint_certs() -> None:
    res = v252.run_verification(verify_all_17272_deg_shift=False, write_results=False)
    assert res["exact_punctured_elliptic_degree"] == 252
    assert res["nonad_contextuality_bracket"] == [1260, 1358]
    assert res["open_gap"] == 98
    assert res["s10_decad_model"]["nonad_lines"] == 4725
    assert res["s10_decad_model"]["uniform_coverage_multiplicity"] == 24
    assert res["super_pigeonhole"]["peres_mermin_grids_in_E12"] == 420
    assert res["super_pigeonhole"]["E12_lower_bound"] == 53
    assert res["super_pigeonhole"]["pigeonhole_cutoff_for_v_le_251"] == 89
    assert res["e_m_exact_range"]["min_violations"] == 27
    assert res["e_m_exact_range"]["max_violations"] == 99
    assert res["attaining_witness"]["v_nonad"] == 1358
    assert res["attaining_witness"]["v_E_prime_min"] == 252
    assert res["css_sign_barrier"]["total_nonads_covered"] == 130560
    assert res["css_sign_barrier"]["minimum_across_all_130560_nonads"] == 1365
    assert res["css_sign_barrier"]["distinct_values"] == [1365, 1379, 1391, 1415]
    sdp = res["exact_integer_sdp_verification"]
    assert sdp["met_sdp_certs_verified_pure_python_int"] == 10
    assert sdp["min_diagonal_dominance_margin_int"] > 4 * 10**12
    assert sdp["negative_tamper_rejected"] is True


def test_negative_bigint_cholesky_rejects_indefinite_matrix() -> None:
    # A 56x56 matrix with a negative diagonal entry must always be rejected
    d_bad = [1000] * 56
    d_bad[7] = -1
    L_zero = [[0] * 56 for _ in range(56)]
    ok, _ = v252.verify_exact_int_pd_py_bigint(d_bad, L_zero)
    assert not ok
    # A 56x56 matrix with a zero eigenvalue (2x2 block [[10, -10], [-10, 10]]) must fail strict PD
    d_sing = [100] * 56
    d_sing[0] = 10
    d_sing[1] = 10
    L_sing = [[0] * 56 for _ in range(56)]
    L_sing[0][1] = 10
    L_sing[1][0] = 10
    ok_sing, _ = v252.verify_exact_int_pd_py_bigint(d_sing, L_sing)
    assert not ok_sing
