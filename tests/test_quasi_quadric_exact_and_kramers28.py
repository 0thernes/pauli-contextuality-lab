"""Tests for Theorems 29 and 30:
- Theorem 29: exact GF(2) negative-parity-circuit packing closures for K_95 (55), K_103 (107),
  S_B^(4) (123), and S_B^+ (127), including live negative tamper-rejection.
- Theorem 30: universal 28x28 Kramers-Hermitian Kronecker-Cholesky + frustrated-triangle
  certificates across all 42/42 Sp(6,2) W(5,2) orbits (n <= 92) of Q^-(7,2) = 315, including
  sharp equality orbits 41 (Hoggar, n=63) and 24 (n=87, 420 cuts) and negative tamper-rejection.
"""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
T29_PATH = ROOT / "data" / "quasi_quadric_exact_certs.json"
T30_PATH = ROOT / "data" / "q7minus_42_kramers28_certs.json"
VERIFIER = ROOT / "tracks" / "spectral-bounds" / "scripts" / "verify_quasi_quadric_exact.py"


def test_theorem29_json_schema_and_exact_closures() -> None:
    assert T29_PATH.is_file()
    data = json.loads(T29_PATH.read_text(encoding="utf-8"))
    expected = {
        "K_95": (95, 635, 55, 100, 5423, 150),
        "K_103": (103, 759, 107, 240, 25441, 478),
        "S_B^(4)": (135, 1063, 123, 360, 44010, 517),
        "S_B^+": (143, 1219, 127, 240, 30254, 462),
    }
    assert set(data.keys()) == set(expected.keys())
    for name, (pts, lines, deg, D, sum_w, n_circs) in expected.items():
        cfg = data[name]
        assert cfg["num_points"] == pts
        assert cfg["num_lines"] == lines
        assert cfg["exact_degree"] == deg
        assert cfg["D"] == D
        assert cfg["sum_W"] == sum_w
        assert cfg["num_circuits"] == n_circs
        assert len(cfg["line_codes"]) == lines
        assert len(cfg["entries"]) == n_circs
        assert sum_w > D * (deg - 1)


def test_theorem30_json_schema_and_sharp_orbits() -> None:
    assert T30_PATH.is_file()
    data = json.loads(T30_PATH.read_text(encoding="utf-8"))
    assert len(data["O0"]) == 28
    assert len(data["O1"]) == 28
    assert len(data["S_pts"]) == 63
    assert data["SHIFT"] == 131072
    assert data["BB"] == 44
    assert data["H_BIAS"] == 65536
    orbits = data["orbits"]
    assert len(orbits) == 42
    methods: dict[str, int] = {}
    for idx, orb in enumerate(orbits):
        assert orb["orbit"] == idx
        assert orb["n"] + orb["target_F"] == 315
        assert len(orb["d28"]) == 28
        assert sum(orb["d28"]) == 0
        assert len(orb["Af"]) == 28
        assert len(orb["Bf"]) == 28
        assert orb["margin"] >= 0
        methods[orb["method"]] = methods.get(orb["method"], 0) + 1
    assert methods == {"eig": 28, "diag": 10, "tri": 4}
    orb24, orb41 = orbits[24], orbits[41]
    assert (orb24["n"], orb24["target_F"], orb24["method"], len(orb24["half_cuts"])) == (87, 228, "tri", 210)
    assert (orb41["n"], orb41["target_F"], orb41["method"], len(orb41["half_cuts"])) == (63, 252, "eig", 0)


def test_independent_python_verifier_passes_all_21_checks() -> None:
    res = subprocess.run(
        [sys.executable, str(VERIFIER)],
        cwd=ROOT / "tracks" / "spectral-bounds",
        capture_output=True,
        text=True,
        check=False,
    )
    assert res.returncode == 0, f"Verifier failed:\n{res.stdout}\n{res.stderr}"
    assert "21 of 21 checks passed." in res.stdout


def test_theorem29_negative_tamper_rejected() -> None:
    """Confirm that deleting one line from a negative parity circuit breaks zero-mod-2 parity."""
    data = json.loads(T29_PATH.read_text(encoding="utf-8"))
    cfg = data["K_95"]
    line_codes = cfg["line_codes"]
    w, edges = cfg["entries"][0]
    assert w > 0 and len(edges) >= 3
    # Intact circuit has zero XOR over all points
    parity_ok: dict[int, int] = {}
    for e in edges:
        code = line_codes[e]
        u, v = code >> 8, code & 255
        for p in (u, v, u ^ v):
            parity_ok[p] = parity_ok.get(p, 0) ^ 1
    assert all(val == 0 for val in parity_ok.values())
    # Dropping one edge breaks the zero-mod-2 point parity invariant
    parity_bad: dict[int, int] = {}
    for e in edges[:-1]:
        code = line_codes[e]
        u, v = code >> 8, code & 255
        for p in (u, v, u ^ v):
            parity_bad[p] = parity_bad.get(p, 0) ^ 1
    assert any(val != 0 for val in parity_bad.values())


def test_theorem30_negative_tamper_rejected() -> None:
    """Confirm that tightening Orbit 41's target_F from 252 to 253 violates the strict bound."""
    data = json.loads(T30_PATH.read_text(encoding="utf-8"))
    orb41 = data["orbits"][41]
    assert orb41["n"] == 63 and orb41["target_F"] == 252
    Q, mu = int(orb41["Q"]), int(orb41["mu"])
    # Valid certificate satisfies 56*mu < 4*Q*(378 - (252 - 1)) = 4*Q*127
    assert 56 * mu < 4 * Q * (378 - (252 - 1))
    # Tightening target_F to 253 (claiming >= 316 on Hoggar!) MUST fail the strict inequality
    assert not (56 * mu < 4 * Q * (378 - (253 - 1)))
