#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Alexander S. Donahue
# SPDX-License-Identifier: Apache-2.0
"""Export independently checked contexts and witnesses for the Track 1 interactive explorer.

Builds all 7 explorer profiles (`3f`, `4h`, `4oct`, `4q9`, `4f`, `5h`, `5f`) directly from
exact bit-algebra and cross-checks all 4-qubit Theorem 26 context signs (`4oct`, `4q9`)
against literal 16x16 Kronecker tensor products of the four 2x2 Pauli matrices.
"""
from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = ROOT.parents[1] if (ROOT.parents[1] / "data").is_dir() else ROOT
WITNESS_DIR = REPO_ROOT / "data" / "witness"
DEST_DATA_JS = ROOT / "web" / "independent-review" / "data.js"

PAULI_2X2 = {
    0: np.array([[1, 0], [0, 1]], dtype=np.complex128),
    1: np.array([[0, 1], [1, 0]], dtype=np.complex128),
    2: np.array([[1, 0], [0, -1]], dtype=np.complex128),
    3: np.array([[0, -1j], [1j, 0]], dtype=np.complex128),
}

OVOID_4Q_CODES = [16, 1, 51, 117, 215, 249, 155, 189, 95]
OCTAD_CENTER_CODE = 250  # YZYZ


def symp(n: int, u: int, v: int) -> int:
    mask = (1 << n) - 1
    return (bin((u & mask) & (v >> n)).count("1") ^ bin((u >> n) & (v & mask)).count("1")) & 1


def qform(n: int, u: int) -> int:
    mask = (1 << n) - 1
    return bin((u & mask) & (u >> n)).count("1") & 1


def line_sign(n: int, u: int, v: int) -> int:
    mask = (1 << n) - 1
    ux, uz, vx, vz = u & mask, u >> n, v & mask, v >> n
    ph = (
        bin(ux & uz).count("1")
        + bin(vx & vz).count("1")
        - bin((ux ^ vx) & (uz ^ vz)).count("1")
        + 2 * bin(uz & vx).count("1")
    ) % 4
    if ph not in (0, 2):
        raise ValueError(f"Non-commuting pair ({u}, {v})")
    return 1 if ph == 0 else -1


def fmt_pauli(n: int, code: int) -> str:
    mask = (1 << n) - 1
    x, z = code & mask, code >> n
    return "".join(
        "IXZY"[((x >> (n - 1 - idx)) & 1) + 2 * ((z >> (n - 1 - idx)) & 1)]
        for idx in range(n)
    )


def pauli_matrix_4q(code: int) -> np.ndarray:
    mask = 15
    x, z = code & mask, code >> 4
    mat = np.array([[1.0 + 0.0j]], dtype=np.complex128)
    for idx in range(4):
        q = 3 - idx
        c = ((x >> q) & 1) + 2 * ((z >> q) & 1)
        mat = np.kron(mat, PAULI_2X2[c])
    return mat


def build_lines(n: int, points: list[int], allowed_filter=None) -> list[list[int]]:
    pset = set(points)
    lines: list[list[int]] = []
    for i, u in enumerate(points):
        for j in range(i + 1, len(points)):
            v = points[j]
            w = u ^ v
            if w > v and w in pset and symp(n, u, v) == 0:
                if allowed_filter is not None and not allowed_filter(u, v, w):
                    continue
                lines.append([u, v, w, line_sign(n, u, v)])
    return lines


def load_witness(path: Path) -> tuple[int, str, int, np.ndarray]:
    head, hex_str = path.read_text(encoding="utf-8").strip().splitlines()
    parts = head.split()
    n, kind, claimed = int(parts[0]), parts[1], int(parts[2])
    mask = int(hex_str.strip(), 16)
    size = 1 << (2 * n)
    signs = np.ones(size, dtype=np.int8)
    for v in range(size):
        if (mask >> v) & 1:
            signs[v] = -1
    return n, kind, claimed, signs


def count_violations(lines: list[list[int]], signs: np.ndarray) -> int:
    return sum(1 for u, v, w, s in lines if int(signs[u]) * int(signs[v]) * int(signs[w]) != s)


def exact_spectral_floor(num_pts: int, num_lines: int, d_dim: int) -> int:
    rhs = (d_dim - 2) ** 2 * (num_pts ** 3)
    b = math.isqrt(rhs // (36 * (d_dim - 1))) + 2
    while b >= 0:
        if ((b ^ num_lines) & 1) == 0 and 36 * (d_dim - 1) * b * b <= rhs:
            return (num_lines - b) // 2
        b -= 1
    raise RuntimeError("No valid parity-matched spectral bound found")


def main() -> None:
    d_set_4q = set(OVOID_4Q_CODES) | {
        OVOID_4Q_CODES[i] ^ OVOID_4Q_CODES[j] for i in range(9) for j in range(i + 1, 9)
    }
    mats_4q = {z: pauli_matrix_4q(z) for z in range(1, 256)}

    specs = [
        ("3f", 3, "f", "Three qubits · Hoggar hexagon", "n3_f_hoggar_moonlab.txt", "three_qubit_contexts", None),
        ("4h", 4, "h", "Four real qubits · realified Hoggar", "n4_h_hoggar_moonlab.txt", "four_qubit_hyperbolic_contexts", None),
        ("4oct", 4, "oct", "Four real qubits · Octad of 8 troilies (Q+(7,2) \\ {YZYZ})", "n4_octad_308.txt", "octad_troilies_bounds_303_308", 303),
        ("4q9", 4, "q9", "Four qubits · Union of 9 ovoid-indexed Q+(7,2)s", "n4_ovoid9q_1358.txt", "nine_ovoid_quadrics_bounds_1123_1358", 1123),
        ("4f", 4, "f", "Four qubits · a certified gap", "n4_f.txt", "four_qubit_contexts", None),
        ("5h", 5, "h", "Five real qubits · beyond one fifth", "n5_h.txt", "five_qubit_hyperbolic_contexts", None),
        ("5f", 5, "f", "Five qubits · 86,955 constraints", "n5_f.txt", "five_qubit_contexts", None),
    ]

    profiles = []
    for pid, n, kind, name, witness_file, thm, override_lb in specs:
        if kind == "f" or kind == "q9":
            points = list(range(1, 1 << (2 * n)))
        elif kind == "h":
            points = [v for v in range(1, 1 << (2 * n)) if qform(n, v) == 0]
        elif kind == "oct":
            points = [v for v in range(1, 1 << (2 * n)) if qform(n, v) == 0 and v != OCTAD_CENTER_CODE]
        else:
            raise ValueError(kind)

        line_filter = None
        if kind == "q9":
            line_filter = lambda u, v, w: ((u in d_set_4q) + (v in d_set_4q) + (w in d_set_4q)) <= 1
        lines = build_lines(n, points, line_filter)

        if pid in ("4oct", "4q9"):
            for u, v, w, s in lines:
                coeff = np.trace(mats_4q[u] @ mats_4q[v] @ mats_4q[w]) / 16.0
                assert abs(coeff - s) < 1e-12, f"Kronecker sign mismatch on {pid} ({u},{v},{w})"

        wn, wk, claimed, signs = load_witness(WITNESS_DIR / witness_file)
        assert (wn, wk) == (n, kind), f"Witness header mismatch for {witness_file}"
        actual = count_violations(lines, signs)
        assert actual == claimed, f"Witness count mismatch for {witness_file}: {actual} != {claimed}"

        lower = override_lb if override_lb is not None else exact_spectral_floor(len(points), len(lines), 1 << n)
        labels = {str(v): fmt_pauli(n, v) for v in points}
        profiles.append(
            {
                "id": pid,
                "name": name,
                "qubits": n,
                "family": kind,
                "points": points,
                "labels": labels,
                "lines": lines,
                "negative": np.flatnonzero(signs < 0).tolist(),
                "witnessViolations": claimed,
                "lowerBound": lower,
                "witnessFile": witness_file,
                "exact": claimed == lower,
                "theorem": thm,
            }
        )

    DEST_DATA_JS.parent.mkdir(parents=True, exist_ok=True)
    DEST_DATA_JS.write_text(
        "globalThis.HOGGAR_DATA = " + json.dumps(profiles, separators=(",", ":")) + ";\n",
        encoding="utf-8",
        newline="\n",
    )
    print(f"Exported {len(profiles)} independently checked profiles to {DEST_DATA_JS.name}")


if __name__ == "__main__":
    main()
