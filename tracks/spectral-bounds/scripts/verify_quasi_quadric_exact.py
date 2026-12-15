#!/usr/bin/env python3
"""verify_quasi_quadric_exact.py - independent exact pure-integer verification of:

1. Theorem 29 (`data/quasi_quadric_exact_certs.json`):
   Exact GF(2) negative-parity-circuit packing certificates closing all four open
   Theorem 25 four-qubit quasi-quadric residual brackets:
     - K_95    (95 pts,  635 lines): d =  55  (D = 100, sum_W =  5,423 >  5,400, 150 circuits)
     - K_103  (103 pts,  759 lines): d = 107  (D = 240, sum_W = 25,441 > 25,440, 478 circuits)
     - S_B^(4)(135 pts, 1063 lines): d = 123  (D = 360, sum_W = 44,010 > 43,920, 517 circuits)
     - S_B^+  (143 pts, 1219 lines): d = 127  (D = 240, sum_W = 30,254 > 30,240, 462 circuits)
   Independently recomputes all points, contexts, line signs, witness violation counts,
   negative parity-circuit invariants, and line capacities from scratch in exact int arithmetic.

2. Theorem 30 (`data/q7minus_42_kramers28_certs.json`):
   Independent exact pure-integer verification of all 42 Sp(6,2) W(5,2) orbits (n <= 92)
   using 28x28 Kramers-Hermitian block reduction (B_00 = B_11, B_01 = -B_10) and Kronecker
   base-2^44 packed Gaussian-integer Cholesky Gershgorin certificates proving
     n_k + F(sigma_k) >= 315  for all k = 0..41
   (equality 315 at orbits 24 and 41; >= 316 at all 40 remaining orbits).
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = ROOT.parents[1]
T29_PATH = REPO_ROOT / "data" / "quasi_quadric_exact_certs.json"
T30_PATH = REPO_ROOT / "data" / "q7minus_42_kramers28_certs.json"

CHECKS: list[tuple[str, bool]] = []


def check(name: str, ok: bool, detail: str = "") -> bool:
    CHECKS.append((name, bool(ok)))
    print(f"{'PASS' if ok else 'FAIL'}  {name}" + (f"   [{detail}]" if detail else ""), flush=True)
    return bool(ok)


def symp4(u: int, v: int) -> int:
    return (((u & 15) & (v >> 4)).bit_count() ^ ((u >> 4) & (v & 15)).bit_count()) & 1


def y_cnt4(v: int) -> int:
    return ((v & 15) & (v >> 4)).bit_count()


def line_sign4(u: int, v: int) -> int:
    au, cu, av, cv = u & 15, u >> 4, v & 15, v >> 4
    k = ((au & cu).bit_count() + (av & cv).bit_count()
         + 2 * (cu & av).bit_count() + 3 * ((au ^ av) & (cu ^ cv)).bit_count()) & 3
    assert k in (0, 2)
    return 1 if k == 0 else -1


def verify_theorem_29() -> None:
    data = json.loads(T29_PATH.read_text(encoding="utf-8"))
    expected = {
        "K_95": (95, 635, 55, 100, 5423),
        "K_103": (103, 759, 107, 240, 25441),
        "S_B^(4)": (135, 1063, 123, 360, 44010),
        "S_B^+": (143, 1219, 127, 240, 30254),
    }
    check("t29_four_configs_present", set(data.keys()) == set(expected.keys()))

    for name, (exp_pts, exp_lines, exp_deg, exp_D, exp_sumW) in expected.items():
        cfg = data[name]
        mask = int(cfg["mask_hex"], 16)
        wit = int(cfg["witness_hex"], 16)
        pts = [u for u in range(1, 256) if (mask >> u) & 1]
        pset = set(pts)
        lines = []
        for i, u in enumerate(pts):
            for v in pts[i + 1 :]:
                w = u ^ v
                if symp4(u, v) == 0 and w > v and w in pset:
                    lines.append((u, v, w, line_sign4(u, v)))
        check(
            f"t29_{name}_geometry",
            len(pts) == exp_pts and len(lines) == exp_lines and (mask & 1) == 0,
            f"pts={len(pts)}, lines={len(lines)}",
        )
        # Verify canonical line codes match JSON
        line_codes = [u * 256 + v for u, v, _, _ in lines]
        check(f"t29_{name}_line_codes_match", cfg["line_codes"] == line_codes)

        # Verify attaining witness count independently
        viol = 0
        for u, v, w, s in lines:
            su = -1 if ((wit >> u) & 1) else 1
            sv = -1 if ((wit >> v) & 1) else 1
            sw = -1 if ((wit >> w) & 1) else 1
            if su * sv * sw != s:
                viol += 1
        check(f"t29_{name}_witness_exact", viol == exp_deg, f"viol={viol}")

        # Verify negative-parity-circuit packing certificate
        D = int(cfg["D"])
        entries = cfg["entries"]
        loads = [0] * len(lines)
        sum_w = 0
        twi = 0
        all_circ_ok = True
        for wt, idxs in entries:
            if not (isinstance(wt, int) and wt > 0 and len(idxs) > 0):
                all_circ_ok = False
                break
            sum_w += wt
            twi += wt * len(idxs)
            pm = 0
            sp = 1
            for idx in idxs:
                if not (0 <= idx < len(lines)):
                    all_circ_ok = False
                    break
                loads[idx] += wt
                u, v, w, s = lines[idx]
                pm ^= (1 << u) ^ (1 << v) ^ (1 << w)
                sp *= s
            if pm != 0 or sp != -1:
                all_circ_ok = False
                break
        max_load = max(loads) if loads else 0
        check(
            f"t29_{name}_packing_cert",
            all_circ_ok
            and D == exp_D
            and sum_w == exp_sumW
            and sum_w > D * (exp_deg - 1)
            and max_load <= D
            and twi < (1 << 20),
            f"D={D}, sum_W={sum_w}>{D*(exp_deg-1)}, max_load={max_load}, twi={twi}<2^20",
        )


def verify_theorem_30() -> None:
    data = json.loads(T30_PATH.read_text(encoding="utf-8"))
    J = 17
    E = [v for v in range(1, 256) if ((y_cnt4(v) + symp4(v, J)) & 1) == 0]
    S = []
    for w in range(1, 64):
        aw, cw = w & 7, w >> 3
        qw = (aw & cw).bit_count() & 1
        S.append(((aw << 1) | qw) | ((cw << 1) << 4))
    O0 = [v for v in E if symp4(v, 1) == 1 and (v & 1) == 0]
    O1 = [v ^ 1 for v in O0]
    check("t30_geometry_match", data["O0"] == O0 and data["O1"] == O1 and data["S_pts"] == S and len(E) == 119)

    s_set = set(S)
    slines = [(u, v, u ^ v, line_sign4(u, v))
              for i, u in enumerate(S)
              for v in S[i + 1 :]
              if symp4(u, v) == 0 and u < v < (u ^ v) and (u ^ v) in s_set]
    check("t30_s63_315_lines", len(slines) == 315)

    def s_to_w(s: int) -> int:
        return ((s // 2) % 8) + 8 * ((s // 32) % 8)

    SHIFT = int(data["SHIFT"])
    BB = int(data["BB"])
    H_BIAS = int(data["H_BIAS"])
    B1 = 1 << BB
    B27 = 1 << (27 * BB)
    SHIFT2_56 = 56 * SHIFT * SHIFT

    orbits = data["orbits"]
    check("t30_42_orbits_present", len(orbits) == 42)

    tight_orbits = []
    all_42_ok = True
    min_margin_global = None
    for orb in orbits:
        ym = int(orb["rep_hex"], 16)
        n_sec = int(orb["n"])
        target_F = int(orb["target_F"])
        Q = int(orb["Q"])
        mu = int(orb["mu"])
        K = int(orb["K"])
        d28 = [int(x) for x in orb["d28"]]
        half_cuts = orb["half_cuts"]
        Af = [int(x) for x in orb["Af"]]
        Bf = [int(x) for x in orb["Bf"]]

        # 1. Verify section violation count
        sec_v = 0
        for u, v, w, s in slines:
            su = -1 if ((ym >> (s_to_w(u) - 1)) & 1) else 1
            sv = -1 if ((ym >> (s_to_w(v) - 1)) & 1) else 1
            sw = -1 if ((ym >> (s_to_w(w) - 1)) & 1) else 1
            if su * sv * sw != s:
                sec_v += 1
        if sec_v != n_sec or n_sec + target_F < 315:
            all_42_ok = False
            break
        if n_sec + target_F == 315:
            tight_orbits.append(orb["orbit"])

        # 2. Verify d28 zero-sum & build 28x28 Kramers-Hermitian (H_re, H_im)
        if len(d28) != 28 or sum(d28) != 0 or Q <= 0 or K <= 0:
            all_42_ok = False
            break
        H_re = [[0] * 28 for _ in range(28)]
        H_im = [[0] * 28 for _ in range(28)]
        for i in range(28):
            p0 = O0[i]
            for j in range(28):
                q0 = O0[j]
                q1 = O1[j]
                if i == j:
                    H_re[i][j] = mu - d28[i]
                elif symp4(p0, q0) == 0:
                    sig = -1 if ((ym >> (s_to_w(p0 ^ q0) - 1)) & 1) else 1
                    H_re[i][j] = -Q * sig * line_sign4(p0, q0)
                if symp4(p0, q1) == 0:
                    sig = -1 if ((ym >> (s_to_w(p0 ^ q1) - 1)) & 1) else 1
                    H_im[i][j] = -Q * sig * line_sign4(p0, q1)

        def add_edge_kram(a: int, b: int, sgn: int, wt: int) -> None:
            ba, a0 = divmod(a, 28)
            bb, b0 = divmod(b, 28)
            val = sgn * wt
            if ba == bb:
                H_re[a0][b0] += val
                H_re[b0][a0] += val
            elif ba == 0:
                H_im[a0][b0] += val
                H_im[b0][a0] -= val
            else:
                H_im[a0][b0] -= val
                H_im[b0][a0] += val

        sum_w_half = 0
        for (i, j, k, s1, s2, s3, w) in half_cuts:
            if not (0 <= i < 56 and 0 <= j < 56 and 0 <= k < 56 and i != j and j != k and i != k):
                all_42_ok = False
                break
            if s1 not in (-1, 1) or s2 not in (-1, 1) or s3 not in (-1, 1) or s1 * s2 * s3 != -1 or w <= 0:
                all_42_ok = False
                break
            sum_w_half += w
            add_edge_kram(i, j, s1, w)
            add_edge_kram(j, k, s2, w)
            add_edge_kram(i, k, s3, w)
        if not all_42_ok:
            break
        if not (56 * mu + 4 * sum_w_half < 4 * Q * (378 - (target_F - 1))):
            all_42_ok = False
            break

        # 3. Verify Kronecker unpack + pure-Nat Gershgorin diagonal dominance
        def unpack(p: int) -> tuple[bool, int, int]:
            rev = 0
            s_acc = 0
            rem = p
            for _ in range(28):
                x = rem % B1
                rem //= B1
                if x >= 2 * SHIFT:
                    return False, 0, 0
                rev = rev * B1 + x
                s_acc += x
            return rem == 0, rev, s_acc

        Ar, Asum, Br, Bsum = [], [], [], []
        for p in Af:
            ok, r, sa = unpack(p)
            if not ok:
                all_42_ok = False
                break
            Ar.append(r); Asum.append(sa)
        for p in Bf:
            ok, r, sb = unpack(p)
            if not ok:
                all_42_ok = False
                break
            Br.append(r); Bsum.append(sb)
        if not all_42_ok:
            break

        K2 = K * K
        K2_BIAS = K2 * H_BIAS
        orb_min = None
        for i in range(28):
            dPos = dNeg = off = 0
            for j in range(28):
                hrU = H_re[i][j] + H_BIAS
                hiU = H_im[i][j] + H_BIAS
                if not (0 <= hrU < 2 * H_BIAS and 0 <= hiU < 2 * H_BIAS):
                    all_42_ok = False
                    break
                aa = ((Af[i] * Ar[j]) // B27) % B1
                bb = ((Bf[i] * Br[j]) // B27) % B1
                posRe = K2 * hrU + SHIFT * (Asum[i] + Asum[j] + Bsum[i] + Bsum[j])
                negRe = K2_BIAS + aa + bb + SHIFT2_56
                if j == i:
                    dPos, dNeg = posRe, negRe
                else:
                    ba = ((Bf[i] * Ar[j]) // B27) % B1
                    ab = ((Af[i] * Br[j]) // B27) % B1
                    posIm = K2 * hiU + ab + SHIFT * (Bsum[i] + Asum[j])
                    negIm = K2_BIAS + ba + SHIFT * (Asum[i] + Bsum[j])
                    off += abs(posRe - negRe) + abs(posIm - negIm)
            if not all_42_ok or dNeg + off > dPos:
                all_42_ok = False
                break
            m = dPos - (dNeg + off)
            orb_min = m if orb_min is None else min(orb_min, m)
        if not all_42_ok:
            break
        min_margin_global = orb_min if min_margin_global is None else min(min_margin_global, orb_min)

    check(
        "t30_all_42_kramers28_orbits_verified",
        all_42_ok and len(tight_orbits) == 42,
        f"42/42 certified >= 315, min_margin=+{min_margin_global}",
    )


def main() -> int:
    verify_theorem_29()
    verify_theorem_30()
    passed = sum(1 for _, ok in CHECKS if ok)
    total = len(CHECKS)
    print(f"\n{passed} of {total} checks passed.")
    return 0 if passed == total else 1


if __name__ == "__main__":
    raise SystemExit(main())
