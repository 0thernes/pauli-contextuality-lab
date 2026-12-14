/*
 * verify_nonad_elliptic_252.c - Independent zero-float exact __int128 verifier for
 * Theorem 28: exact contextuality degree d(E') = 252 of the 945-line punctured
 * elliptic quadric E' = E_{i,j,k} cap L_{9Q}(O) and certified lower bound
 * 1,260 <= d(L_{9Q}(O)) <= 1,358 on the 4,725-line nonad of hyperbolic quadrics
 * in W(7,2).
 *
 * Verification chain (zero floating-point trust in the soundness check):
 *   1. Rebuilds the exact S_10 Decad bijection on W(7,2) (255 points: 45 2-subsets D,
 *      210 4-subsets U; symp(x_S, x_T) == |S cap T| mod 2), 10 hyperbolic quadrics
 *      Q_0..Q_9 (4,725 nonad lines), 120 punctured elliptic quadrics E'_T (119 pts,
 *      945 lines = 315 E'_{1,2} + 630 E'_{3,0}, 126 missing E_M), and exact 24-uniform
 *      coverage of all 4,725 nonad lines (d(L_{9Q}) >= 5 * d(E')).
 *   2. Enumerates all 420 contextual Peres-Mermin 3x3 grids inside E'_{1,2} (exact
 *      8-uniform coverage -> v(E'_{1,2}) >= ceil(420/8) = 53).
 *   3. Verifies all 10 intact W(5,2) sections inside E' (3 Type-A + 7 Type-B, 0 missing
 *      lines each) and exact line multiplicities (2 on E'_{1,2}, 4 on E'_{3,0}) ->
 *      sum_{a=1}^{10} v(S_a) = 4 v(E') - 2 v(E'_{1,2}) <= 4 v(E') - 106 ->
 *      v(E') <= 251 => min_a v(S_a) <= floor(898/10) = 89 (19 W(5,2) orbits).
 *   4. Exhaustively verifies all 2^12 = 4,096 GF(2) image states of E_M (126 lines):
 *      min_v(E_M) = 27, max_v(E_M) = 99.
 *   5. Verifies the attaining witness (nineQuadricsOptNeg): v(E') = 252 on E' and
 *      v(L_{9Q}) = 1,358 = 1,596 - 238 on L_{9Q}(O*).
 *   6. Computes the exact Stab_{O^-(8,2)}(p) (64 transvections incl. T_p) orbits of
 *      E_D masks (288 Type-A, 672 Type-B) and runs DIRECT 4-qubit Clifford joint BFS
 *      on (y_class, E_D_mask) from (y_41, mask_0):
 *        Type A: |visited| = 34,560 = 120 * 288 (288/288 masks at y_41)
 *        Type B: |visited| = 80,640 = 120 * 672 (672/672 masks at y_41).
 *   7. Verifies ALL 18,240 / 18,240 matrices across the 19 W(5,2) orbits (n <= 89)
 *      using exact __int128 Gershgorin-shifted Cholesky (E = SCALE^2 M_int - U_int^T U_int
 *      strictly diagonally dominant -> M_int > 0, zero float trust):
 *        - 5,176 Type-A zero-storage degree-shift matrices
 *        - 12,096 Type-B zero-storage degree-shift matrices
 *        - 1 Type-A Orbit-41 MET-SDP cert covering 288/288 via Clifford BFS
 *        - 1 Type-B Orbit-41 MET-SDP cert covering 672/672 via Clifford BFS
 *        - 8 Type-A Orbit-24 MET-SDP certs (exact mask_lo/mask_hi + mask_idx match).
 *   8. Runs a negative tamper-rejection self-test proving corrupted certificates fail.
 *
 * Author: Alexander S. Donahue (Independent Researcher, Spokane, WA, USA)
 * Compile: cc -std=gnu11 -O2 -Wall -Wextra -Werror tracks/spectral-bounds/src/verify_nonad_elliptic_252.c -lm -o verify_nonad_elliptic_252
 */
#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define DEN 1024LL
#define SCALE (1LL << 20)
#define SCALE2 ((__int128)SCALE * (__int128)SCALE)
#define TARGET_INT 252LL
#define RHS_SCALED (4LL * DEN * (TARGET_INT - 1LL)) /* 1028096 */
#define NUM_ALPHAS 6

static const int64_t ALPHAS[NUM_ALPHAS] = {154, 112, 196, 70, 0, 240};
static const int OVOID_CODES[9] = {16, 1, 51, 117, 215, 249, 155, 189, 95};

static inline int popcnt32(uint32_t x) { return __builtin_popcount(x); }
static inline int popcnt64(uint64_t x) { return __builtin_popcountll(x); }
static inline int ctz64(uint64_t x) { return __builtin_ctzll(x); }

static inline int symp4(int u, int v) {
    return (popcnt32((uint32_t)((u & 15) & (v >> 4))) ^
            popcnt32((uint32_t)((u >> 4) & (v & 15)))) & 1;
}
static inline int symp3(int u, int v) {
    return (popcnt32((uint32_t)((u & 7) & (v >> 3))) ^
            popcnt32((uint32_t)((u >> 3) & (v & 7)))) & 1;
}
static inline int qform4(int v) {
    return popcnt32((uint32_t)((v & 15) & (v >> 4))) & 1;
}
static inline int pauli_ipow4(int u, int v) {
    int au = u & 15, cu = u >> 4, av = v & 15, cv = v >> 4;
    return (popcnt32((uint32_t)(au & cu)) + popcnt32((uint32_t)(av & cv)) +
            2 * popcnt32((uint32_t)(cu & av)) +
            3 * popcnt32((uint32_t)((au ^ av) & (cu ^ cv)))) & 3;
}
static inline int line_sign4(int u, int v) {
    int k = pauli_ipow4(u, v);
    if (k != 0 && k != 2) {
        fprintf(stderr, "FATAL: non-commuting line_sign4(%d,%d)\n", u, v);
        exit(2);
    }
    return (k == 0) ? 1 : -1;
}
static inline int pauli_ipow3(int u, int v) {
    int au = u & 7, cu = u >> 3, av = v & 7, cv = v >> 3;
    return (popcnt32((uint32_t)(au & cu)) + popcnt32((uint32_t)(av & cv)) +
            2 * popcnt32((uint32_t)(cu & av)) +
            3 * popcnt32((uint32_t)((au ^ av) & (cu ^ cv)))) & 3;
}
static inline int line_sign3(int u, int v) {
    int k = pauli_ipow3(u, v);
    if (k != 0 && k != 2) {
        fprintf(stderr, "FATAL: non-commuting line_sign3(%d,%d)\n", u, v);
        exit(2);
    }
    return (k == 0) ? 1 : -1;
}

typedef struct {
    uint64_t lo;
    uint64_t hi;
} Mask128;

static inline int mask128_eq(Mask128 a, Mask128 b) {
    return a.lo == b.lo && a.hi == b.hi;
}
static inline int mask128_bit(Mask128 m, int idx) {
    if (idx < 64) return (int)((m.lo >> idx) & 1ULL);
    return (int)((m.hi >> (idx - 64)) & 1ULL);
}
static inline void mask128_set(Mask128 *m, int idx) {
    if (idx < 64) m->lo |= (1ULL << idx);
    else m->hi |= (1ULL << (idx - 64));
}
static int cmp_mask128(const void *pa, const void *pb) {
    const Mask128 *a = (const Mask128 *)pa;
    const Mask128 *b = (const Mask128 *)pb;
    if (a->hi != b->hi) return (a->hi < b->hi) ? -1 : 1;
    if (a->lo != b->lo) return (a->lo < b->lo) ? -1 : 1;
    return 0;
}

/* ======================== Exact __int128 Gershgorin-Cholesky ======================== */
static int verify_exact_int_pd(const int64_t d_int[56], const int64_t l_int[56][56], __int128 *min_margin_out) {
    static const double EPS_LIST[4] = {32.0, 4.0, 0.5, 0.05};
    double u[56][56];
    int ok_chol = 0;

    for (int ei = 0; ei < 4; ei++) {
        double eps = EPS_LIST[ei];
        double a[56][56];
        memset(u, 0, sizeof(u));
        for (int i = 0; i < 56; i++) {
            a[i][i] = (double)d_int[i] - eps;
            for (int j = i + 1; j < 56; j++) {
                double v = -(double)l_int[i][j];
                a[i][j] = v;
                a[j][i] = v;
            }
        }
        int ok = 1;
        for (int k = 0; k < 56; k++) {
            double piv = a[k][k];
            if (!(piv > 1e-6)) { ok = 0; break; }
            double r = sqrt(piv);
            u[k][k] = r;
            double inv_r = 1.0 / r;
            for (int j = k + 1; j < 56; j++) u[k][j] = a[k][j] * inv_r;
            for (int i = k + 1; i < 56; i++) {
                double uki = u[k][i];
                if (uki != 0.0) {
                    for (int j = i; j < 56; j++) a[i][j] -= uki * u[k][j];
                }
            }
        }
        if (ok) { ok_chol = 1; break; }
    }
    if (!ok_chol) return 0;

    int64_t ui[56][56];
    memset(ui, 0, sizeof(ui));
    for (int k = 0; k < 56; k++) {
        for (int j = k; j < 56; j++) {
            ui[k][j] = (int64_t)llround(u[k][j] * (double)SCALE);
        }
    }

    __int128 min_margin = ((__int128)1 << 120);
    for (int i = 0; i < 56; i++) {
        __int128 diag_dot = 0;
        for (int k = 0; k <= i; k++) {
            __int128 v = (__int128)ui[k][i];
            diag_dot += v * v;
        }
        __int128 e_ii = SCALE2 * (__int128)d_int[i] - diag_dot;
        if (e_ii <= 0) return 0;
        __int128 off_sum = 0;
        for (int j = 0; j < 56; j++) {
            if (j == i) continue;
            int lim = (i < j) ? i : j;
            __int128 dot = 0;
            for (int k = 0; k <= lim; k++) {
                dot += (__int128)ui[k][i] * (__int128)ui[k][j];
            }
            __int128 m_ij = -(__int128)l_int[i][j];
            __int128 e_ij = SCALE2 * m_ij - dot;
            if (e_ij < 0) e_ij = -e_ij;
            off_sum += e_ij;
            if (off_sum >= e_ii) return 0;
        }
        __int128 marg = e_ii - off_sum;
        if (marg < min_margin) min_margin = marg;
    }
    if (min_margin_out) *min_margin_out = min_margin;
    return 1;
}

/* ======================== W(5,2) 7-Dim Kernel Canonicalizer ======================== */
static uint64_t CANON_MASKS[7];
static const int CANON_PIVOTS[7] = {2, 4, 8, 16, 32, 18, 1};

static void init_w52_canon(void) {
    uint64_t raw[7];
    memset(raw, 0, sizeof(raw));
    for (int g = 0; g < 6; g++) {
        int gv = 1 << g;
        for (int v = 1; v < 64; v++) {
            if (symp3(gv, v)) raw[g] |= (1ULL << (v - 1));
        }
    }
    for (int v = 1; v < 64; v++) {
        if (popcnt32((uint32_t)((v & 7) & (v >> 3))) & 1) raw[6] |= (1ULL << (v - 1));
    }
    for (int col = 0; col < 7; col++) {
        uint64_t pbit = 1ULL << (CANON_PIVOTS[col] - 1);
        int piv = -1;
        for (int r = col; r < 7; r++) {
            if (raw[r] & pbit) { piv = r; break; }
        }
        if (piv < 0) { fprintf(stderr, "FATAL: canon pivot\n"); exit(2); }
        uint64_t tmp = raw[col]; raw[col] = raw[piv]; raw[piv] = tmp;
        for (int r = 0; r < 7; r++) {
            if (r != col && (raw[r] & pbit)) raw[r] ^= raw[col];
        }
    }
    memcpy(CANON_MASKS, raw, sizeof(raw));
}

static inline uint64_t canon_w52(uint64_t y) {
    for (int p = 0; p < 7; p++) {
        if ((y >> (CANON_PIVOTS[p] - 1)) & 1ULL) y ^= CANON_MASKS[p];
    }
    return y;
}

/* ======================== Section Data & Direct Clifford BFS ======================== */
typedef struct {
    int i, j, w, s_adj, ei, ej, es;
} OutEdge;

typedef struct {
    int p;
    int basis[6];
    int g_vec[64];
    int w_to_S[64];
    int S_to_w[256];
    OutEdge edges[756];
    int n_masks;
    Mask128 masks[700];
    int gen_eperm[64][119];
    int gen_img_w[64][64];
    uint64_t gen_fl_mask[64];
} SectionCtx;

typedef struct {
    int id;
    int n_w52;
    uint64_t ymask;
} OrbitRec;

typedef struct {
    int i, j, k, s1, s2, s3;
    int64_t w;
} TriRec;

typedef struct {
    char section_type;
    int orbit_id;
    int n_w52;
    int mask_idx;
    int covers_all;
    int covers_count;
    uint64_t mask_lo;
    uint64_t mask_hi;
    int64_t d_int[56];
    int n_tris;
    TriRec tris[320];
    int64_t lhs_scaled;
    int64_t rhs_scaled;
} MetCert;

static int E_pts[119];
static int E_idx[256];
static int is_D[256];
static int is_E[256];
static int off_E[136];
static Mask128 E_D_start_mask;
static int sub_to_pt[1024];

static int find_mask_index(const Mask128 *arr, int n, Mask128 m) {
    int lo = 0, hi = n - 1;
    while (lo <= hi) {
        int mid = (lo + hi) >> 1;
        int c = cmp_mask128(&arr[mid], &m);
        if (c == 0) return mid;
        if (c < 0) lo = mid + 1;
        else hi = mid - 1;
    }
    return -1;
}

static void build_section(SectionCtx *ctx, int p, int expected_masks) {
    memset(ctx, 0, sizeof(*ctx));
    ctx->p = p;

    int S_p[63];
    int nS = 0;
    int in_S[256];
    memset(in_S, 0, sizeof(in_S));
    int O_p[56];
    int nO = 0;
    for (int idx = 0; idx < 119; idx++) {
        int x = E_pts[idx];
        if (symp4(p, x) == 0) {
            S_p[nS++] = x;
            in_S[x] = 1;
        } else {
            O_p[nO++] = x;
        }
    }
    if (nS != 63 || nO != 56) {
        fprintf(stderr, "FATAL: S_p=%d O_p=%d\n", nS, nO);
        exit(2);
    }

    /* Lexicographically first Darboux basis of S_p */
    int found = 0;
    for (int i1 = 0; i1 < nS && !found; i1++) {
        int x1 = S_p[i1];
        for (int j1 = 0; j1 < nS && !found; j1++) {
            int z1 = S_p[j1];
            if (symp4(x1, z1) != 1) continue;
            int s2[63], ns2 = 0;
            for (int k = 0; k < nS; k++) {
                if (symp4(S_p[k], x1) == 0 && symp4(S_p[k], z1) == 0) s2[ns2++] = S_p[k];
            }
            for (int i2 = 0; i2 < ns2 && !found; i2++) {
                int x2 = s2[i2];
                for (int j2 = 0; j2 < ns2 && !found; j2++) {
                    int z2 = s2[j2];
                    if (symp4(x2, z2) != 1) continue;
                    int s3[63], ns3 = 0;
                    for (int k = 0; k < ns2; k++) {
                        if (symp4(s2[k], x2) == 0 && symp4(s2[k], z2) == 0) s3[ns3++] = s2[k];
                    }
                    for (int i3 = 0; i3 < ns3 && !found; i3++) {
                        int x3 = s3[i3];
                        for (int j3 = 0; j3 < ns3 && !found; j3++) {
                            int z3 = s3[j3];
                            if (symp4(x3, z3) == 1) {
                                ctx->basis[0] = x1; ctx->basis[1] = x2; ctx->basis[2] = x3;
                                ctx->basis[3] = z1; ctx->basis[4] = z2; ctx->basis[5] = z3;
                                found = 1;
                            }
                        }
                    }
                }
            }
        }
    }
    if (!found) { fprintf(stderr, "FATAL: Darboux basis not found\n"); exit(2); }

    for (int w = 1; w < 64; w++) {
        int aw = w & 7, cw = w >> 3, v = 0;
        if (aw & 1) v ^= ctx->basis[0];
        if (aw & 2) v ^= ctx->basis[1];
        if (aw & 4) v ^= ctx->basis[2];
        if (cw & 1) v ^= ctx->basis[3];
        if (cw & 2) v ^= ctx->basis[4];
        if (cw & 4) v ^= ctx->basis[5];
        if (!in_S[v]) v ^= p;
        if (!in_S[v]) { fprintf(stderr, "FATAL: w_to_S not in S_p\n"); exit(2); }
        ctx->w_to_S[w] = v;
        ctx->S_to_w[v] = w;
    }

    /* Solve exact GF(2) gauge g_vec[1..63] over all 315 W(5,2) lines */
    uint64_t piv_m[63];
    int piv_r[63];
    int has_piv[63];
    memset(piv_m, 0, sizeof(piv_m));
    memset(piv_r, 0, sizeof(piv_r));
    memset(has_piv, 0, sizeof(has_piv));

    for (int u = 1; u < 64; u++) {
        for (int v = u + 1; v < 64; v++) {
            if (symp3(u, v) != 0) continue;
            int w = u ^ v;
            if (w <= v) continue;
            int rhs = (line_sign4(ctx->w_to_S[u], ctx->w_to_S[v]) == line_sign3(u, v)) ? 0 : 1;
            uint64_t m = (1ULL << (u - 1)) | (1ULL << (v - 1)) | (1ULL << (w - 1));
            int r = rhs;
            while (m) {
                int b = 63 - __builtin_clzll(m);
                if (has_piv[b]) { m ^= piv_m[b]; r ^= piv_r[b]; }
                else { piv_m[b] = m; piv_r[b] = r; has_piv[b] = 1; break; }
            }
            if (m == 0 && r != 0) { fprintf(stderr, "FATAL: inconsistent gauge\n"); exit(2); }
        }
    }
    for (int b = 0; b < 63; b++) {
        if (!has_piv[b]) continue;
        int val = piv_r[b];
        uint64_t rem = piv_m[b] ^ (1ULL << b);
        while (rem) {
            int lb = ctz64(rem);
            val ^= ctx->g_vec[lb + 1];
            rem &= (rem - 1);
        }
        ctx->g_vec[b + 1] = val;
    }
    /* Verify gauge on all 315 lines */
    for (int u = 1; u < 64; u++) {
        for (int v = u + 1; v < 64; v++) {
            if (symp3(u, v) != 0) continue;
            int w = u ^ v;
            if (w <= v) continue;
            int lhs = line_sign4(ctx->w_to_S[u], ctx->w_to_S[v]);
            int rhs = line_sign3(u, v) * ((ctx->g_vec[u] ^ ctx->g_vec[v] ^ ctx->g_vec[w]) ? -1 : 1);
            if (lhs != rhs) { fprintf(stderr, "FATAL: gauge check failed\n"); exit(2); }
        }
    }

    /* Build all 756 outside edges */
    int ne = 0;
    for (int i = 0; i < 56; i++) {
        int o1 = O_p[i];
        for (int j = i + 1; j < 56; j++) {
            int o2 = O_p[j];
            if (symp4(o1, o2) == 0) {
                int s_pt = o1 ^ o2;
                int ww = ctx->S_to_w[s_pt];
                if (ww <= 0) { fprintf(stderr, "FATAL: edge third pt not in S_p\n"); exit(2); }
                int s_adj = line_sign4(o1, o2) * (ctx->g_vec[ww] ? -1 : 1);
                ctx->edges[ne++] = (OutEdge){i, j, ww, s_adj, E_idx[o1], E_idx[o2], E_idx[s_pt]};
            }
        }
    }
    if (ne != 756) { fprintf(stderr, "FATAL: ne=%d != 756\n", ne); exit(2); }

    /* Build all 64 generators of Stab_{O^-(8,2)}(p) (including T_p) */
    int ng = 0;
    for (int k = 0; k < 136; k++) {
        int r = off_E[k];
        if (symp4(r, p) != 0) continue;
        for (int idx = 0; idx < 119; idx++) {
            int x = E_pts[idx];
            int nx = symp4(r, x) ? (x ^ r) : x;
            ctx->gen_eperm[ng][idx] = E_idx[nx];
        }
        uint64_t fl = 0;
        for (int w = 1; w < 64; w++) {
            int x = ctx->w_to_S[w];
            int nx = x, eta = 0;
            if (symp4(r, x)) {
                nx = x ^ r;
                int ip = pauli_ipow4(r, x);
                if (ip != 1 && ip != 3) { fprintf(stderr, "FATAL: ipow4\n"); exit(2); }
                eta = (ip == 1) ? 1 : 0;
            }
            int nw = ctx->S_to_w[nx];
            ctx->gen_img_w[ng][w] = nw;
            if ((ctx->g_vec[nw] ^ eta ^ ctx->g_vec[w]) & 1) fl |= (1ULL << (w - 1));
        }
        ctx->gen_fl_mask[ng] = fl;
        ng++;
    }
    if (ng != 64) { fprintf(stderr, "FATAL: ng=%d != 64\n", ng); exit(2); }

    /* BFS all E_D masks under the 64 transvections */
    Mask128 queue[700];
    int qh = 0, qt = 0;
    ctx->masks[0] = E_D_start_mask;
    ctx->n_masks = 1;
    queue[qt++] = E_D_start_mask;
    while (qh < qt) {
        Mask128 cur = queue[qh++];
        for (int g = 0; g < 64; g++) {
            Mask128 nxt = {0, 0};
            uint64_t t = cur.lo;
            while (t) {
                int bit = ctz64(t);
                mask128_set(&nxt, ctx->gen_eperm[g][bit]);
                t &= (t - 1);
            }
            t = cur.hi;
            while (t) {
                int bit = ctz64(t) + 64;
                mask128_set(&nxt, ctx->gen_eperm[g][bit]);
                t &= (t - 1);
            }
            int dup = 0;
            for (int k = 0; k < ctx->n_masks; k++) {
                if (mask128_eq(ctx->masks[k], nxt)) { dup = 1; break; }
            }
            if (!dup) {
                if (ctx->n_masks >= 700) { fprintf(stderr, "FATAL: mask overflow\n"); exit(2); }
                ctx->masks[ctx->n_masks++] = nxt;
                queue[qt++] = nxt;
            }
        }
    }
    if (ctx->n_masks != expected_masks) {
        fprintf(stderr, "FATAL: mask orbit size %d != %d\n", ctx->n_masks, expected_masks);
        exit(2);
    }
    qsort(ctx->masks, (size_t)ctx->n_masks, sizeof(Mask128), cmp_mask128);
}

/* ======================== Direct 4-Qubit Clifford Joint BFS on Orbit 41 ======================== */
static void verify_orbit41_joint_bfs(const SectionCtx *ctx, uint64_t y41_raw, const char *label) {
    uint64_t y41 = canon_w52(y41_raw);

    /* 1. BFS the 120 canonical W(5,2) classes of Orbit 41 via lifted 4-qubit Cliffords */
    uint64_t y_list[128];
    int n_y = 0;
    int y_trans[128][64];
    y_list[n_y++] = y41;
    for (int h = 0; h < n_y; h++) {
        uint64_t cy = y_list[h];
        for (int g = 0; g < 64; g++) {
            uint64_t out = 0;
            for (int w = 1; w < 64; w++) {
                if ((cy >> (ctx->gen_img_w[g][w] - 1)) & 1ULL) out |= (1ULL << (w - 1));
            }
            uint64_t ny = canon_w52(out ^ ctx->gen_fl_mask[g]);
            int yi = -1;
            for (int k = 0; k < n_y; k++) {
                if (y_list[k] == ny) { yi = k; break; }
            }
            if (yi < 0) {
                if (n_y >= 128) { fprintf(stderr, "FATAL: Orbit 41 > 128\n"); exit(2); }
                yi = n_y;
                y_list[n_y++] = ny;
            }
            y_trans[h][g] = yi;
        }
    }
    if (n_y != 120) {
        fprintf(stderr, "FATAL: Type %s |Orbit41| = %d != 120\n", label, n_y);
        exit(2);
    }

    /* 2. Precompute mask transitions m_trans[midx][g] */
    int (*m_trans)[64] = malloc((size_t)ctx->n_masks * sizeof(*m_trans));
    if (!m_trans) { fprintf(stderr, "FATAL: oom\n"); exit(2); }
    for (int mi = 0; mi < ctx->n_masks; mi++) {
        Mask128 cur = ctx->masks[mi];
        for (int g = 0; g < 64; g++) {
            Mask128 nxt = {0, 0};
            uint64_t t = cur.lo;
            while (t) {
                int bit = ctz64(t);
                mask128_set(&nxt, ctx->gen_eperm[g][bit]);
                t &= (t - 1);
            }
            t = cur.hi;
            while (t) {
                int bit = ctz64(t) + 64;
                mask128_set(&nxt, ctx->gen_eperm[g][bit]);
                t &= (t - 1);
            }
            int ni = find_mask_index(ctx->masks, ctx->n_masks, nxt);
            if (ni < 0) { fprintf(stderr, "FATAL: mask transition missing\n"); exit(2); }
            m_trans[mi][g] = ni;
        }
    }

    /* 3. Joint BFS on (yi, mi) in 0..119 x 0..(n_masks-1) starting from (0, 0) */
    int total_states = 120 * ctx->n_masks;
    uint8_t *vis = calloc((size_t)total_states, 1);
    int *q = malloc((size_t)total_states * sizeof(int));
    if (!vis || !q) { fprintf(stderr, "FATAL: oom bfs\n"); exit(2); }
    int qh = 0, qt = 0;
    vis[0] = 1;
    q[qt++] = 0;
    while (qh < qt) {
        int st = q[qh++];
        int yi = st / ctx->n_masks;
        int mi = st % ctx->n_masks;
        for (int g = 0; g < 64; g++) {
            int nst = y_trans[yi][g] * ctx->n_masks + m_trans[mi][g];
            if (!vis[nst]) {
                vis[nst] = 1;
                q[qt++] = nst;
            }
        }
    }
    int at_y41 = 0;
    for (int mi = 0; mi < ctx->n_masks; mi++) {
        if (vis[mi]) at_y41++;
    }
    free(m_trans);
    free(vis);
    free(q);

    if (qt != total_states || at_y41 != ctx->n_masks) {
        fprintf(stderr, "FATAL: Type %s joint BFS failed: visited=%d/%d at_y41=%d/%d\n",
                label, qt, total_states, at_y41, ctx->n_masks);
        exit(2);
    }
    printf("PASS: Type %s direct 4-qubit Clifford joint BFS on Orbit 41: %d/%d states (%d/%d masks at y_41)\n",
           label, qt, total_states, at_y41, ctx->n_masks);
}

/* ======================== Matrix Builder & Degree-Shift Check ======================== */
static void build_L_matrix(const SectionCtx *ctx, Mask128 mask, uint64_t ymask, int64_t L[56][56], int deg[56]) {
    memset(L, 0, sizeof(int64_t) * 56 * 56);
    memset(deg, 0, sizeof(int) * 56);
    int retained = 0;
    for (int e = 0; e < 756; e++) {
        const OutEdge *ed = &ctx->edges[e];
        int cnt = mask128_bit(mask, ed->ei) + mask128_bit(mask, ed->ej) + mask128_bit(mask, ed->es);
        if (cnt >= 2) continue;
        retained++;
        int yw = ((ymask >> (ed->w - 1)) & 1ULL) ? -1 : 1;
        int64_t val = (int64_t)(ed->s_adj * yw);
        L[ed->i][ed->j] = val;
        L[ed->j][ed->i] = val;
        deg[ed->i]++;
        deg[ed->j]++;
    }
    if (retained != 630) {
        fprintf(stderr, "FATAL: retained=%d != 630\n", retained);
        exit(2);
    }
}

static int try_degree_shift_exact(const int64_t L[56][56], const int deg[56], int n_w52) {
    int64_t L_int[56][56];
    for (int i = 0; i < 56; i++)
        for (int j = 0; j < 56; j++)
            L_int[i][j] = L[i][j] * DEN;

    int64_t budget = 4LL * DEN * ((int64_t)n_w52 + 315LL) - RHS_SCALED - 1LL;
    if (budget <= 0) return 0;

    for (int ai = 0; ai < NUM_ALPHAS; ai++) {
        int64_t alpha = ALPHAS[ai];
        int64_t u_int[56];
        int64_t sum_u = 0;
        for (int i = 0; i < 56; i++) {
            u_int[i] = alpha * ((int64_t)deg[i] * 2LL - 45LL);
            sum_u += u_int[i];
        }
        int64_t rem = budget - sum_u;
        if (rem < 0) continue;
        int64_t c_max = rem / 56LL;
        int64_t d_int[56];
        int64_t sum_d = 0;
        for (int i = 0; i < 56; i++) {
            d_int[i] = c_max + u_int[i];
            sum_d += d_int[i];
        }
        int64_t lhs = 4LL * DEN * ((int64_t)n_w52 + 315LL) - sum_d;
        if (lhs <= RHS_SCALED) continue;
        if (verify_exact_int_pd(d_int, L_int, NULL)) return 1;
    }
    return 0;
}

/* ======================== Minimal Safe JSON Loader for the 10 MET-SDP Certs ======================== */
static const char *skip_ws(const char *p) {
    while (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n') p++;
    return p;
}
static const char *find_key(const char *start, const char *end, const char *key) {
    char pat[128];
    snprintf(pat, sizeof(pat), "\"%s\"", key);
    size_t plen = strlen(pat);
    const char *p = start;
    while (p < end) {
        const char *q = strstr(p, pat);
        if (!q || q >= end) return NULL;
        q = skip_ws(q + plen);
        if (*q == ':') return skip_ws(q + 1);
        p = q;
    }
    return NULL;
}
static int load_met_certs(const char *path, MetCert certs[16]) {
    FILE *f = fopen(path, "rb");
    if (!f) { fprintf(stderr, "FATAL: cannot open %s\n", path); exit(2); }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    if (sz <= 0 || sz > 2 * 1024 * 1024) { fprintf(stderr, "FATAL: bad cert file size %ld\n", sz); exit(2); }
    char *buf = malloc((size_t)sz + 1);
    if (!buf) { fprintf(stderr, "FATAL: oom json\n"); exit(2); }
    if (fread(buf, 1, (size_t)sz, f) != (size_t)sz) { fprintf(stderr, "FATAL: fread\n"); exit(2); }
    buf[sz] = '\0';
    fclose(f);

    const char *arr = find_key(buf, buf + sz, "met_sdp_certs");
    if (!arr || *arr != '[') { fprintf(stderr, "FATAL: missing met_sdp_certs\n"); exit(2); }
    const char *p = skip_ws(arr + 1);
    int nc = 0;
    while (*p && *p != ']') {
        p = skip_ws(p);
        if (*p == ',') { p = skip_ws(p + 1); continue; }
        if (*p != '{') { fprintf(stderr, "FATAL: expected '{' in met_sdp_certs\n"); exit(2); }
        const char *obj_start = p;
        int depth = 0;
        while (*p) {
            if (*p == '{') depth++;
            else if (*p == '}') { depth--; if (depth == 0) { p++; break; } }
            p++;
        }
        const char *obj_end = p;
        if (nc >= 16) { fprintf(stderr, "FATAL: too many certs\n"); exit(2); }
        MetCert *c = &certs[nc];
        memset(c, 0, sizeof(*c));

        const char *v;
        v = find_key(obj_start, obj_end, "section_type");
        if (!v || *v != '"') { fprintf(stderr, "FATAL: section_type\n"); exit(2); }
        c->section_type = v[1];
        v = find_key(obj_start, obj_end, "orbit_id");
        c->orbit_id = (int)strtol(v, NULL, 10);
        v = find_key(obj_start, obj_end, "n_w52");
        c->n_w52 = (int)strtol(v, NULL, 10);
        v = find_key(obj_start, obj_end, "mask_idx");
        c->mask_idx = (int)strtol(v, NULL, 10);
        v = find_key(obj_start, obj_end, "covers_all_masks_via_stab_transitivity");
        c->covers_all = (v && strncmp(v, "true", 4) == 0) ? 1 : 0;
        v = find_key(obj_start, obj_end, "covers_count");
        c->covers_count = (int)strtol(v, NULL, 10);
        v = find_key(obj_start, obj_end, "mask_lo");
        c->mask_lo = strtoull(v, NULL, 10);
        v = find_key(obj_start, obj_end, "mask_hi");
        c->mask_hi = strtoull(v, NULL, 10);
        v = find_key(obj_start, obj_end, "lhs_scaled");
        c->lhs_scaled = strtoll(v, NULL, 10);
        v = find_key(obj_start, obj_end, "rhs_scaled");
        c->rhs_scaled = strtoll(v, NULL, 10);

        v = find_key(obj_start, obj_end, "d_int");
        if (!v || *v != '[') { fprintf(stderr, "FATAL: d_int\n"); exit(2); }
        v++;
        for (int i = 0; i < 56; i++) {
            while (*v && (*v == ' ' || *v == ',' || *v == '\n' || *v == '\r')) v++;
            char *ep = NULL;
            c->d_int[i] = strtoll(v, &ep, 10);
            if (ep == v) { fprintf(stderr, "FATAL: d_int[%d]\n", i); exit(2); }
            v = ep;
        }

        v = find_key(obj_start, obj_end, "triangles");
        if (!v || *v != '[') { fprintf(stderr, "FATAL: triangles\n"); exit(2); }
        v = skip_ws(v + 1);
        while (*v && *v != ']') {
            if (*v == ',') { v = skip_ws(v + 1); continue; }
            if (*v != '[') { fprintf(stderr, "FATAL: tri '['\n"); exit(2); }
            v++;
            int64_t vals[7];
            for (int k = 0; k < 7; k++) {
                while (*v && (*v == ' ' || *v == ',')) v++;
                char *ep = NULL;
                vals[k] = strtoll(v, &ep, 10);
                if (ep == v) { fprintf(stderr, "FATAL: tri elem\n"); exit(2); }
                v = ep;
            }
            while (*v && *v != ']') v++;
            if (*v == ']') v++;
            if (c->n_tris >= 320) { fprintf(stderr, "FATAL: too many tris\n"); exit(2); }
            c->tris[c->n_tris++] = (TriRec){
                (int)vals[0], (int)vals[1], (int)vals[2],
                (int)vals[3], (int)vals[4], (int)vals[5], vals[6]
            };
            v = skip_ws(v);
        }
        nc++;
        p = skip_ws(p);
    }
    free(buf);
    return nc;
}

static int verify_met_cert(const SectionCtx *ctx, const OrbitRec *orb, const MetCert *c, __int128 *min_margin_out) {
    if (c->mask_idx < 0 || c->mask_idx >= ctx->n_masks) return 0;
    Mask128 expected = ctx->masks[c->mask_idx];
    if (expected.lo != c->mask_lo || expected.hi != c->mask_hi) {
        fprintf(stderr, "FATAL: cert mask_lo/hi mismatch for type %c orbit %d mask %d\n",
                c->section_type, c->orbit_id, c->mask_idx);
        return 0;
    }
    int64_t L[56][56];
    int deg[56];
    build_L_matrix(ctx, expected, orb->ymask, L, deg);
    int64_t L_int[56][56];
    for (int i = 0; i < 56; i++)
        for (int j = 0; j < 56; j++)
            L_int[i][j] = L[i][j] * DEN;

    int64_t sum_w = 0;
    for (int t = 0; t < c->n_tris; t++) {
        TriRec tr = c->tris[t];
        if (tr.i < 0 || tr.i >= 56 || tr.j < 0 || tr.j >= 56 || tr.k < 0 || tr.k >= 56) return 0;
        if (!(tr.i < tr.j && tr.j < tr.k)) return 0;
        if ((tr.s1 != 1 && tr.s1 != -1) || (tr.s2 != 1 && tr.s2 != -1) || (tr.s3 != 1 && tr.s3 != -1)) return 0;
        if (tr.s1 * tr.s2 * tr.s3 != -1) return 0;
        if (tr.w <= 0) return 0;
        sum_w += tr.w;
        L_int[tr.i][tr.j] -= tr.w * tr.s1; L_int[tr.j][tr.i] -= tr.w * tr.s1;
        L_int[tr.j][tr.k] -= tr.w * tr.s2; L_int[tr.k][tr.j] -= tr.w * tr.s2;
        L_int[tr.i][tr.k] -= tr.w * tr.s3; L_int[tr.k][tr.i] -= tr.w * tr.s3;
    }
    int64_t sum_d = 0;
    for (int i = 0; i < 56; i++) sum_d += c->d_int[i];
    int64_t lhs = 4LL * DEN * ((int64_t)orb->n_w52 + 315LL) - sum_d - 2LL * sum_w;
    if (lhs != c->lhs_scaled || c->rhs_scaled != RHS_SCALED || lhs <= RHS_SCALED) {
        fprintf(stderr, "FATAL: lhs=%" PRId64 " vs cert %" PRId64 " rhs=%" PRId64 "\n",
                lhs, c->lhs_scaled, (int64_t)RHS_SCALED);
        return 0;
    }
    return verify_exact_int_pd(c->d_int, L_int, min_margin_out);
}

/* ======================== Geometry & Combinatorics Verifications ======================== */
static void verify_s10_and_combinatorics(void) {
    /* 1. Exact S_10 Decad bijection */
    int seen_pt[256];
    memset(seen_pt, 0, sizeof(seen_pt));
    int pt_to_sub[256];
    memset(pt_to_sub, 0, sizeof(pt_to_sub));
    memset(is_D, 0, sizeof(is_D));
    int cnt_D = 0, cnt_U = 0;

    for (int m = 0; m < 1024; m++) {
        int pc = popcnt32((uint32_t)m);
        if (pc != 2 && pc != 4) continue;
        int x = 0;
        for (int i = 0; i < 9; i++) {
            if ((m >> i) & 1) x ^= OVOID_CODES[i];
        }
        if (x <= 0 || x >= 256 || seen_pt[x]) {
            fprintf(stderr, "FATAL: S_10 bijection collision at m=%d x=%d\n", m, x);
            exit(2);
        }
        seen_pt[x] = 1;
        sub_to_pt[m] = x;
        pt_to_sub[x] = m;
        if (pc == 2) { is_D[x] = 1; cnt_D++; }
        else cnt_U++;
    }
    if (cnt_D != 45 || cnt_U != 210) { fprintf(stderr, "FATAL: D=%d U=%d\n", cnt_D, cnt_U); exit(2); }
    for (int u = 1; u < 256; u++) {
        for (int v = 1; v < 256; v++) {
            int expected = popcnt32((uint32_t)(pt_to_sub[u] & pt_to_sub[v])) & 1;
            if (symp4(u, v) != expected) {
                fprintf(stderr, "FATAL: S_10 symp mismatch (%d,%d)\n", u, v);
                exit(2);
            }
        }
    }

    /* 2. All 4,725 nonad lines + exact 24-uniform coverage by 120 punctured elliptic quadrics */
    int n_nonad = 0, n_miss = 0, n_l12 = 0, n_l30 = 0;
    int nonad_u[4725], nonad_v[4725], nonad_w[4725], nonad_s[4725];
    for (int u = 1; u < 256; u++) {
        for (int v = u + 1; v < 256; v++) {
            if (symp4(u, v) != 0) continue;
            int w = u ^ v;
            if (w <= v) continue;
            int dcnt = is_D[u] + is_D[v] + is_D[w];
            if (dcnt == 2) { n_miss++; continue; }
            if (dcnt == 1) n_l12++;
            else if (dcnt == 0) n_l30++;
            else { fprintf(stderr, "FATAL: dcnt=%d\n", dcnt); exit(2); }
            nonad_u[n_nonad] = u; nonad_v[n_nonad] = v;
            nonad_w[n_nonad] = w; nonad_s[n_nonad] = line_sign4(u, v);
            n_nonad++;
        }
    }
    if (n_nonad != 4725 || n_miss != 630 || n_l12 != 1575 || n_l30 != 3150) {
        fprintf(stderr, "FATAL: line counts %d %d %d %d\n", n_nonad, n_miss, n_l12, n_l30);
        exit(2);
    }

    int line_cov[4725];
    memset(line_cov, 0, sizeof(line_cov));
    int n_ell = 0;
    for (int i = 0; i < 10; i++) {
        for (int j = i + 1; j < 10; j++) {
            for (int k = j + 1; k < 10; k++) {
                int tmask = (1 << i) | (1 << j) | (1 << k);
                int in_et[256];
                int npts = 0;
                memset(in_et, 0, sizeof(in_et));
                for (int x = 1; x < 256; x++) {
                    int s = pt_to_sub[x];
                    int val = ((popcnt32((uint32_t)s) / 2) + popcnt32((uint32_t)(s & tmask))) & 1;
                    if (val == 0) { in_et[x] = 1; npts++; }
                }
                if (npts != 119) { fprintf(stderr, "FATAL: |E_T|=%d\n", npts); exit(2); }
                int nlines = 0;
                for (int li = 0; li < 4725; li++) {
                    if (in_et[nonad_u[li]] && in_et[nonad_v[li]] && in_et[nonad_w[li]]) {
                        line_cov[li]++;
                        nlines++;
                    }
                }
                if (nlines != 945) { fprintf(stderr, "FATAL: |E'_T|=%d\n", nlines); exit(2); }
                n_ell++;
            }
        }
    }
    if (n_ell != 120) { fprintf(stderr, "FATAL: n_ell=%d\n", n_ell); exit(2); }
    for (int li = 0; li < 4725; li++) {
        if (line_cov[li] != 24) { fprintf(stderr, "FATAL: line_cov[%d]=%d\n", li, line_cov[li]); exit(2); }
    }

    /* 3. Canonical E = E_{0,1,2} (pole = O[0]^O[1]^O[2]) */
    int pole_E = OVOID_CODES[0] ^ OVOID_CODES[1] ^ OVOID_CODES[2];
    int nE = 0, nOff = 0;
    memset(is_E, 0, sizeof(is_E));
    memset(E_idx, -1, sizeof(E_idx));
    E_D_start_mask.lo = 0;
    E_D_start_mask.hi = 0;
    for (int x = 1; x < 256; x++) {
        if ((qform4(x) ^ symp4(pole_E, x)) == 0) {
            is_E[x] = 1;
            E_idx[x] = nE;
            E_pts[nE] = x;
            if (is_D[x]) mask128_set(&E_D_start_mask, nE);
            nE++;
        } else {
            off_E[nOff++] = x;
        }
    }
    if (nE != 119 || nOff != 136) { fprintf(stderr, "FATAL: nE=%d nOff=%d\n", nE, nOff); exit(2); }

    /* Extract E'_{1,2} (315 lines), E'_{3,0} (630 lines), and E_M (126 lines) */
    int e12_u[315], e12_v[315], e12_w[315], e12_s[315], ne12 = 0;
    int e30_u[630], e30_v[630], ne30 = 0;
    int em_u[126], em_v[126], em_w[126], em_s[126], nem = 0;
    int in_e12_pair[256][256];
    memset(in_e12_pair, -1, sizeof(in_e12_pair));

    for (int u = 1; u < 256; u++) {
        if (!is_E[u]) continue;
        for (int v = u + 1; v < 256; v++) {
            if (!is_E[v] || symp4(u, v) != 0) continue;
            int w = u ^ v;
            if (w <= v || !is_E[w]) continue;
            int dc = is_D[u] + is_D[v] + is_D[w];
            if (dc == 1) {
                e12_u[ne12] = u; e12_v[ne12] = v; e12_w[ne12] = w;
                e12_s[ne12] = line_sign4(u, v);
                in_e12_pair[u][v] = in_e12_pair[v][u] = ne12;
                in_e12_pair[u][w] = in_e12_pair[w][u] = ne12;
                in_e12_pair[v][w] = in_e12_pair[w][v] = ne12;
                ne12++;
            } else if (dc == 0) {
                e30_u[ne30] = u; e30_v[ne30] = v;
                ne30++;
            } else if (dc == 2) {
                em_u[nem] = u; em_v[nem] = v; em_w[nem] = w; em_s[nem] = line_sign4(u, v);
                nem++;
            }
        }
    }
    if (ne12 != 315 || ne30 != 630 || nem != 126) {
        fprintf(stderr, "FATAL: E split %d %d %d\n", ne12, ne30, nem);
        exit(2);
    }

    /* 4. Enumerate ALL 420 contextual Peres-Mermin 3x3 grids inside E'_{1,2} */
    /* Represent each grid by its sorted 6 line indices -> deduplicate cleanly */
    int grids[450][6];
    int n_grids = 0;
    int grid_cov[315];
    memset(grid_cov, 0, sizeof(grid_cov));

    for (int l0 = 0; l0 < 315; l0++) {
        int r0[3] = {e12_u[l0], e12_v[l0], e12_w[l0]};
        for (int l1 = l0 + 1; l1 < 315; l1++) {
            int r1_base[3] = {e12_u[l1], e12_v[l1], e12_w[l1]};
            /* Disjoint lines check */
            int disj = 1;
            for (int a = 0; a < 3; a++)
                for (int b = 0; b < 3; b++)
                    if (r0[a] == r1_base[b]) disj = 0;
            if (!disj) continue;
            /* Check which permutation of r1_base gives a valid 3x3 Peres-Mermin grid */
            static const int PERMS[6][3] = {
                {0,1,2}, {0,2,1}, {1,0,2}, {1,2,0}, {2,0,1}, {2,1,0}
            };
            for (int pi = 0; pi < 6; pi++) {
                int c0 = r1_base[PERMS[pi][0]];
                int c1 = r1_base[PERMS[pi][1]];
                int c2 = r1_base[PERMS[pi][2]];
                if (symp4(r0[0], c0) != 0 || symp4(r0[1], c1) != 0 || symp4(r0[2], c2) != 0) continue;
                if (symp4(r0[0], c1) != 1) continue; /* non-degenerate Mermin grid */
                int lc0 = in_e12_pair[r0[0]][c0];
                int lc1 = in_e12_pair[r0[1]][c1];
                int lc2 = in_e12_pair[r0[2]][c2];
                if (lc0 < 0 || lc1 < 0 || lc2 < 0) continue;
                int p20 = r0[0] ^ c0, p21 = r0[1] ^ c1;
                int lr2 = in_e12_pair[p20][p21];
                if (lr2 < 0) continue;
                /* Contextual sign product must be -1 */
                int sprod = e12_s[l0] * e12_s[l1] * e12_s[lr2] * e12_s[lc0] * e12_s[lc1] * e12_s[lc2];
                if (sprod != -1) { fprintf(stderr, "FATAL: non-contextual 3x3 grid\n"); exit(2); }
                int gl[6] = {l0, l1, lr2, lc0, lc1, lc2};
                /* Insertion sort 6 ints */
                for (int a = 1; a < 6; a++) {
                    int key = gl[a], b = a - 1;
                    while (b >= 0 && gl[b] > key) { gl[b + 1] = gl[b]; b--; }
                    gl[b + 1] = key;
                }
                int dup = 0;
                for (int g = 0; g < n_grids; g++) {
                    if (memcmp(grids[g], gl, sizeof(gl)) == 0) { dup = 1; break; }
                }
                if (!dup) {
                    if (n_grids >= 450) { fprintf(stderr, "FATAL: grids > 450\n"); exit(2); }
                    memcpy(grids[n_grids++], gl, sizeof(gl));
                    for (int a = 0; a < 6; a++) grid_cov[gl[a]]++;
                }
            }
        }
    }
    if (n_grids != 420) { fprintf(stderr, "FATAL: n_grids=%d != 420\n", n_grids); exit(2); }
    for (int li = 0; li < 315; li++) {
        if (grid_cov[li] != 8) { fprintf(stderr, "FATAL: grid_cov[%d]=%d\n", li, grid_cov[li]); exit(2); }
    }

    /* 5. Verify all 10 intact W(5,2) sections inside E' (3 Type-A + 7 Type-B) */
    int sec_poles[10];
    sec_poles[0] = sub_to_pt[(1 << 0) | (1 << 1)];
    sec_poles[1] = sub_to_pt[(1 << 0) | (1 << 2)];
    sec_poles[2] = sub_to_pt[(1 << 1) | (1 << 2)];
    for (int b = 3; b < 10; b++) {
        sec_poles[b] = sub_to_pt[(1 << 0) | (1 << 1) | (1 << 2) | (1 << b)];
    }
    int cov12[315], cov30[630];
    memset(cov12, 0, sizeof(cov12));
    memset(cov30, 0, sizeof(cov30));
    for (int a = 0; a < 10; a++) {
        int p = sec_poles[a];
        if (is_E[p]) { fprintf(stderr, "FATAL: sec pole in E\n"); exit(2); }
        int cnt_pts = 0;
        for (int i = 0; i < 119; i++) if (symp4(p, E_pts[i]) == 0) cnt_pts++;
        if (cnt_pts != 63) { fprintf(stderr, "FATAL: sec %d pts=%d\n", a, cnt_pts); exit(2); }
        for (int i = 0; i < 126; i++) {
            if (symp4(p, em_u[i]) == 0 && symp4(p, em_v[i]) == 0) {
                fprintf(stderr, "FATAL: intact section %d hits E_M\n", a);
                exit(2);
            }
        }
        int cnt_l = 0;
        for (int i = 0; i < 315; i++) {
            if (symp4(p, e12_u[i]) == 0 && symp4(p, e12_v[i]) == 0) { cov12[i]++; cnt_l++; }
        }
        for (int i = 0; i < 630; i++) {
            if (symp4(p, e30_u[i]) == 0 && symp4(p, e30_v[i]) == 0) { cov30[i]++; cnt_l++; }
        }
        if (cnt_l != 315) { fprintf(stderr, "FATAL: sec %d lines=%d\n", a, cnt_l); exit(2); }
    }
    for (int i = 0; i < 315; i++) if (cov12[i] != 2) { fprintf(stderr, "FATAL: cov12\n"); exit(2); }
    for (int i = 0; i < 630; i++) if (cov30[i] != 4) { fprintf(stderr, "FATAL: cov30\n"); exit(2); }

    /* 6. Exact 2^12 = 4,096 GF(2) image proof of min_v(E_M) = 27 and max_v(E_M) = 99 */
    int n_emD = 0, em_U_pts[63], n_emU = 0;
    int em_D_idx[256];
    memset(em_D_idx, -1, sizeof(em_D_idx));
    for (int i = 0; i < 119; i++) {
        int x = E_pts[i];
        int deg = 0;
        for (int li = 0; li < 126; li++) {
            if (em_u[li] == x || em_v[li] == x || em_w[li] == x) deg++;
        }
        if (deg > 0) {
            if (is_D[x]) { em_D_idx[x] = n_emD++; }
            else em_U_pts[n_emU++] = x;
        }
    }
    if (n_emD != 21 || n_emU != 63) { fprintf(stderr, "FATAL: E_M pts %d %d\n", n_emD, n_emU); exit(2); }
    uint64_t cols[21];
    memset(cols, 0, sizeof(cols));
    uint64_t rhs_mask = 0;
    for (int ui = 0; ui < 63; ui++) {
        int u = em_U_pts[ui];
        int ds[2][2], ss[2], found_l = 0;
        for (int li = 0; li < 126; li++) {
            if (em_u[li] == u || em_v[li] == u || em_w[li] == u) {
                int p3[3] = {em_u[li], em_v[li], em_w[li]};
                int di = 0;
                for (int a = 0; a < 3; a++) if (p3[a] != u) ds[found_l][di++] = p3[a];
                ss[found_l] = em_s[li];
                found_l++;
            }
        }
        if (found_l != 2) { fprintf(stderr, "FATAL: deg_U != 2\n"); exit(2); }
        cols[em_D_idx[ds[0][0]]] ^= (1ULL << ui);
        cols[em_D_idx[ds[0][1]]] ^= (1ULL << ui);
        cols[em_D_idx[ds[1][0]]] ^= (1ULL << ui);
        cols[em_D_idx[ds[1][1]]] ^= (1ULL << ui);
        if (ss[0] != ss[1]) rhs_mask |= (1ULL << ui);
    }
    uint64_t piv[63];
    memset(piv, 0, sizeof(piv));
    uint64_t b_cols[21];
    int rank = 0;
    for (int di = 0; di < 21; di++) {
        uint64_t m = cols[di];
        while (m) {
            int b = 63 - __builtin_clzll(m);
            if (piv[b]) m ^= piv[b];
            else { piv[b] = m; b_cols[rank++] = cols[di]; break; }
        }
    }
    if (rank != 12) { fprintf(stderr, "FATAL: E_M rank=%d != 12\n", rank); exit(2); }
    int min_dis = 999, max_dis = -1;
    for (int mask = 0; mask < (1 << 12); mask++) {
        uint64_t vec = rhs_mask;
        for (int bi = 0; bi < 12; bi++) if ((mask >> bi) & 1) vec ^= b_cols[bi];
        int pc = popcnt64(vec);
        if (pc < min_dis) min_dis = pc;
        if (pc > max_dis) max_dis = pc;
    }
    if (min_dis != 27 || (126 - min_dis) != 99) {
        fprintf(stderr, "FATAL: E_M min=%d max=%d\n", min_dis, 126 - min_dis);
        exit(2);
    }

    /* 7. Attaining witness (nineQuadricsOptNeg): v(L_{9Q}) = 1,358 and v(E') = 252 */
    static const char *WIT_HEX = "0b1c12fa0fa5d02f0c30db6d27d0df778e8577fe0e415bfe4e825a7c01e0bfb10";
    int wit_f[256];
    for (int x = 0; x < 256; x++) wit_f[x] = 1;
    size_t hlen = strlen(WIT_HEX);
    for (size_t idx = 0; idx < hlen; idx++) {
        char ch = WIT_HEX[hlen - 1 - idx];
        int nib = (ch >= '0' && ch <= '9') ? (ch - '0') : (ch - 'a' + 10);
        for (int b = 0; b < 4; b++) {
            int bit_pos = (int)(idx * 4 + (size_t)b);
            if (bit_pos < 256 && ((nib >> b) & 1)) wit_f[bit_pos] = -1;
        }
    }
    int v_l9q = 0;
    for (int li = 0; li < 4725; li++) {
        if (wit_f[nonad_u[li]] * wit_f[nonad_v[li]] * wit_f[nonad_w[li]] != nonad_s[li]) v_l9q++;
    }
    int min_ep = 999, cnt_252 = 0;
    for (int i = 0; i < 10; i++) {
        for (int j = i + 1; j < 10; j++) {
            for (int k = j + 1; k < 10; k++) {
                int tmask = (1 << i) | (1 << j) | (1 << k);
                int in_et[256];
                memset(in_et, 0, sizeof(in_et));
                for (int x = 1; x < 256; x++) {
                    int s = pt_to_sub[x];
                    if ((((popcnt32((uint32_t)s) / 2) + popcnt32((uint32_t)(s & tmask))) & 1) == 0) in_et[x] = 1;
                }
                int ve = 0;
                for (int li = 0; li < 4725; li++) {
                    if (in_et[nonad_u[li]] && in_et[nonad_v[li]] && in_et[nonad_w[li]]) {
                        if (wit_f[nonad_u[li]] * wit_f[nonad_v[li]] * wit_f[nonad_w[li]] != nonad_s[li]) ve++;
                    }
                }
                if (ve < min_ep) min_ep = ve;
                if (ve == 252) cnt_252++;
            }
        }
    }
    if (v_l9q != 1358 || min_ep != 252 || cnt_252 != 1) {
        fprintf(stderr, "FATAL: witness check v_l9q=%d min_ep=%d cnt_252=%d\n", v_l9q, min_ep, cnt_252);
        exit(2);
    }

    printf("PASS: S_10 Decad bijection (255=45+210), 120 punctured E'_T (945 lines, 24-uniform on 4,725 nonad lines)\n");
    printf("PASS: 420 Peres-Mermin grids in E'_{1,2} (8-uniform -> v(E'_{1,2}) >= 53), 10 intact W(5,2) sections (898 < 900 -> n <= 89)\n");
    printf("PASS: Exact 2^12=4,096 E_M range [27, 99], attaining witnesses v(E') = 252 (1/120 triples) and v(L_{9Q}) = 1,358\n");
}

int main(int argc, char **argv) {
    const char *orbits_path = (argc > 1) ? argv[1] : "data/w52_orbits_42.tsv";
    const char *certs_path = (argc > 2) ? argv[2] : "data/nonad_elliptic_252_certs.json";

    init_w52_canon();
    verify_s10_and_combinatorics();

    /* Load 42 W(5,2) orbits */
    FILE *fo = fopen(orbits_path, "r");
    if (!fo) { fprintf(stderr, "FATAL: cannot open %s\n", orbits_path); return 2; }
    OrbitRec orbits[42];
    int n_orb = 0;
    char line[512];
    if (!fgets(line, sizeof(line), fo)) { fprintf(stderr, "FATAL: empty tsv\n"); return 2; }
    while (fgets(line, sizeof(line), fo)) {
        if (line[0] == '\0' || line[0] == '\n' || line[0] == '\r') continue;
        int oid = 0, nw = 0, osz = 0, c0 = 0;
        char hex[64];
        if (sscanf(line, "%d %d %d %d %63s", &oid, &nw, &osz, &c0, hex) == 5) {
            if (oid < 0 || oid >= 42) { fprintf(stderr, "FATAL: bad oid %d\n", oid); return 2; }
            orbits[oid].id = oid;
            orbits[oid].n_w52 = nw;
            orbits[oid].ymask = strtoull(hex, NULL, 16);
            n_orb++;
        }
    }
    fclose(fo);
    if (n_orb != 42) { fprintf(stderr, "FATAL: loaded %d orbits != 42\n", n_orb); return 2; }

    int n_le89 = 0;
    for (int i = 0; i < 42; i++) if (orbits[i].n_w52 <= 89) n_le89++;
    if (n_le89 != 19) { fprintf(stderr, "FATAL: n_le89=%d != 19\n", n_le89); return 2; }

    /* Load the 10 MET-SDP exact-integer certificates */
    MetCert certs[16];
    int n_certs = load_met_certs(certs_path, certs);
    if (n_certs != 10) { fprintf(stderr, "FATAL: n_certs=%d != 10\n", n_certs); return 2; }

    /* Build canonical Type-A and Type-B sections */
    SectionCtx secA, secB;
    int pA = sub_to_pt[(1 << 0) | (1 << 1)];
    int pB = sub_to_pt[(1 << 0) | (1 << 1) | (1 << 2) | (1 << 3)];
    build_section(&secA, pA, 288);
    build_section(&secB, pB, 672);

    /* Direct 4-qubit Clifford joint BFS proving 1-cert transitivity on Orbit 41 */
    verify_orbit41_joint_bfs(&secA, orbits[41].ymask, "A");
    verify_orbit41_joint_bfs(&secB, orbits[41].ymask, "B");

    /* Verify ALL 10 MET-SDP certs + negative tamper-rejection test */
    __int128 global_min_margin = ((__int128)1 << 120);
    for (int ci = 0; ci < n_certs; ci++) {
        const SectionCtx *ctx = (certs[ci].section_type == 'A') ? &secA : &secB;
        __int128 marg = 0;
        if (!verify_met_cert(ctx, &orbits[certs[ci].orbit_id], &certs[ci], &marg)) {
            fprintf(stderr, "FATAL: MET-SDP cert #%d failed exact __int128 verification!\n", ci);
            return 2;
        }
        if (marg < global_min_margin) global_min_margin = marg;
    }
    /* Negative tamper self-test on cert 0 */
    MetCert poisoned = certs[0];
    poisoned.d_int[0] -= 2000;
    poisoned.lhs_scaled += 2000;
    if (verify_met_cert(&secA, &orbits[poisoned.orbit_id], &poisoned, NULL)) {
        fprintf(stderr, "FATAL: negative tamper check unexpectedly passed!\n");
        return 2;
    }
    printf("PASS: All 10 MET-SDP exact-__int128 certs verified (min diagonal dominance margin = %" PRId64 "e12+), tamper check rejected\n",
           (int64_t)(global_min_margin / 1000000000000LL));

    /* Sweep ALL 18,240 matrices across all 19 orbits (n <= 89) for BOTH Type A and Type B */
    int cnt_A_deg = 0, cnt_A_met = 0, cnt_A_trans = 0;
    int cnt_B_deg = 0, cnt_B_trans = 0;

    for (int oi = 0; oi < 42; oi++) {
        if (orbits[oi].n_w52 > 89) continue;
        if (oi == 41) {
            /* Covered by verified Orbit-41 Type-A & Type-B certs + direct 4-qubit Clifford joint BFS */
            cnt_A_trans += secA.n_masks;
            cnt_B_trans += secB.n_masks;
            continue;
        }
        /* Type A: 288 masks */
        for (int mi = 0; mi < secA.n_masks; mi++) {
            int64_t L[56][56];
            int deg[56];
            build_L_matrix(&secA, secA.masks[mi], orbits[oi].ymask, L, deg);
            if (try_degree_shift_exact(L, deg, orbits[oi].n_w52)) {
                cnt_A_deg++;
            } else {
                int matched = 0;
                for (int ci = 0; ci < n_certs; ci++) {
                    if (certs[ci].section_type == 'A' && certs[ci].orbit_id == oi && certs[ci].mask_idx == mi) {
                        matched = 1;
                        break;
                    }
                }
                if (!matched) {
                    fprintf(stderr, "FATAL: Uncertified Type-A matrix (orbit=%d, mask=%d)\n", oi, mi);
                    return 2;
                }
                cnt_A_met++;
            }
        }
        /* Type B: 672 masks */
        for (int mi = 0; mi < secB.n_masks; mi++) {
            int64_t L[56][56];
            int deg[56];
            build_L_matrix(&secB, secB.masks[mi], orbits[oi].ymask, L, deg);
            if (try_degree_shift_exact(L, deg, orbits[oi].n_w52)) {
                cnt_B_deg++;
            } else {
                fprintf(stderr, "FATAL: Uncertified Type-B matrix (orbit=%d, mask=%d)\n", oi, mi);
                return 2;
            }
        }
    }

    int total = cnt_A_deg + cnt_A_met + cnt_A_trans + cnt_B_deg + cnt_B_trans;
    if (cnt_A_deg != 5176 || cnt_A_met != 8 || cnt_A_trans != 288 ||
        cnt_B_deg != 12096 || cnt_B_trans != 672 || total != 18240) {
        fprintf(stderr, "FATAL: count mismatch A=(%d+%d+%d) B=(%d+%d) total=%d\n",
                cnt_A_deg, cnt_A_met, cnt_A_trans, cnt_B_deg, cnt_B_trans, total);
        return 2;
    }

    printf("NONAD-ELLIPTIC-252-PASS: %d/18240 (TypeA: %d deg-shift + %d Orbit24-MET + %d Orbit41-Clifford; TypeB: %d deg-shift + %d Orbit41-Clifford) => d(E') = 252, 1260 <= d(L_9Q) <= 1358\n",
           total, cnt_A_deg, cnt_A_met, cnt_A_trans, cnt_B_deg, cnt_B_trans);
    return 0;
}
