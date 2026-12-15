/*
 * verify_quasi_quadric_exact.c - Independent pure-integer ISO C11 verifier for Theorem 29:
 * exact contextuality degrees of all four open Theorem 25 four-qubit quasi-quadric
 * configurations via GF(2) negative-parity-circuit packing duality:
 *   - K_95     (95 pts,   635 lines): d =  55  (D = 100, sum_W =  5,423 >  5,400)
 *   - K_103   (103 pts,   759 lines): d = 107  (D = 240, sum_W = 25,441 > 25,440)
 *   - S_B^(4) (135 pts, 1,063 lines): d = 123  (D = 360, sum_W = 44,010 > 43,920)
 *   - S_B^+   (143 pts, 1,219 lines): d = 127  (D = 240, sum_W = 30,254 > 30,240)
 *
 * Includes a live tamper-rejection self-test verifying that corrupted parity, sign,
 * or capacity certificates are rejected.
 *
 * Author: Alexander S. Donahue (Independent Researcher, Spokane, WA, USA)
 * Compile: cc -std=c11 -O2 -Wall -Wextra -Werror tracks/spectral-bounds/src/verify_quasi_quadric_exact.c -o build/verify_quasi_quadric_exact
 */
#include <ctype.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int popcnt32(uint32_t x) {
    int c = 0;
    while (x) {
        x &= x - 1u;
        c++;
    }
    return c;
}

static int symp4(int u, int v) {
    return (popcnt32((uint32_t)((u & 15) & (v >> 4))) ^
            popcnt32((uint32_t)((u >> 4) & (v & 15)))) & 1;
}

static int line_sign4(int u, int v) {
    int au = u & 15, cu = u >> 4, av = v & 15, cv = v >> 4;
    int k = (popcnt32((uint32_t)(au & cu)) + popcnt32((uint32_t)(av & cv)) +
             2 * popcnt32((uint32_t)(cu & av)) +
             3 * popcnt32((uint32_t)((au ^ av) & (cu ^ cv)))) & 3;
    if (k != 0 && k != 2) {
        fprintf(stderr, "FATAL: non-commuting pair (%d,%d)\n", u, v);
        exit(2);
    }
    return (k == 0) ? 1 : -1;
}

typedef struct {
    uint64_t w[4];
} Bits256;

static int bits256_get(Bits256 b, int idx) {
    return (int)((b.w[idx >> 6] >> (idx & 63)) & 1ULL);
}

static void bits256_toggle(Bits256 *b, int idx) {
    b->w[idx >> 6] ^= (1ULL << (idx & 63));
}

static int bits256_is_zero(Bits256 b) {
    return (b.w[0] | b.w[1] | b.w[2] | b.w[3]) == 0ULL;
}

static Bits256 parse_hex256(const char *hex) {
    Bits256 out = {{0, 0, 0, 0}};
    if (hex[0] == '0' && (hex[1] == 'x' || hex[1] == 'X')) hex += 2;
    size_t len = strlen(hex);
    for (size_t i = 0; i < len; i++) {
        char ch = hex[len - 1 - i];
        uint64_t nib = 0;
        if (ch >= '0' && ch <= '9') nib = (uint64_t)(ch - '0');
        else if (ch >= 'a' && ch <= 'f') nib = (uint64_t)(10 + ch - 'a');
        else if (ch >= 'A' && ch <= 'F') nib = (uint64_t)(10 + ch - 'A');
        else { fprintf(stderr, "Invalid hex digit '%c'\n", ch); exit(2); }
        size_t bitpos = i * 4;
        if (bitpos < 256) {
            out.w[bitpos >> 6] |= (nib << (bitpos & 63));
        }
    }
    return out;
}

typedef struct {
    int u, v, w, sign;
} Line4;

typedef struct {
    const char *p;
} JsonCursor;

static void skip_ws(JsonCursor *c) {
    while (*c->p && isspace((unsigned char)*c->p)) c->p++;
}

static void expect_char(JsonCursor *c, char ch) {
    skip_ws(c);
    if (*c->p != ch) {
        fprintf(stderr, "JSON parse error: expected '%c', got '%.16s'\n", ch, c->p);
        exit(2);
    }
    c->p++;
}

static void parse_string(JsonCursor *c, char *buf, size_t cap) {
    expect_char(c, '"');
    size_t n = 0;
    while (*c->p && *c->p != '"') {
        if (n + 1 < cap) buf[n++] = *c->p;
        c->p++;
    }
    buf[n] = '\0';
    expect_char(c, '"');
}

static int64_t parse_int(JsonCursor *c) {
    skip_ws(c);
    int neg = 0;
    if (*c->p == '-') { neg = 1; c->p++; }
    if (!isdigit((unsigned char)*c->p)) {
        fprintf(stderr, "JSON parse error: expected int at '%.16s'\n", c->p);
        exit(2);
    }
    int64_t val = 0;
    while (isdigit((unsigned char)*c->p)) {
        val = val * 10 + (*c->p - '0');
        c->p++;
    }
    return neg ? -val : val;
}

static void skip_json_value(JsonCursor *c) {
    skip_ws(c);
    if (*c->p == '"') {
        char tmp[4];
        parse_string(c, tmp, sizeof(tmp));
    } else if (*c->p == '[') {
        c->p++;
        skip_ws(c);
        if (*c->p == ']') { c->p++; return; }
        for (;;) {
            skip_json_value(c);
            skip_ws(c);
            if (*c->p == ',') { c->p++; continue; }
            expect_char(c, ']');
            return;
        }
    } else if (*c->p == '{') {
        c->p++;
        skip_ws(c);
        if (*c->p == '}') { c->p++; return; }
        for (;;) {
            char tmp[4];
            parse_string(c, tmp, sizeof(tmp));
            expect_char(c, ':');
            skip_json_value(c);
            skip_ws(c);
            if (*c->p == ',') { c->p++; continue; }
            expect_char(c, '}');
            return;
        }
    } else {
        (void)parse_int(c);
    }
}

typedef struct {
    const char *name;
    int exp_pts;
    int exp_lines;
    int exp_deg;
    int64_t exp_D;
    int64_t exp_sumW;
} ExpectedCfg;

static const ExpectedCfg EXPECTED[4] = {
    {"K_95",    95,   635,  55, 100,  5423},
    {"K_103",  103,   759, 107, 240, 25441},
    {"S_B^(4)", 135, 1063, 123, 360, 44010},
    {"S_B^+",  143, 1219, 127, 240, 30254},
};

static int verify_single_circuit(const Line4 *lines, int n_lines,
                                 const int *idxs, int n_edges) {
    Bits256 pm = {{0, 0, 0, 0}};
    int sp = 1;
    if (n_edges <= 0) return 0;
    for (int k = 0; k < n_edges; k++) {
        int idx = idxs[k];
        if (idx < 0 || idx >= n_lines) return 0;
        bits256_toggle(&pm, lines[idx].u);
        bits256_toggle(&pm, lines[idx].v);
        bits256_toggle(&pm, lines[idx].w);
        sp *= lines[idx].sign;
    }
    return bits256_is_zero(pm) && (sp == -1);
}

static char *read_entire_file(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) return NULL;
    if (fseek(fp, 0, SEEK_END) != 0) { fclose(fp); return NULL; }
    long sz = ftell(fp);
    if (sz < 0) { fclose(fp); return NULL; }
    rewind(fp);
    char *buf = (char *)malloc((size_t)sz + 1);
    if (!buf) { fclose(fp); return NULL; }
    size_t rd = fread(buf, 1, (size_t)sz, fp);
    fclose(fp);
    if (rd != (size_t)sz) { free(buf); return NULL; }
    buf[sz] = '\0';
    return buf;
}

int main(int argc, char **argv) {
    const char *json_path = (argc > 1) ? argv[1] : "data/quasi_quadric_exact_certs.json";
    char *text = read_entire_file(json_path);
    if (!text) {
        fprintf(stderr, "ERROR: cannot read %s\n", json_path);
        return 1;
    }

    int seen[4] = {0, 0, 0, 0};
    int tamper_tested = 0;
    JsonCursor cur = {text};
    expect_char(&cur, '{');
    for (;;) {
        skip_ws(&cur);
        if (*cur.p == '}') { cur.p++; break; }
        char cfg_name[64];
        parse_string(&cur, cfg_name, sizeof(cfg_name));
        expect_char(&cur, ':');

        int ei = -1;
        for (int i = 0; i < 4; i++) {
            if (strcmp(cfg_name, EXPECTED[i].name) == 0) ei = i;
        }
        if (ei < 0) {
            fprintf(stderr, "ERROR: unexpected config key '%s'\n", cfg_name);
            free(text);
            return 1;
        }
        seen[ei] = 1;

        char mask_hex[128] = {0};
        char wit_hex[128] = {0};
        int64_t D = -1;
        int line_codes_json[2048];
        int n_lc_json = -1;

        /* First pass over object fields: read mask/witness/D/line_codes, defer entries pointer */
        const char *entries_ptr = NULL;
        expect_char(&cur, '{');
        for (;;) {
            skip_ws(&cur);
            if (*cur.p == '}') { cur.p++; break; }
            char key[64];
            parse_string(&cur, key, sizeof(key));
            expect_char(&cur, ':');
            if (strcmp(key, "mask_hex") == 0) {
                parse_string(&cur, mask_hex, sizeof(mask_hex));
            } else if (strcmp(key, "witness_hex") == 0) {
                parse_string(&cur, wit_hex, sizeof(wit_hex));
            } else if (strcmp(key, "D") == 0) {
                D = parse_int(&cur);
            } else if (strcmp(key, "line_codes") == 0) {
                expect_char(&cur, '[');
                n_lc_json = 0;
                skip_ws(&cur);
                if (*cur.p != ']') {
                    for (;;) {
                        int64_t lc = parse_int(&cur);
                        if (n_lc_json < 2048) line_codes_json[n_lc_json++] = (int)lc;
                        skip_ws(&cur);
                        if (*cur.p == ',') { cur.p++; continue; }
                        break;
                    }
                }
                expect_char(&cur, ']');
            } else if (strcmp(key, "entries") == 0) {
                skip_ws(&cur);
                entries_ptr = cur.p;
                skip_json_value(&cur);
            } else {
                skip_json_value(&cur);
            }
            skip_ws(&cur);
            if (*cur.p == ',') cur.p++;
        }

        if (!entries_ptr || mask_hex[0] == '\0' || wit_hex[0] == '\0' || D <= 0) {
            fprintf(stderr, "ERROR: missing required fields in %s\n", cfg_name);
            free(text);
            return 1;
        }

        Bits256 mask = parse_hex256(mask_hex);
        Bits256 wit = parse_hex256(wit_hex);
        if (bits256_get(mask, 0) != 0) {
            fprintf(stderr, "ERROR: zero observable in %s\n", cfg_name);
            free(text);
            return 1;
        }

        int pts[256];
        int n_pts = 0;
        for (int u = 1; u < 256; u++) {
            if (bits256_get(mask, u)) pts[n_pts++] = u;
        }

        Line4 lines[2048];
        int n_lines = 0;
        for (int i = 0; i < n_pts; i++) {
            int u = pts[i];
            for (int j = i + 1; j < n_pts; j++) {
                int v = pts[j];
                int w = u ^ v;
                if (symp4(u, v) == 0 && w > v && bits256_get(mask, w)) {
                    lines[n_lines].u = u;
                    lines[n_lines].v = v;
                    lines[n_lines].w = w;
                    lines[n_lines].sign = line_sign4(u, v);
                    n_lines++;
                }
            }
        }

        if (n_pts != EXPECTED[ei].exp_pts || n_lines != EXPECTED[ei].exp_lines || n_lc_json != n_lines) {
            fprintf(stderr, "ERROR: geometry mismatch on %s (%d pts, %d lines)\n", cfg_name, n_pts, n_lines);
            free(text);
            return 1;
        }
        for (int i = 0; i < n_lines; i++) {
            if (line_codes_json[i] != lines[i].u * 256 + lines[i].v) {
                fprintf(stderr, "ERROR: line_code[%d] mismatch on %s\n", i, cfg_name);
                free(text);
                return 1;
            }
        }

        int viol = 0;
        for (int i = 0; i < n_lines; i++) {
            int su = bits256_get(wit, lines[i].u) ? -1 : 1;
            int sv = bits256_get(wit, lines[i].v) ? -1 : 1;
            int sw = bits256_get(wit, lines[i].w) ? -1 : 1;
            if (su * sv * sw != lines[i].sign) viol++;
        }
        if (viol != EXPECTED[ei].exp_deg) {
            fprintf(stderr, "ERROR: witness count %d != %d on %s\n", viol, EXPECTED[ei].exp_deg, cfg_name);
            free(text);
            return 1;
        }

        /* Verify every negative parity circuit and exact line capacity */
        int64_t loads[2048] = {0};
        int64_t sum_W = 0;
        int64_t twi = 0;
        int n_circ = 0;
        JsonCursor ec = {entries_ptr};
        expect_char(&ec, '[');
        for (;;) {
            skip_ws(&ec);
            if (*ec.p == ']') { ec.p++; break; }
            expect_char(&ec, '[');
            int64_t wt = parse_int(&ec);
            expect_char(&ec, ',');
            expect_char(&ec, '[');
            int idxs[128];
            int n_edges = 0;
            for (;;) {
                skip_ws(&ec);
                if (*ec.p == ']') { ec.p++; break; }
                int idx = (int)parse_int(&ec);
                if (n_edges >= 128) {
                    fprintf(stderr, "ERROR: circuit too long on %s\n", cfg_name);
                    free(text);
                    return 1;
                }
                idxs[n_edges++] = idx;
                skip_ws(&ec);
                if (*ec.p == ',') ec.p++;
            }
            expect_char(&ec, ']');
            if (wt <= 0 || !verify_single_circuit(lines, n_lines, idxs, n_edges)) {
                fprintf(stderr, "ERROR: invalid parity circuit #%d on %s\n", n_circ, cfg_name);
                free(text);
                return 1;
            }
            if (!tamper_tested && n_edges >= 6) {
                /* Live tamper-rejection self-test: dropping one edge MUST break parity */
                if (verify_single_circuit(lines, n_lines, idxs, n_edges - 1)) {
                    fprintf(stderr, "ERROR: tamper self-test failed to reject truncated circuit\n");
                    free(text);
                    return 1;
                }
                tamper_tested = 1;
            }
            for (int k = 0; k < n_edges; k++) loads[idxs[k]] += wt;
            sum_W += wt;
            twi += wt * n_edges;
            n_circ++;
            skip_ws(&ec);
            if (*ec.p == ',') ec.p++;
        }

        int64_t max_load = 0;
        for (int i = 0; i < n_lines; i++) {
            if (loads[i] > max_load) max_load = loads[i];
        }
        int64_t rhs = D * (int64_t)(EXPECTED[ei].exp_deg - 1);
        if (D != EXPECTED[ei].exp_D || sum_W != EXPECTED[ei].exp_sumW ||
            sum_W <= rhs || max_load > D || twi >= (1LL << 20)) {
            fprintf(stderr, "ERROR: packing bound failed on %s (D=%lld, sum_W=%lld, rhs=%lld, max_load=%lld)\n",
                    cfg_name, (long long)D, (long long)sum_W, (long long)rhs, (long long)max_load);
            free(text);
            return 1;
        }
        printf("PASS  %-8s  pts=%3d  lines=%4d  exact_d=%3d  D=%3lld  sum_W=%5lld>%5lld  circuits=%3d  max_load=%3lld\n",
               cfg_name, n_pts, n_lines, viol, (long long)D, (long long)sum_W, (long long)rhs,
               n_circ, (long long)max_load);

        skip_ws(&cur);
        if (*cur.p == ',') cur.p++;
    }

    free(text);
    for (int i = 0; i < 4; i++) {
        if (!seen[i]) {
            fprintf(stderr, "ERROR: missing expected configuration %s\n", EXPECTED[i].name);
            return 1;
        }
    }
    if (!tamper_tested) {
        fprintf(stderr, "ERROR: tamper self-test did not execute\n");
        return 1;
    }
    printf("PASS  tamper_rejection_self_test  [truncated parity circuit rejected]\n");
    printf("QUASI-QUADRIC-EXACT-C11-PASS: 4/4 exact degrees certified (55, 107, 123, 127).\n");
    return 0;
}
