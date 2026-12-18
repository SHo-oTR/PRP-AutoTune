#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>

/*
 * FormülAI-PRP-AutoTune: Deneme-Yanılma ile Sıfırdan PRP Kare-Alma Formülü Keşfi
 * -------------------------------------------------------------------------------
 * Aday formüller:
 *   1) Base-Sym      : Simetrik kare alma + ayrı mersenne_fold (2n bellek)
 *   2) Fused-W       : 2^(64n) ≡ 2^(64n-p) = W özdeşliği ile tek-geçişli birleşik
 *                      katlama (yüksek terimler doğrudan W ile kaydırılıp toplanır)
 *   3) Karatsuba(T)  : Deneme-yanılma eşik taraması T in {8,12,16,20,24,32,40,48}
 *   4) FastFold-K(T) : En iyi Karatsuba(T*) + optimize çift-limb taşımasız katlama
 *
 * Tüm formüller M_4423 (1332 basamak), M_9689 (2917), M_11213 (3376) ve
 * M_19937 (6002 basamak, Asal #24) üzerinde gerçek PRP-3 sonucuyla doğrulanır.
 */

typedef unsigned __int128 u128;

#define MAX_N 320  /* En fazla 320 * 64 = 20,480 bit (M_19937 -> 312 limb) */

static inline int is_all_ones(const uint64_t *a, int n, uint32_t p) {
    int full = (int)(p / 64);
    int rem  = (int)(p % 64);
    for (int i = 0; i < full; ++i)
        if (a[i] != UINT64_MAX) return 0;
    if (rem > 0 && a[full] != ((1ULL << rem) - 1ULL)) return 0;
    return 1;
}

static void mersenne_fold(const uint64_t *prod, int plen, uint32_t p, int n, uint64_t *r) {
    int sw = (int)(p / 64);
    int sb = (int)(p % 64);
    uint64_t mask = (sb == 0) ? UINT64_MAX : ((1ULL << sb) - 1ULL);

    u128 c = 0;
    for (int i = 0; i < n; ++i) {
        uint64_t lo = (i < plen) ? prod[i] : 0;
        if (sb != 0 && i == n - 1) lo &= mask;
        int src = i + sw;
        uint64_t hi = 0;
        if (sb == 0) {
            if (src < plen) hi = prod[src];
        } else {
            if (src < plen) hi = prod[src] >> sb;
            if (src + 1 < plen) hi |= prod[src + 1] << (64 - sb);
        }
        u128 s = (u128)lo + hi + c;
        r[i] = (uint64_t)s;
        c = s >> 64;
    }
    while (1) {
        uint64_t ov = (uint64_t)c;
        if (sb != 0) {
            ov = (ov << (64 - sb)) | (r[n - 1] >> sb);
            r[n - 1] &= mask;
        }
        if (ov == 0) break;
        c = ov;
        for (int i = 0; i < n && c; ++i) {
            u128 s = (u128)r[i] + c;
            r[i] = (uint64_t)s;
            c = s >> 64;
        }
    }
    if (is_all_ones(r, n, p)) memset(r, 0, sizeof(uint64_t) * n);
}

/* Simetrik kare alma (taban) */
static void sqr_sym(const uint64_t *a, int n, uint64_t *out) {
    memset(out, 0, sizeof(uint64_t) * (2 * n));
    for (int i = 0; i < n; ++i) {
        uint64_t ai = a[i];
        if (!ai) continue;
        u128 c = 0;
        for (int j = i + 1; j < n; ++j) {
            u128 cur = (u128)out[i + j] + (u128)ai * a[j] + c;
            out[i + j] = (uint64_t)cur;
            c = cur >> 64;
        }
        int k = i + n;
        while (c) {
            u128 cur = (u128)out[k] + c;
            out[k] = (uint64_t)cur;
            c = cur >> 64;
            k++;
        }
    }
    uint64_t sh = 0;
    for (int i = 0; i < 2 * n; ++i) {
        uint64_t ns = out[i] >> 63;
        out[i] = (out[i] << 1) | sh;
        sh = ns;
    }
    u128 c = 0;
    for (int i = 0; i < n; ++i) {
        u128 sq = (u128)a[i] * a[i];
        u128 c0 = (u128)out[2 * i] + (uint64_t)sq + c;
        out[2 * i] = (uint64_t)c0;
        u128 c1 = (u128)out[2 * i + 1] + (sq >> 64) + (c0 >> 64);
        out[2 * i + 1] = (uint64_t)c1;
        c = c1 >> 64;
    }
}

/*
 * FormülAI Fused-W:
 *   2^(64n) ≡ 2^(64n - p) (mod 2^p - 1).
 *   s = 64n - p  (0 <= s < 64).
 *   Simetrik kare sonrasında lo[0..n-1] ve hi[0..n-1] birleştirilirken
 *   hi doğrudan s-bit sola kaydırılıp (W = 2^s çarpımı = 0 çarpım!)
 *   lo'ya tek geçişte eklenir.
 */
static void fast_fold_W(const uint64_t *prod, uint32_t p, int n, uint64_t *r) {
    int s = (int)(64 * n - (int)p); /* 0..63 */
    if (s == 0) {
        u128 c = 0;
        for (int i = 0; i < n; ++i) {
            u128 sum = (u128)prod[i] + prod[n + i] + c;
            r[i] = (uint64_t)sum;
            c = sum >> 64;
        }
        while (c) {
            for (int i = 0; i < n && c; ++i) {
                u128 sum = (u128)r[i] + c;
                r[i] = (uint64_t)sum;
                c = sum >> 64;
            }
        }
    } else {
        uint64_t mask = (1ULL << (64 - s)) - 1ULL;
        uint64_t carry_prev = prod[n - 1] >> (64 - s);
        u128 c = 0;
        for (int i = 0; i < n; ++i) {
            uint64_t lo = prod[i];
            if (i == n - 1) lo &= mask;
            uint64_t hi_sh = (prod[n + i] << s) | carry_prev;
            carry_prev = prod[n + i] >> (64 - s);
            u128 sum = (u128)lo + hi_sh + c;
            r[i] = (uint64_t)sum;
            c = sum >> 64;
        }
        /* Tek kalan taşma (carry_prev + c) */
        uint64_t ov = carry_prev + (uint64_t)c;
        while (1) {
            uint64_t top = r[n - 1] >> (64 - s);
            r[n - 1] &= mask;
            u128 fold = (u128)(ov << s) + top;
            /* Dikkat: üst sınır için ov * 2^s yerine doğrudan tek adım: */
            uint64_t add_lo = (uint64_t)( ((u128)ov << s) + top );
            uint64_t add_hi = (uint64_t)( (((u128)ov << s) + top) >> 64 );
            if (add_lo == 0 && add_hi == 0) break;
            u128 cc = add_lo;
            for (int i = 0; i < n && (cc || add_hi); ++i) {
                u128 sum = (u128)r[i] + cc;
                r[i] = (uint64_t)sum;
                cc = (sum >> 64) + add_hi;
                add_hi = 0;
            }
            ov = (uint64_t)cc;
            (void)fold;
        }
    }
    if (is_all_ones(r, n, p)) memset(r, 0, sizeof(uint64_t) * n);
}

/* Hızlandırılmış parametrik Karatsuba kare alma (eşik T ile) */
static void sqr_karatsuba_T(const uint64_t *a, int n, uint64_t *out, int T) {
    if (n <= T) {
        sqr_sym(a, n, out);
        return;
    }
    int half = n / 2;
    int rem  = n - half;
    const uint64_t *lo = a;
    const uint64_t *hi = a + half;

    uint64_t z0[2 * MAX_N];
    uint64_t z2[2 * MAX_N];
    uint64_t sum[MAX_N + 1];
    uint64_t z1[2 * MAX_N + 2];

    sqr_karatsuba_T(lo, half, z0, T);
    sqr_karatsuba_T(hi, rem,  z2, T);

    u128 c = 0;
    for (int i = 0; i < rem; ++i) {
        uint64_t lv = (i < half) ? lo[i] : 0;
        u128 s = (u128)lv + hi[i] + c;
        sum[i] = (uint64_t)s;
        c = s >> 64;
    }
    int sum_n = rem;
    if (c) { sum[rem] = (uint64_t)c; sum_n = rem + 1; }

    sqr_karatsuba_T(sum, sum_n, z1, T);

    int z0_n = 2 * half, z2_n = 2 * rem, z1_n = 2 * sum_n;
    u128 borrow = 0;
    for (int i = 0; i < z1_n; ++i) {
        uint64_t v0 = (i < z0_n) ? z0[i] : 0;
        u128 d = (u128)z1[i] - v0 - borrow;
        z1[i] = (uint64_t)d;
        borrow = (d >> 127) & 1ULL;
    }
    borrow = 0;
    for (int i = 0; i < z1_n; ++i) {
        uint64_t v2 = (i < z2_n) ? z2[i] : 0;
        u128 d = (u128)z1[i] - v2 - borrow;
        z1[i] = (uint64_t)d;
        borrow = (d >> 127) & 1ULL;
    }

    memset(out, 0, sizeof(uint64_t) * (2 * n));
    for (int i = 0; i < z0_n; ++i) out[i] = z0[i];
    for (int i = 0; i < z2_n; ++i) out[2 * half + i] = z2[i];

    c = 0;
    for (int i = 0; i < z1_n && (half + i) < 2 * n; ++i) {
        u128 s = (u128)out[half + i] + z1[i] + c;
        out[half + i] = (uint64_t)s;
        c = s >> 64;
    }
    for (int k = half + z1_n; c && k < 2 * n; ++k) {
        u128 s = (u128)out[k] + c;
        out[k] = (uint64_t)s;
        c = s >> 64;
    }
}

/* mode: 0=Base-Sym+fold, 1=Sym+FastFoldW, 2=Karatsuba(T)+FastFoldW */
static int run_prp3_mode(uint32_t p, int mode, int T, double *elapsed_ms) {
    int n = (int)((p + 63) / 64);
    uint64_t a[MAX_N] = {0};
    uint64_t prod[2 * MAX_N];
    a[0] = 3;

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    for (uint32_t i = 0; i < p; ++i) {
        if (mode == 2) sqr_karatsuba_T(a, n, prod, T);
        else           sqr_sym(a, n, prod);

        if (mode == 0) mersenne_fold(prod, 2 * n, p, n, a);
        else           fast_fold_W(prod, p, n, a);
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    *elapsed_ms = (double)(t1.tv_sec - t0.tv_sec) * 1000.0
                + (double)(t1.tv_nsec - t0.tv_nsec) * 1e-6;

    uint64_t target = (p == 3) ? 2 : 9;
    if (a[0] != target) return 0;
    for (int i = 1; i < n; ++i)
        if (a[i] != 0) return 0;
    return 1;
}

int main(void) {
    printf("=== FormülAI-PRP-AutoTune: Deneme-Yanılma Formül Keşfi ===\n\n");

    /* 1) M_11213 üzerinde T eşiği deneme-yanılma taraması */
    const uint32_t p_tune = 11213;
    int T_grid[] = {8, 12, 16, 20, 24, 32, 40, 48};
    int nT = (int)(sizeof(T_grid) / sizeof(T_grid[0]));

    double base_ms = 0, w_ms = 0;
    int r0 = run_prp3_mode(p_tune, 0, 0, &base_ms);
    int r1 = run_prp3_mode(p_tune, 1, 0, &w_ms);
    printf("[1] M_11213 (3376 basamak) Aday Arama:\n");
    printf("    Base-Sym + fold    : %7.2f ms (%s)\n", base_ms, r0 ? "PRP" : "HATA");
    printf("    Sym + FastFold-W   : %7.2f ms (%s, %.2fx)\n\n", w_ms, r1 ? "PRP" : "HATA", base_ms / w_ms);

    int best_T = 24;
    double best_ms = 1e30;
    printf("    Karatsuba(T) + FastFold-W deneme-yanılma tablosu:\n");
    for (int i = 0; i < nT; ++i) {
        double ms = 0;
        int ok = run_prp3_mode(p_tune, 2, T_grid[i], &ms);
        printf("      T = %-2d  ->  %7.2f ms  (%s, %.2fx vs Base)\n",
               T_grid[i], ms, ok ? "PRP" : "HATA", base_ms / ms);
        if (ok && ms < best_ms) { best_ms = ms; best_T = T_grid[i]; }
    }
    printf("\n    => Keşfedilen optimum formül: Karatsuba(T*=%d) + FastFold-W (%.2f ms, %.2fx)\n\n",
           best_T, best_ms, base_ms / best_ms);

    /* 2) Keşfedilen formülün M_4423, M_9689, M_11213, M_19937 üzerinde doğrulaması */
    uint32_t tests[] = {4423, 9689, 11213, 19937};
    const char *names[] = {"Asal#20", "Asal#21", "Asal#23", "Asal#24"};
    printf("[2] Keşfedilen Formülün Büyük Asallar Üzerinde Ölçeklenme Testi:\n");
    for (int i = 0; i < 4; ++i) {
        uint32_t p = tests[i];
        int digits = (int)floor((double)p * 0.30102999566398119521) + 1;
        double m0 = 0, m2 = 0;
        int ok0 = run_prp3_mode(p, 0, 0, &m0);
        int ok2 = run_prp3_mode(p, 2, best_T, &m2);
        printf("    M_%-5u (%4d basamak, %s) | Base: %8.2f ms (%s) | FormülAI*: %8.2f ms (%s) | Hızlanma: %.2fx\n",
               p, digits, names[i],
               m0, ok0 ? "PRP" : "HATA",
               m2, ok2 ? "PRP" : "HATA",
               m0 / m2);
    }

    return 0;
}