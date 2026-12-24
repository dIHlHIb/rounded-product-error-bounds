/* Largest error of RN(RN(m)*RN(n)) in ulp(m*n), all cells, p = 2..12.
 *
 * Independent of bounds.py: 64-bit integers only, every pair of rounded
 * factors, then the finite rule of the paper for p >= 7 as a comparison.
 * The two binary32/binary64 witnesses are replayed in native arithmetic.
 *
 * cc -std=c99 -O2 -ffp-contract=off exhaustive.c -o exhaustive -lm
 */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

typedef int64_t I;

static I min(I a, I b) { return a < b ? a : b; }
static I max(I a, I b) { return a > b ? a : b; }

/* nearest multiple of g, ties to the even multiple */
static I nearest(I z, I g)
{
    I q = z / g, r = z % g;
    if (2 * r > g || (2 * r == g && (q & 1)))
        q++;
    return q * g;
}

/* maximum over every cell, in units of 1/(4*A^3) ulp */
static void cells(I A, int sums, I *best, I *limit)
{
    I B = 2 * A * A;
    *best = *limit = 0;
    for (I h = A; h <= 2 * A; h += 2)
        for (I k = h; k <= 2 * A; k += 2) {
            I s = nearest(h * k, h * k < B ? 2 * A : 4 * A);
            I e = sums * (h % 4 / 2), f = sums * (k % 4 / 2);
            /* corners scaled by A, their product by A^2 */
            I v[2];
            v[0] = max(A * A, (h - 1) * A + e) * max(A * A, (k - 1) * A + f);
            v[1] = min(B, (h + 1) * A - e) * min(B, (k + 1) * A - f);
            for (int j = 0; j < 2; j++)
                *best = max(*best, llabs(s * A * A - v[j])
                                   * (v[j] < B * A * A ? 2 : 1));
            if (v[0] < B * A * A && v[1] >= B * A * A)
                *limit = max(*limit, llabs(s - B) * A * A * 2);
        }
}

/* the rule: for each q the largest admissible even x */
static void rule(I A, I *sup, I *top)
{
    I w0 = INT64_MAX, v0 = INT64_MAX;
    for (I q = 1; q <= A / 8; q++) {
        I x = 0;
        for (I t = 2; 3 * t <= A + 2 + 2 * q; t += 2)
            if (t >= q + 1 && t * (t - 1 - q) <= q * A - 1)
                x = t;
        if (!x)
            continue;
        I h = A + x, k = 2 * A - 2 * (x - 1 - q);
        I w = h * k - 2 * A * A + A - h - k;
        I e = h % 4 / 2, f = k % 4 / 2;
        w0 = min(w0, w);
        v0 = min(v0, w * A * A + ((k - 1) * e + (h - 1) * f) * A + e * f);
    }
    *sup = 2 * A * A * (5 * A - 1 - w0);
    *top = 2 * ((5 * A - 1) * A * A - v0);
}

int main(void)
{
    puts(" p  supremum (real)  maximum (two sums)");
    for (int p = 2; p <= 12; p++) {
        I A = (I)1 << p, s, m, l0, l1, rs, rm;
        double unit = 4.0 * (double)A * (double)A * (double)A;
        cells(A, 0, &s, &l0);
        cells(A, 1, &m, &l1);
        s = max(s, l0);
        if (l1 > m) {                   /* unattained limit must not matter */
            puts("limit exceeds maximum");
            return 1;
        }
        printf("%2d  %.12f   %.12f", p, s / unit, m / unit);
        if (p >= 7) {
            rule(A, &rs, &rm);
            if (rs != s || rm != m) {
                puts("  RULE DIFFERS");
                return 1;
            }
            printf("   rule agrees");
        }
        putchar('\n');
    }

    volatile float a = 16783010.0f, b = 33542850.0f, c = -0x1.fffffep-1f;
    volatile float m = a + c, n = b + c, s = m * n;
    printf("binary32  %a * %a = %a\n", m, n, s);
    if (m != a || n != b || s != 0x1.000002p+49f)
        return 1;
    volatile double x = 9007199419123468.0, y = 18014398180717040.0, d = -1.0;
    volatile double mm = x + d, nn = y + d, ss = mm * nn;
    printf("binary64  %a * %a = %a\n", mm, nn, ss);
    if (mm != x || nn != y || ss != 0x1.0000000000001p+107)
        return 1;
    puts("all checks passed");
    return 0;
}
