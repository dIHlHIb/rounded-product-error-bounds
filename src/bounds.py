"""Largest error, in ulp of the exact product, of RN(RN(m) * RN(n)).

Radix 2, precision p (leading bit included), rounding to nearest with ties
to even, no overflow or underflow.  All arithmetic below is exact.

  supremum over real m, n                      S_p
  maximum over m = a + b, n = c + d with
  four p-bit numbers a, b, c, d                M_p

Normalisation: A = 2**p and A <= m, n < 2A, so p-bit factors are even integers.
"""
from fractions import Fraction
from math import isqrt
import sys


def rn(z, p):
    """Round a positive Fraction or int to p bits, ties to even."""
    z = Fraction(z)
    e = z.numerator.bit_length() - z.denominator.bit_length() - p
    while z >= Fraction(2) ** (e + p):
        e += 1
    while z < Fraction(2) ** (e + p - 1):
        e -= 1
    q = Fraction(2) ** e
    n, r = divmod(z, q)
    if 2 * r > q or (2 * r == q and n % 2):
        n += 1
    return n * q


def ulp(z, p):
    """Spacing 2**(floor(log2 z) - p + 1) for a positive rational z."""
    z = Fraction(z)
    e = z.numerator.bit_length() - z.denominator.bit_length()
    if z < Fraction(2) ** e:
        e -= 1
    return Fraction(2) ** (e - p + 1)


def error(m, n, p):
    """Error of the evaluated product, by the definition."""
    m, n = Fraction(m), Fraction(n)
    return abs(rn(rn(m, p) * rn(n, p), p) - m * n) / ulp(m * n, p)


def costs(A, h, k):
    """Return W and A*A*V for the cell of the rounded factors (h, k)."""
    e, f = h % 4 // 2, k % 4 // 2
    w = h * k - 2 * A * A - 2 * A + 3 * A - h - k
    return w, w * A * A + ((k - 1) * e + (h - 1) * f) * A + e * f


def extrema(p):
    """The finite rule of the paper, p >= 7.

    Returns S_p, M_p, the pair (h, k) that attains each, and whether the
    supremum S_p is attained by real factors.
    """
    if p < 7:
        raise ValueError("the finite rule is stated for p >= 7")
    A = 1 << p
    best_w = best_v = None
    for q in range(1, (64 if p >= 22 else A // 8) + 1):
        # largest even x with x(x-1-q) <= qA-1 and h <= k
        x = (q + 1 + isqrt((q + 1) ** 2 + 4 * (q * A - 1))) // 2
        x = min(x, (A + 2 + 2 * q) // 3)
        x -= x % 2
        if x < q + 1:
            continue
        h, k = A + x, 2 * A - 2 * (x - 1 - q)
        w, v = costs(A, h, k)
        closed = h % 4 == 0 and k % 4 == 0
        # among equal W prefer an attained cell
        if best_w is None or (w, not closed) < best_w[0]:
            best_w = (w, not closed), h, k
        if best_v is None or v < best_v[0]:
            best_v = v, h, k
    (w, is_open), h0, k0 = best_w
    v, h1, k1 = best_v
    assert v < (A - 1) * A * A          # both minimisers cross 2*A*A
    sup = Fraction(5 * A - 1 - w, 2 * A)
    top = Fraction((5 * A - 1) * A * A - v, 2 * A ** 3)
    return sup, top, (h0, k0), (h1, k1), not is_open


def operands(p, h, k):
    """Four p-bit numbers a, b, c, d whose sums are the best in cell (h, k)."""
    A = 1 << p
    return (Fraction(h), Fraction(h % 4 // 2, A) - 1,
            Fraction(k), Fraction(k % 4 // 2, A) - 1)


def exhaustive(p):
    """S_p and M_p from every pair of rounded factors, without the theory.

    On a cell the error is linear in m*n between spacing changes, so its
    supremum is at a corner or at the jump of the spacing at 2*A*A.
    """
    A = 1 << p
    B = 2 * A * A
    sup = top = jump = Fraction(0)
    for h in range(A, 2 * A + 1, 2):
        for k in range(h, 2 * A + 1, 2):
            s = rn(h * k, p)
            for sums in (False, True):
                def ends(g):
                    d = Fraction(g % 4 // 2, A) if sums else 0
                    return max(A, g - 1 + d), min(2 * A, g + 1 - d)
                (m0, m1), (n0, n1) = ends(h), ends(k)
                lo, hi = m0 * n0, m1 * n1
                # value at a corner; at B itself the limit from below is
                # treated separately because the spacing doubles there
                found = [abs(s - v) / Fraction(2 * A if v < B else 4 * A)
                         for v in (lo, hi)]
                if lo < B <= hi:
                    limit = abs(s - B) / Fraction(2 * A)
                    if sums:
                        jump = max(jump, limit)
                    else:
                        found.append(limit)
                if sums:
                    top = max([top] + found)
                else:
                    sup = max([sup] + found)
    assert jump <= top      # so the unattained limit is irrelevant for sums
    return sup, top


if __name__ == "__main__":
    for p in map(int, sys.argv[1:] or ["24", "53"]):
        s, m, c0, c1, hit = extrema(p)
        print("p = %d" % p)
        print("  supremum, real factors : %s = %.12f (%s)"
              % (s, s, "attained" if hit else "not attained"))
        print("  maximum, two sums      : %s = %.12f" % (m, m))
        print("  a, b, c, d             :", *operands(p, *c1))
