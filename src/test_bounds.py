"""Tests of the paper's statements.  Run: python3 test_bounds.py"""
from fractions import Fraction as Q
from bounds import error, exhaustive, extrema, operands, rn

SMALL = {2: ("9/8", "9/8"), 3: ("29/16", "221/128"), 4: ("57/32", "57/32"),
         5: ("151/64", "151743/65536"), 6: ("283/128", "283/128")}


def main():
    print("exhaustive over all pairs of rounded factors")
    for p in range(2, 8):
        s, m = exhaustive(p)
        print("  p=%d  S=%s  M=%s" % (p, s, m))
        assert m <= s < Q(5, 2)
        if p in SMALL:
            assert (s, m) == tuple(map(Q, SMALL[p]))
        else:
            assert (s, m) == extrema(p)[:2]

    print("smallest sum of two numbers in an open cell, by enumeration")
    for p in (3, 4, 5):
        A = 1 << p
        numbers = [Q(n) * Q(2) ** e for n in range(A // 2, A)
                   for e in range(-2 * p - 2, 3)]
        numbers += [-x for x in numbers] + [Q(0)]
        numbers_set = set(numbers)
        for h in range(A + 2, 2 * A, 4):        # h = 2 mod 4
            assert h % 4 == 2
            low = min(a + b for a in numbers if a >= A // 2 for b in numbers
                      if a + b > h - 1)
            assert low == h - 1 + Q(1, A) and rn(low, p) == h
        assert 1 - Q(1, A) in numbers_set

    print("finite rule, witnesses replayed by the definition")
    for p in list(range(7, 130)) + [237, 256, 511, 1024]:
        s, m, c0, c1, hit = extrema(p)
        A = 1 << p
        a, b, c, d = operands(p, *c1)
        assert all(rn(abs(x), p) == abs(x) for x in (a, b, c, d))
        assert error(a + b, c + d, p) == m <= s < Q(5, 2)
        assert (m == s) == hit
        # (sqrt(A)-2)/(2A) < 5/2-S <= 5/2-M < (8 sqrt(A)+1)/(2A)
        assert (2 * A * (Q(5, 2) - s) + 2) ** 2 > A
        assert (2 * A * (Q(5, 2) - m) - 1) ** 2 < 64 * A
        # the same bound for every rule of breaking ties
        h, k = c1
        x, y = h - 1 + Q(1, A), k - 1 + Q(1, A)
        assert abs(x - h) < 1 and abs(y - k) < 1 and x * y < 2 * A * A
        assert 2 * A * A + 2 * A < h * k < 2 * A * A + 6 * A
        assert abs(h * k - 2 * A * A - 4 * A) < 2 * A

    print("binary64 arithmetic of this interpreter")
    a, b, c, d = map(float, operands(53, *extrema(53)[3]))
    computed = (a + b) * (c + d)
    exact = (Q(a) + Q(b)) * (Q(c) + Q(d))
    e = abs(Q(computed) - exact) / 2 ** 54
    print("  (%r + %r) * (%r + %r) = %r, error %.12f ulp"
          % (a, b, c, d, computed, e))
    assert e == extrema(53)[1] == Q(45035996097597883, 18014398509481984)
    print("all tests passed")


if __name__ == "__main__":
    main()
