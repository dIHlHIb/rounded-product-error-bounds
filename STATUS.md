# Partial Lean proof

"PROVED" refers to Lean 4.19.0. Nothing that is only assumed in Lean is called proved.

| Claim of the note | Lean coverage |
|---|---|
| Theorem 1: for every p ≥ 7 and every rule for ties there are four p-bit numbers with error above 5/2 − (8√A+1)/(2A), A = 2^p | **PROVED in full** by [`Cross.conjecture`](lean/Cross.lean), with one quadruple for all rules at once. |
| 5/2 is therefore asymptotically optimal for all p | **PROVED in part**: the lower side, by Theorem 1. The upper bound 5/2 + 2^−p/2 is earlier work and is not in Lean. |
| Theorem 2: S_p, M_p, the finite rule, 64 candidates, the lower bound on the gap, the strict bound 5/2, attainment | **PROVED in part**: only that M_p and S_p exceed 5/2 − (8√A+1)/(2A), which is Theorem 1 with ties to even. The rest is **NOT covered**. |
| Lemma on the smallest sum above h−1 | **PROVED in part**: `Cross.roundedFactors` shows that h and −(1−1/A) are p-bit numbers and that their sum rounds to h. Minimality is **NOT covered**. |
| Binary64 example has computed value 2^107 + 2^55 | **PROVED in full** by `Cross.binary64`. That it is the worst case is **NOT covered**. |
| Exhaustion for p = 2 to 6, table of values, binary32 example, hardware runs | **NOT covered**. |

## Reading the main statement

`Cross.conjecture` uses mathematical integers. `A p` is 2^p. The four numbers a, b, c, d count ticks of size 1/A,
so the exact product N = (a+b)(c+d) counts ticks of size 1/A². `Q` is A². The condition Q² ≤ N < 2Q² says that the real product lies
in [A², 2A²), where one ulp is 2A, that is 2A³ ticks. `computed` rounds each sum, multiplies the rounded sums exactly and rounds
the product. The conclusion

    (5A − 1 − 8r) A² < computed − N,   0 ≤ r,   r² ≤ A

divided by 2A³ gives an error above 5/2 − (8r+1)/(2A) ulp, and r ≤ √A gives the bound of the note. The integer r replaces the real
square root. The choice between the two families uses 2A ≤ 2l² + 3l in place of the cut at t = 3/4 in the paper.

The statement quantifies over every tie rule, a Boolean function of the argument and of the lower quotient. No rounding in the
proof meets a midpoint.

[Binary.lean](lean/Binary.lean) rounds an integer number of ticks. `lg` is the binary logarithm of the magnitude,
`shift` the number of bits beyond p, and the spacing is 2 to that power, or one tick when nothing is discarded.
Floor division gives the two neighbouring multiples, also for negative numbers. The nearer one is taken,
and at a midpoint the tie rule decides. The rule `even` takes the neighbour with even index. A `Word` is a number that
rounding leaves unchanged, so it includes zero. A finer tick by a power of two gives the same rounded value (`rn_scale`).
Exponents are unbounded.

## Checking

`sh check.sh` needs only Lean 4.19.0 and its bundled library. It scans the sources, builds a fresh copy in a
temporary directory, prints the axiom reports and removes its files. The only axioms are `propext`,
`Classical.choice` and `Quot.sound`. No theorem uses `Lean.ofReduceBool` or `native_decide`: finite cases are
evaluated by the kernel. The `#eval` lines are diagnostics and prove nothing. The Lean sources and the shell script are
MIT licensed. This guide is CC BY 4.0.
