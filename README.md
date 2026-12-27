# Exact ulp error bounds for the product of two rounded values

Two real numbers `m` and `n` are rounded to nearest in binary floating point with
precision `p`, and the rounded values are multiplied with one more rounding:

    s = RN( RN(m) * RN(n) )

How far can `s` be from the exact product `m*n`, in units in the last place (ulp)
of that product? This is a product of **two rounded values**, not the
multiplication of a floating-point number by a constant. A typical case is
`(a+b)*(c+d)`.

The paper is [`paper/paper.pdf`](paper/paper.pdf) (LaTeX source beside it).

## What was known

N. Brisebarre, J.-M. Muller and J. Picot (ARITH 2023, and IEEE Transactions on
Emerging Topics in Computing, doi
[10.1109/TETC.2023.3294986](https://doi.org/10.1109/TETC.2023.3294986), preprint
[hal-04044716](https://hal.science/hal-04044716)) proved the upper bound
`5/2 + 2^-p/2` ulp, showed that `5/2` is asymptotically optimal for even `p`, and
conjectured the same for odd `p`.

## What is new, as far as we could find

1. **The conjecture holds.** For every `p >= 7`, odd or even, and every rule for breaking
   ties there are four `p`-bit numbers with error of `(a+b)*(c+d)` larger than
   `5/2 - (8*sqrt(2^p) + 1) / 2^(p+1)`. This is a short extension of the published
   example for even `p`.
2. **The exact worst case at each fixed precision**, for ties to even. `S_p` is the supremum over
   real `m, n`. `M_p` is the maximum over `m = a+b`, `n = c+d` with `p`-bit
   `a, b, c, d`. For `p >= 7` both follow from an integer rule, with at most 64
   candidates once `p >= 22`, and

       (sqrt(2^p) - 2) / 2^(p+1)  <  5/2 - S_p  <=  5/2 - M_p  <  (8*sqrt(2^p) + 1) / 2^(p+1)

   So the error is always strictly below `5/2` ulp.
3. For `p = 2..6` the values are found by exhaustion.

## Numbers

| p | S_p, real factors | M_p, sums of two numbers | how |
|---:|---|---|---|
| 2 | 9/8 | 9/8 | exhaustion |
| 3 | 29/16 | 221/128 | exhaustion |
| 4 | 57/32 | 57/32 | exhaustion |
| 5 | 151/64 = 2.359375 | 151743/65536 = 2.315414... | exhaustion |
| 6 | 283/128 = 2.2109375 | 283/128 | exhaustion |
| 7 | 615/256 = 2.402343... | 615/256 | rule and exhaustion |
| 8 | 1245/512 = 2.431640... | 2.429512... | rule and exhaustion |
| 11 | 10149/4096 = 2.477783... | 2.477305... | rule and exhaustion |
| 24 | 83877535/33554432 = 2.499745339..., not attained | 2.499745249... | rule |
| 53 | 45035996097597883/2^54 = 2.499999990224..., attained | the same | rule |

Worst case in binary64 (try it in any language):

    (9007199419123468.0 + -1.0) * (18014398180717040.0 + -1.0)

## Partial Lean proof

Lean 4.19.0 checks **result 1**: for every `p >= 7`, odd or even, there are four `p`-bit numbers for which the error of
`(a+b)*(c+d)` is larger than `5/2 - (8*sqrt(2^p) + 1) / 2^(p+1)` ulp. The same four numbers work for every rule for breaking ties.
Lean also checks the rounded value of the binary64 example above.

Lean now proves the exact extrema in **result 2** for normalized inputs at every
`p >= 7`, including the finite rule, its 64-diagonal cutoff and the lower
gap inequality implying the strict bound `5/2`. It checks both values in the five table rows
from 7 through 53, and that the rounded factors of the binary32 and binary64
operands displayed in the paper are optimal. The criterion for attainment by
real factors, including the remark that the supremum at `p = 24` is not attained,
and result 3 are not in Lean. For other tie rules, the upper bound `5/2 + 2^-p/2`,
needed to conclude that `5/2` is optimal, is taken from the literature and is not
in Lean. [STATUS.md](STATUS.md) goes through the claims one by one.

    sh check.sh

builds the [sources](lean) in a temporary directory with Lean 4.19.0 and its bundled library, and prints the axioms used. Set
`LEAN` to the absolute path of the executable if it is not on PATH. The unchanged paper predates the proofs for
result 2; its closing statement that Theorem 2, the optimality of the example and the table are not proved in Lean is out of date. The [Lean guide](lean/README.md) explains the additional proofs,
the units and the binary expansion model.

## Reproduce

Python 3.8 or later and a C99 compiler, nothing else. The run takes seconds.

    sh reproduce.sh

| file | what it does |
|---|---|
| `src/bounds.py` | the finite rule, exhaustive search, witnesses, all in exact rationals. `python3 src/bounds.py 24 53` prints values for given precisions |
| `src/test_bounds.py` | exhaustion for `p <= 7`; the lemma on sums by enumeration for `p = 3, 4, 5`; rule, witnesses and inequalities for 127 precisions up to 1024; one binary64 evaluation |
| `src/exhaustive.c` | separate exhaustive search in integers for `p = 2..12`, comparison with the rule for `p >= 7`, native binary32 and binary64 witnesses |

The paper needs only a LaTeX kernel and `amsmath`:
`cd paper && pdflatex paper.tex` (twice). The class file `note.cls` is included. The PDF
here was made with a XeTeX-based engine and other fonts, so line breaks will differ.

## Limits

* Radix 2, rounding to nearest, no underflow or overflow, three separate
  roundings at one precision, no fused multiply-add across them.
* `S_p`, `M_p` and the strict bound `5/2` are for ties to even only. The result on the
  conjecture is for all rules for ties.
* These are worst cases over both operands. They say nothing about typical errors.
* The proofs are on paper. Only the part named above is also checked in Lean. The programs check
  finitely many precisions.
* The search for earlier work used web search. The 2023 paper was read in its conference
  version, not in the journal version. An unnoticed earlier proof is possible;
  please open an issue if you know one.

## How this was made

The proofs, the programs and the text were produced with heavy use of AI systems.
Independent AI reviews re-derived the proofs and recomputed the values with their own
programs, and parts of the present argument come from one of those reviews. Another AI review compared the earlier Lean
statements with the paper, rebuilt that proof and tested stronger statements. An independent AI reader compared the added Lean statements with the text. **No
human expert and no journal has reviewed this work.**

## Licence

Code: MIT ([`LICENSE`](LICENSE)). Paper and text: CC BY 4.0
([`LICENSE-TEXT.md`](LICENSE-TEXT.md)).
