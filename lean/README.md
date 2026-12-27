# Exact products of rounded factors in Lean

Use `sh check.sh` at the package root with Lean 4.19.0 on PATH or the
absolute path in LEAN. Only Lean's bundled library is needed.

## The two extrema

[Rule.lean](Rule.lean) proves `Cross.exactMaxima` for every p ≥ 7.
Divide the integer `value` by 2A³ to obtain ulps, where A = 2^p.
`Wins` minimizes the product of the lower endpoints times A². For
real factors these endpoints are h−1 and k−1. For sums add 1/A to each
endpoint whose high word is 2 modulo 4. Thus `cost` is precisely
A²(B−A+1+W) or A²(B−A+1+V) in the paper's notation.
Both columns use the same eligibility and final even x on each diagonal.
They are minimized independently. Existence and optimality are proved.
No input certificate is required for the general theorem.

* [Cross](Cross.lean) gives the common witness for all tie rules.
  [Mesh](Mesh.lean) contains integer grid lemmas. [SumGap](SumGap.lean) excludes sums strictly between the
  forbidden tie and the first possible sum, even with cancellation.
* [Corners](Corners.lean) gives an initial minimum and proves it crosses.
  [Rounding](Rounding.lean), [Output](Output.lean), [Split](Split.lean)
  and [Upper](Upper.lean) prove the bound with all three applications
  of Binary.rn, including exact powers of two and ties. [Attain](Attain.lean)
  gives the four words and a sequence approaching either kind of endpoint.
* [Diagonal](Diagonal.lean) reduces the minimum to the last eligible x
  for 1 ≤ q ≤ A/8. [Gap](Gap.lean) proves the gap inequality by squaring
  and the restriction to q ≤ 64 when p ≥ 22. The statements in Rule
  use a greatest integer specification, independent of any square root code.
* [Values](Values.lean) and [Formats](Formats.lean) check each supplied
  x against its two defining inequalities, reject x+2, prove maximality,
  and compare the scores. They verify both columns for p = 7, 8, 11, 24,
  53. In particular the best high words for the sum problem at p = 24
  are 16783010 and 33542850. Both use the offset 1/A. At p = 53 the
  words 9007199419123468 and 18014398180717040 both allow exact ties.

## Units and real factors

As in Section 2, factors are positive and normalized independently to
[A,2A). Either order is allowed. Arbitrarily fine grids are permitted.
At level j, T = 2^(p+j). A factor m counts ticks of 1/T and the product
counts ticks of 1/T². The denominator for the ulp error is 2AT² ticks
below B and 4AT² at or above B. This explains the factor 2 in the
second branch of Bound. SumOf allows any two signed Word values on this
grid. A common sufficiently fine grid exists for any finite set of dyadics.

[RealFactors](RealFactors.lean) uses binary expansions represented by
successive ceilings, starting at any sufficiently fine level. Each upper
endpoint m/T represents the interval ((m−1)/T,m/T]. A step either keeps
the upper endpoint or lowers it by half a tick. The canonical condition
excludes convergence to an excluded lower endpoint. Eventually the
rounding stabilizes, even if the real input is exactly a tie. Large checks
the exact product binade with equality on the upper side.
[RealBounds](RealBounds.lean) proves the upper inequalities for the whole
tail of these enclosing upper endpoints. For every rational strictly
below the proposed supremum, Above constructs exact dyadic streams that
beat it uniformly by at least half a numerator unit over that rational's
denominator. This formulation uses no external real-number library.

Author dIHlHIb. Heavy AI assistance. No human expert or journal review.
