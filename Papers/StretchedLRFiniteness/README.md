# Finiteness of stretched Littlewood–Richardson polynomials

[Read the proof (PDF)](LRFiniteness.pdf) · [LaTeX source](LRFiniteness.tex) · [Lean theorems][main]

Fix a nonnegative integer $k$. We prove that only finitely many rational
polynomials $P$ satisfy $P(1)=k$ and

$$
P(N)=c^{N\nu}_{N\lambda,N\mu}\qquad(N=1,2,\ldots)
$$

for some triple of partitions $\lambda,\mu,\nu$. We fix the triple for
each polynomial. Its size and number of rows are unrestricted.

## What Lean checks

~~~lean
import AFPublic.StretchedLRFiniteness.EhrhartPolynomials

open StretchedLRFiniteness

#check finite_lrEhrhartPolynomials
#print axioms finite_lrEhrhartPolynomials
~~~

We [define the stretched coefficient][stretch] by counting
Littlewood–Richardson tableaux of stretched shape and content.
We [identify that count][counts] with the number of lattice points
in the dilated Littlewood–Richardson polytope.

* [`finite_lrStretch`][functions] gives finiteness of the counting
  functions on positive integers for $k>0$.
* [`finite_lrEhrhartPolynomials`][polynomials] gives the assertion above
  for every $k$, including zero. We use the fact that positive integer
  evaluations determine a polynomial. The theorem concerns the set of
  [polynomials satisfying the displayed identity][definition]. It does
  not require a separate polynomiality theorem.
* [`finite_lrPolytopeEhrhartPolynomials`][polytope] gives the same
  result for lattice counts, allowing any number of rows that accommodates
  the three diagrams.

All three theorems use only `propext`, `Classical.choice` and `Quot.sound`.
The [audit](../../scripts/AuditLR.lean) prints their dependencies and checks the
theorems in the LR proof and its AFPublic imports. See the [verification instructions](../../README.md#verification)
for Lean and Mathlib 4.36.0.

## Reading the argument

In Example 1.2 a single integer between $0$ and $N$ determines the tableau.
In general we ask how many independent coordinates we need. For $k>0$,
[bounding the dimension][dimension] in terms of $k$ suffices for finiteness.

Sections 3 and 4 explain why we study two stretching operations. We first
[bound the smaller degree][minimum] in the reduced problem. To recover
the degree we need, we use the structure of the quiver with three arms.
Section 10 gives the [induction][induction].

For the geometric argument, start with the two solutions of $x^2=z$ in
Example 5.1. In Sections 5–8 we [evaluate at moving points][moving] on
marked curves to construct differential forms. Section 9 explains how
trace identities restrict the number of independent forms. We first
[prove finite dimensionality][finite] for each system, then [pass to a
limit of differential fields][uniform] to obtain a uniform bound.
The PDF also gives a Hodge-theoretic argument and an explicit estimate in
rank one. These two supplementary arguments are outside the formalization.

## Related work and provenance

This is the finiteness assertion in [King, Tollu and Toumazet,
Conjecture 3.3](https://doi.org/10.1090/crmp/034/10).
Zachary Slonim gives another proof of finiteness in
[On stretched Littlewood–Richardson polynomials, Theorem 1.1](https://hexagonmath.org/2612.01809v1).
His Theorem 1.2 also classifies the polynomials for $k=3$.

We used AI assistants to develop the argument, formalize it in Lean
and write the exposition. Individual files retain their author and
source credits.

We first published this version in AFPublic on 18 December 2026.
The following milestones come from the private development repository.
They document the earlier development and do not establish an earlier
public posting.

| UTC on 13 December 2026 | Milestone | Original Git commit |
| --- | --- | --- |
| 06:30:16 | General finiteness proof | `dff41705261643e71464cd34b1eb80aca2d6ffc6` |
| 06:37:00 | Lattice-count formulation and audit | `869ad3d3fee245820d50899a3c46b7a9eac04bfd` |
| 06:37:54 | Merge into the development branch | `a6ee47fc08a59b6de6d360f9e1cfe46069853327` |

GitHub records verification of the signed merge at 06:37:55 UTC.
These commits remain in the private repository. We exported the proof
from revision `1277e50929bfdebcbee7f3a7bec64cf4c15c22b9`, which includes
the later compactness argument in Section 9. We adapted the imports to
AFPublic and omitted the earlier conditional proof and the explicit
standard basis estimate.

[main]: ../../AFPublic/StretchedLRFiniteness/EhrhartPolynomials.lean
[definition]: ../../AFPublic/StretchedLRFiniteness/EhrhartPolynomials.lean#L49
[functions]: ../../AFPublic/StretchedLRFiniteness/EhrhartPolynomials.lean#L127
[polynomials]: ../../AFPublic/StretchedLRFiniteness/EhrhartPolynomials.lean#L134
[polytope]: ../../AFPublic/StretchedLRFiniteness/EhrhartPolynomials.lean#L139
[stretch]: ../../AFPublic/Shared/SymmetricFunctions/LittlewoodRichardson/StretchDefs.lean#L30
[counts]: ../../AFPublic/Shared/SymmetricFunctions/LittlewoodRichardson/Stretch.lean#L40
[dimension]: ../../AFPublic/Shared/SymmetricFunctions/LittlewoodRichardson/FinitenessMain.lean#L33
[minimum]: ../../AFPublic/StretchedLRFiniteness/Skeleton/FormRecovery.lean#L99
[induction]: ../../AFPublic/StretchedLRFiniteness/Skeleton/ProfileTerminal.lean#L97
[moving]: ../../AFPublic/StretchedLRFiniteness/Skeleton/CurveInterpolation.lean#L52
[finite]: ../../AFPublic/Shared/RingTheory/TraceModuleDirect.lean#L199
[uniform]: ../../AFPublic/Shared/RingTheory/TraceCompactness.lean#L111
