# Formalizations

These links point to the source repositories for the papers. We retain
the original links so readers can reproduce the versions cited in print.

| Subject | Source and entry point |
| --- | --- |
| Vertical-strip LLT polynomials | [VerticalStripLLT](https://github.com/PerAlexandersson/VerticalStripLLT/tree/ceeeed22251c97c06824c6f52519fbab0a46f246) includes the paper, the diagram and word proofs, and the [cyclic Hessenberg formulas](https://github.com/PerAlexandersson/VerticalStripLLT/blob/ceeeed22251c97c06824c6f52519fbab0a46f246/VerticalStripLLT/CyclicHessenberg.lean). |
| Partition division and elementary positivity | [PartitionDivisionLean](https://github.com/PerAlexandersson/PartitionDivisionLean) |
| Lorentzianity for doubly flagged skew Schur polynomials | [FlaggedSkewSchurLorentzian](https://github.com/PerAlexandersson/FlaggedSkewSchurLorentzian) contains the tableau proof. Its [shared modules](../AFPublic/Shared/) are maintained here for Lean 4.36. |
| Direct last-letter approach to flagged Schur polynomials | [DirectFlaggedSchur](https://github.com/PerAlexandersson/DirectFlaggedSchur) is a separate development. |

## Other libraries

[LeanLGV](https://github.com/PerAlexandersson/LeanLGV) provides the
Lindström–Gessel–Viennot method. [RealRooted](https://github.com/PerAlexandersson/RealRooted)
provides the polynomial theory used by the Lorentzian modules.
AFPublic depends on both through Lake.
