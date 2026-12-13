# Formalizations

We list one proof for each result. The links open the corresponding Lean
files in the original repositories.

| Subject | Source and entry point |
| --- | --- |
| Lorentzianity of factorial-normalized doubly flagged skew Schur polynomials | [Direct induction on the largest letter][direct] · [Proof outline][outline] |
| Ordinary and circular vertical-strip LLT polynomials | [Diagram proof of the flip-class expansions and elementary positivity][diagrams] |
| Cyclic Hessenberg LLT polynomials | [Expansion and matching formula][cyclic] |
| Partition division and elementary positivity | [Symmetric-function proof][division] |

[direct]: https://github.com/PerAlexandersson/DirectFlaggedSchur/blob/607ffb75baad7781cf1c941e3095326b8f296faa/DirectFlaggedSchur.lean#L68-L71
[outline]: https://github.com/PerAlexandersson/DirectFlaggedSchur/blob/607ffb75baad7781cf1c941e3095326b8f296faa/PROOF.md
[diagrams]: https://github.com/PerAlexandersson/VerticalStripLLT/blob/ceeeed22251c97c06824c6f52519fbab0a46f246/VerticalStripLLT/Components/DiagramProof.lean
[cyclic]: https://github.com/PerAlexandersson/VerticalStripLLT/blob/ceeeed22251c97c06824c6f52519fbab0a46f246/VerticalStripLLT/CyclicHessenberg.lean
[division]: https://github.com/PerAlexandersson/PartitionDivisionLean/blob/981fce7d0d86fbf1b27fdddd3d14ed2053b2554f/PartitionDivision/Division/SymmetricFunction.lean#L381

## Other libraries

[LeanLGV](https://github.com/PerAlexandersson/LeanLGV) provides the
Lindström–Gessel–Viennot method. [RealRooted](https://github.com/PerAlexandersson/RealRooted)
provides the polynomial theory used by the Lorentzian modules.
AFPublic depends on both through Lake.
