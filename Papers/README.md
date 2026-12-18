# Formalizations

We list one proof for each result. The links open the corresponding Lean files.

| Subject | Source and entry point |
| --- | --- |
| Stretched Littlewood–Richardson polynomials | [Finiteness at fixed value at one][lr] · [Proof guide](StretchedLRFiniteness/README.md) · [PDF](StretchedLRFiniteness/LRFiniteness.pdf) |
| Lorentzianity of factorial-normalized doubly flagged skew Schur polynomials | [Direct induction on the largest letter][direct] · [Proof outline][outline] |
| Ordinary and circular vertical-strip LLT polynomials | [Diagram proof of the flip-class expansions and elementary positivity][diagrams] |
| Cyclic Hessenberg LLT polynomials | [Expansion and matching formula][cyclic] |
| Square root Demazure characters | [Lascoux expansion][expansion], conditional on [insertion results][insertion] |
| Partition division and elementary positivity | [Symmetric-function proof][division] |

[lr]: ../AFPublic/StretchedLRFiniteness/EhrhartPolynomials.lean
[direct]: https://github.com/PerAlexandersson/DirectFlaggedSchur/blob/607ffb75baad7781cf1c941e3095326b8f296faa/DirectFlaggedSchur.lean#L68-L71
[outline]: https://github.com/PerAlexandersson/DirectFlaggedSchur/blob/607ffb75baad7781cf1c941e3095326b8f296faa/PROOF.md
[diagrams]: https://github.com/PerAlexandersson/VerticalStripLLT/blob/ceeeed22251c97c06824c6f52519fbab0a46f246/VerticalStripLLT/Components/DiagramProof.lean
[cyclic]: https://github.com/PerAlexandersson/VerticalStripLLT/blob/ceeeed22251c97c06824c6f52519fbab0a46f246/VerticalStripLLT/CyclicHessenberg.lean
[division]: https://github.com/PerAlexandersson/PartitionDivisionLean/blob/981fce7d0d86fbf1b27fdddd3d14ed2053b2554f/PartitionDivision/Division/SymmetricFunction.lean#L381

[expansion]: ../AFPublic/Shared/MarbergTong/Character.lean
[insertion]: ../AFPublic/Shared/MarbergTong/Insertion.lean

## Square root Demazure characters

We prove a reduction of [Marberg–Tong, Conjecture 4.12](https://arxiv.org/pdf/2501.16640#page=34)
to five insertion properties. We use the reverse tableau formula of
[Shimozono–Yu, Theorem 1.1](https://arxiv.org/pdf/2106.13922#page=4)
to [define Lascoux polynomials](../AFPublic/Shared/MarbergTong/Tableaux.lean)
at β = 1. We number rows from the top and columns from the right, starting at zero.

* [`InsertionFacts`][insertion] lists the hypotheses that remain unproved
  here. We assume validity and weight preservation for recording tableaux,
  [Marberg–Tong, Theorem 3.14](https://arxiv.org/pdf/2501.16640#page=27),
  the [first-column rule](https://arxiv.org/pdf/2106.13922#page=28)
  from Shimozono–Yu, Proposition 2.18 and Lemma 4.8, and their
  [key updates](https://arxiv.org/pdf/2106.13922#page=29) in Lemmas
  4.14, 4.15, 4.18 and 4.19. We use the order reversal of
  [Marberg–Tong, Definition 3.1](https://arxiv.org/pdf/2501.16640#page=20),
  bumping the first strictly smaller entry in a decreasing column.
* [`diagram_iff`](../AFPublic/Shared/MarbergTong/Pipes.lean) proves
  the Bruhat membership test from a history of key updates.
  [`Sorts.unique`](../AFPublic/Shared/MarbergTong/Words.lean) proves
  independence of the reduced word.
* [`MarbergTong.fiber`, `expansion` and `positive`][expansion] give one
  Lascoux polynomial per distinct decreasing insertion tableau, sum over
  these tableaux and check the alphabet and width bounds. The index is
  obtained by deleting zero parts from the right key weight and then
  sorting adjacent parts along a reduced word.

OpenAI Codex suggested the argument and wrote the Lean formalization.

## Other libraries

See our [guide to public Lean repositories](LeanRepositories.md) for related
results on tableaux, insertion and symmetric functions.

[LeanLGV](https://github.com/PerAlexandersson/LeanLGV) provides the
Lindström–Gessel–Viennot method. [RealRooted](https://github.com/PerAlexandersson/RealRooted)
provides the polynomial theory used by the Lorentzian modules.
AFPublic depends on both through Lake.
