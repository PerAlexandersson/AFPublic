# Public Lean repositories for algebraic combinatorics

We checked the sources linked below on 14 December 2026. The links point to
specific revisions. We have read the relevant declarations without rebuilding
the external libraries or adding dependencies to AFPublic.

## Tableaux, keys and insertion

| Repository | Where to start |
| --- | --- |
| [TauCetiProject/TauCeti][tau] | [Gelfand–Tsetlin patterns and semistandard tableaux][gt] (`gtPatternEquivSSYT`), [RSK for two-line arrays][knuth], [normal crystals][crystal] and [the longest Demazure character][ls]. |
| [google-deepmind/formal-papers][paperlib] | PaperLib has [reverse set-valued tableaux and left keys][reverse], [Lascoux polynomials][lascoux], [Schensted column insertion][schensted] and [Edelman–Greene insertion for reduced words][eg]. |
| [google-deepmind/formal-papers-2022][pan] | Pan and Yu's bijection between K-Kohnert diagrams and reverse set-valued tableaux. |
| [AxiomMath/EnumerativeCombinatorics][ec] | [Injectivity and surjectivity of RSK][rsk] and the [fundamental quasisymmetric expansion of skew Schur functions][skew]. |
| [AxiomMath/HJO][hjo] | [Bounds on the content of a semistandard tableau][content] (`sum_content_le_partialSum`). |
| [rhodges-math/rs-counterexample][rs] | [Joseph–Polo tableau characters][joseph] and [Lascoux polynomials by operator recursion][operator]. The latter file proves `betaZero_lascoux`, the specialization to keys. |
| [npflueger/demazure][asp] | [Experimental code][factor] relating Hecke factorizations of 321-avoiding ASP permutations to set-valued tableaux on inversion sets. |

### Which results help with Hecke insertion?

We found no direct proof of any of the five fields of
[`InsertionFacts`][facts] in the sources we checked. Two distinctions matter
for the [Marberg–Tong argument](README.md#square-root-demazure-characters).

* In ordinary RSK each insertion creates a box. TauCeti's
  [recording weight lemma][weight] tracks the letters placed in those boxes.
  Hecke insertion can put a label in an existing box. For `weight_eq` we
  must also show that this label is new to that box, since we record a set.
* PaperLib's [`mem_rsvtOfComp_iff`][bound] characterizes the tableaux in its
  Lascoux sum by the left-key bound. Taking β = 1 gives the formula used in
  [`MarbergTong.lascoux`][ours]. To transfer the result we would need to
  identify the two encodings of tableaux and key bounds.

The closest result for `steps` is PaperLib's [`greedyMatch_union`][union].
Write $M(V,S)$ for the letters of $S$ selected by matching each request
$v$ in $V$, in increasing order, to the least unused $s$ with $s \ge v$.
For $q \notin V$, assume all the requests in $V \cup \lbrace q\rbrace$ can be matched.
The lemma gives

$$
M(V \cup \lbrace q\rbrace,S) = M(V,S) \cup M(\lbrace q\rbrace, S \setminus M(V,S)).
$$

For example, take $S=\lbrace 2,4,6\rbrace$ and $V=\lbrace 2,5\rbrace$. The old match uses
$2$ and $6$. When we add the request $1$, it takes $2$ and displaces the
request $2$ to $4$. The formula finds the new letter $4$ directly by
matching $1$ against the unused letters.

Here is a useful consequence for successive columns. Suppose $V$ is a
proper subset of $W$, all of $W$ can be matched into $S$, and
$q=\min(W\setminus V)$. Then

$$
M(V \cup \lbrace q\rbrace,S) \setminus M(V,S)
= \lbrace \min(M(W,S) \setminus M(V,S))\rbrace.
$$

Indeed, by the same lemma we can match $V$ first and then $W\setminus V$.
The first remaining request is $q$, so it receives the smallest remaining
letter used by the full match. Thus adding the least missing request
adds the least missing output.

[`leftKeyStep_eq_greedyMatch`][step] identifies the match with one
left-key step under the same feasibility condition. To prove [`steps`][facts]
we still have to connect these column operations to Hecke insertion and
verify the [conditions on both keys][box] for each new box.

## Symmetric functions and related libraries

| Repository | Subject |
| --- | --- |
| [ajdobner/SymmetricFun][sym] | Symmetric functions as bounded-degree power series. |
| [rhodges-math/klebers-conjecture][kleber] | Symmetric function bases, Jacobi–Trudi and the Littlewood–Richardson rule. |
| [rhodges-math/schubert-forward-stability][schubert] | Divided differences and products of Schubert polynomials. |
| [NoahW314/KostkaNumbers][kostka] | An inequality for Kostka numbers. |
| [apellis/odd-lean][odd] | Odd symmetric functions and the odd Littlewood–Richardson rule. |
| [PerAlexandersson/LeanLGV][lgv] | The Lindström–Gessel–Viennot lemma for lattice paths. |
| [anthropics/formal-math][anthropic] | A broader collection of independent Lean projects, indexed by theorem and toolchain. |

[facts]: ../AFPublic/Shared/MarbergTong/Insertion.lean#L112-L125
[ours]: ../AFPublic/Shared/MarbergTong/Tableaux.lean#L75-L76
[box]: ../AFPublic/Shared/MarbergTong/Keys.lean#L70-L84
[tau]: https://github.com/TauCetiProject/TauCeti/tree/2dfd83479d9e5179b5e51480c656bbff2aeb36f9
[gt]: https://github.com/TauCetiProject/TauCeti/blob/2dfd83479d9e5179b5e51480c656bbff2aeb36f9/TauCeti/RepresentationTheory/ClassicalGroups/GelfandTsetlin/Tableau.lean#L421
[knuth]: https://github.com/TauCetiProject/TauCeti/blob/2dfd83479d9e5179b5e51480c656bbff2aeb36f9/TauCeti/Combinatorics/Young/KnuthCorrespondence.lean
[weight]: https://github.com/TauCetiProject/TauCeti/blob/2dfd83479d9e5179b5e51480c656bbff2aeb36f9/TauCeti/Combinatorics/Young/KnuthCorrespondence.lean#L141
[crystal]: https://github.com/TauCetiProject/TauCeti/blob/2dfd83479d9e5179b5e51480c656bbff2aeb36f9/TauCeti/RepresentationTheory/Crystal/Basic.lean
[ls]: https://github.com/TauCetiProject/TauCeti/blob/2dfd83479d9e5179b5e51480c656bbff2aeb36f9/TauCeti/RepresentationTheory/LSPath/Crystal/Demazure.lean
[kleber]: https://github.com/rhodges-math/klebers-conjecture/tree/9467edf64dce0015ab964a4be6196ea3844af800
[schubert]: https://github.com/rhodges-math/schubert-forward-stability/tree/9e2441774a482ce6f8eb449ba5a16153029ee6ed
[rs]: https://github.com/rhodges-math/rs-counterexample/tree/8fb1989aa7342e9e1db97f25dd8f5eda9c6353c6
[joseph]: https://github.com/rhodges-math/rs-counterexample/blob/8fb1989aa7342e9e1db97f25dd8f5eda9c6353c6/RSCounterexample/Demazure/JosephPolo/TableauKeys.lean#L61
[operator]: https://github.com/rhodges-math/rs-counterexample/blob/8fb1989aa7342e9e1db97f25dd8f5eda9c6353c6/RSCounterexample/Paper/Lascoux/Polynomials.lean#L26-L67
[sym]: https://github.com/ajdobner/SymmetricFun/tree/08629227375f220f3966645ccd8b05909f7ca4c0
[kostka]: https://github.com/NoahW314/KostkaNumbers/tree/135e49269833f4a760717b30777046d9629240df
[odd]: https://github.com/apellis/odd-lean/tree/c6b4d7551f61fc7f6bf677253fce469e9f210949
[lgv]: https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1
[ec]: https://github.com/AxiomMath/EnumerativeCombinatorics/tree/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa
[rsk]: https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/RSK/Bijection.lean
[skew]: https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PPartition/SkewSchurFundamental.lean
[hjo]: https://github.com/AxiomMath/HJO/tree/6a58dfa6ab98bd35d841cb2cf8fd9081f62fad03
[content]: https://github.com/AxiomMath/HJO/blob/6a58dfa6ab98bd35d841cb2cf8fd9081f62fad03/HJO/Classical/SsytContent.lean#L86-L88
[anthropic]: https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b
[paperlib]: https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819
[reverse]: https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/KeyPolynomial/ReverseTableau.lean
[lascoux]: https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/KeyPolynomial/Lascoux.lean#L654-L660
[bound]: https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/KeyPolynomial/Lascoux.lean#L519-L520
[schensted]: https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/Young/ColumnInsertion.lean#L693
[eg]: https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/Young/EdelmanGreene/Insertion.lean#L642
[union]: https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/KeyPolynomial/GreedyMatching.lean#L319-L320
[step]: https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/KeyPolynomial/ReverseTableau.lean#L891-L893
[pan]: https://github.com/google-deepmind/formal-papers-2022/tree/a21e82040a1aeee5094971a08c6eac4fb58fe3d4/arxiv/2206.08993
[asp]: https://github.com/npflueger/demazure/tree/21522a502e3c07c09d5efd62c8dff19f95039662
[factor]: https://github.com/npflueger/demazure/blob/21522a502e3c07c09d5efd62c8dff19f95039662/Demazure/Tableaux.lean
