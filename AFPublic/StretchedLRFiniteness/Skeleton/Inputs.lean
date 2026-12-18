/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
public import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-!
# The explicit inputs to conditional Stage-II finiteness

These are named propositions, not theorems, instances, or assumptions. Each proposition cites
its companion label. The actual character spaces, generic Hom dimensions, determinants,
and geometric factor labels occur in the statements. Fine models and their geometric
properties are not replaced by purported formalizations of schemes.
The numerical reciprocal input and its induction are in `ReciprocalReduction`.
The qualitative P3 input `DegreeTransferBounded` uses only bounds on the smaller degree.
-/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace LittlewoodRichardson

/-- P1: the three-arm LR dictionary, including both reciprocal rays.
Companion `sec:prelim` and the first part of `reciprocal-theorem-1`. -/
def ThreeArmDictionary : Prop :=
  ∀ T : LRTriple, 0 < lrStretch T.lam T.mu T.nu 1 →
    ∃ p : ThreeArmPair, IsPositivePair p.source p.target ∧ LRRealization p.toPair T ∧
      ∀ M N : ℕ, 1 ≤ M → 1 ≤ N → T.biStretch M N =
        circ ℂ (M • p.source) (N • p.target)

/-- A simultaneous reciprocal factorization, with the bounds and degree identifications
needed for the least-failure argument. Companion `reciprocal-theorem-1` and
`reciprocal-consequences-for-the-general-conjecture`. -/
structure ReciprocalFactorizationData (T : LRTriple) (k : ℕ) where
  binomialCount : ℕ
  pairCount : ℕ
  a : Fin binomialCount → ℕ
  b : Fin binomialCount → ℕ
  a_pos : ∀ i, 0 < a i
  b_pos : ∀ i, 0 < b i
  a_le : ∀ i, a i ≤ k - 1
  b_le : ∀ i, b i ≤ k - 1
  binomialCount_le : binomialCount ≤ k - 1
  terminal : Fin pairCount → ThreeArmPair
  stable : ∀ i, (terminal i).toPair.IsStableNegative
  coefficient_ge_three : ∀ i, 3 ≤ (terminal i).toPair.coeff
  coefficient_dvd : ∀ i, (terminal i).toPair.coeff ∣ k
  pairCount_le : pairCount ≤ Nat.log 3 k
  realization : ∀ i, ∃ U : LRTriple, LRRealization (terminal i).toPair U ∧
    lrDim U.lam U.mu U.nu = (terminal i).toPair.sourceDegree ∧
    lrDim U.lam.transpose U.mu.transpose U.nu.transpose = (terminal i).toPair.targetDegree
  formula : ∀ M N : ℕ, 1 ≤ M → 1 ≤ N → T.biStretch M N =
    (∏ i, Nat.choose (a i * M + b i * N) (a i * M)) *
      ∏ j, circ ℂ (M • (terminal j).source) (N • (terminal j).target)
  source_degree : lrDim T.lam T.mu T.nu =
    (∑ i, a i) + ∑ j, (terminal j).toPair.sourceDegree
  target_degree : lrDim T.lam.transpose T.mu.transpose T.nu.transpose =
    (∑ i, b i) + ∑ j, (terminal j).toPair.targetDegree

/-- P2: existence of simultaneous reciprocal factorization.
Companion `reciprocal-theorem-1`; DW Propositions 3.16--3.18 and Theorem 3.20,
and Sherman's multiplicity-two theorem are among its external inputs. -/
def ReciprocalFactorization : Prop :=
  ∀ T : LRTriple, 0 < lrStretch T.lam T.mu T.nu 1 →
    Nonempty (ReciprocalFactorizationData T (lrStretch T.lam T.mu T.nu 1))

/-- P3: bounded reciprocal degree bounds source degree on stable negative three-arm pairs.
Companion `moduli-theorem-4`. The constant need not be monotone. -/
def DegreeTransfer : Prop :=
  ∃ C : ℕ → ℕ, ∀ p : ThreeArmPair, p.toPair.IsStableNegative →
    p.toPair.sourceDegree ≤ C p.toPair.targetDegree * (p.toPair.coeff - 1) ^ 2

/-- Qualitative P3 on the terminal stable negative three-arm pairs used by P2. -/
def DegreeTransferBounded : Prop :=
  ∀ k T : ℕ, ∃ E : ℕ, ∀ p : ThreeArmPair,
    p.toPair.IsStableNegative → p.toPair.coeff = k →
    min p.toPair.sourceDegree p.toPair.targetDegree ≤ T → p.toPair.sourceDegree ≤ E

/-- P4: both degrees can be preserved or increased by sincere primitive reduction,
once smaller coefficients are bounded and both degrees exceed a threshold.
Companion `models-proposition-1`, `moduli-proposition-6`, `moduli-lemma-7`,
`reduction-theorem-2`, and items 4--7 of the reduced-pair construction.
The output quiver may change; all positive subpairs retain both LR realizations. -/
def ReducedPairExists : Prop :=
  ∀ k D : ℕ, 1 ≤ k → SmallerLRBound k D → ∃ R : ℕ,
    ∀ p : ThreeArmPair, p.toPair.IsStableNegative → p.toPair.coeff = k →
      R < p.toPair.sourceDegree → R < p.toPair.targetDegree →
        ∃ q : Pair, q.coeff = k ∧ q.IsReduced ∧ HasLRSubpairRealizations q ∧
          p.toPair.sourceDegree ≤ q.sourceDegree ∧ p.toPair.targetDegree ≤ q.targetDegree

/-- P5: the irreducible branch bounds one degree in terms of the coefficient.
Companion `factors-proposition-3`, `local-theorem-1`, `albanese-theorem-1`,
and `albanese-consequences-for-lr-finiteness`. This is the affine/numeric conclusion,
with the geometric argument left as an explicit input. -/
def IrreducibleBranch : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ A : ℕ, ∀ p : Pair,
    p.coeff = k → p.IsReduced → HasLRSubpairRealizations p → p.DetIrreducible →
      min p.sourceDegree p.targetDegree ≤ A

/-- P6: the geometric generic reduced determinant is squarefree; over the rational
function field it has no source-character factor strictly between zero and a primitive
multiple. Companion `core-lemma-1`. The character is considered on the source support.
The gcd's own character is specified, so subtraction gives the residual character. -/
def CoreLemma1 : Prop :=
  ∀ (Q : FiniteAcyclicQuiver) (α β : Q.Vertex → ℕ), IsPositivePair α β →
    ∀ P : ReducedDeterminant α β,
      Squarefree (atGeometricGenericTarget P.polynomial) ∧
      ∀ (γ χ : Q.Vertex → ℤ) (M : ℕ),
        P.gcd ∈ semiInvariants ℂ α γ → 0 < M → PrimitiveWeight α χ →
        (∀ i, α i ≠ 0 → eulerWeightRight β i - γ i = (M : ℤ) * χ i) →
        ∀ L : ℕ, 0 < L → L < M →
          ¬ ∃ f : MvPolynomial (RepVar α) (TargetFunctionField β),
            f ∣ atGenericTarget P.polynomial ∧
              f ∈ semiInvariants (TargetFunctionField β) α (L • χ)

/-- A proper constant-column Galois-invariant relation on two actual geometric label sets.
Companion `core-lemma-3`, with the equal nonzero row character used by `core-lemma-2`.
Galois invariance is stated using association, so it is independent of representatives. -/
structure TestRelation (p : Pair) where
  decomposition : TestDecomposition p
  row : Fin decomposition.count
  column : Fin decomposition.count
  different_groups : decomposition.group row ≠ decomposition.group column
  extension : 0 < genericExt (decomposition.dimension row) (decomposition.dimension column) ℂ
  rowLabels : GeometricFactorLabels (decomposition.test row).polynomial
  columnLabels : GeometricFactorLabels (decomposition.test column).polynomial
  rowCharacter : p.quiver.Vertex → ℤ
  character_nonzero : ∃ v, decomposition.dimension row v ≠ 0 ∧ rowCharacter v ≠ 0
  character : ∀ i, rowLabels.factor i ∈ semiInvariants (TargetAlgebraicClosure p.target)
    (decomposition.dimension row) rowCharacter
  relation : Fin rowLabels.count → Fin columnLabels.count → Prop
  columnSize : ℕ
  positive : 0 < columnSize
  proper : columnSize < rowLabels.count
  column_count : ∀ j, Nat.card {i // relation i j} = columnSize
  columns_nonempty : 0 < columnLabels.count
  invariant : ∀ (g : TargetAlgebraicClosure p.target ≃ₐ[TargetFunctionField p.target]
      TargetAlgebraicClosure p.target) i i' j j',
    Associated (MvPolynomial.map g.toRingHom (rowLabels.factor i)) (rowLabels.factor i') →
    Associated (MvPolynomial.map g.toRingHom (columnLabels.factor j)) (columnLabels.factor j') →
      (relation i j ↔ relation i' j')

/-- P7: large reduced pairs with reducible determinant supply test decompositions and
proper Galois-invariant relations. Companion `core-lemma-3`, `factors-proposition-1`,
`factors-proposition-5`, `factors-proposition-6`, and `local-extension-blocks-and-residues`.
The threshold permits discarding a bounded initial range as in the companion. -/
def CoreLemma3 : Prop :=
  ∀ k D : ℕ, 1 ≤ k → SmallerLRBound k D → ∃ B : ℕ, ∀ p : Pair,
    p.coeff = k → p.IsReduced → HasLRSubpairRealizations p → ¬ p.DetIrreducible →
      B < p.sourceDegree → B < p.targetDegree → Nonempty (TestRelation p)

/-- Completion input used before Z3 assembles P6, P7 and `core-lemma-2`.
Companion `core-completion-of-the-argument`. This remains a separate hypothesis;
no implication from `CoreLemma1` and `CoreLemma3` is asserted here. -/
def ReducibleBranch : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ B : ℕ, ∀ p : Pair,
    p.coeff = k → p.IsReduced → HasLRSubpairRealizations p →
      B < p.sourceDegree → B < p.targetDegree → p.DetIrreducible

end StretchedLRFiniteness.Skeleton
