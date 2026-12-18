/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.BlockPolarization
public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.Polarization

/-!
# Polarization on the replicated quiver

## Main declarations

* `ReplicatedVertex`: the same vertices, with the specified number of copies of every arrow.
* `copyExpansion_mem_semiInvariants`: summing the arrow copies preserves the character.
* `quiverPolarization_mem`, `quiverPolarization_homogeneous`, `fold_quiverPolarization`:
  the normalized multilinear semi-invariant and its diagonal specialization.

This completes worksheet A2, SVdB arXiv:math/9907174v1, proof of Theorem 2.3.
Zero arrow degrees and parallel arrows are retained. The copy tags below identify actual
arrows bijectively with their original arrow and copy number.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial

universe u v w

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]

/-- A fresh vertex type allows the original and replicated quiver instances to coexist. -/
structure ReplicatedVertex (δ : ArrowIndex Q → ℕ) where
  val : Q

/-- Replication leaves the vertices unchanged. -/
def replicatedVertexEquiv (δ : ArrowIndex Q → ℕ) : Q ≃ ReplicatedVertex δ where
  toFun i := ⟨i⟩
  invFun i := i.val
  left_inv _ := rfl
  right_inv _ := rfl

instance replicatedQuiver (δ : ArrowIndex Q → ℕ) : Quiver (ReplicatedVertex δ) :=
  ⟨fun i j ↦ Σ e : i.val ⟶ j.val, Fin (δ ⟨i.val, j.val, e⟩)⟩

instance replicatedVertexFintype [Fintype Q] (δ : ArrowIndex Q → ℕ) :
    Fintype (ReplicatedVertex δ) := Fintype.ofEquiv Q (replicatedVertexEquiv δ)

instance replicatedArrowFintype [∀ i j : Q, Fintype (i ⟶ j)] (δ : ArrowIndex Q → ℕ)
    (i j : ReplicatedVertex δ) : Fintype (i ⟶ j) := by
  change Fintype (Σ e : i.val ⟶ j.val, Fin (δ ⟨i.val, j.val, e⟩))
  infer_instance

/-- The arrow-copy labels are the actual arrows of the replicated quiver. -/
def replicatedArrowEquiv (δ : ArrowIndex Q → ℕ) :
    ArrowIndex (ReplicatedVertex δ) ≃ Σ e : ArrowIndex Q, Fin (δ e) where
  toFun x := ⟨⟨x.1.val, x.2.1.val, x.2.2.1⟩, x.2.2.2⟩
  invFun x := ⟨⟨x.1.1⟩, ⟨x.1.2.1⟩, x.1.2.2, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Dimension vectors are unchanged at vertices. -/
def replicatedDimension (δ : ArrowIndex Q → ℕ) (a : Q → ℕ) : ReplicatedVertex δ → ℕ :=
  fun i ↦ a i.val

variable {a : Q → ℕ} (δ : ArrowIndex Q → ℕ)

/-- Insert the copy number into an arrow-entry coordinate. -/
def liftReplicatedVar (x : RepVar a) (j : Fin (δ x.1)) : RepVar (replicatedDimension δ a) :=
  ⟨⟨⟨x.1.1⟩, ⟨x.1.2.1⟩, x.1.2.2, j⟩, x.2.1, x.2.2⟩

/-- Forget the copy number, keeping the arrow and its two matrix indices. -/
def foldReplicatedVar (x : RepVar (replicatedDimension δ a)) : RepVar a :=
  ⟨⟨x.1.1.val, x.1.2.1.val, x.1.2.2.1⟩, x.2.1, x.2.2⟩

/-- Tag an entry by its actual replicated arrow. -/
def tagReplicatedVar (x : RepVar (replicatedDimension δ a)) :
    Σ e : ArrowIndex Q, Fin (δ e) := replicatedArrowEquiv δ x.1

@[simp] theorem foldReplicatedVar_lift (x : RepVar a) (j : Fin (δ x.1)) :
    foldReplicatedVar δ (liftReplicatedVar δ x j) = x := rfl

@[simp] theorem tagReplicatedVar_lift (x : RepVar a) (j : Fin (δ x.1)) :
    tagReplicatedVar δ (liftReplicatedVar δ x j) = ⟨x.1, j⟩ := rfl

/-- Add all copies of an arrow to recover an original representation. -/
def sumReplicatedRepresentation (A : CoordRep k (ReplicatedVertex δ)
    (replicatedDimension δ a)) : CoordRep k Q a :=
  fun i j e ↦ ∑ c : Fin (δ ⟨i, j, e⟩), A ⟨i⟩ ⟨j⟩ ⟨e, c⟩

/-- A gauge on the replicated quiver is the same family of vertex gauges. -/
def unreplicateGauge (g : GaugeGroup k (ReplicatedVertex δ)
    (fun i ↦ Fin (replicatedDimension δ a i) → k)) :
    GaugeGroup k Q (fun i ↦ Fin (a i) → k) := fun i ↦ g ⟨i⟩

/-- Summing copies commutes with inverse change of vertex bases. -/
theorem sumReplicatedRepresentation_gauge (g : GaugeGroup k (ReplicatedVertex δ)
    (fun i ↦ Fin (replicatedDimension δ a i) → k))
    (A : CoordRep k (ReplicatedVertex δ) (replicatedDimension δ a)) :
    sumReplicatedRepresentation δ (g⁻¹ • A) =
      (unreplicateGauge δ g)⁻¹ • sumReplicatedRepresentation δ A := by
  refine RepSpace.ext fun i j e ↦ LinearMap.ext fun x ↦ ?_
  let F : Fin (δ ⟨i, j, e⟩) → ((Fin (a i) → k) →ₗ[k] (Fin (a j) → k)) :=
    fun c ↦ A ⟨i⟩ ⟨j⟩ ⟨e, c⟩
  let L : (Fin (a j) → k) →ₗ[k] (Fin (a j) → k) := ((g ⟨j⟩)⁻¹).toLinearMap
  let R : (Fin (a i) → k) →ₗ[k] (Fin (a i) → k) := ((g ⟨i⟩)⁻¹).symm.toLinearMap
  change (∑ c, L.comp ((F c).comp R)) x = L ((∑ c, F c) (R x))
  calc
    _ = ∑ c, L (F c (R x)) := LinearMap.sum_apply Finset.univ _ x
    _ = L (∑ c, F c (R x)) := (map_sum L _ Finset.univ).symm
    _ = _ := congrArg L (LinearMap.sum_apply Finset.univ F (R x)).symm

section Finite

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- The determinant character is unchanged by relabeling the vertices. -/
theorem weightCharacter_unreplicateGauge (θ : Q → ℤ)
    (g : GaugeGroup k (ReplicatedVertex δ)
      (fun i ↦ Fin (replicatedDimension δ a i) → k)) :
    weightCharacter θ (unreplicateGauge δ g) = weightCharacter (fun i ↦ θ i.val) g := by
  unfold weightCharacter
  exact Fintype.prod_equiv (replicatedVertexEquiv δ) _ _ (fun i ↦ rfl)

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Evaluation of the arrow-sum substitution is evaluation at the sum representation. -/
theorem eval_copyExpansion (p : MvPolynomial (RepVar a) k)
    (A : CoordRep k (ReplicatedVertex δ) (replicatedDimension δ a)) :
    eval (arrowCoords _ _ k A)
        (copyExpansion δ (fun x : RepVar a ↦ x.1) (liftReplicatedVar δ) p) =
      eval (arrowCoords a a k (sumReplicatedRepresentation δ A)) p := by
  classical
  change MvPolynomial.aeval (arrowCoords _ _ k A) (MvPolynomial.aeval _ p) =
    MvPolynomial.aeval (arrowCoords a a k (sumReplicatedRepresentation δ A)) p
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun f : RepVar a → k ↦ MvPolynomial.aeval f p)
  funext x
  simp only [map_sum, aeval_X]
  calc
    _ = (∑ c : Fin (δ x.1),
        A ⟨x.1.1⟩ ⟨x.1.2.1⟩ ⟨x.1.2.2, c⟩ (Pi.single x.2.2 (1 : k))) x.2.1 :=
      (Finset.sum_apply x.2.1 Finset.univ _).symm
    _ = _ := (congrArg (fun z : Fin (a x.1.2.1) → k ↦ z x.2.1)
      (LinearMap.sum_apply Finset.univ
        (fun c : Fin (δ x.1) ↦ A ⟨x.1.1⟩ ⟨x.1.2.1⟩ ⟨x.1.2.2, c⟩)
        (Pi.single x.2.2 (1 : k)))).symm

/-- Replication and summation preserve every semi-invariant character. -/
theorem copyExpansion_mem_semiInvariants [Infinite k] {θ : Q → ℤ}
    {p : MvPolynomial (RepVar a) k} (hp : p ∈ semiInvariants k a θ) :
    copyExpansion δ (fun x : RepVar a ↦ x.1) (liftReplicatedVar δ) p ∈
      semiInvariants k (replicatedDimension δ a) (fun i ↦ θ i.val) := by
  intro g
  refine MvPolynomial.funext fun y ↦ ?_
  let A : CoordRep k (ReplicatedVertex δ) (replicatedDimension δ a) :=
    (arrowCoords _ _ k).symm y
  have hy : arrowCoords _ _ k A = y := LinearEquiv.apply_symm_apply _ y
  rw [← hy, eval_polynomialGaugePullback, inverseGaugeCoords_apply,
    eval_copyExpansion, MvPolynomial.smul_eval, eval_copyExpansion,
    sumReplicatedRepresentation_gauge]
  have he := congrArg (eval (arrowCoords a a k (sumReplicatedRepresentation δ A)))
    (hp (unreplicateGauge δ g))
  rw [eval_polynomialGaugePullback, inverseGaugeCoords_apply, MvPolynomial.smul_eval,
    weightCharacter_unreplicateGauge] at he
  exact he

end Finite

section TaggedProjection

variable {S J : Type*} [Quiver S] {d : S → ℕ}

/-- An arbitrary labeling of arrows still assigns the same label to all entries of one arrow. -/
def taggedArrowWeight (tag : ArrowIndex S → J) (x : RepVar d) : J →₀ ℕ :=
  Finsupp.single (tag x.1) 1

/-- Vertex gauges preserve every grading obtained by labeling arrows. -/
theorem matrixGaugePullback_X_tagged (tag : ArrowIndex S → J)
    (U : ∀ i, Matrix.GeneralLinearGroup (Fin (d i)) k) (x : RepVar d) :
    (matrixGaugePullback U (X x)).IsWeightedHomogeneous (taggedArrowWeight tag)
      (taggedArrowWeight tag x) := by
  classical
  simp only [matrixGaugePullback, aeval_X, Matrix.mul_apply, Matrix.map_apply,
    representationMatrix]
  apply IsWeightedHomogeneous.sum
  intro t _
  have hsum : (∑ s, C (((U x.1.2.1)⁻¹).val x.2.1 s) *
      X (⟨x.1, s, t⟩ : RepVar d)).IsWeightedHomogeneous
        (taggedArrowWeight tag) (taggedArrowWeight tag x) := by
    exact IsWeightedHomogeneous.sum _ _ _ fun s _ ↦
      (isWeightedHomogeneous_X k (taggedArrowWeight tag) ⟨x.1, s, t⟩).C_mul _
  simpa only [add_zero] using hsum.mul
    (isWeightedHomogeneous_C (taggedArrowWeight tag) ((U x.1.1).val t x.2.2))

variable [Fintype S] [∀ i j : S, Fintype (i ⟶ j)]

/-- Projecting to a degree in labeled arrows preserves semi-invariants. -/
theorem taggedArrowComponent_mem [Infinite k] (tag : ArrowIndex S → J) (n : J →₀ ℕ)
    {θ : S → ℤ} {p : MvPolynomial (RepVar d) k} (hp : p ∈ semiInvariants k d θ) :
    weightedHomogeneousComponent (taggedArrowWeight tag) n p ∈ semiInvariants k d θ := by
  intro g
  have hc : weightedHomogeneousComponent (taggedArrowWeight tag) n
      (polynomialGaugePullback d g p) = polynomialGaugePullback d g
        (weightedHomogeneousComponent (taggedArrowWeight tag) n p) := by
    let U := matricesOfLinearGauge g
    have hU : linearGaugeOfMatrices U = g := linearGaugeOfMatrices_matricesOfLinearGauge g
    rw [← hU, ← matrixGaugePullback_eq_polynomialGaugePullback,
      ← matrixGaugePullback_eq_polynomialGaugePullback]
    change weightedHomogeneousComponent _ _ (MvPolynomial.aeval _ p) =
      MvPolynomial.aeval _ (weightedHomogeneousComponent _ _ p)
    apply weightedHomogeneousComponent_aeval
    intro x
    simpa only [matrixGaugePullback, aeval_X] using matrixGaugePullback_X_tagged tag U x
  rw [← hc, hp g, map_smul]

end TaggedProjection

section Normalized

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] [CharZero k]

/-- The multilinear semi-invariant on the actual replicated quiver. -/
def quiverPolarization (p : MvPolynomial (RepVar a) k) :
    MvPolynomial (RepVar (replicatedDimension δ a)) k :=
  normalizedBlockPolarization δ (fun x : RepVar a ↦ x.1) (tagReplicatedVar δ)
    (liftReplicatedVar δ) p

/-- Polarization preserves the determinant character at every vertex. -/
theorem quiverPolarization_mem {θ : Q → ℤ} {p : MvPolynomial (RepVar a) k}
    (hp : p ∈ semiInvariants k a θ) :
    quiverPolarization δ p ∈ semiInvariants k (replicatedDimension δ a) (fun i ↦ θ i.val) := by
  unfold quiverPolarization normalizedBlockPolarization blockPolarization
  exact Submodule.smul_mem _ _ <| taggedArrowComponent_mem (replicatedArrowEquiv δ) (copyDegree δ)
    (copyExpansion_mem_semiInvariants δ hp)

omit [CharZero k] in
/-- Every actual replicated arrow has degree one in the polarized polynomial. -/
theorem quiverPolarization_homogeneous (p : MvPolynomial (RepVar a) k) :
    (quiverPolarization δ p).IsWeightedHomogeneous
      (taggedArrowWeight (replicatedArrowEquiv δ)) (copyDegree δ) :=
  normalizedBlockPolarization_homogeneous δ _ _ _ p

/-- Diagonal specialization recovers the original arrow multidegree component. -/
theorem fold_quiverPolarization (p : MvPolynomial (RepVar a) k) :
    rename (foldReplicatedVar δ) (quiverPolarization δ p) = arrowComponent (blockDegree δ) p :=
  fold_normalizedBlockPolarization δ (fun x : RepVar a ↦ x.1) (tagReplicatedVar δ)
    (liftReplicatedVar δ) (foldReplicatedVar δ) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) p

/-- Diagonal specializations of multilinear semi-invariants on replicated quivers. -/
def multilinearDiagonalGenerators (θ : Q → ℤ) : Set (MvPolynomial (RepVar a) k) :=
  {f | ∃ (δ : ArrowIndex Q → ℕ)
      (q : MvPolynomial (RepVar (replicatedDimension δ a)) k),
    q ∈ semiInvariants k (replicatedDimension δ a) (fun i ↦ θ i.val) ∧
    q.IsWeightedHomogeneous (taggedArrowWeight (replicatedArrowEquiv δ)) (copyDegree δ) ∧
    rename (foldReplicatedVar δ) q = f}

/-- Every semi-invariant is a finite linear combination of diagonal specializations of
multilinear semi-invariants. This is the complete polarization reduction, without FFT. -/
theorem semiInvariants_le_span_multilinearDiagonals (θ : Q → ℤ) :
    semiInvariants k a θ ≤ Submodule.span k (multilinearDiagonalGenerators (a := a) θ) := by
  intro p hp
  have hc (d : ArrowIndex Q →₀ ℕ) : arrowComponent d p ∈
      Submodule.span k (multilinearDiagonalGenerators (a := a) θ) := by
    let δ' : ArrowIndex Q → ℕ := fun i ↦ d i
    have hd : blockDegree δ' = d := by ext i; rfl
    have he := fold_quiverPolarization δ' p
    rw [hd] at he
    exact Submodule.subset_span ⟨δ', quiverPolarization δ' p,
      quiverPolarization_mem δ' hp, quiverPolarization_homogeneous δ' p, he⟩
  rw [← sum_weightedHomogeneousComponent arrowWeight p,
    finsum_eq_sum _ (weightedHomogeneousComponent_finsupp p)]
  exact Submodule.sum_mem _ (fun d _ ↦ hc d)

end Normalized

end Quiver.RepSpace.Spanning
