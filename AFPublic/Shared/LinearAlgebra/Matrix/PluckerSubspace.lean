/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import AFPublic.Shared.LinearAlgebra.Matrix.RankMinors
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # Subspaces from ordered Plücker coordinates -/

public section

namespace Matrix.PluckerSubspace

open scoped BigOperators

variable {a n : ℕ} {R S k : Type*}

/-- Replace one entry of an ordered minor, assigning zero to repeated row indices. -/
noncomputable def replace [Zero R] (p : (Fin a ↪ Fin n) → R)
    (J : Fin a ↪ Fin n) (s : Fin a) (r : Fin n) : R := by
  classical
  exact if h : Function.Injective (Function.update J s r) then
    p ⟨Function.update J s r, h⟩ else 0

/-- The contraction vector associated with an ordered minor and one of its rows. -/
@[expose]
noncomputable def spanVec [Zero R] (p : (Fin a ↪ Fin n) → R)
    (J : Fin a ↪ Fin n) (s : Fin a) : Fin n → R := fun r ↦ replace p J s r

@[simp] theorem replace_self [Zero R] (p : (Fin a ↪ Fin n) → R)
    (J : Fin a ↪ Fin n) (s : Fin a) : replace p J s (J s) = p J := by
  classical
  simp only [replace, Function.update_eq_self, dite_eq_left J.injective]
  rfl

@[simp] theorem replace_other [Zero R] (p : (Fin a ↪ Fin n) → R)
    (J : Fin a ↪ Fin n) {s t : Fin a} (hst : t ≠ s) : replace p J s (J t) = 0 := by
  classical
  have h : ¬Function.Injective (Function.update J s (J t)) := by
    intro hi
    have he : Function.update J s (J t) s = Function.update J s (J t) t := by
      simp [hst]
    exact hst (hi he).symm
  simp [replace, h]

@[simp] theorem spanVec_apply_image [Zero R] (p : (Fin a ↪ Fin n) → R)
    (J : Fin a ↪ Fin n) (s t : Fin a) :
    spanVec p J s (J t) = if t = s then p J else 0 := by
  classical
  by_cases h : t = s <;> simp [spanVec, h]

/-- The span of all contraction vectors. -/
@[expose]
noncomputable def spanSub [Field k] (p : (Fin a ↪ Fin n) → k) :
    Submodule k (Fin n → k) :=
  Submodule.span k {v | ∃ J s, v = spanVec p J s}

/-- The linear equations satisfied by vectors of the candidate subspace. -/
noncomputable def ann [Field k] (p : (Fin a ↪ Fin n) → k) :
    Submodule k (Fin n → k) where
  carrier := {v | ∀ J r, v r * p J = ∑ s, v (J s) * replace p J s r}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw J r
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hv J r, hw J r]
  smul_mem' := by
    intro c v hv J r
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hv J r]

variable [Field k] {p : (Fin a ↪ Fin n) → k}

@[simp] theorem mem_ann (v : Fin n → k) :
    v ∈ ann p ↔ ∀ J r, v r * p J = ∑ s, v (J s) * replace p J s r := Iff.rfl

theorem spanVec_mem_spanSub (p : (Fin a ↪ Fin n) → k) (J : Fin a ↪ Fin n)
    (s : Fin a) : spanVec p J s ∈ spanSub p :=
  Submodule.subset_span ⟨J, s, rfl⟩

/-- Any nonzero coordinate makes restriction to its rows injective on `ann`. -/
theorem ann_restrict_injective (J : Fin a ↪ Fin n) (hJ : p J ≠ 0) :
    Function.Injective (fun v : ann p ↦ fun s ↦ v.val (J s)) := by
  intro v w h
  apply Subtype.ext
  funext r
  apply mul_right_cancel₀ hJ
  rw [v.property J r, w.property J r]
  exact Finset.sum_congr rfl fun s _ ↦ congrArg (· * replace p J s r) (congrFun h s)

/-- Nonzero coordinates impose at least `n - a` independent linear conditions. -/
theorem finrank_ann_le (hp : p ≠ 0) : Module.finrank k (ann p) ≤ a := by
  obtain ⟨J, hJ⟩ := Function.ne_iff.mp hp
  simpa using LinearMap.finrank_le_finrank_of_injective
    (f := LinearMap.pi fun s ↦ (LinearMap.proj (J s)).comp (ann p).subtype)
    (ann_restrict_injective J hJ)

/-- The contractions of a nonzero coordinate are independent. -/
theorem linearIndependent_spanVec (J : Fin a ↪ Fin n) (hJ : p J ≠ 0) :
    LinearIndependent k (spanVec p J) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc s
  have hs := congrFun hc (J s)
  simpa [spanVec_apply_image, Finset.sum_apply, Pi.smul_apply, mul_eq_zero, hJ]
    using hs

/-- The contraction span has at least the prescribed dimension. -/
theorem le_finrank_spanSub (hp : p ≠ 0) : a ≤ Module.finrank k (spanSub p) := by
  obtain ⟨J, hJ⟩ := Function.ne_iff.mp hp
  have hdim := Submodule.finrank_mono (Submodule.span_le.mpr
    (Set.range_subset_iff.mpr (spanVec_mem_spanSub p J)) :
      Submodule.span k (Set.range (spanVec p J)) ≤ spanSub p)
  simpa [finrank_span_eq_card (linearIndependent_spanVec J hJ)] using hdim

/-- The incidence equations characterize an `a`-dimensional subspace. -/
theorem spanSub_eq_ann_of_le (hp : p ≠ 0) (h : spanSub p ≤ ann p) :
    spanSub p = ann p ∧ Module.finrank k (ann p) = a := by
  have h₁ := le_finrank_spanSub hp
  have h₂ := finrank_ann_le hp
  have h₃ := Submodule.finrank_mono h
  exact ⟨Submodule.eq_of_le_of_finrank_le h (h₂.trans h₁), by lia⟩

/-- Ordered maximal minors of a rectangular matrix. -/
noncomputable def minors [CommRing R] (B : Matrix (Fin n) (Fin a) R) :
    (Fin a ↪ Fin n) → R := fun J ↦ (B.submatrix J id).det

/-- Replacing an index agrees with the determinant of the row-updated minor, even with repeats. -/
theorem replace_minors [CommRing R] (B : Matrix (Fin n) (Fin a) R)
    (J : Fin a ↪ Fin n) (s : Fin a) (r : Fin n) :
    replace (minors B) J s r = ((B.submatrix J id).updateRow s (B r)).det := by
  classical
  have he :
      B.submatrix (Function.update J s r) id = (B.submatrix J id).updateRow s (B r) := by
    ext i j
    by_cases h : i = s <;> simp [h]
  unfold replace
  split_ifs with h
  · exact congrArg Matrix.det he
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp h
    rw [← he]
    exact (Matrix.det_zero_of_row_eq hne (congrArg B hij)).symm

/-- Cramer's rule expresses every contraction vector as a column combination. -/
theorem spanVec_minors_eq_mulVec (B : Matrix (Fin n) (Fin a) k)
    (J : Fin a ↪ Fin n) (s : Fin a) :
    spanVec (minors B) J s = B *ᵥ fun t ↦ (B.submatrix J id).adjugate t s := by
  funext r
  rw [spanVec, replace_minors, ← Matrix.cramer_transpose_apply,
    Matrix.cramer_eq_adjugate_mulVec, ← Matrix.adjugate_transpose]
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- The Cramer equations hold for every vector in the column space. -/
theorem range_le_ann_minors (B : Matrix (Fin n) (Fin a) k) :
    LinearMap.range B.mulVecLin ≤ ann (minors B) := by
  rintro v ⟨c, rfl⟩ J r
  simp only [Matrix.mulVecLin_apply, replace_minors]
  let A := B.submatrix J id
  change (B *ᵥ c) r * A.det = ∑ s, (A *ᵥ c) s * (A.updateRow s (B r)).det
  simp_rw [← Matrix.cramer_transpose_apply]
  change (B *ᵥ c) r * A.det = (A *ᵥ c) ⬝ᵥ Aᵀ.cramer (B r)
  rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec,
    Matrix.mulVec_cramer, Matrix.det_transpose]
  simp only [dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm]
  exact mul_comm _ _

/-- Independent columns have a nonzero ordered maximal minor. -/
theorem minors_ne_zero {B : Matrix (Fin n) (Fin a) k}
    (hB : LinearIndependent k B.col) : minors B ≠ 0 := by
  classical
  obtain ⟨J, hJ⟩ :=
    Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero
      (A := B.transpose) |>.mp hB
  rw [← Matrix.det_transpose] at hJ
  exact fun h ↦ hJ (congrFun h J)

/-- The contraction span of maximal minors is precisely the column space. -/
theorem spanSub_minors {B : Matrix (Fin n) (Fin a) k}
    (hB : LinearIndependent k B.col) : spanSub (minors B) = LinearMap.range B.mulVecLin := by
  have hs : spanSub (minors B) ≤ LinearMap.range B.mulVecLin := by
    rw [spanSub, Submodule.span_le]
    rintro _ ⟨J, s, rfl⟩
    exact ⟨_, (spanVec_minors_eq_mulVec B J s).symm⟩
  apply Submodule.eq_of_le_of_finrank_le hs
  rw [Matrix.range_mulVecLin, finrank_span_eq_card hB, Fintype.card_fin]
  exact le_finrank_spanSub (minors_ne_zero hB)

/-- The contraction equations of maximal minors cut out precisely the column space. -/
theorem ann_minors {B : Matrix (Fin n) (Fin a) k}
    (hB : LinearIndependent k B.col) : ann (minors B) = LinearMap.range B.mulVecLin := by
  have h := (spanSub_eq_ann_of_le (minors_ne_zero hB)
    ((spanSub_minors hB).le.trans (range_le_ann_minors B))).1
  exact h.symm.trans (spanSub_minors hB)

section Polynomial

variable {σ D : Type*} [CommRing R] [CommRing S]

/-- The universal membership equation, allowing arbitrary polynomial coordinate maps. -/
@[expose]
noncomputable def annEqPoly (v : Fin n → MvPolynomial σ R)
    (p : (Fin a ↪ Fin n) → MvPolynomial σ R) (J : Fin a ↪ Fin n) (r : Fin n) :
    MvPolynomial σ R := v r * p J - ∑ s, v (J s) * replace p J s r

/-- Row replacement commutes with every coefficient homomorphism. -/
theorem map_replace (f : R →+* S) (p : (Fin a ↪ Fin n) → R)
    (J : Fin a ↪ Fin n) (s : Fin a) (r : Fin n) :
    f (replace p J s r) = replace (fun I ↦ f (p I)) J s r := by
  classical
  unfold replace
  split_ifs <;> simp

/-- Replacement preserves the homogeneous degree of a coordinate family. -/
theorem isWeightedHomogeneous_replace [AddCommMonoid D] (w : σ → D) (d : D)
    (p : (Fin a ↪ Fin n) → MvPolynomial σ R)
    (hp : ∀ I, (p I).IsWeightedHomogeneous w d)
    (J : Fin a ↪ Fin n) (s : Fin a) (r : Fin n) :
    (replace p J s r).IsWeightedHomogeneous w d := by
  classical
  unfold replace
  split_ifs
  exacts [hp _, MvPolynomial.isWeightedHomogeneous_zero R w d]

/-- Membership has degree `d + e`: in particular quadratic or of bidegree `(1, 1)`. -/
theorem isWeightedHomogeneous_annEqPoly [AddCommMonoid D] (w : σ → D) (d e : D)
    (v : Fin n → MvPolynomial σ R) (p : (Fin a ↪ Fin n) → MvPolynomial σ R)
    (hv : ∀ r, (v r).IsWeightedHomogeneous w d)
    (hp : ∀ I, (p I).IsWeightedHomogeneous w e) (J : Fin a ↪ Fin n) (r : Fin n) :
    (annEqPoly v p J r).IsWeightedHomogeneous w (d + e) := by
  apply (hv r |>.mul (hp J)).sub
  exact MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun s _ ↦
    (hv (J s)).mul (isWeightedHomogeneous_replace w e p hp J s r)

end Polynomial

end Matrix.PluckerSubspace
