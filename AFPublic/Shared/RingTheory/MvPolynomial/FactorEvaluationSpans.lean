/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.FactorEvaluation
public import Mathlib.Algebra.Algebra.Operations
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Tactic

/-! # Evaluation spans and pairing ranks of mixed polynomials -/

@[expose] public section

noncomputable section

namespace MvPolynomial

variable {k σ τ : Type*} [Field k]

/-- The source polynomials obtained by evaluating all target coordinates. -/
def sourceEvaluationSpan (P : MvPolynomial (σ ⊕ τ) k) : Submodule k (MvPolynomial σ k) :=
  Submodule.span k (Set.range fun y : τ → k ↦ specializeRight y P)

/-- The target polynomials obtained by evaluating all source coordinates. -/
def targetEvaluationSpan (P : MvPolynomial (σ ⊕ τ) k) : Submodule k (MvPolynomial τ k) :=
  sourceEvaluationSpan (rename Sum.swap P)

/-- Specialization agrees with evaluation of the coefficient polynomials. -/
theorem specializeRight_eq_map_sumAlgEquiv (P : MvPolynomial (σ ⊕ τ) k) (y : τ → k) :
    specializeRight y P = map (eval y) (sumAlgEquiv k σ τ P) := by
  have he : specializeRight y =
      (map (eval y)).comp (sumAlgEquiv k σ τ : MvPolynomial (σ ⊕ τ) k →+* _) := by
    ext a : 1
    · ext c : 1
      simp [specializeRight]
    · cases a <;> simp [specializeRight]
  exact RingHom.congr_fun he P

/-- The monomials in the finite support of the iterated polynomial span all its
specializations; no finiteness of the ambient variable types is required. -/
theorem finite_sourceEvaluationSpan (P : MvPolynomial (σ ⊕ τ) k) :
    Module.Finite k (sourceEvaluationSpan P) := by
  classical
  let q := sumAlgEquiv k σ τ P
  let S := q.support.image fun d ↦ monomial d (1 : k)
  let V := Submodule.span k (S : Set (MvPolynomial σ k))
  have : Module.Finite k V := FiniteDimensional.span_of_finite k S.finite_toSet
  have hle : sourceEvaluationSpan P ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    change specializeRight y P ∈ V
    rw [specializeRight_eq_map_sumAlgEquiv]
    change map (eval y) q ∈ V
    rw [q.as_sum, map_sum]
    refine V.sum_mem fun d hd ↦ ?_
    rw [map_monomial]
    have he : monomial d ((eval y) (q.coeff d)) =
        ((eval y) (q.coeff d)) • monomial d (1 : k) := by
      simp only [smul_monomial, smul_eq_mul, mul_one]
    rw [he]
    exact V.smul_mem _ (Submodule.subset_span (Finset.mem_image_of_mem _ hd))
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- Swapping variable blocks gives the corresponding finite target span. -/
theorem finite_targetEvaluationSpan (P : MvPolynomial (σ ⊕ τ) k) :
    Module.Finite k (targetEvaluationSpan P) :=
  finite_sourceEvaluationSpan (rename Sum.swap P)

/-- Polynomial evaluation as a linear map to functions on affine space. -/
def evaluationFunction : MvPolynomial σ k →ₗ[k] ((σ → k) → k) where
  toFun p x := eval x p
  map_add' p q := by ext x; simp
  map_smul' c p := by ext x; simp

/-- Polynomials over an infinite field are determined by their evaluations. -/
theorem evaluationFunction_injective [Infinite k] :
    Function.Injective (evaluationFunction (k := k) (σ := σ)) :=
  fun _ _ hpq ↦ MvPolynomial.funext fun x ↦ congrFun hpq x

/-- Polynomial spans are isomorphic to the corresponding spans of evaluation functions. -/
def evaluationSpanEquiv [Infinite k] {X : Type*} (f : X → MvPolynomial σ k) :
    Submodule.span k (Set.range f) ≃ₗ[k]
      Submodule.span k (Set.range fun x ↦ evaluationFunction (f x)) :=
  (Submodule.equivMapOfInjective evaluationFunction evaluationFunction_injective _).trans
    (LinearEquiv.ofEq _ _ (by rw [Submodule.map_span, ← Set.range_comp']))

/-- Evaluating a partial specialization is the same as evaluating the original polynomial. -/
theorem eval_specializeRight (P : MvPolynomial (σ ⊕ τ) k) (x : σ → k) (y : τ → k) :
    eval x (specializeRight y P) = eval (Sum.elim x y) P := by
  have he : (eval x).comp (specializeRight y) = eval (Sum.elim x y) := by
    ext a : 1
    · ext c : 1
      simp [specializeRight]
    · cases a <;> simp [specializeRight]
  exact RingHom.congr_fun he P

/-- The two polynomial evaluation spans have the same finite dimension. -/
theorem finrank_sourceEvaluationSpan_eq_targetEvaluationSpan [Infinite k]
    (P : MvPolynomial (σ ⊕ τ) k) :
    Module.finrank k (sourceEvaluationSpan P) = Module.finrank k (targetEvaluationSpan P) := by
  let c : (τ → k) → (σ → k) → k := fun y x ↦ eval (Sum.elim x y) P
  have es : Submodule.span k (Set.range fun y : τ → k ↦
      evaluationFunction (specializeRight y P)) = Quiver.RepSpace.rowSpan c := by
    congr 2
    funext y x
    exact eval_specializeRight P x y
  have et : Submodule.span k (Set.range fun x : σ → k ↦
      evaluationFunction (specializeRight x (rename Sum.swap P))) =
      Quiver.RepSpace.columnSpan c := by
    congr 2
    funext x y
    change eval y (specializeRight x (rename Sum.swap P)) = c y x
    rw [eval_specializeRight, eval_rename]
    congr 2
    ext (_ | _) <;> rfl
  let eS := (evaluationSpanEquiv (fun y : τ → k ↦ specializeRight y P)).trans
    (LinearEquiv.ofEq _ _ es)
  let eT := (evaluationSpanEquiv (fun x : σ → k ↦
    specializeRight x (rename Sum.swap P))).trans (LinearEquiv.ofEq _ _ et)
  have : Module.Finite k (Submodule.span k
      (Set.range fun y : τ → k ↦ specializeRight y P)) := finite_sourceEvaluationSpan P
  have : Module.Finite k (Submodule.span k (Set.range fun x : σ → k ↦
      specializeRight x (rename Sum.swap P))) := finite_targetEvaluationSpan P
  have : Module.Finite k (Quiver.RepSpace.rowSpan c) := Module.Finite.equiv eS
  have : Module.Finite k (Quiver.RepSpace.columnSpan c) := Module.Finite.equiv eT
  exact eS.finrank_eq.trans
    ((Quiver.RepSpace.finrank_span_range_eq_finrank_span_range_flip c).trans eT.finrank_eq.symm)

/-- The finite rank of the evaluation pairing. -/
def pairingRank (P : MvPolynomial (σ ⊕ τ) k) : ℕ :=
  Module.finrank k (sourceEvaluationSpan P)

/-- Exchanging the source and target does not change pairing rank. -/
theorem pairingRank_rename_swap [Infinite k] (P : MvPolynomial (σ ⊕ τ) k) :
    pairingRank (rename Sum.swap P) = pairingRank P :=
  (finrank_sourceEvaluationSpan_eq_targetEvaluationSpan P).symm

/-- Multiplication by a fixed source polynomial as a linear map. -/
def multiplyLeft (u : MvPolynomial σ k) : MvPolynomial σ k →ₗ[k] MvPolynomial σ k where
  toFun p := u * p
  map_add' p q := mul_add u p q
  map_smul' c p := by simp

/-- Multiplication by a source polynomial identifies the two source spans. -/
theorem sourceEvaluationSpan_mul_rename_inl (P : MvPolynomial (σ ⊕ τ) k)
    (u : MvPolynomial σ k) :
    sourceEvaluationSpan (P * rename Sum.inl u) =
      (sourceEvaluationSpan P).map (multiplyLeft u) := by
  rw [sourceEvaluationSpan, sourceEvaluationSpan, Submodule.map_span, ← Set.range_comp']
  congr 2
  funext y
  simp [map_mul, specializeRight_rename_inl, multiplyLeft, mul_comm]

/-- A nonzero source factor preserves the rank of the mixed polynomial. -/
theorem pairingRank_mul_separated_left (P : MvPolynomial (σ ⊕ τ) k)
    {u : MvPolynomial σ k} (hu : u ≠ 0) :
    pairingRank (P * rename Sum.inl u) = pairingRank P := by
  have hi : Function.Injective (multiplyLeft u) := fun p q h ↦ mul_left_cancel₀ hu h
  exact (LinearEquiv.ofEq _ _ (sourceEvaluationSpan_mul_rename_inl P u)).finrank_eq.trans
    (Submodule.equivMapOfInjective (multiplyLeft u) hi (sourceEvaluationSpan P)).finrank_eq.symm

/-- A nonzero target factor also preserves pairing rank. -/
theorem pairingRank_mul_separated_right [Infinite k] (P : MvPolynomial (σ ⊕ τ) k)
    {v : MvPolynomial τ k} (hv : v ≠ 0) :
    pairingRank (P * rename Sum.inr v) = pairingRank P := by
  rw [← pairingRank_rename_swap (P * rename Sum.inr v), map_mul,
    rename_swap_rename_inr, pairingRank_mul_separated_left _ hv, pairingRank_rename_swap]

/-- Polynomial factorization puts the entire evaluation span in the product of
any subspaces that contain every factor evaluation. This is the surjectivity
half of the factor-space multiplication argument, without tensor products. -/
theorem sourceEvaluationSpan_le_prod_of_associated_prod {I : Type*} [Fintype I]
    (P : MvPolynomial (σ ⊕ τ) k) (f : I → MvPolynomial (σ ⊕ τ) k)
    (M : I → Submodule k (MvPolynomial σ k)) (hfac : Associated P (∏ i, f i))
    (hf : ∀ i (y : τ → k), specializeRight y (f i) ∈ M i) :
    sourceEvaluationSpan P ≤ ∏ i, M i := by
  classical
  apply Submodule.span_le.mpr
  rintro _ ⟨y, rfl⟩
  change specializeRight y P ∈ ∏ i, M i
  have hm (J : Finset I) : (∏ i ∈ J, specializeRight y (f i)) ∈ ∏ i ∈ J, M i := by
    induction J using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact Submodule.one_le.mp le_rfl
    | @insert i J hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact Submodule.mul_mem_mul (hf i y) ih
  obtain ⟨u, hu⟩ := hfac.symm
  obtain ⟨c, _, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [← hu, hc, map_mul, map_prod]
  have he : specializeRight y (C c : MvPolynomial (σ ⊕ τ) k) = C c := by
    simp [specializeRight]
  rw [he, mul_comm, ← MvPolynomial.smul_eq_C_mul]
  exact (∏ i, M i).smul_mem c (hm Finset.univ)

end MvPolynomial
