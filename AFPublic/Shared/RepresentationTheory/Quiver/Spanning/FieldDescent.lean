/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.FactorEvaluationSpans
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-! # Interpolation and descent for polynomial spans -/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial

variable {k R σ τ : Type*} [Field k] [CommRing R] [Algebra k R]

/-- Apply a linear functional to the coefficients of a polynomial. Multiplicativity
of the functional is neither assumed nor used. -/
def mapCoefficientsLinear (L : R →ₗ[k] k) : MvPolynomial τ R →ₗ[k] MvPolynomial τ k :=
  (AddMonoidAlgebra.coeffLinearEquiv k).symm.toLinearMap ∘ₗ
    Finsupp.mapRange.linearMap L ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

@[simp] theorem coeff_mapCoefficientsLinear (L : R →ₗ[k] k)
    (p : MvPolynomial τ R) (d : τ →₀ ℕ) :
    (mapCoefficientsLinear L p).coeff d = L (p.coeff d) := rfl

@[simp] theorem mapCoefficientsLinear_monomial (L : R →ₗ[k] k) (d : τ →₀ ℕ) (r : R) :
    mapCoefficientsLinear L (monomial d r) = monomial d (L r) := by
  classical
  ext e
  by_cases h : d = e <;> simp [coeff_monomial, h]

/-- A coefficientwise linear functional commutes with evaluation at base-field points. -/
theorem eval_mapCoefficientsLinear (L : R →ₗ[k] k) (p : MvPolynomial τ R) (y : τ → k) :
    eval y (mapCoefficientsLinear L p) =
      L (eval (fun i ↦ algebraMap k R (y i)) p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    simp only [mapCoefficientsLinear_monomial, eval_monomial]
    have he : d.prod (fun i e ↦ algebraMap k R (y i) ^ e) =
        algebraMap k R (d.prod fun i e ↦ y i ^ e) := by
      simp only [map_finsuppProd, map_pow]
    rw [he, mul_comm r, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  | add p q hp hq => simp only [map_add, hp, hq]

/-- Interpolation in an arbitrary coefficient algebra: if all evaluations at base-field
points lie in a linear subspace, every coefficient lies there too. -/
theorem coeff_mem_of_forall_eval_mem [Infinite k] (p : MvPolynomial τ R)
    (M : Submodule k R) (h : ∀ y : τ → k, eval (fun i ↦ algebraMap k R (y i)) p ∈ M)
    (d : τ →₀ ℕ) : p.coeff d ∈ M := by
  classical
  by_contra hd
  obtain ⟨L, hL, hLM⟩ := M.exists_dual_map_eq_bot_of_notMem hd inferInstance
  have hz : mapCoefficientsLinear L p = 0 := by
    refine MvPolynomial.funext fun y ↦ ?_
    rw [map_zero, eval_mapCoefficientsLinear]
    have hm : L (eval (fun i ↦ algebraMap k R (y i)) p) ∈ M.map L :=
      Submodule.mem_map_of_mem (h y)
    simpa only [hLM, Submodule.mem_bot] using hm
  have he := congrArg (fun q : MvPolynomial τ k ↦ q.coeff d) hz
  exact hL (by simpa only [coeff_mapCoefficientsLinear, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] using he)

/-- The subspace spanned by the coefficient polynomials in the right variables. -/
def sourceCoefficientSpan (P : MvPolynomial (σ ⊕ τ) k) : Submodule k (MvPolynomial σ k) :=
  Submodule.span k (Set.range fun d : τ →₀ ℕ ↦
    (sumAlgEquiv k τ σ (rename Sum.swap P)).coeff d)

/-- After putting the right variables outside, evaluation is the original partial
specialization. -/
theorem eval_sumAlgEquiv_swap (P : MvPolynomial (σ ⊕ τ) k) (y : τ → k) :
    eval (fun i ↦ C (y i)) (sumAlgEquiv k τ σ (rename Sum.swap P)) =
      specializeRight y P := by
  have he : (eval (fun i ↦ C (y i))).comp
      ((sumAlgEquiv k τ σ).toRingEquiv.toRingHom.comp (rename Sum.swap).toRingHom) =
        specializeRight y := by
    ext i : 1
    · ext c : 1
      simp [specializeRight]
    · cases i <;> simp [specializeRight]
  exact RingHom.congr_fun he P

/-- Over an infinite field, coefficient extraction introduces no new source vectors
beyond the span of evaluations of the universal polynomial. -/
theorem sourceEvaluationSpan_eq_coefficientSpan [Infinite k]
    (P : MvPolynomial (σ ⊕ τ) k) :
    sourceEvaluationSpan P = sourceCoefficientSpan P := by
  classical
  let q := sumAlgEquiv k τ σ (rename Sum.swap P)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    change specializeRight y P ∈ sourceCoefficientSpan P
    rw [← eval_sumAlgEquiv_swap]
    change eval (fun i ↦ C (y i)) q ∈ sourceCoefficientSpan P
    rw [q.as_sum, map_sum]
    refine Submodule.sum_mem _ fun d _ ↦ ?_
    have he : eval (fun i ↦ C (y i)) (monomial d (q.coeff d)) =
        (d.prod fun i e ↦ y i ^ e) • q.coeff d := by
      rw [eval_monomial]
      simp only [← map_pow, ← map_finsuppProd]
      rw [MvPolynomial.smul_eq_C_mul, mul_comm]
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self d))
  · apply Submodule.span_le.mpr
    rintro _ ⟨d, rfl⟩
    refine coeff_mem_of_forall_eval_mem (k := k) q (sourceEvaluationSpan P) (fun y ↦ ?_) d
    change eval (fun i ↦ C (y i)) q ∈ sourceEvaluationSpan P
    rw [eval_sumAlgEquiv_swap]
    exact Submodule.subset_span (Set.mem_range_self y)

section ScalarExtension

variable {K : Type*} [Field K] [Algebra k K]

/-- Extend a functional on a polynomial ring using its values on the monomial basis. -/
def extendPolynomialFunctional (L : MvPolynomial σ k →ₗ[k] k) :
    MvPolynomial σ K →ₗ[K] K :=
  (AddMonoidAlgebra.basis (σ →₀ ℕ) K).constr K
    (fun d ↦ algebraMap k K (L (monomial d 1)))

@[simp] theorem extendPolynomialFunctional_monomial_one
    (L : MvPolynomial σ k →ₗ[k] k) (d : σ →₀ ℕ) :
    extendPolynomialFunctional (K := K) L (monomial d 1) =
      algebraMap k K (L (monomial d 1)) :=
  (AddMonoidAlgebra.basis (σ →₀ ℕ) K).constr_basis K _ d

/-- The extended functional has the expected value on every polynomial over the base field. -/
theorem extendPolynomialFunctional_map (L : MvPolynomial σ k →ₗ[k] k)
    (p : MvPolynomial σ k) :
    extendPolynomialFunctional (K := K) L (map (algebraMap k K) p) =
      algebraMap k K (L p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    have hk : monomial d c = c • monomial d (1 : k) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    have hK : map (algebraMap k K) (monomial d c) =
        (algebraMap k K c) • monomial d (1 : K) := by
      rw [map_monomial, smul_monomial, smul_eq_mul, mul_one]
    rw [hK, map_smul, extendPolynomialFunctional_monomial_one, hk, map_smul,
      smul_eq_mul, smul_eq_mul, map_mul]
  | add p q hp hq => simp only [map_add, hp, hq]

/-- Membership of a base-field polynomial in the extension-field span of any family
of base-field polynomials descends. Neither finiteness nor algebraic closure is required. -/
theorem map_mem_span_image_iff (S : Set (MvPolynomial σ k)) (p : MvPolynomial σ k) :
    map (algebraMap k K) p ∈ Submodule.span K ((map (algebraMap k K)) '' S) ↔
      p ∈ Submodule.span k S := by
  classical
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · by_contra h
    obtain ⟨L, hL, hLS⟩ := (Submodule.span k S).exists_dual_map_eq_bot_of_notMem h
      inferInstance
    have hs : Submodule.span K ((map (algebraMap k K)) '' S) ≤
        LinearMap.ker (extendPolynomialFunctional (K := K) L) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨q, hq, rfl⟩
      change extendPolynomialFunctional (K := K) L (map (algebraMap k K) q) = 0
      rw [extendPolynomialFunctional_map]
      have hz : L q ∈ (Submodule.span k S).map L :=
        Submodule.mem_map_of_mem (Submodule.subset_span hq)
      have hq0 : L q = 0 := by simpa only [hLS, Submodule.mem_bot] using hz
      rw [hq0, map_zero]
    have hz := hs hp
    change extendPolynomialFunctional (K := K) L (map (algebraMap k K) p) = 0 at hz
    rw [extendPolynomialFunctional_map] at hz
    exact hL ((algebraMap k K).injective (by simpa only [map_zero] using hz))
  · induction hp using Submodule.span_induction with
    | mem q hq => exact Submodule.subset_span ⟨q, hq, rfl⟩
    | zero => simp
    | add q r _ _ hq hr => simpa only [map_add] using Submodule.add_mem _ hq hr
    | smul c q _ hq =>
      have he : map (algebraMap k K) (c • q) =
          algebraMap k K c • map (algebraMap k K) q := by
        simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_C]
      rw [he]
      exact Submodule.smul_mem _ _ hq

/-- Splitting variables into an outer and an inner block commutes with coefficient
extension. This keeps coefficient extraction independent of the chosen field. -/
theorem sumAlgEquiv_swap_map (P : MvPolynomial (σ ⊕ τ) k) :
    sumAlgEquiv K τ σ (rename Sum.swap (map (algebraMap k K) P)) =
      map (map (algebraMap k K)) (sumAlgEquiv k τ σ (rename Sum.swap P)) := by
  have he : (((sumAlgEquiv K τ σ).toRingEquiv.toRingHom).comp
      (rename Sum.swap).toRingHom).comp (map (algebraMap k K)) =
      (map (map (algebraMap k K))).comp
        (((sumAlgEquiv k τ σ).toRingEquiv.toRingHom).comp (rename Sum.swap).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun c ↦ by simp) fun i ↦ ?_
    cases i <;> simp
  exact RingHom.congr_fun he P

/-- The extension-field coefficient span is generated by the images of the same
base-field coefficient polynomials. -/
theorem sourceCoefficientSpan_map (P : MvPolynomial (σ ⊕ τ) k) :
    sourceCoefficientSpan (map (algebraMap k K) P) =
      Submodule.span K ((map (algebraMap k K)) ''
        Set.range (fun d : τ →₀ ℕ ↦
          (sumAlgEquiv k τ σ (rename Sum.swap P)).coeff d)) := by
  unfold sourceCoefficientSpan
  simp only [sumAlgEquiv_swap_map, coeff_map]
  congr 1
  exact Set.range_comp _ _

/-- Evaluation-span membership descends along any extension of infinite fields.
Extension-field parameter points never have to descend individually. -/
theorem map_mem_sourceEvaluationSpan_iff [Infinite k]
    (P : MvPolynomial (σ ⊕ τ) k) (p : MvPolynomial σ k) :
    map (algebraMap k K) p ∈ sourceEvaluationSpan (map (algebraMap k K) P) ↔
      p ∈ sourceEvaluationSpan P := by
  let : Infinite K := Infinite.of_injective (algebraMap k K) (algebraMap k K).injective
  rw [sourceEvaluationSpan_eq_coefficientSpan, sourceCoefficientSpan_map,
    map_mem_span_image_iff, sourceEvaluationSpan_eq_coefficientSpan]
  rfl

end ScalarExtension

end Quiver.RepSpace.Spanning
