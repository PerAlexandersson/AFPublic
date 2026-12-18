/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
public import AFPublic.StretchedLRFiniteness.Skeleton.DiagonalMixedPrime
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import AFPublic.Shared.RingTheory.MvPolynomial.FactorEvaluationSpans
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
import AFPublic.StretchedLRFiniteness.Skeleton.GlobalSpanningAdapters

/-! # Existence of a mixed determinant factor -/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace MvPolynomial

private theorem exists_pure_product_of_no_mixed {σ τ : Type} (p : MvPolynomial (σ ⊕ τ) ℂ)
    (hp : p ≠ 0) (h : ∀ f, Irreducible f → f ∣ p → ¬ JointMixed f) :
    ∃ (u : MvPolynomial σ ℂ) (v : MvPolynomial τ ℂ),
      p = rename Sum.inl u * rename Sum.inr v := by
  classical
  revert hp h
  refine UniqueFactorizationMonoid.induction_on_prime p ?_ ?_ ?_
  · intro hn _
    exact (hn rfl).elim
  · intro r hr _ _
    obtain ⟨c, _, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp hr
    exact ⟨C c, 1, by simpa only [rename_C, map_one, mul_one] using hc⟩
  · intro r f hr hf ih _ h
    obtain ⟨u, v, huv⟩ := ih hr (fun g hg hgr ↦ h g hg (hgr.trans (dvd_mul_left r f)))
    have hfm : ¬ JointMixed f := h f hf.irreducible (dvd_mul_right f r)
    by_cases hright : IsUnit (genericRight f)
    · obtain ⟨w, hw⟩ := exists_rename_inr_of_isUnit_genericRight hright
      refine ⟨u, w * v, ?_⟩
      rw [hw, huv, map_mul]
      ac_rfl
    · have hleft : IsUnit (genericRight (rename Sum.swap f)) := by
        by_contra hn
        exact hfm ⟨hright, hn⟩
      obtain ⟨w, hw⟩ := exists_rename_inr_of_isUnit_genericRight hleft
      have hf_eq : f = rename Sum.inl w := by
        apply rename_injective (R := ℂ) Sum.swap Sum.swap_leftInverse.injective
        simpa only [rename_rename, Function.comp_def, Sum.swap_inl] using hw
      refine ⟨w * u, v, ?_⟩
      rw [hf_eq, huv, map_mul]
      ac_rfl

/-- Coefficient greater than one forces a mixed irreducible divisor of the joint determinant. -/
theorem exists_mixed_of_one_lt_circ {Q : FiniteAcyclicQuiver} {s t : Q.Vertex → ℕ}
    (τ : AIdx s t ≃ VIdx s t) (hp : IsPositivePair s t) (hk : 1 < circ ℂ s t) :
    ∃ f : MvPolynomial (RepVar s ⊕ RepVar t) ℂ,
      Irreducible f ∧ JointMixed f ∧ f ∣ determinantPolynomial τ := by
  by_contra hnone
  have hdet := determinantPolynomial_ne_zero_of_positive τ hp
  obtain ⟨u, v, hfac⟩ := exists_pure_product_of_no_mixed _ hdet
    (fun f hf hd hm ↦ hnone ⟨f, hf, hm, hd⟩)
  have hu : u ≠ 0 := by
    intro h
    exact hdet (by rw [hfac, h, map_zero, zero_mul])
  have hline : sourceEvaluationSpan (determinantPolynomial τ) ≤ Submodule.span ℂ {u} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    change specializeRight y (determinantPolynomial τ) ∈ Submodule.span ℂ {u}
    have hv : specializeRight y (rename Sum.inr v : MvPolynomial (RepVar s ⊕ RepVar t) ℂ) =
        C (eval y v) := by
      have he := AlgHom.congr_fun
        (sumAlgEquiv_comp_rename_inr (R := ℂ) (S₁ := RepVar s) (S₂ := RepVar t)) v
      change sumAlgEquiv ℂ (RepVar s) (RepVar t) (rename Sum.inr v) = C v at he
      rw [specializeRight_eq_map_sumAlgEquiv, he, map_C]
    rw [hfac, map_mul, specializeRight_rename_inl, hv, mul_comm, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
  have hDW := globalFactorDeterminantalSpanningInput_of_algebraicallyClosedSincere_input
    Spanning.algebraicallyClosedSincereSpanningInput
  obtain ⟨hs, _⟩ := factorFixedDimensionSpanningInput_of_globalSpanning hDW Q
  have hle : circ ℂ s t ≤ 1 := calc
    circ ℂ s t = Module.finrank ℂ (sourceEvaluationSpan (determinantPolynomial τ)) := by
      rw [circ, hs s t τ, sourceEvaluationSpan_determinantPolynomial]
    _ ≤ Module.finrank ℂ (Submodule.span ℂ {u}) := Submodule.finrank_mono hline
    _ = 1 := finrank_span_singleton hu
  exact (not_le_of_gt hk) hle

end StretchedLRFiniteness.Skeleton
