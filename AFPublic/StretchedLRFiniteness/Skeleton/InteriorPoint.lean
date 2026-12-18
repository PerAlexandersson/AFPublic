/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ResidualStep
import Mathlib.Analysis.Complex.Polynomial.Basic
public import AFPublic.StretchedLRFiniteness.Skeleton.DiagonalMixedPrime
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.MarkedChart
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Hypersurface
import AFPublic.Shared.RepresentationTheory.Quiver.FixedDivisor.ChartClosure
import AFPublic.Shared.RingTheory.MvPolynomial.SplitSlotFactors
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-!
# A generic point of an interior component

The closure of the rank stratum determines the ideal of polynomial
relations on the marked chart. A variable of the mixed prime can be
omitted on the source side while retaining every target coordinate.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial AlgebraicGeometry Quiver.RepSpace

variable {Q : FiniteAcyclicQuiver} {a b c : Q.Vertex → ℕ} {L : Type} [Field L] [Algebra ℂ L]

private theorem marked_aeval (z : MarkedVar a b c → L) (t) :
    aeval z (markedPoly a b c ℂ t) = markedMap z t := by
  let φ := (aeval (R := ℂ) z).toRingHom
  have he : (markedPtEquiv (X : MarkedVar a b c → MvPolynomial _ ℂ)).map φ =
      markedPtEquiv z := by
    apply MarkedPt.ext <;> (funext i; ext r s; exact aeval_X z _)
  rcases t with t | t
  · have h := MarkedPt.src_map φ (markedPtEquiv X) t.1.1 t.1.2.1 t.1.2.2
    rw [he] at h
    exact congrFun (congrFun h (finSumFinEquiv.symm t.2.1)) (finSumFinEquiv.symm t.2.2)
  · have h := MarkedPt.tgt_map φ (markedPtEquiv X) t.1.1 t.1.2.1 t.1.2.2
    rw [he] at h
    exact congrFun (congrFun h (finSumFinEquiv.symm t.2.1)) (finSumFinEquiv.symm t.2.2)

/-- The mixed prime generates the kernel of evaluation at the generic marked pair. -/
theorem marked_aeval_eq_zero_iff
    {f : MvPolynomial (RepVar (a + b) ⊕ RepVar (b + c)) ℂ} (hf : Irreducible f)
    (hcl : @closure _ (affineZariskiTopology ℂ _)
      (rankLocus (k := ℂ) (a + b) (b + c) b) = {x | eval x f = 0})
    {z : MarkedVar a b c → L} (hz : AlgebraicIndependent ℂ z)
    (g : MvPolynomial (RepVar (a + b) ⊕ RepVar (b + c)) ℂ) :
    aeval (markedMap z) g = 0 ↔ f ∣ g := by
  let w := aeval (markedPoly a b c ℂ) g
  have he : aeval z w = aeval (markedMap z) g := by
    simp only [w, comp_aeval_apply, marked_aeval]
  have hw (t : MarkedVar a b c → ℂ) : eval t w = eval (markedMap t) g := by
    simpa only [aeval_eq_eval, eval_markedPoly, w] using
      comp_aeval_apply (markedPoly a b c ℂ) (aeval t) g
  have hI : vanishingIdeal ℂ
      (markedMap '' {x : MarkedVar a b c → ℂ | eval x (markedDet a b c ℂ) ≠ 0}) =
      Ideal.span {f} := by
    rw [← vanishingIdeal_zeroLocus_span_singleton hf, ← hcl,
      rankChartClosure (k := ℂ) (Q := Q.Vertex) a b c,
      closure_affineZariski_eq_zariskiClosure, vanishingIdeal_zariskiClosure]
  rw [← he, ← Ideal.mem_span_singleton, ← hI]
  constructor
  · intro h
    rintro _ ⟨t, _, rfl⟩
    change eval (markedMap t) g = 0
    rw [← hw, hz.eq_zero_of_aeval_eq_zero _ h, map_zero]
  · intro h
    have hd : markedDet a b c ℂ ≠ 0 := by
      let p : MarkedPt a b c ℂ := ⟨0, 0, fun _ ↦ 1, 0, 0, 0, 0, 0⟩
      intro h0
      have hh := eval_markedDet (markedPtEquiv.symm p)
      rw [h0, map_zero, Equiv.apply_symm_apply] at hh
      exact zero_ne_one (by simpa only [p, Matrix.det_one, Finset.prod_const_one] using hh)
    have hw0 : markedDet a b c ℂ * w = 0 := by
      apply MvPolynomial.funext
      intro t
      rw [map_mul, map_zero, hw]
      by_cases ht : eval t (markedDet a b c ℂ) = 0
      · rw [ht, zero_mul]
      exact mul_eq_zero_of_right _ (h _ ⟨t, ht, rfl⟩)
    rw [(mul_eq_zero.mp hw0).resolve_left hd, map_zero]

theorem independent_complement_of_mixed_kernel {σ τ : Type}
    {f : MvPolynomial (σ ⊕ τ) ℂ} (hf : f ≠ 0) (hm : JointMixed f)
    {x : σ → L} {y : τ → L}
    (h : ∀ g : MvPolynomial (σ ⊕ τ) ℂ, aeval (Sum.elim x y) g = 0 → f ∣ g) :
    ∃ j : σ, AlgebraicIndependent ℂ
      (Sum.elim (fun i : {i : σ // i ≠ j} ↦ x i) y) := by
  classical
  have hj : ∃ j : σ, Sum.inl j ∈ f.vars := by
    by_contra! hn
    obtain ⟨g, hg⟩ := exists_rename_eq_of_vars_subset_range f
      (Sum.inr : τ → σ ⊕ τ) Sum.inr_injective (by
        rintro (j | t) ht
        · exact (hn j ht).elim
        · exact ⟨_, rfl⟩)
    apply hm.1
    rw [← hg, genericRight_rename_inr]
    have hg0 : g ≠ 0 := fun h0 ↦ hf (hg.symm.trans (by rw [h0, map_zero]))
    exact (isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial τ ℂ)
        (FractionRing (MvPolynomial τ ℂ)))).mpr hg0)).map C
  obtain ⟨j, hj⟩ := hj
  let e : {i : σ // i ≠ j} ⊕ τ → σ ⊕ τ := Sum.map Subtype.val id
  have hi : Function.Injective e :=
    Sum.map_injective.mpr ⟨Subtype.val_injective, Function.injective_id⟩
  refine ⟨j, algebraicIndependent_iff.mpr fun g hg ↦ ?_⟩
  have hd : f ∣ rename e g := by
    apply h
    have he : Sum.elim x y ∘ e = Sum.elim (fun i : {i : σ // i ≠ j} ↦ x i) y := by
      funext i; cases i <;> rfl
    rwa [aeval_rename, he]
  by_contra hn
  have hn' := (rename_eq_zero_iff_of_injective g hi).not.mpr hn
  obtain ⟨i, _, he⟩ := mem_vars_rename e g (vars_subset_of_dvd_of_ne_zero hd hn' hj)
  rcases i with i | i
  · exact i.property (Sum.inl.inj he)
  · contradiction

end StretchedLRFiniteness.Skeleton
