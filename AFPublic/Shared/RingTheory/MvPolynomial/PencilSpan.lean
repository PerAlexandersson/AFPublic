/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import AFPublic.Shared.RingTheory.MvPolynomial.SeparatedDerivatives

/-!
# Polynomial pencils detected by evaluation rank

Evaluating on the original field detects independence even after extension
of scalars, since the image of the original field is infinite.
-/

namespace MvPolynomial

private theorem linearIndependent_eval_comp {F L σ ι : Type} [Field F] [Field L]
    [Infinite F] [Finite ι] (e : F →+* L) (g : ι → MvPolynomial σ F)
    (hg : LinearIndependent F g) :
    LinearIndependent L (fun i (x : σ → F) ↦ e (eval x (g i))) := by
  let : Algebra F L := e.toAlgebra
  let D : MvPolynomial σ L →ₗ[L] ((σ → F) → L) :=
    LinearMap.pi fun x ↦ (aeval (e ∘ x)).toLinearMap
  have hD : Function.Injective D := by
    intro p q hpq
    apply MvPolynomial.funext_set (fun _ : σ ↦ Set.range e)
      (fun _ ↦ Set.infinite_range_of_injective e.injective)
    intro x hx
    have hx' (i : σ) : x i ∈ Set.range e := hx i (Set.mem_univ _)
    choose y hy using hx'
    have he : e ∘ y = x := by
      funext i
      exact hy i
    have h := congrFun hpq y
    change (aeval (e ∘ y)) p = (aeval (e ∘ y)) q at h
    rwa [he, aeval_eq_eval] at h
  have hi := (linearIndependent_map_algebraMap g hg).map' D (LinearMap.ker_eq_bot.mpr hD)
  have he : D ∘ (fun i ↦ map (algebraMap F L) (g i)) = fun i x ↦ e (eval x (g i)) := by
    funext i x
    change aeval (e ∘ x) (map e (g i)) = e (eval x (g i))
    rw [aeval_eq_eval, eval_map, eval₂_comp]
  rwa [he] at hi

/-- A family with evaluation rank two lies in a pencil over the original
field, with any prescribed nonzero member as one of its generators. -/
public theorem exists_pencil_of_eval_rank {F L σ : Type} [Field F] [Field L] [Infinite F]
    {n : ℕ} (e : F →+* L) (w : Fin (n + 1) → MvPolynomial σ F) (hw : w 0 ≠ 0)
    (hr : Module.finrank L (Submodule.span L (Set.range
      (fun i (x : σ → F) ↦ e (eval x (w i))))) = 2) :
    ∃ j, LinearIndependent F ![w 0, w j] ∧
      ∀ i, ∃ p q : F, w i = C p * w 0 + C q * w j := by
  let v (i : Fin (n + 1)) (x : σ → F) := e (eval x (w i))
  let S := Submodule.span L (Set.range v)
  have hS : Module.finrank L S = 2 := hr
  let : FiniteDimensional L S := FiniteDimensional.span_of_finite L (Set.finite_range _)
  have hv (i : Fin (n + 1)) : v i ∈ S := Submodule.subset_span (Set.mem_range_self i)
  have hv₀ : v 0 ≠ 0 := by
    intro hz
    apply hw
    apply MvPolynomial.funext
    intro x
    apply e.injective
    simpa only [v, Pi.zero_apply, map_zero] using congrFun hz x
  have hbound {ι : Type} [Fintype ι] {g : ι → MvPolynomial σ F}
      (hg : LinearIndependent F g) (hgw : ∀ i, ∃ j, g i = w j) : Fintype.card ι ≤ 2 := by
    have hg' := linearIndependent_eval_comp e g hg
    have hmem (i : ι) : (fun x ↦ e (eval x (g i))) ∈ S := by
      obtain ⟨j, hj⟩ := hgw i
      rw [hj]
      exact hv j
    rw [← hS]
    exact (hg'.codRestrict S hmem).fintype_card_le_finrank
  have hj : ∃ j : Fin (n + 1), ∀ r : F, r • w 0 ≠ w j := by
    by_contra! h
    have hle : S ≤ Submodule.span L {v 0} := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      obtain ⟨r, hr'⟩ := h i
      refine Submodule.mem_span_singleton.mpr ⟨e r, ?_⟩
      funext x
      change e r * e (eval x (w 0)) = e (eval x (w i))
      rw [← hr', smul_eq_C_mul, map_mul, eval_C, map_mul]
    have hle' := Submodule.finrank_mono hle
    rw [hS, finrank_span_singleton hv₀] at hle'
    exact (by decide : ¬ 2 ≤ 1) hle'
  obtain ⟨j, hj⟩ := hj
  have hj' := (LinearIndependent.pair_iff' hw).mpr hj
  refine ⟨j, hj', fun i ↦ ?_⟩
  have hmem : w i ∈ Submodule.span F (Set.range ![w 0, w j]) := by
    by_contra hn
    let g : Fin 3 → MvPolynomial σ F := Fin.cons (w i) ![w 0, w j]
    have hg : LinearIndependent F g := linearIndependent_finCons.mpr ⟨hj', hn⟩
    have hgw (l : Fin 3) : ∃ k, g l = w k := by
      fin_cases l
      · exact ⟨i, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨j, rfl⟩
    exact (by decide : ¬ 3 ≤ 2) (by simpa only [Fintype.card_fin] using hbound hg hgw)
  rw [Matrix.range_cons_cons_empty] at hmem
  obtain ⟨p, q, he⟩ := Submodule.mem_span_pair.mp hmem
  exact ⟨p, q, by simpa only [smul_eq_C_mul] using he.symm⟩

end MvPolynomial
