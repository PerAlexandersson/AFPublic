/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.ByContra

/-! # Spanning by automorphism orbits -/

public section

namespace IsGalois

/-- A family independent over the fixed field stays independent if conjugating
the coefficients preserves every relation. Normalize one coefficient to one.
Subtracting a conjugate then removes that index. -/
theorem linearIndependent_of_invariant_relations {k C I W : Type} [Field k] [Field C]
    [Algebra k C] [AddCommGroup W] [Module k W] [Module C W] [IsScalarTower k C W]
    (H : Subgroup (C ≃ₐ[k] C))
    (hH : ∀ x : C, (∀ σ ∈ H, σ x = x) → x ∈ Set.range (algebraMap k C))
    {v : I → W} (hv : LinearIndependent k v)
    (h : ∀ σ ∈ H, ∀ (s : Finset I) (a : I → C), ∑ j ∈ s, a j • v j = 0 →
      ∑ j ∈ s, σ (a j) • v j = 0) : LinearIndependent C v := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro a ha i hi
    by_contra hn
    let b j := (a i)⁻¹ * a j
    have hb : ∑ j ∈ s, b j • v j = 0 := by
      simp only [b, mul_smul, ← Finset.smul_sum, ha, smul_zero]
    have hone : b i = 1 := inv_mul_cancel₀ hn
    have hfixed (j : I) (hj : j ∈ s) : b j ∈ Set.range (algebraMap k C) := by
      apply hH
      intro σ hσ
      by_cases he : j = i
      · rw [he, hone, map_one]
      apply sub_eq_zero.mp
      apply ih (s.erase i) (Finset.erase_ssubset hi) (fun l ↦ σ (b l) - b l) _
        j (Finset.mem_erase.mpr ⟨he, hj⟩)
      have heq := congrArg₂ (· - ·) (h σ hσ s b hb) hb
      rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ hi] at heq
      simpa only [sub_smul, hone, map_one, sub_self, zero_add] using heq
    choose! t ht using hfixed
    have hz : ∑ j ∈ s, t j • v j = 0 := by
      refine Eq.trans (Finset.sum_congr rfl fun j hj ↦ ?_) hb
      rw [← IsScalarTower.algebraMap_smul C, ht j hj]
    have he := ht i hi
    rw [linearIndependent_iff'.mp hv _ _ hz i hi, map_zero, hone] at he
    exact zero_ne_one he

/-- The orbit of an independent tuple spans when the subgroup fixes only base scalars. -/
theorem span_orbit_eq_top {k C I : Type} [Field k] [Field C] [Algebra k C] [Finite I]
    (H : Subgroup (C ≃ₐ[k] C))
    (hH : ∀ x : C, (∀ σ ∈ H, σ x = x) → x ∈ Set.range (algebraMap k C))
    {c : I → C} (hc : LinearIndependent k c) :
    Submodule.span C
      ((fun σ : C ≃ₐ[k] C ↦ fun i ↦ σ (c i)) '' (H : Set (C ≃ₐ[k] C))) = ⊤ := by
  let w (i : I) (σ : H) := σ.val (c i)
  rw [Set.image_eq_range]
  apply (span_flip_eq_top_iff_linearIndependent (f := w)).mpr
  have hw : LinearIndependent k w := by
    apply LinearIndependent.of_comp (LinearMap.proj (1 : H) : (H → C) →ₗ[k] C)
    exact hc
  apply linearIndependent_of_invariant_relations H hH hw
  intro σ hσ s a h
  funext τ
  have he := congrArg σ (congrFun h ((⟨σ, hσ⟩ : H)⁻¹ * τ))
  simpa [w, Finset.sum_apply, map_sum] using he

end IsGalois
