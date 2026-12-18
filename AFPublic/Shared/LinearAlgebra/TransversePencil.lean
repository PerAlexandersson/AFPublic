/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# A diagonal form for a transverse pencil

A map in a two-dimensional pencil and a transverse value of another map give two
independent output vectors. Subtracting their coordinates from the second map and the
first input removes both cross terms.
-/

public section

namespace LinearMap

open Module

variable {k U V W : Type*} [Field k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- A transverse value on the kernel of a nonzero pencil map gives diagonal values in
appropriate bases of the pencil and its target. -/
theorem diagonalize_transverse (L : U →ₗ[k] V →ₗ[k] W)
    (hu : finrank k U = 2) (hw : finrank k W = 2) (f g : U) (v : V)
    (hz : L f v = 0) (hn : L f ≠ 0) (hg : L g v ∉ range (L f)) :
    ∃ (B : Basis (Fin 2) k U) (C : Basis (Fin 2) k W) (u v : V),
      L (B 0) u = C 0 ∧ L (B 1) u = 0 ∧ L (B 0) v = 0 ∧ L (B 1) v = C 1 := by
  obtain ⟨u, hfu⟩ : ∃ u : V, L f u ≠ 0 := by
    by_contra! he
    exact hn (LinearMap.ext fun u ↦ he u)
  have hgv : L g v ≠ 0 := fun he ↦ hg (he ▸ Submodule.zero_mem _)
  let w : Fin 2 → W := Fin.cons (L f u) fun _ ↦ L g v
  have hwi : LinearIndependent k w := by
    apply linearIndependent_fin2.mpr
    change L g v ≠ 0 ∧ ∀ a : k, a • L g v ≠ L f u
    refine ⟨hgv, fun a ha ↦ hg ?_⟩
    have ha₀ : a ≠ 0 := fun he ↦ hfu (by simpa only [he, zero_smul] using ha.symm)
    refine ⟨a⁻¹ • u, ?_⟩
    rw [map_smul, ← ha, smul_smul, inv_mul_cancel₀ ha₀, one_smul]
  have hwcard : Fintype.card (Fin 2) = finrank k W := by rw [Fintype.card_fin, hw]
  let C := basisOfLinearIndependentOfCardEqFinrank hwi hwcard
  have hC : ⇑C = w := coe_basisOfLinearIndependentOfCardEqFinrank hwi hwcard
  have hC₀ : C 0 = L f u := congrFun hC 0
  have hC₁ : C 1 = L g v := congrFun hC 1
  let a := C.repr (L g u) 0
  let b := C.repr (L g u) 1
  have hab : a • L f u + b • L g v = L g u := by
    have he := C.sum_repr (L g u)
    rwa [Fin.sum_univ_two, hC₀, hC₁] at he
  let g' := g - a • f
  let u' := u - b • v
  have hgv' : L g' v = L g v := by simp [g', hz]
  have hfu' : L f u' = L f u := by simp [u', hz]
  have hgu' : L g' u = b • L g v := by
    rw [show L g' u = L g u - a • L f u by simp [g'], ← hab, add_sub_cancel_left]
  have hcross : L g' u' = 0 := by simp [u', hgu', hgv']
  let p : Fin 2 → U := Fin.cons f fun _ ↦ g'
  have hpi : LinearIndependent k p := by
    apply linearIndependent_fin2.mpr
    change g' ≠ 0 ∧ ∀ d : k, d • g' ≠ f
    constructor
    · intro he
      exact hgv (by rw [← hgv', he, map_zero, LinearMap.zero_apply])
    · intro d hd
      have he := congrArg (fun x : U ↦ L x v) hd
      change L (d • g') v = L f v at he
      rw [map_smul, LinearMap.smul_apply, hgv', hz] at he
      rcases smul_eq_zero.mp he with h₀ | h₀
      · exact hn (by rw [← hd, h₀, zero_smul, map_zero])
      · exact hgv h₀
  have hucard : Fintype.card (Fin 2) = finrank k U := by rw [Fintype.card_fin, hu]
  let B := basisOfLinearIndependentOfCardEqFinrank hpi hucard
  have hB : ⇑B = p := coe_basisOfLinearIndependentOfCardEqFinrank hpi hucard
  have hB₀ : B 0 = f := congrFun hB 0
  have hB₁ : B 1 = g' := congrFun hB 1
  exact ⟨B, C, u', v, by rw [hB₀, hfu', hC₀], by rw [hB₁, hcross], by rw [hB₀, hz],
    by rw [hB₁, hgv', hC₁]⟩

end LinearMap
