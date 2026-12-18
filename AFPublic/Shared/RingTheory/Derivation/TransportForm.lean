/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.Conjugate
public import AFPublic.Shared.RingTheory.Derivation.RegularForm
import all AFPublic.Shared.RingTheory.Derivation.RegularForm

/-! # Transporting regular and closed forms by automorphisms -/

public section

namespace Derivation

variable {k K : Type} [Field k] [Field K] [Algebra k K]

local notation "D" => Derivation ℤ K K
local notation "Ω" => Module.Dual K (Derivation ℤ K K)

private theorem conjugate_cancel (g : K ≃ₐ[k] K) (X : D) :
    conjDeriv g (conjDeriv g.symm X) = X := by
  ext a
  simp only [conjDeriv_apply, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply]

private theorem conjugate_bracket (g : K ≃ₐ[k] K) (X Y : D) :
    ⁅conjDeriv g X, conjDeriv g Y⁆ = conjDeriv g ⁅X, Y⁆ := by
  ext a
  simp only [commutator_apply, conjDeriv_apply, AlgEquiv.symm_apply_apply, map_sub]

/-- Conjugation over the base field transports closed forms on relative derivations. -/
theorem IsClosedFormOn.transport (g : K ≃ₐ[k] K) {α β : Ω}
    (h : IsClosedFormOn (relative k K) α)
    (he : ∀ X ∈ relative k K, β (conjDeriv g X) = g (α X)) :
    IsClosedFormOn (relative k K) β := by
  intro X hx Y hy
  let X' := conjDeriv g.symm X
  let Y' := conjDeriv g.symm Y
  have hx' : X' ∈ relative k K := (conjDeriv_mem_relative g.symm X).mpr hx
  have hy' : Y' ∈ relative k K := (conjDeriv_mem_relative g.symm Y).mpr hy
  have hb : ⁅X', Y'⁆ ∈ relative k K :=
    vertical_bracket (⊥ : IntermediateField k K) X' hx' Y' hy'
  have hgx : conjDeriv g X' = X := conjugate_cancel g X
  have hgy : conjDeriv g Y' = Y := conjugate_cancel g Y
  rw [← hgx, ← hgy, conjugate_bracket, he Y' hy', he X' hx', he _ hb]
  simp only [conjDeriv_apply, AlgEquiv.symm_apply_apply, ← map_sub, h X' hx' Y' hy']

/-- Conjugation over the base field transports regularity along the induced
isomorphisms of discrete valuation rings. -/
theorem RegularForm.transport (g : K ≃ₐ[k] K) {α β : Ω} (h : RegularForm k α)
    (he : ∀ X ∈ relative k K, β (conjDeriv g X) = g (α X)) : RegularForm k β := by
  intro S _ _ X hx hs
  let T := S.comap g.toAlgHom
  let e : T ≃+* S :=
    { toFun := fun a ↦ ⟨g a.val, a.property⟩
      invFun := fun a ↦ ⟨g.symm a.val, by
        change g (g.symm a.val) ∈ S
        rw [AlgEquiv.apply_symm_apply]
        exact a.property⟩
      left_inv := fun a ↦ Subtype.ext (g.symm_apply_apply a.val)
      right_inv := fun a ↦ Subtype.ext (g.apply_symm_apply a.val)
      map_mul' := fun a b ↦ Subtype.ext (map_mul g a.val b.val)
      map_add' := fun a b ↦ Subtype.ext (map_add g a.val b.val) }
  let : IsDiscreteValuationRing T :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm
  let : IsFractionRing T K := IsFractionRing.of_field T K fun z ↦ by
    obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective S (g z)
    refine ⟨e.symm a, e.symm b, ?_⟩
    change z = g.symm a.val / g.symm b.val
    rw [← map_div₀]
    exact (g.symm_apply_apply z).symm.trans (congrArg g.symm hab.symm)
  let Y := conjDeriv g.symm X
  have hy : Y ∈ relative k K := (conjDeriv_mem_relative g.symm X).mpr hx
  have ht (a : T) : Y a.val ∈ T := by
    change g (conjDeriv g.symm X a.val) ∈ S
    rw [conjDeriv_apply, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply]
    exact hs (e a)
  have ha := h T Y hy ht
  change g (α Y) ∈ S at ha
  rwa [← he Y hy, conjugate_cancel] at ha

end Derivation
