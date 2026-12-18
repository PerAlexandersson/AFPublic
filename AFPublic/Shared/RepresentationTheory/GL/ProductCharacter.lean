/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
import TauCeti.RepresentationTheory.ClassicalGroups.UnitaryTrick
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.Basic.Complex.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.Rational

/-!
# Characters of representations of two general linear groups

## Main declarations

* `Representation.isIntertwiningMap_product_of_factors`: intertwine the two factors
  separately to intertwine the product.
* `TauCeti.nonempty_equiv_of_character_diagGL_product_eq`: separately rational
  representations of `GL m × GL n` are determined by their diagonal characters.

This is the product-group unitary argument needed to reconstruct the homogeneous
Cauchy decomposition in companion `prelim-the-three-arm-calculation`, revision
`6b849680`, from the pinned Tau Ceti APIs. We use `UnitaryTrick.lean` at `d91980bd`
for the single-factor rational density theorem, without copying its source.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open Matrix

namespace Representation

variable {k G H V W : Type*} [CommSemiring k] [Monoid G] [Monoid H]
variable [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

/-- The factor actions generate the product action. -/
theorem isIntertwiningMap_product_of_factors
    {ρ : Representation k (G × H) V} {σ : Representation k (G × H) W}
    {f : V →ₗ[k] W}
    (hL : IsIntertwiningMap (ρ.comp (MonoidHom.inl G H))
      (σ.comp (MonoidHom.inl G H)) f)
    (hR : IsIntertwiningMap (ρ.comp (MonoidHom.inr G H))
      (σ.comp (MonoidHom.inr G H)) f) : ρ.IsIntertwiningMap σ f := by
  refine ⟨?_⟩
  rintro ⟨g, h⟩ v
  have he : (g, h) = (g, 1) * (1, h) := by simp
  rw [he, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
  exact (hL.isIntertwining g _).trans (congrArg (σ (g, 1)) (hR.isIntertwining h v))

end Representation

namespace TauCeti

open scoped Matrix.Norms.Operator

variable {m n : ℕ} {V W : Type*} [AddCommGroup V] [Module ℂ V]
variable [AddCommGroup W] [Module ℂ W]
variable {ρ : Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) V}
variable {σ : Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) W}

private def unitaryProductHom :
    Matrix.unitaryGroup (Fin m) ℂ × Matrix.unitaryGroup (Fin n) ℂ →*
      GL (Fin m) ℂ × GL (Fin n) ℂ :=
  MonoidHom.prodMap Unitary.toUnits Unitary.toUnits

private theorem continuous_dual_apply_unitaryProduct
    (hL : IsRationalRep (ρ.comp (MonoidHom.inl _ _)))
    (hR : IsRationalRep (ρ.comp (MonoidHom.inr _ _)))
    (f : Module.Dual ℂ V) (v : V) :
    Continuous fun u : Matrix.unitaryGroup (Fin m) ℂ × Matrix.unitaryGroup (Fin n) ℂ ↦
      f (ρ (unitaryProductHom u) v) := by
  have := hL.finite
  let b := Module.finBasis ℂ V
  have he (u : Matrix.unitaryGroup (Fin m) ℂ × Matrix.unitaryGroup (Fin n) ℂ) :
      f (ρ (unitaryProductHom u) v) = ∑ i,
        b.coord i (ρ (1, Unitary.toUnits u.2) v) *
          f (ρ (Unitary.toUnits u.1, 1) (b i)) := by
    have hp : unitaryProductHom u =
        (Unitary.toUnits u.1, 1) * (1, Unitary.toUnits u.2) := by
      ext <;> simp [unitaryProductHom]
    rw [hp, map_mul, mul_apply_eq_comp]
    conv_lhs => rw [← b.sum_repr (ρ (1, Unitary.toUnits u.2) v)]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  simp_rw [he]
  apply continuous_finsetSum
  intro i _
  exact ((hR.continuous_dual_apply_toUnits (b.coord i) v).comp continuous_snd).mul
    ((hL.continuous_dual_apply_toUnits f (b i)).comp continuous_fst)

/-- Equality on both diagonal tori determines a separately rational product
representation. Rank-zero general linear factors are included. -/
theorem nonempty_equiv_of_character_diagGL_product_eq
    (hρL : IsRationalRep (ρ.comp (MonoidHom.inl _ _)))
    (hρR : IsRationalRep (ρ.comp (MonoidHom.inr _ _)))
    (hσL : IsRationalRep (σ.comp (MonoidHom.inl _ _)))
    (hσR : IsRationalRep (σ.comp (MonoidHom.inr _ _)))
    (hchar : ∀ (s : Fin m → ℂˣ) (t : Fin n → ℂˣ),
      ρ.character (diagGL s, diagGL t) = σ.character (diagGL s, diagGL t)) :
    Nonempty (ρ.Equiv σ) := by
  have := hρL.finite
  have := hσL.finite
  let ρu : Representation ℂ
      (Matrix.unitaryGroup (Fin m) ℂ × Matrix.unitaryGroup (Fin n) ℂ) V :=
    ρ.comp (unitaryProductHom (m := m) (n := n))
  let σu : Representation ℂ
      (Matrix.unitaryGroup (Fin m) ℂ × Matrix.unitaryGroup (Fin n) ℂ) W :=
    σ.comp (unitaryProductHom (m := m) (n := n))
  have : ρu.IsSemisimpleRepresentation :=
    Representation.isSemisimpleRepresentation_of_continuous ρu
      (continuous_dual_apply_unitaryProduct hρL hρR)
  have : σu.IsSemisimpleRepresentation :=
    Representation.isSemisimpleRepresentation_of_continuous σu
      (continuous_dual_apply_unitaryProduct hσL hσR)
  have hcu : ρu.character = σu.character := by
    funext u
    obtain ⟨s, hs⟩ := exists_isConj_unitaryTorusHom u.1
    obtain ⟨t, ht⟩ := exists_isConj_unitaryTorusHom u.2
    obtain ⟨c, hc⟩ := isConj_iff.mp hs
    obtain ⟨d, hd⟩ := isConj_iff.mp ht
    have hcd : (c, d) * u * (c, d)⁻¹ = (unitaryTorusHom (Fin m) s, unitaryTorusHom (Fin n) t) := by
      exact Prod.ext hc hd
    rw [← Representation.char_conj ρu u (c, d), hcd,
      ← Representation.char_conj σu u (c, d), hcd]
    simpa [ρu, σu, unitaryProductHom, Representation.character,
      toUnits_unitaryTorusHom] using hchar _ _
  obtain ⟨e⟩ :=
    Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation ρu σu hcu
  let f := e.toIntertwiningMap
  have hInt : Representation.IsIntertwiningMap ρ σ f.toLinearMap := by
    apply Representation.isIntertwiningMap_product_of_factors
    · apply hρL.isIntertwiningMap_of_comp_toUnits hσL
      refine ⟨?_⟩
      intro u v
      change f.toLinearMap (ρ (Unitary.toUnits u, 1) v) =
        σ (Unitary.toUnits u, 1) (f.toLinearMap v)
      have h := Representation.IntertwiningMap.isIntertwining ρu σu f (u, 1) v
      change f.toLinearMap (ρ (unitaryProductHom (u, 1)) v) =
        σ (unitaryProductHom (u, 1)) (f.toLinearMap v) at h
      simpa only [unitaryProductHom, MonoidHom.coe_prodMap, Prod.map_apply,
        map_one] using h
    · apply hρR.isIntertwiningMap_of_comp_toUnits hσR
      refine ⟨?_⟩
      intro u v
      change f.toLinearMap (ρ (1, Unitary.toUnits u) v) =
        σ (1, Unitary.toUnits u) (f.toLinearMap v)
      have h := Representation.IntertwiningMap.isIntertwining ρu σu f (1, u) v
      change f.toLinearMap (ρ (unitaryProductHom (1, u)) v) =
        σ (unitaryProductHom (1, u)) (f.toLinearMap v) at h
      simpa only [unitaryProductHom, MonoidHom.coe_prodMap, Prod.map_apply,
        map_one] using h
  let g : Representation.IntertwiningMap ρ σ :=
    f.toLinearMap.intertwiningMap_of_isIntertwiningMap ρ σ hInt.isIntertwining
  refine ⟨g.ofBijective ?_⟩
  change Function.Bijective (fun v ↦ f.toLinearMap v)
  have he : (fun v ↦ f.toLinearMap v) = (fun v ↦ e.toLinearEquiv v) := by
    funext v
    exact (e.toLinearEquiv_apply v).symm
  rw [he]
  exact e.toLinearEquiv.bijective

end TauCeti
