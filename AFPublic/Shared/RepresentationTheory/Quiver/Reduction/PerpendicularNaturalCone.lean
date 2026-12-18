/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalSchurStability
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularDimensionTransport
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularSimpleSums
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularSimpleDimensions
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalStability
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The full natural cone for the actual fixed exceptional object

## Main declarations

* `exists_fixed_perpendicular_of_generic`: alignment with a fixed stable object.
* `PerpendicularBasicPresentation.simpleDimensionMap_image_nat_iff_perp`: the exact natural cone.

Source: companion revision 6b849680, `models-proposition-1`, dimension-lattice paragraph;
blueprint issue142-7602757830, section 6.1. We intersect actual generic loci, use the proved
Schur-rigid stability weight and transport actual isomorphisms. No dense-orbit input is assumed.
-/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [IsAlgClosed k] [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]
variable {e : Q → ℕ} (E : CoordRep k Q e)

/-- Generic perpendicularity can be realized against the fixed stable exceptional source,
using two stable objects of self-Euler one and an actual nonzero morphism between them. -/
theorem exists_fixed_perpendicular_of_generic {θ : Q → ℤ}
    (hE : IsDimensionStable θ E)
    (hee : eulerForm Q (fun v ↦ (e v : ℤ)) (fun v ↦ (e v : ℤ)) = 1)
    (d : Q → ℕ) (hH : genericHom e d k = 0) (hExt : genericExt e d k = 0) :
    ∃ B : CoordRep k Q d, Subsingleton (homSpace E B) ∧ Subsingleton (extSpace E B) := by
  have hpair := (generically_homDimension_eq e d k).and (generically_extDimension_eq e d k)
  have hs := generically_isDimensionStable_of_exists e θ ⟨E, hE⟩
  obtain ⟨x, hxstable, hxpair⟩ := (hs.and hpair.sum_elim).exists_point
  obtain ⟨y, hyH, hyExt⟩ := hxpair.exists_point
  let E' : CoordRep k Q e := (arrowCoords e e k).symm x
  let B : CoordRep k Q d := (arrowCoords d d k).symm y
  have hp : coords E' B = Sum.elim x y := by simp [coords, E', B]
  have hH' : Module.finrank k (homSpace E' B) = 0 := by
    rw [← homDimension_coords, hp]
    exact hyH.trans hH
  have hExt' : Module.finrank k (extSpace E' B) = 0 := by
    rw [← extDimension_coords, hp]
    exact hyExt.trans hExt
  have hpos : 0 < Module.finrank k (homSpace E E') := by
    have h := finrank_homSpace_sub_finrank_extSpace E E'
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    rw [hee] at h
    lia
  obtain ⟨f, hf⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k)).mp hpos
  obtain ⟨s, hs⟩ := exists_equiv_of_ne_zero_of_isDimensionStable hE hxstable f hf
  have htrans : transport s E = E' := by
    refine Quiver.RepSpace.ext fun i j c ↦ LinearMap.ext fun z ↦ ?_
    change s j (E i j c ((s i).symm z)) = E' i j c z
    simpa using (LinearMap.congr_fun (hs i j c) ((s i).symm z)).symm
  have hB : transport (fun v ↦ LinearEquiv.refl k (Fin (d v) → k)) B = B :=
    Quiver.RepSpace.ext fun _ _ _ ↦ rfl
  have hhom := (homSpaceTransport s
    (fun v ↦ LinearEquiv.refl k (Fin (d v) → k)) E B).finrank_eq
  have hext := finrank_extSpace_transport s
    (fun v ↦ LinearEquiv.refl k (Fin (d v) → k)) E B
  rw [htrans, hB, hH'] at hhom
  rw [htrans, hB, hExt'] at hext
  exact ⟨B, (Module.finrank_zero_iff (R := k)).mp hhom,
    (Module.finrank_zero_iff (R := k)).mp hext⟩

namespace PerpendicularBasicPresentation

variable {E} {T : ∀ v, UniversalProjectiveExtension E v} (P : PerpendicularBasicPresentation E T)
variable (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
  Subsingleton (extSpace E (T v).total)) {height : Q → ℕ} (hQ : IsAcyclicBy height)

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- The nonnegative image is exactly the generic perpendicular cone, with the fixed object
alignment proved using its explicit Schur-rigid stability weight. -/
theorem simpleDimensionMap_image_nat_iff_perp [∀ i j : Q, Finite (i ⟶ j)] (he : e ≠ 0)
    (hEnd : Module.finrank k (homSpace E E) = 1) (hExt : Subsingleton (extSpace E E))
    (d : Q → ℕ) : d ∈ Set.range (P.simpleDimensionMap hT hQ) ↔
      genericHom e d k = 0 ∧ genericExt e d k = 0 := by
  let _ : ∀ i j : Q, Fintype (i ⟶ j) := fun i j ↦ Fintype.ofFinite _
  constructor
  · rintro ⟨x, rfl⟩
    have hF : Fintype.ofFinite Q = (inferInstance : Fintype Q) := Subsingleton.elim _ _
    have H := P.simpleDimensionMap_generic_perp hT hQ x
    have hG := congrArg (fun I : Fintype Q ↦
      @genericHom Q _ e (P.simpleDimensionMap hT hQ x) k _ I) hF
    have hX := congrArg (fun I : Fintype Q ↦
      @genericExt Q _ e (P.simpleDimensionMap hT hQ x) k _ I) hF
    exact ⟨hG.symm.trans H.1, hX.symm.trans H.2⟩
  · intro hd
    have hstable := isDimensionStable_of_schur_rigid E he hEnd hExt
    have hee : eulerForm Q (fun v ↦ (e v : ℤ)) (fun v ↦ (e v : ℤ)) = 1 := by
      let := hExt
      have h := finrank_homSpace_sub_finrank_extSpace E E
      simpa only [hEnd, Module.finrank_zero_of_subsingleton, Nat.cast_zero, Nat.cast_one,
        sub_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using h.symm
    obtain ⟨B, hBH, hBE⟩ := exists_fixed_perpendicular_of_generic E hstable hee d hd.1 hd.2
    let X : PerpendicularRepresentation E := ⟨d, B, hBH, hBE⟩
    exact ⟨P.transportDimension hT hQ X, P.simpleDimensionMap_transportDimension hT hQ X⟩

end PerpendicularBasicPresentation

end Quiver.RepSpace.Reduction
