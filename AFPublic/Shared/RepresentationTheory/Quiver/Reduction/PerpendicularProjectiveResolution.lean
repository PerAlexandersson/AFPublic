/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularSubobjects
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularGenerator
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SupportVanishing
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularProjectives
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.GeneratorHomFaithful

/-! # Actual finite projective resolutions in the perpendicular category -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Quiver.{0} Q]
variable {e : Q → ℕ} (E : CoordRep k Q e)

/-- A concrete finite coordinate object projective inside E-perp. -/
structure PerpendicularProjectiveObject where
  dimension : Q → ℕ
  representation : CoordRep k Q dimension
  hom_zero : Subsingleton (homSpace E representation)
  ext_zero : Subsingleton (extSpace E representation)
  relative_projective : ∀ (b : Q → ℕ) (B : CoordRep k Q b),
    Subsingleton (homSpace E B) → Subsingleton (extSpace E B) →
      Subsingleton (extSpace representation B)

/-- A projective epimorphism, without a minimality assertion. -/
structure PerpendicularProjectiveCover {b : Q → ℕ} (B : CoordRep k Q b) where
  object : PerpendicularProjectiveObject E
  projection : homSpace object.representation B
  surjective : ∀ i, Function.Surjective (projection.val i)

/-- A genuine short exact projective resolution of an actual perpendicular object. -/
structure PerpendicularProjectiveResolution {b : Q → ℕ} (B : CoordRep k Q b) where
  first : PerpendicularProjectiveObject E
  zeroth : PerpendicularProjectiveObject E
  inclusion : homSpace first.representation zeroth.representation
  projection : homSpace zeroth.representation B
  injective : ∀ i, Function.Injective (inclusion.val i)
  surjective : ∀ i, Function.Surjective (projection.val i)
  exact : ∀ i, Function.Exact (inclusion.val i) (projection.val i)

variable [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]

section Coordinates

variable {V : Q → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable [∀ i, FiniteDimensional k (V i)]

/-- Standard finite coordinates on any finite vertex-space family. -/
def finiteVertexCoordinates (i : Q) : V i ≃ₗ[k] (Fin (Module.finrank k (V i)) → k) :=
  LinearEquiv.ofFinrankEq _ _ (by simp)

/-- Changing finite coordinates preserves the actual perpendicularity conditions. -/
theorem perpendicular_transport_coordinates (A : RepSpace k Q V) {d : Q → ℕ}
    (s : ∀ i, V i ≃ₗ[k] (Fin (d i) → k))
    (hH : Subsingleton (homSpace E A)) (hExt : Subsingleton (extSpace E A)) :
    Subsingleton (homSpace E (transport s A)) ∧ Subsingleton (extSpace E (transport s A)) := by
  let _ := hH
  let _ := hExt
  have h := homSpaceTransport (fun i ↦ LinearEquiv.refl k (Fin (e i) → k)) s E A
  change homSpace E A ≃ₗ[k] homSpace E (transport s A) at h
  refine ⟨h.symm.injective.subsingleton, ?_⟩
  have hd := finrank_extSpace_transport
    (fun i ↦ LinearEquiv.refl k (Fin (e i) → k)) s E A
  change Module.finrank k (extSpace E A) = Module.finrank k (extSpace E (transport s A)) at hd
  apply (Module.finrank_zero_iff (R := k)).mp
  rw [← hd]
  exact Module.finrank_zero_of_subsingleton

/-- Relative projectivity is also preserved under the actual coordinate isomorphism. -/
theorem relative_projective_transport_coordinates (A : RepSpace k Q V) {d : Q → ℕ}
    (s : ∀ i, V i ≃ₗ[k] (Fin (d i) → k))
    (hP : ∀ (b : Q → ℕ) (B : CoordRep k Q b),
      Subsingleton (homSpace E B) → Subsingleton (extSpace E B) →
        Subsingleton (extSpace A B)) :
    ∀ (b : Q → ℕ) (B : CoordRep k Q b),
      Subsingleton (homSpace E B) → Subsingleton (extSpace E B) →
        Subsingleton (extSpace (transport s A) B) := by
  intro b B hH hExt
  let _ := hP b B hH hExt
  have hd := finrank_extSpace_transport s
    (fun i ↦ LinearEquiv.refl k (Fin (b i) → k)) A B
  change Module.finrank k (extSpace A B) = Module.finrank k (extSpace (transport s A) B) at hd
  apply (Module.finrank_zero_iff (R := k)).mp
  rw [← hd]
  exact Module.finrank_zero_of_subsingleton

end Coordinates

variable (T : ∀ v, UniversalProjectiveExtension E v)
variable (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
  Subsingleton (extSpace E (T v).total))
variable {height : Q → ℕ} (hQ : IsAcyclicBy height)

include T hT hQ

/-- The finite-sum generator gives an actual projective epimorphism in coordinates. -/
theorem exists_perpendicular_projective_cover {b : Q → ℕ} (B : CoordRep k Q b)
    (hH : Subsingleton (homSpace E B)) (hExt : Subsingleton (extSpace E B)) :
    Nonempty (PerpendicularProjectiveCover E B) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let I := Σ v, Fin (b v)
  let G := piRep (fun i : I ↦ (T i.1).total)
  obtain ⟨hGH, hGE, _, f, hf⟩ := perpendicularGenerator_properties hQ E T hT B hH hExt
  let s (i : Q) := finiteVertexCoordinates (k := k)
    (V := fun i ↦ ∀ t : I, Fin ((T t.1).q i) → k) i
  have hperp := perpendicular_transport_coordinates E G s hGH hGE
  have hproj : ∀ (d : Q → ℕ) (M : CoordRep k Q d),
      Subsingleton (homSpace E M) → Subsingleton (extSpace E M) →
        Subsingleton (extSpace G M) := by
    intro d M hMH hME
    apply (Module.finrank_zero_iff (R := k)).mp
    rw [finrank_extSpace_pi_source]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    let _ (i : Q) : Finite (Path t.1 i) := finite_paths_of_height hQ t.1 i
    let _ := (T t.1).ext_subsingleton M hMH hME
    exact Module.finrank_zero_of_subsingleton
  let P : PerpendicularProjectiveObject E := {
    dimension := fun i ↦ Module.finrank k (∀ t : I, Fin ((T t.1).q i) → k)
    representation := transport s G
    hom_zero := hperp.1
    ext_zero := hperp.2
    relative_projective := relative_projective_transport_coordinates E G s hproj }
  let p := homSpaceTransport s (fun i ↦ LinearEquiv.refl k (Fin (b i) → k)) G B f
  refine ⟨⟨P, p, fun i ↦ ?_⟩⟩
  change Function.Surjective (fun x ↦ f.val i ((s i).symm x))
  exact (hf i).comp (s i).symm.surjective

/-- Every perpendicular object has a short exact projective resolution of length one.
The first projective is the actual kernel of the constructed cover, in finite coordinates. -/
theorem exists_perpendicular_projective_resolution {b : Q → ℕ} (B : CoordRep k Q b)
    (hH : Subsingleton (homSpace E B)) (hExt : Subsingleton (extSpace E B)) :
    Nonempty (PerpendicularProjectiveResolution E B) := by
  obtain ⟨C⟩ := exists_perpendicular_projective_cover E T hT hQ B hH hExt
  let K := Subrep.ker C.projection
  have hker := (perpendicular_kernel_range_quotient E C.object.representation B C.projection
    C.object.hom_zero C.object.ext_zero hH hExt).1
  let s (i : Q) := finiteVertexCoordinates (k := k) (V := fun i ↦ K.carrier i) i
  have hperp := perpendicular_transport_coordinates E K.restrict s hker.1 hker.2
  have hproj : ∀ (d : Q → ℕ) (M : CoordRep k Q d),
      Subsingleton (homSpace E M) → Subsingleton (extSpace E M) →
        Subsingleton (extSpace K.restrict M) :=
    fun d M hMH hME ↦ subsingleton_extSpace_restrict (C.object.relative_projective d M hMH hME) K
  let P : PerpendicularProjectiveObject E := {
    dimension := fun i ↦ Module.finrank k (K.carrier i)
    representation := transport s K.restrict
    hom_zero := hperp.1
    ext_zero := hperp.2
    relative_projective := relative_projective_transport_coordinates E K.restrict s hproj }
  let j := homSpaceTransport s
    (fun i ↦ LinearEquiv.refl k (Fin (C.object.dimension i) → k))
    K.restrict C.object.representation K.inclusion
  refine ⟨⟨P, C.object, j, C.projection, fun i ↦ ?_, C.surjective, fun i x ↦ ?_⟩⟩
  · change Function.Injective (fun x ↦ ((s i).symm x : Fin (C.object.dimension i) → k))
    exact Subtype.val_injective.comp (s i).symm.injective
  · constructor
    · intro hx
      let y : K.carrier i := ⟨x, hx⟩
      refine ⟨s i y, ?_⟩
      change ((s i).symm (s i y) : Fin (C.object.dimension i) → k) = x
      rw [(s i).symm_apply_apply]
    · rintro ⟨y, rfl⟩
      exact ((s i).symm y).property

end Quiver.RepSpace.Reduction
