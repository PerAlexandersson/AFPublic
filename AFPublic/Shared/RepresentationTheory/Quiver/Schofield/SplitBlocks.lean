/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Basic.Complex.Basic
public import AFPublic.Shared.RepresentationTheory.Quiver.ReverseExtensionSlope
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.TargetZeroProjection
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Split coordinates at a subrepresentation -/

public section

noncomputable section

namespace Quiver.RepSpace

variable {Q : Type} [Quiver.{0} Q] {b : Q → ℕ} {A : CoordRep ℂ Q b}

namespace Subrep

abbrev TopSpace (K : Subrep A) (i : Q) := ↥(K.carrier i)
abbrev BottomSpace (K : Subrep A) (i : Q) := (Fin (b i) → ℂ) ⧸ K.carrier i

/-- Vertex coordinates with fixed inclusion and fixed quotient map. -/
structure VertexSplitting (K : Subrep A) where
  e : ∀ i, (K.TopSpace i × K.BottomSpace i) ≃ₗ[ℂ] (Fin (b i) → ℂ)
  left : ∀ i x, e i (x, 0) = x.val
  right : ∀ i x, (K.carrier i).mkQ (e i x) = x.2

variable (K : Subrep A)

/-- A complement independently at each vertex gives a vertex splitting. -/
theorem exists_vertexSplitting : Nonempty K.VertexSplitting := by
  choose L hL using fun i => (K.carrier i).exists_isCompl
  let f i := (K.carrier i).quotientEquivOfIsCompl (L i) (hL i)
  let e i := ((LinearEquiv.refl ℂ (K.TopSpace i)).prodCongr (f i)).trans
    ((K.carrier i).prodEquivOfIsCompl (L i) (hL i))
  refine ⟨⟨e, ?_, ?_⟩⟩
  · intro i x
    simp [e]
  · intro i x
    change (K.carrier i).mkQ (x.1.val + (f i x.2).val) = x.2
    rw [map_add, show (K.carrier i).mkQ x.1.val = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr x.1.property, zero_add]
    exact (f i).symm_apply_apply _

abbrev Diag := ArrowMaps ℂ Q K.TopSpace K.TopSpace ×
  ArrowMaps ℂ Q K.BottomSpace K.BottomSpace
abbrev Upper := ArrowMaps ℂ Q K.BottomSpace K.TopSpace
abbrev Lower := ArrowMaps ℂ Q K.TopSpace K.BottomSpace
abbrev Shear := VertexMaps ℂ Q K.TopSpace K.BottomSpace
abbrev BlockSpace := K.Diag × K.Upper × K.Lower

/-- The diagonal of the original representation in any vertex splitting. -/
@[expose] def diagonal : K.Diag := (K.restrict, K.quotient)

namespace VertexSplitting

variable {K : Subrep A} (s : K.VertexSplitting)

set_option maxHeartbeats 600000 in
-- Elaborating linearity in the four dependent block spaces exceeds the default limit.
/-- Assemble the four blocks in the original coordinates. -/
@[expose] def assemble : K.BlockSpace →ₗ[ℂ] CoordRep ℂ Q b where
  toFun z i j a := (s.e j).toLinearMap.comp
    ((((z.1.1 i j a).coprod (z.2.1 i j a)).prod
      ((z.2.2 i j a).coprod (z.1.2 i j a))).comp (s.e i).symm.toLinearMap)
  map_add' x y := by
    refine RepSpace.ext fun i j a ↦ LinearMap.ext fun v ↦ ?_
    change s.e j _ = s.e j _ + s.e j _
    rw [← map_add]
    congr 1
    apply Prod.ext <;> simp [add_add_add_comm]
  map_smul' c z := by
    refine RepSpace.ext fun i j a ↦ LinearMap.ext fun v ↦ ?_
    change s.e j _ = c • s.e j _
    rw [← map_smul]
    congr 1
    apply Prod.ext <;> simp [smul_add]

/-- Evaluation on a block vector. -/
theorem assemble_apply (z : K.BlockSpace) (i j : Q) (a : i ⟶ j)
    (x : K.TopSpace i) (y : K.BottomSpace i) :
    s.assemble z i j a (s.e i (x, y)) =
      s.e j (z.1.1 i j a x + z.2.1 i j a y, z.2.2 i j a x + z.1.2 i j a y) := by
  change s.e j ((z.1.1 i j a) _ + (z.2.1 i j a) _, (z.2.2 i j a) _ + (z.1.2 i j a) _) = _
  simp

/-- Test equality on split inputs. -/
theorem ext {B C : CoordRep ℂ Q b}
    (h : ∀ i j (a : i ⟶ j) x y, B i j a (s.e i (x, y)) = C i j a (s.e i (x, y))) :
    B = C := by
  refine RepSpace.ext fun i j a ↦ LinearMap.ext fun v ↦ ?_
  obtain ⟨⟨x, y⟩, rfl⟩ := (s.e i).surjective v
  exact h i j a x y

/-- The arrow matrices in split coordinates. -/
@[expose] def splitArrow (B : CoordRep ℂ Q b) (i j : Q) (a : i ⟶ j) :=
  (s.e j).symm.toLinearMap.comp ((B i j a).comp (s.e i).toLinearMap)

/-- Every representation decomposes into four independent blocks. -/
theorem assemble_surjective : Function.Surjective s.assemble := by
  let D := fun (B : CoordRep ℂ Q b) i j a => s.splitArrow B i j a
  intro B
  let M := D B
  refine ⟨((fun i j a => (LinearMap.fst ℂ _ _).comp ((M i j a).comp (LinearMap.inl ℂ _ _)),
    fun i j a => (LinearMap.snd ℂ _ _).comp ((M i j a).comp (LinearMap.inr ℂ _ _))),
    (fun i j a => (LinearMap.fst ℂ _ _).comp ((M i j a).comp (LinearMap.inr ℂ _ _))),
    (fun i j a => (LinearMap.snd ℂ _ _).comp ((M i j a).comp (LinearMap.inl ℂ _ _)))), ?_⟩
  refine s.ext fun i j a x y ↦ ?_
  rw [assemble_apply]
  apply (s.e j).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change ((M i j a (x, 0)).1 + (M i j a (0, y)).1,
    (M i j a (x, 0)).2 + (M i j a (0, y)).2) = M i j a (x, y)
  change M i j a (x, 0) + M i j a (0, y) = _
  rw [← map_add]
  simp

/-- In the original representation the lower block is zero. -/
theorem exists_upper : ∃ U : K.Upper, A = s.assemble (K.diagonal, U, 0) := by
  let U : K.Upper := fun i j a =>
    (LinearMap.fst ℂ _ _).comp ((s.splitArrow A i j a).comp (LinearMap.inr ℂ _ _))
  refine ⟨U, ?_⟩
  refine s.ext fun i j a x y ↦ ?_
  have hleft : A i j a (s.e i (x, 0)) = s.e j (K.restrict i j a x, 0) := by
    rw [s.left, s.left]
    rfl
  have hright : A i j a (s.e i (0, y)) = s.e j (U i j a y, K.quotient i j a y) := by
    apply (s.e j).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    apply Prod.ext
    · rfl
    · rw [← s.right, LinearEquiv.apply_symm_apply, ← K.quotient_apply, s.right]
  rw [assemble_apply]
  change A i j a (s.e i (x, y)) =
    s.e j (K.restrict i j a x + U i j a y, 0 + K.quotient i j a y)
  have he : s.e i (x, y) = s.e i (x, 0) + s.e i (0, y) := by rw [← map_add]; simp
  rw [he, map_add, hleft, hright, ← map_add]
  simp

/-- Scale the subrepresentation by a unit and fix the quotient. -/
@[expose] def scale (c : ℂˣ) : GaugeGroup ℂ Q (fun i => Fin (b i) → ℂ) :=
  fun i => ((s.e i).symm.trans ((LinearEquiv.smulOfUnit c).prodCongr
    (LinearEquiv.refl ℂ (K.BottomSpace i)))).trans (s.e i)

theorem scale_apply (c : ℂˣ) (i : Q) (x : K.TopSpace i) (y : K.BottomSpace i) :
    s.scale c i (s.e i (x, y)) = s.e i ((c : ℂ) • x, y) := by
  simp only [scale, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

theorem scale_inv_apply (c : ℂˣ) (i : Q) (x : K.TopSpace i) (y : K.BottomSpace i) :
    (s.scale c i).symm (s.e i (x, y)) = s.e i (((c⁻¹ : ℂˣ) : ℂ) • x, y) := by
  apply (s.scale c i).injective
  rw [LinearEquiv.apply_symm_apply, scale_apply, smul_smul]
  simp

/-- The diagonal, upper and lower blocks have scaling exponents zero,
one and minus one. -/
theorem scale_assemble (c : ℂˣ) (D : K.Diag) (U : K.Upper) (Z : K.Lower) :
    s.scale c • s.assemble (D, U, Z) =
      s.assemble (D, (c : ℂ) • U, ((c⁻¹ : ℂˣ) : ℂ) • Z) := by
  refine s.ext fun i j a x y ↦ ?_
  rw [gaugeSmul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, scale_inv_apply, assemble_apply,
    scale_apply, assemble_apply]
  simp [smul_add, smul_smul]

/-- The split representation lies on the affine line obtained by closing
the scaling orbit. -/
theorem orbit : ∃ Y : CoordRep ℂ Q b, ∀ c : ℂˣ,
    s.scale c • A = s.assemble (K.diagonal, 0, 0) + (c : ℂ) • Y := by
  obtain ⟨U, hU⟩ := s.exists_upper
  refine ⟨s.assemble (0, U, 0), fun c => ?_⟩
  calc
    _ = s.scale c • s.assemble (K.diagonal, U, 0) := congrArg (s.scale c • ·) hU
    _ = _ := by
      rw [scale_assemble, ← map_smul, ← map_add]
      simp

/-- Identify the actual nonsplit reverse extensions in the lower block. -/
theorem reverse [Fintype Q] {θ : Q → ℤ}
    (E : MaximalSlopeSubrep θ A) (s : E.subrep.VertexSplitting)
    (Z : E.subrep.Lower)
    (hz : Z ∉ LinearMap.range (homDifferential E.subrep.restrict E.subrep.quotient)) :
    E.IsNonsplitReverse (s.assemble (E.subrep.diagonal, 0, Z)) := by
  let B := s.assemble (E.subrep.diagonal, 0, Z)
  let p := fun i => (LinearMap.fst ℂ _ _).comp (s.e i).symm.toLinearMap
  let q := fun i => (LinearMap.snd ℂ _ _).comp (s.e i).symm.toLinearMap
  have he (i j : Q) (a : i ⟶ j) (v : Fin (b i) → ℂ) :
      (s.e j).symm (B i j a v) =
        (E.subrep.restrict i j a (p i v),
          E.subrep.quotient i j a (q i v) + Z i j a (p i v)) := by
    obtain ⟨⟨x, y⟩, rfl⟩ := (s.e i).surjective v
    unfold B
    rw [assemble_apply, LinearEquiv.symm_apply_apply]
    simp [p, q, diagonal, add_comm]
  have hp : p ∈ homSpace B E.subrep.restrict := by
    rw [mem_homSpace]
    intro i j a
    exact LinearMap.ext fun v ↦ (congrArg Prod.fst (he i j a v)).symm
  refine ⟨Z, ⟨p, hp⟩, q, ?_, ?_, hz⟩
  · intro i x hx hy
    apply (s.e i).symm.injective
    rw [map_zero]
    exact Prod.ext hx hy
  · exact fun i j a x => congrArg Prod.snd (he i j a x)

end VertexSplitting
end Subrep
end Quiver.RepSpace
