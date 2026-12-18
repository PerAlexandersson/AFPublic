/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.PolynomialShear
import AFPublic.Shared.RingTheory.MvPolynomial.SpanningLines
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Transverse slices at split quiver representations -/

public section

noncomputable section

namespace Quiver.RepSpace.Subrep.VertexSplitting

open MvPolynomial Reduction

variable {Q : Type} [Quiver.{0} Q] {b : Q → ℕ} {A : CoordRep ℂ Q b}
  {K : Subrep A} (s : K.VertexSplitting) {N : Submodule ℂ K.Lower}
  {β : Type}

private abbrev Params {K : Subrep A} (N : Submodule ℂ K.Lower) :=
  K.Shear × K.Diag × K.Upper × N

private def plane (N : Submodule ℂ K.Lower) : Params N →ₗ[ℂ] CoordRep ℂ Q b where
  toFun z := s.assemble (z.2.1, z.2.2.1, z.2.2.2.val)
  map_add' x y := by rw [← map_add]; rfl
  map_smul' c x := by rw [← map_smul]; rfl

private def base : CoordRep ℂ Q b := s.assemble (K.diagonal, 0, 0)

private def affine (z : Params N) := s.base + s.plane N z

private theorem affine_eq (z : Params N) :
    s.affine z = s.assemble (K.diagonal + z.2.1, z.2.2.1, z.2.2.2.val) := by
  unfold affine base
  change _ + s.assemble _ = _
  rw [← map_add]
  simp

private def chart (z : Params N) : CoordRep ℂ Q b := s.shear z.1 • s.affine z

private theorem shear_zero (B : CoordRep ℂ Q b) : s.shear 0 • B = B := by
  have he : s.shear 0 = 1 := by
    funext i
    apply LinearEquiv.ext
    intro v
    obtain ⟨⟨x, y⟩, rfl⟩ := (s.e i).surjective v
    rw [shear_apply]
    simp
  rw [he, one_smul]

private theorem chart_zero : s.chart (0 : Params N) = s.base := by
  change s.shear 0 • (s.base + s.plane N 0) = _
  rw [map_zero, add_zero, shear_zero]

private theorem chart_lines
    (hc : IsCompl (LinearMap.range (homDifferential K.restrict K.quotient)) N)
    (Y : CoordRep ℂ Q b) :
    ∃ v w : Params N, ∃ Z U : CoordRep ℂ Q b, Z + U = Y ∧
      (∀ t : ℂ, s.chart (t • v) = s.base + t • Z) ∧
      (∀ t : ℂ, s.chart (t • w) = s.base + t • U) := by
  obtain ⟨⟨D, B, L⟩, rfl⟩ := s.assemble_surjective Y
  let d := homDifferential K.restrict K.quotient
  have hL : L ∈ LinearMap.range d ⊔ N := by rw [hc.sup_eq_top]; trivial
  obtain ⟨_, ⟨r, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp hL
  let w : Params N := (0, D, B, ⟨z, hz⟩)
  refine ⟨(-r, 0, 0, 0), w, s.assemble (0, 0, d r), s.plane N w, ?_, ?_, ?_⟩
  · change _ + s.assemble (D, B, z) = _
    rw [← map_add]
    simp
  · intro t
    rw [chart, affine_eq]
    change s.shear (t • -r) • s.assemble (K.diagonal + t • 0, t • 0, t • (0 : K.Lower)) = _
    rw [smul_zero, smul_zero, smul_zero, add_zero, shear_diagonal, map_smul, map_neg,
      smul_neg, neg_neg, base, ← map_smul s.assemble, ← map_add]
    simp [d]
  · intro t
    change s.shear (t • 0) • (s.base + s.plane N (t • w)) = _
    rw [smul_zero, shear_zero, map_smul]

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
private theorem chart_poly [Finite Q] [Finite β] (T : (β → ℂ) ≃ₗ[ℂ] Params N) :
    ∃ F G : RepVar b → MvPolynomial β ℂ,
      (∀ x, slicePoint F x = s.chart (T x)) ∧ (∀ x, slicePoint G x = s.affine (T x)) := by
  have ha : IsPolynomialFamily (fun x => s.affine (T x)) :=
    (IsPolynomialFamily.const s.base).add
      (IsPolynomialFamily.linear ((s.plane N).comp T.toLinearMap))
  have hr : IsPolynomialFamily (fun x => (T x).1) :=
    IsPolynomialFamily.linear ((LinearMap.fst ℂ _ _).comp T.toLinearMap)
  obtain ⟨G, hG⟩ := exists_slicePoint ha
  obtain ⟨F, hF⟩ := exists_slicePoint (s.polynomial_shear hr ha)
  exact ⟨F, G, hF, hG⟩

open Classical in
private theorem chart_minor [Finite β]
    (hc : IsCompl (LinearMap.range (homDifferential K.restrict K.quotient)) N)
    (T : (β → ℂ) ≃ₗ[ℂ] Params N) (F : RepVar b → MvPolynomial β ℂ)
    (hF : ∀ x, slicePoint F x = s.chart (T x)) :
    ∃ e : RepVar b ↪ β, constantCoeff (polynomialJacobianMinor F e) ≠ 0 := by
  let L : CoordRep ℂ Q b ≃ₗ[ℂ] (RepVar b → ℂ) := arrowCoords b b ℂ
  have he (x : β → ℂ) : (fun i => eval x (F i)) = L (s.chart (T x)) :=
    L.symm_apply_eq.mp (hF x)
  apply exists_minor_of_spanning_lines F (L s.base)
  intro y
  obtain ⟨v, w, Z, U, hz, hv, hw⟩ := s.chart_lines hc (L.symm y)
  refine ⟨T.symm v, T.symm w, L Z, L U, ?_, ?_, ?_⟩
  · rw [← map_add, hz, LinearEquiv.apply_symm_apply]
  · intro t
    rw [he, map_smul, LinearEquiv.apply_symm_apply, hv, map_add, map_smul]
  · intro t
    rw [he, map_smul, LinearEquiv.apply_symm_apply, hw, map_add, map_smul]

section Coordinates

variable {δ ι υ ζ : Type}
  (R : (δ → ℂ) ≃ₗ[ℂ] K.Shear) (D : (ι → ℂ) ≃ₗ[ℂ] K.Diag)
  (U : (υ → ℂ) ≃ₗ[ℂ] K.Upper) (Z : (ζ → ℂ) ≃ₗ[ℂ] N)

private def join {α β V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module ℂ V] [Module ℂ W] (f : (α → ℂ) ≃ₗ[ℂ] V) (g : (β → ℂ) ≃ₗ[ℂ] W) :
    (α ⊕ β → ℂ) ≃ₗ[ℂ] V × W :=
  (LinearEquiv.sumArrowLequivProdArrow α β ℂ ℂ).trans (f.prodCongr g)

private def wt : δ ⊕ ι ⊕ υ ⊕ ζ → ℤ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => -1) (fun _ => 1)))

local notation "T₀" => join R (join D (join U Z))

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
private theorem scale_coords (x : δ ⊕ ι ⊕ υ ⊕ ζ → ℂ) :
    s.affine (T₀ (fun j => (2 : ℂ) ^ wt j * x j)) =
      s.scale half • s.affine (T₀ x) := by
  let d := fun i : ι => x (.inr (.inl i))
  let u := fun i : υ => x (.inr (.inr (.inl i)))
  let z := fun i : ζ => x (.inr (.inr (.inr i)))
  let y := fun j => (2 : ℂ) ^ wt j * x j
  have hd : (fun i : ι => y (.inr (.inl i))) = d := by funext i; simp [y, wt, d]
  have hu : (fun i : υ => y (.inr (.inr (.inl i)))) = (half : ℂ) • u := by
    funext i
    simp [y, wt, u]
  have hz : (fun i : ζ => y (.inr (.inr (.inr i)))) = ((half⁻¹ : ℂˣ) : ℂ) • z := by
    funext i
    simp [y, wt, z]
  rw [affine_eq, affine_eq, scale_assemble]
  change s.assemble (K.diagonal + D (fun i => y (.inr (.inl i))),
    U (fun i => y (.inr (.inr (.inl i)))), (Z (fun i => y (.inr (.inr (.inr i))))).val) =
    s.assemble (K.diagonal + D d, (half : ℂ) • U u, ((half⁻¹ : ℂˣ) : ℂ) • (Z z).val)
  rw [hd, hu, hz, map_smul, map_smul]
  rfl

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
private theorem positive_coords (x : δ ⊕ ι ⊕ υ ⊕ ζ → ℂ) (hx : x ≠ 0)
    (hw : ∀ j, wt j ≤ 0 → x j = 0) :
    (T₀ x).2.1 = 0 ∧ (T₀ x).2.2.1 = 0 ∧ (T₀ x).2.2.2 ≠ 0 := by
  have hr : (fun i : δ => x (.inl i)) = 0 := funext fun _ => hw _ le_rfl
  have hd : (fun i : ι => x (.inr (.inl i))) = 0 := funext fun _ => hw _ le_rfl
  have hu : (fun i : υ => x (.inr (.inr (.inl i)))) = 0 :=
    funext fun _ => hw _ (by norm_num [wt])
  refine ⟨(congrArg D hd).trans (map_zero D), (congrArg U hu).trans (map_zero U), ?_⟩
  intro he
  apply hx
  apply (T₀).injective
  rw [map_zero]
  exact Prod.ext ((congrArg R hr).trans (map_zero R))
    (Prod.ext ((congrArg D hd).trans (map_zero D))
      (Prod.ext ((congrArg U hu).trans (map_zero U)) he))

end Coordinates

set_option maxHeartbeats 800000 in
-- The chart carries four dependent coordinate families and two gauge actions.
/-- The split slice exists whenever the chosen block has positive Euler weight. -/
theorem exists_equivariantSlice (a : Q → ℕ) {θ : Q → ℤ} (E : MaximalSlopeSubrep θ A)
    (hp : 0 < weight (coordLeftEulerWeight a) E.subrep.dimensionVector) :
    Nonempty (EquivariantSlice a E) := by
  classical
  obtain ⟨s⟩ := E.subrep.exists_vertexSplitting
  obtain ⟨N, hc⟩ := (LinearMap.range
    (homDifferential E.subrep.restrict E.subrep.quotient)).exists_isCompl
  let R := (Module.finBasis ℂ E.subrep.Shear).equivFun.symm
  let D := (Module.finBasis ℂ E.subrep.Diag).equivFun.symm
  let U := (Module.finBasis ℂ E.subrep.Upper).equivFun.symm
  let Z := (Module.finBasis ℂ N).equivFun.symm
  let T := join R (join D (join U Z))
  obtain ⟨F, G, hF, hG⟩ := s.chart_poly T
  obtain ⟨e, he⟩ := s.chart_minor hc T F hF
  refine ⟨⟨_, _, inferInstance, F, G, e, he, ?_, ?_, wt, ?_,
    s.scale half, s.scale_quadratic, s.inverse_quadratic, _, hp, s.character_scale a, ?_, ?_⟩⟩
  · obtain ⟨Y, hY⟩ := s.orbit
    let L : CoordRep ℂ Q b ≃ₗ[ℂ] (RepVar b → ℂ) := arrowCoords b b ℂ
    have hz : (fun i => constantCoeff (F i)) = L s.base := by
      have h := hF 0
      rw [map_zero, chart_zero] at h
      rw [← eval_zero]
      exact L.symm_apply_eq.mp h
    refine ⟨L Y, fun t => ⟨s.scale t, ?_⟩⟩
    change L _ = _
    rw [hY, map_add, map_smul, hz]
    rfl
  · intro t
    refine ⟨s.shear (R t), s.character_shear a _, fun x => ?_⟩
    rw [hF, hG]
    rfl
  · rintro (_ | _ | _ | _) <;> norm_num [wt]
  · intro x
    rw [hG, hG]
    exact s.scale_coords R D U Z x
  · intro x hx hw
    obtain ⟨hd, hu, hz⟩ := positive_coords R D U Z x hx hw
    rw [hG, affine_eq, show (T x).2.1 = 0 from hd, add_zero, show (T x).2.2.1 = 0 from hu]
    apply reverse E s
    intro hm
    exact hz (Subtype.ext (Submodule.disjoint_def.mp hc.disjoint _ hm (T x).2.2.2.property))

end Quiver.RepSpace.Subrep.VertexSplitting
