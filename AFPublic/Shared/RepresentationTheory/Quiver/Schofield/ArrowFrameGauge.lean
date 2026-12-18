/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Basic.Complex.Basic
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ExtensionTrace
import all AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ExtensionTrace

/-! # The arrow frame in the square gauge law -/

public section

namespace Quiver.RepSpace

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a b : Q → ℕ}

open Classical in
/-- The left frame matrix of the Hom differential in arrow coordinates. -/
@[expose] noncomputable def arrowFrameGauge (a : Q → ℕ)
    (g : GaugeGroup ℂ Q (fun i ↦ Fin (b i) → ℂ)) : Matrix (AIdx a b) (AIdx a b) ℂ :=
  let f := arrowCoords a b ℂ
  let u : GaugeGroup ℂ Q (fun i ↦ Fin (a i) → ℂ) := 1
  LinearMap.toMatrix'
    ((f.toLinearMap.comp (arrowChange u⁻¹ g).toLinearMap).comp f.symm.toLinearMap)

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
private theorem arrowChange_gauge_one
    (X : ArrowMaps ℂ Q (fun i ↦ Fin (a i) → ℂ) (fun i ↦ Fin (b i) → ℂ)) :
    arrowChange (1 : GaugeGroup ℂ Q (fun i ↦ Fin (a i) → ℂ)) 1 X = X := by
  funext i j e
  refine LinearMap.ext fun x ↦ ?_
  rfl

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
private theorem arrowChange_gauge_mul
    (g h : GaugeGroup ℂ Q (fun i ↦ Fin (b i) → ℂ))
    (X : ArrowMaps ℂ Q (fun i ↦ Fin (a i) → ℂ) (fun i ↦ Fin (b i) → ℂ)) :
    arrowChange (1 : GaugeGroup ℂ Q (fun i ↦ Fin (a i) → ℂ)) (g * h) X =
      arrowChange 1 g (arrowChange 1 h X) := by
  funext i j e
  refine LinearMap.ext fun x ↦ ?_
  rfl

open Classical in
@[simp]
theorem arrowFrameGauge_one (a b : Q → ℕ) :
    arrowFrameGauge a (1 : GaugeGroup ℂ Q (fun i ↦ Fin (b i) → ℂ)) = 1 := by
  rw [arrowFrameGauge, ← LinearMap.toMatrix'_id]
  apply congrArg LinearMap.toMatrix'
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, inv_one, arrowChange_gauge_one,
    LinearEquiv.apply_symm_apply, LinearMap.id_apply]

open Classical in
theorem arrowFrameGauge_mul (a : Q → ℕ) (g h : GaugeGroup ℂ Q (fun i ↦ Fin (b i) → ℂ)) :
    arrowFrameGauge a (g * h) = arrowFrameGauge a g * arrowFrameGauge a h := by
  rw [arrowFrameGauge, arrowFrameGauge, arrowFrameGauge, ← LinearMap.toMatrix'_comp]
  apply congrArg LinearMap.toMatrix'
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, inv_one,
    LinearEquiv.symm_apply_apply, arrowChange_gauge_mul]

open Classical in
/-- The column of the frame matrix is the gauge action on that coordinate basis vector. -/
theorem arrowFrameGauge_apply (g : GaugeGroup ℂ Q (fun i ↦ Fin (b i) → ℂ))
    (i j : AIdx a b) : arrowFrameGauge a g i j =
      (g i.1.2.1 (fun t ↦ if (⟨i.1, t, i.2.2⟩ : AIdx a b) = j then 1 else 0)) i.2.1 := by
  rw [arrowFrameGauge, LinearMap.toMatrix'_apply]
  let F := (arrowCoords a b ℂ).symm (Pi.single j 1)
  let u : GaugeGroup ℂ Q (fun i ↦ Fin (a i) → ℂ) := 1
  change LinearMap.toMatrix' (arrowChange u⁻¹ g F i.1.1 i.1.2.1 i.1.2.2) i.2.1 i.2.2 = _
  rw [LinearMap.toMatrix'_apply, arrowChange_apply]
  change g i.1.2.1 (F i.1.1 i.1.2.1 i.1.2.2 (Pi.single i.2.2 1)) i.2.1 = _
  have hF : F i.1.1 i.1.2.1 i.1.2.2 (Pi.single i.2.2 1) =
      fun t ↦ if (⟨i.1, t, i.2.2⟩ : AIdx a b) = j then 1 else 0 := by
    let M : Matrix (Fin (b i.1.2.1)) (Fin (a i.1.1)) ℂ := Matrix.of fun r s ↦
      (Pi.single j 1 : AIdx a b → ℂ) ⟨i.1, r, s⟩
    change Matrix.toLin' M (Pi.single i.2.2 1) = _
    rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
    funext t
    simp only [Matrix.col_apply, M, Matrix.of_apply, Pi.single_apply]
  rw [hF]

open Classical in
/-- The square gauge law with the left matrix fixed to the arrow frame action. -/
theorem arrowFrameGauge_quadratic (τ : AIdx a b ≃ VIdx a b)
    (g : GaugeGroup ℂ Q (fun i ↦ Fin (b i) → ℂ)) :
    let L := arrowFrameGauge a g
    ∃ P : Matrix (AIdx a b) (AIdx a b) ℂ, L.det * P.det = χ_right a g ∧
      (∀ (U : CoordRep ℂ Q a) (W : CoordRep ℂ Q b),
        (diffMatrix U (g • W)).submatrix id τ = L * (diffMatrix U W).submatrix id τ * P) ∧
      (∀ p q : ℂ, (∀ i x, g i (g i x) = p • g i x - q • x) →
        L * L = p • L - q • 1) ∧
      (∀ p q : ℂ, (∀ i x, g⁻¹ i (g⁻¹ i x) = p • g⁻¹ i x - q • x) →
        P * P = p • P - q • 1) := by
  let e := (vertexCoords a b ℂ).trans (LinearEquiv.funCongrLeft ℂ ℂ τ)
  let u : GaugeGroup ℂ Q (fun i ↦ Fin (a i) → ℂ) := 1
  let P := (e.toLinearMap.comp (familyChange u g⁻¹).toLinearMap).comp e.symm.toLinearMap
  have h := square_gauge_coordinates τ g
  refine ⟨LinearMap.toMatrix' P, h.1, h.2, ?_, ?_⟩
  · intro p q hg
    apply quadratic_matrix (arrowCoords a b ℂ) (arrowChange u⁻¹ g)
    intro X
    funext i j r
    exact LinearMap.ext fun x ↦ hg j (X i j r x)
  · intro p q hg
    apply quadratic_matrix e (familyChange u g⁻¹)
    intro X
    funext i
    exact LinearMap.ext fun x ↦ hg i (X i x)

end Quiver.RepSpace
