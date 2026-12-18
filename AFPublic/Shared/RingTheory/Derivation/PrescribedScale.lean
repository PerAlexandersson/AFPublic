/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.FrameScaling
import all AFPublic.Shared.RingTheory.Derivation.FrameScaling

/-! # Extending a line with a prescribed scale on the first chart -/

public section

namespace Derivation.LineFrame

variable {E : Type} [Field E] {S T U V W P : Subring E} {A B : LineFrame E}

/-- The dual test for the contraction applies to its own integral generators. -/
theorem Contracts.self (a : A.Contracts B S T) : B.Compatible B S := by
  have h (i j) := a.dual _ (a.integral j) (fun l ↦ a.generic.1 l j) i
  exact ⟨h, h⟩

/-- If the first generators already clear at a given scale, contract at exactly
that scale. All original generators remain in the extended module on that chart.
The same denominator controls the new generators. -/
theorem extend_prescribed (o : Overlap S T W P) (u : Overlap U V W P) (hwp : W ≤ P)
    (lift : ∀ C : LineFrame E, C.Compatible C T → (∀ i, C.w i ∈ T) → ∃ D, C.Contracts D S T)
    (lift' : ∀ C : LineFrame E, C.Compatible C V → (∀ i, C.w i ∈ V) → ∃ D, C.Contracts D U V)
    (ha : A.Compatible A T) (hb : B.Compatible B V) (hab : A.Compatible B P)
    {c : E} (hc : c ≠ 0) (hA : ∀ i, c * A.w i ∈ S) (hB : ∀ j, c * B.w j ∈ P) :
    ∃ A' B' : LineFrame E, A.Compatible A' T ∧ B.Compatible B' V ∧ A'.Compatible B' W ∧
      A'.Compatible A' S ∧ B'.Compatible B' U ∧
      (∀ i j, A'.z i * A.w j ∈ S) ∧ ∀ i, c * A'.w i ∈ S := by
  have unit (R : Subring E) (x : E) (hx : x ≠ 0) : x⁻¹ * x ∈ R := by
    rw [inv_mul_cancel₀ hx]
    exact R.one_mem
  have h := ha.scale hc hc (unit T c hc) (unit T c hc)
  obtain ⟨D, hD⟩ := lift (A.scale c hc) h (fun i ↦ o.incl (hA i))
  obtain ⟨e, he, hec, hei, H, hH⟩ := scale_on_chart u lift' hb hc hB
  have h₁ : c⁻¹ * (e * c) ∈ W := by
    rwa [mul_left_comm, inv_mul_cancel₀ hc, mul_one]
  have h₂ : (e * c)⁻¹ * c ∈ W := by
    rwa [mul_inv, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  have hDH := hD.compatible hH o u (hab.scale hc hec (hwp h₁) (hwp h₂))
  refine ⟨_, _, unscale hc hD.generic, unscale hec hH.generic,
    hDH.scale (inv_ne_zero hc) (inv_ne_zero hec) ?_ ?_,
    hD.self.scale _ _ (unit S _ (inv_ne_zero hc)) (unit S _ (inv_ne_zero hc)),
    hH.self.scale _ _ (unit U _ (inv_ne_zero hec)) (unit U _ (inv_ne_zero hec)), ?_, ?_⟩
  · rw [inv_inv, mul_comm]
    exact h₂
  · rw [inv_inv, mul_comm]
    exact h₁
  · intro i j
    change (c⁻¹)⁻¹ * D.z i * A.w j ∈ S
    rw [inv_inv, mul_comm c, mul_assoc]
    exact hD.dual _ (hA j) (fun l ↦ h.1 l j) i
  · intro i
    change c * (c⁻¹ * D.w i) ∈ S
    rw [mul_inv_cancel_left₀ hc]
    exact hD.integral i

end Derivation.LineFrame
