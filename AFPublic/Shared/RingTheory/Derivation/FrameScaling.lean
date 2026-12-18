/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.FrameOverlap
import Mathlib.Tactic

/-! # Clearing poles on two affine charts -/

public section

namespace Derivation.LineFrame

variable {E : Type} [Field E] {S T U V W P : Subring E} {A B : LineFrame E}

/-- Change the rational trivialization of the line. -/
@[expose] noncomputable def scale (A : LineFrame E) (c : E) (hc : c ≠ 0) : LineFrame E where
  n := A.n
  w i := c * A.w i
  z i := c⁻¹ * A.z i
  unit := by
    have he (i) : c * A.w i * (c⁻¹ * A.z i) = A.w i * A.z i := by
      rw [mul_mul_mul_comm, mul_inv_cancel₀ hc, one_mul]
    simp only [he, A.unit]

theorem Compatible.scale {c d : E} (h : A.Compatible B T) (hc : c ≠ 0) (hd : d ≠ 0)
    (hcd : c⁻¹ * d ∈ T) (hdc : d⁻¹ * c ∈ T) :
    (A.scale c hc).Compatible (B.scale d hd) T := by
  refine ⟨fun i j ↦ ?_, fun j i ↦ ?_⟩
  · change c⁻¹ * A.z i * (d * B.w j) ∈ T
    rw [mul_mul_mul_comm]
    exact T.mul_mem hcd (h.1 i j)
  · change d⁻¹ * B.z j * (c * A.w i) ∈ T
    rw [mul_mul_mul_comm]
    exact T.mul_mem hdc (h.2 j i)

private theorem unscale {c : E} (hc : c ≠ 0) (h : (A.scale c hc).Compatible B T) :
    A.Compatible (B.scale c⁻¹ (inv_ne_zero hc)) T := by
  refine ⟨fun i j ↦ ?_, fun j i ↦ ?_⟩
  · change A.z i * (c⁻¹ * B.w j) ∈ T
    rw [mul_left_comm, ← mul_assoc]
    exact h.1 i j
  · change (c⁻¹)⁻¹ * B.z j * A.w i ∈ T
    rw [inv_inv, mul_comm c, mul_assoc]
    exact h.2 j i

private theorem scale_on_chart (o : Overlap S T W P)
    (lift : ∀ C : LineFrame E, C.Compatible C T → (∀ i, C.w i ∈ T) → ∃ D, C.Contracts D S T)
    (ha : A.Compatible A T) {c : E} (hc : c ≠ 0) (hw : ∀ i, c * A.w i ∈ P) :
    ∃ d ∈ W, ∃ hn : d * c ≠ 0, d⁻¹ ∈ W ∧ ∃ D, (A.scale (d * c) hn).Contracts D S T := by
  obtain ⟨d, hd, hn, hi, he⟩ := clear_family S T W o.incl
    (fun i ↦ c * A.w i) (fun i ↦ o.fraction _ (hw i))
  have h := mul_ne_zero hn hc
  have hm : (d * c)⁻¹ * (d * c) ∈ T := by rw [inv_mul_cancel₀ h]; exact T.one_mem
  refine ⟨d, o.base hd, h, hi, lift _ (ha.scale h h hm hm) ?_⟩
  intro i
  change d * c * A.w i ∈ T
  rw [mul_assoc]
  exact he i

/-- Clear all poles on the generic overlap at once. Further chart denominators are
units on the integral overlap, so we can undo both changes of trivialization. -/
theorem extend_of_overlap (o : Overlap S T W P) (u : Overlap U V W P) (hwp : W ≤ P)
    (hfrac : ∀ x : E, ∃ d ∈ P, d ≠ 0 ∧ d * x ∈ P)
    (lift : ∀ C : LineFrame E, C.Compatible C T → (∀ i, C.w i ∈ T) → ∃ D, C.Contracts D S T)
    (lift' : ∀ C : LineFrame E, C.Compatible C V → (∀ i, C.w i ∈ V) → ∃ D, C.Contracts D U V)
    (ha : A.Compatible A T) (hb : B.Compatible B V) (hab : A.Compatible B P) :
    ∃ A' B' : LineFrame E, A.Compatible A' T ∧ B.Compatible B' V ∧ A'.Compatible B' W := by
  obtain ⟨c, _, hc, _, hw⟩ := clear_family P P ⊤ le_rfl (Sum.elim A.w B.w) (fun i ↦ by
    obtain ⟨d, hd, hn, hd'⟩ := hfrac (Sum.elim A.w B.w i)
    exact ⟨d, hd, hn, trivial, hd'⟩)
  obtain ⟨d, hd, hdc, hdi, A', hA'⟩ :=
    scale_on_chart o lift ha hc (fun i ↦ hw (.inl i))
  obtain ⟨e, he, hec, hei, B', hB'⟩ :=
    scale_on_chart u lift' hb hc (fun j ↦ hw (.inr j))
  have ratio {a b : E} (hai : a⁻¹ ∈ W) (hb : b ∈ W) : (a * c)⁻¹ * (b * c) ∈ W := by
    rw [mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hc, mul_one]
    exact W.mul_mem hai hb
  have hde := ratio hdi he
  have hed := ratio hei hd
  have h := hA'.compatible hB' o u (hab.scale hdc hec (hwp hde) (hwp hed))
  refine ⟨_, _, unscale hdc hA'.generic, unscale hec hB'.generic,
    h.scale (inv_ne_zero hdc) (inv_ne_zero hec) ?_ ?_⟩
  · rw [inv_inv, mul_comm]
    exact hed
  · rw [inv_inv, mul_comm]
    exact hde

end Derivation.LineFrame
