/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FintypeOpposite

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalTransport
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.OppositeStability
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import Mathlib.Tactic

/-! # All-positive LR admissibility under reciprocal quiver reversal -/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [IsAlgClosed k] [CharZero k]
variable [Fintype Q] [Quiver.{0} Q] [∀ i j : Q, Fintype (i ⟶ j)]

theorem allPositivePairsHaveLRRealizations_opposite {height : Q → ℕ}
    (hQ : IsAcyclicBy height) (hLR : AllPositivePairsHaveLRRealizations k Q) :
    AllPositivePairsHaveLRRealizations k Qᵒᵖ := by
  classical
  have hD (c : Q → ℕ) :=
    Spanning.determinantalSpanning_charZero_of_acyclic (k := k) c hQ
  have hDop (c : Qᵒᵖ → ℕ) :=
    Spanning.determinantalSpanning_charZero_of_acyclic (k := k) c (isAcyclicBy_opposite hQ)
  have hR := circleReciprocityInput_of_determinantalSpanning_acyclic hQ hD hDop
  have hcir (x y : Q → ℕ) := circ_eq_circ_opposite hR x y
  intro a b he hHom
  let a0 : Q → ℕ := fun v ↦ b (Opposite.op v)
  let b0 : Q → ℕ := fun v ↦ a (Opposite.op v)
  have he0 : eulerForm Q (fun v ↦ (a0 v : ℤ)) (fun v ↦ (b0 v : ℤ)) = 0 := by
    have h := eulerForm_opposite_nat a0 b0
    change eulerForm Qᵒᵖ (fun v ↦ (a v : ℤ)) (fun v ↦ (b v : ℤ)) = _ at h
    exact h.symm.trans he
  have hc := card_VIdx_sub_card_AIdx a b
  rw [he] at hc
  let tau : AIdx a b ≃ VIdx a b := Fintype.equivOfCardEq (by lia)
  have hpos : 0 < circ k a b := (circ_pos_iff (hDop a) tau).mpr hHom
  have hcir0 : circ k a0 b0 = circ k a b := hcir a0 b0
  have hc0 := card_VIdx_sub_card_AIdx a0 b0
  rw [he0] at hc0
  let tau0 : AIdx a0 b0 ≃ VIdx a0 b0 := Fintype.equivOfCardEq (by lia)
  have hHom0 : genericHom a0 b0 k = 0 :=
    (circ_pos_iff (hD a0) tau0).mp (by rwa [hcir0])
  obtain ⟨lam, mu, nu, hN, hM⟩ := hLR a0 b0 he0 hHom0
  refine ⟨lam.transpose, mu.transpose, nu.transpose, ?_, ?_⟩
  · intro N hNp
    exact (hM N hNp).trans (hcir (N • a0) b0)
  · intro M hMp
    have hs : (fun i : Qᵒᵖ ↦ (M • b0) i.unop) = M • a := by
      funext i
      simp [b0]
    have ht : (fun i : Qᵒᵖ ↦ a0 i.unop) = b := rfl
    have h := (hN M hMp).trans (hcir a0 (M • b0))
    rw [hs, ht] at h
    simpa only [YoungDiagram.transpose_transpose] using h

end Quiver.RepSpace.Reduction
