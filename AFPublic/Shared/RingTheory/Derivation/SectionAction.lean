/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.LineFrame
import Mathlib.Tactic.Ring

/-! # Derivations of sections in dual generator coordinates -/

public section

namespace Derivation.LineFrame

variable {E : Type} [Field E] {U : Subring E} {G : LineFrame E}

private theorem section_action_eq (G : LineFrame E) (Y : Derivation ℤ E E)
    (c x : E) (i : Fin G.n) :
    G.z i * (Y x - c * x) =
      (∑ j, (G.z i * G.w j) * Y (G.z j * x)) - (c - G.theta Y) * (G.z i * x) := by
  have hsum : (∑ j, (G.z i * G.w j) * Y (G.z j * x)) =
      G.z i * (Y x - G.theta Y * x) := by
    calc
      _ = ∑ j, (G.w j * G.z j * (G.z i * Y x) + G.w j * Y (G.z j) * (G.z i * x)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Y.leibniz, smul_eq_mul]
        ring
      _ = (∑ j, G.w j * G.z j) * (G.z i * Y x) +
          (∑ j, G.w j * Y (G.z j)) * (G.z i * x) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
      _ = _ := by
        rw [G.unit, G.sum_dual, one_mul]
        ring
  rw [hsum]
  ring

/-- A connection whose coefficient differs from the frame connection by a regular
function sends sections to sections. -/
theorem section_action (g : G.Compatible G U) {Y : Derivation ℤ E E}
    (hy : ∀ a ∈ U, Y a ∈ U) {c : E} (hc : c - G.theta Y ∈ U)
    {x : E} (hx : ∀ i, G.z i * x ∈ U) : ∀ i, G.z i * (Y x - c * x) ∈ U := by
  intro i
  rw [section_action_eq G Y c x i]
  exact U.sub_mem (U.sum_mem fun j _ ↦ U.mul_mem (g.1 i j) (hy _ (hx j))) (U.mul_mem hc (hx i))

/-- If the derivation preserves the kernel of the marking, the connection preserves
sections vanishing at the mark. -/
theorem marked_action {K : Type} [Field K] (g : G.Compatible G U) {Y : Derivation ℤ E E}
    (hy : ∀ a ∈ U, Y a ∈ U) {c : E} (hc : c - G.theta Y ∈ U)
    {x : E} (hx : ∀ i, G.z i * x ∈ U) (p : U →+* K)
    (hp : ∀ z : U, p z = 0 → p ⟨Y z, hy _ z.property⟩ = 0)
    (hx0 : ∀ i, p ⟨_, hx i⟩ = 0) : ∀ i, p ⟨_, section_action g hy hc hx i⟩ = 0 := by
  intro i
  let a (j : Fin G.n) : U := ⟨_, g.1 i j⟩
  let b (j : Fin G.n) : U := ⟨_, hy _ (hx j)⟩
  let Δ : U := ⟨_, hc⟩
  let v : U := ⟨_, hx i⟩
  have he : (⟨_, section_action g hy hc hx i⟩ : U) = (∑ j, a j * b j) - Δ * v := by
    apply Subtype.ext
    change G.z i * (Y x - c * x) = U.subtype ((∑ j, a j * b j) - Δ * v)
    rw [map_sub, map_sum]
    simpa only [map_mul, Subring.subtype_apply] using section_action_eq G Y c x i
  have hb (j : Fin G.n) : p (b j) = 0 := hp ⟨_, hx j⟩ (hx0 j)
  have hv : p v = 0 := hx0 i
  rw [he]
  simp only [map_sub, map_sum, map_mul, hb, hv, mul_zero, Finset.sum_const_zero, sub_zero]

end Derivation.LineFrame
