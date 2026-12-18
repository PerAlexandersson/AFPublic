/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveSections.FiberModule
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Evaluation in dual coordinates -/

public section

namespace Derivation.LineFrame

variable {K E F : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra F E]

/-- A single evaluation of sections works for every dual coordinate whose
pairings with the generators specialize correctly. -/
theorem dual_evaluation {A G : LineFrame E} {B : Subalgebra K F} {W : Subring E}
    (f : chart B W →+* E) (e : Fin G.n ≃ Fin A.n) :
    ∃ S : E → E, ∀ x ∈ A.frameModule B W, ∀ a b : E,
      ∀ (ha : ∀ i, a * A.w i ∈ chart B W),
      (∀ i, b * G.w i = f ⟨_, ha (e i)⟩) →
      ∀ hx : a * x ∈ chart B W, b * S x = f ⟨_, hx⟩ := by
  classical
  let v (x : E) (hx : x ∈ A.frameModule B W) (i : Fin G.n) : chart B W :=
    ⟨_, mem_frameModule.mp hx (e i)⟩
  let S (x : E) : E :=
    if h : x ∈ A.frameModule B W then ∑ i, G.w i * f (v x h i) else 0
  refine ⟨S, fun x hx a b ha hb hax ↦ ?_⟩
  let u (i : Fin G.n) : chart B W := ⟨_, ha (e i)⟩
  have he : (∑ i, u i * v x hx i) = (⟨_, hax⟩ : chart B W) := by
    apply Subtype.ext
    change (chart B W).subtype (∑ i, u i * v x hx i) = a * x
    rw [map_sum]
    change ∑ i, a * A.w (e i) * (A.z (e i) * x) = a * x
    simp_rw [mul_assoc a]
    rw [← Finset.mul_sum, e.sum_comp (fun j ↦ A.w j * (A.z j * x)), A.frame_sum]
  unfold S
  rw [dite_eq_left hx, Finset.mul_sum, ← he, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, hb, map_mul]

end Derivation.LineFrame
