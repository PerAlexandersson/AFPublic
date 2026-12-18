/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveSections.ChartReduction
public import AFPublic.Shared.RingTheory.Derivation.FrameScaling
public import AFPublic.Shared.RingTheory.Derivation.ChartFraction

/-! # Evaluation of pairings after twisting a curve chart -/

public section

namespace Derivation.LineFrame

variable {K E F : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra F E]
  [Algebra K E] {B : Subalgebra K F} {V W : Subalgebra K E} {y : B →ₐ[K] K}
  {f : chart B W.toSubring →+* E} {C H A G : LineFrame E} {r : E}

/-- Evaluation preserves the pairing identities when the second frame is scaled by a
constant whose inverse is regular on the overlap. -/
theorem twist_evaluation (hf : EvaluatesAt y f) (hv : V ≤ W) (hn : r ≠ 0) (hr : r⁻¹ ∈ W)
    (k : C.Compatible C (chart B V.toSubring)) (c : A.Compatible C (chart B W.toSubring))
    (k' : (C.scale r hn).Compatible (C.scale r hn) (chart B V.toSubring))
    (c' : A.Compatible (C.scale r hn) (chart B W.toSubring))
    (e : Fin G.n ≃ Fin A.n) (d : Fin H.n ≃ Fin C.n)
    (hmat : ∀ i j, H.z i * H.w j = f ⟨_, chart_mono le_rfl hv (k.1 (d i) (d j))⟩)
    (hcross : ∀ j i, H.z j * G.w i = f ⟨_, c.2 (d j) (e i)⟩) :
    (∀ i j : Fin H.n, (H.scale r hn).z i * (H.scale r hn).w j =
      f ⟨_, chart_mono le_rfl hv (k'.1 (d i) (d j))⟩) ∧
    ∀ (j : Fin H.n) i, (H.scale r hn).z j * G.w i = f ⟨_, c'.2 (d j) (e i)⟩ := by
  have hs (P : LineFrame E) (i j : Fin P.n) :
      (P.scale r hn).z i * (P.scale r hn).w j = P.z i * P.w j := by
    change (r⁻¹ * P.z i) * (r * P.w j) = _
    rw [mul_mul_mul_comm, inv_mul_cancel₀ hn, one_mul]
  constructor
  · intro i j
    rw [hs, hmat]
    exact congrArg f (Subtype.ext (hs C (d i) (d j)).symm)
  · intro j i
    let a : chart B W.toSubring := ⟨r⁻¹, Subring.subset_closure (Or.inr hr)⟩
    let b : chart B W.toSubring := ⟨_, c.2 (d j) (e i)⟩
    have hp : (⟨_, c'.2 (d j) (e i)⟩ : chart B W.toSubring) = a * b := by
      apply Subtype.ext
      exact mul_assoc r⁻¹ (C.z (d j)) (A.w (e i))
    have ha : f a = r⁻¹ := evaluates_constant hf _ hr
    rw [hp, map_mul, ha]
    change (r⁻¹ * H.z j) * G.w i = r⁻¹ * f b
    rw [mul_assoc, hcross]

end Derivation.LineFrame
