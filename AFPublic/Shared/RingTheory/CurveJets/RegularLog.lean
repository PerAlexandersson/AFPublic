/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveJets.BaseJet
public import AFPublic.Shared.RingTheory.CurveJets.ClearedSection
public import AFPublic.Shared.RingTheory.Derivation.ChartFraction

/-! # The regular part of the logarithmic correction on a product chart -/

public section

namespace ParameterCurve.BaseJet

open Derivation Derivation.LineFrame

variable {K E R : Type} [Field K] [Field E] [Field R]
  [Algebra K R] [Algebra K E] [Algebra R E] {U : Subalgebra K E}
  {p : U →ₐ[K] DualNumber K} (j : BaseJet R p)

/-- If a dual coordinate of the section has value one, its quotient by
the local generator has invertible value. The logarithmic derivative
of the quotient therefore belongs to the coefficient algebra. -/
theorem regular_log (A : Subalgebra K R) (G : LineFrame E)
    {d s u : E} (hu : u ≠ 0) (hd : d ∈ chart A U.toSubring)
    (hn : (j.J ⟨d, chart_mono le_top le_rfl hd⟩).fst ≠ 0)
    (hi : (j.J ⟨d, chart_mono le_top le_rfl hd⟩).fst⁻¹ ∈ A)
    (hw : ∀ i, d * (G.w i / u) ∈ chart A U.toSubring)
    (hs : ∀ i, G.z i * s ∈ chart A U.toSubring)
    (i : Fin G.n) (hz : G.z i * u ∈ chart A U.toSubring)
    (he : (j.J ⟨_, chart_mono le_top le_rfl (hs i)⟩).fst = 1) :
    ∃ v ∈ A, HasLog j.J (s / u) v := by
  let C := chart (⊤ : Subalgebra K R) U.toSubring
  have ha := G.clear_section hw hs
  let a : C := ⟨_, chart_mono le_top le_rfl ha⟩
  let b : C := ⟨_, chart_mono le_top le_rfl hd⟩
  let z : C := ⟨_, chart_mono le_top le_rfl hz⟩
  let x : C := ⟨_, chart_mono le_top le_rfl (hs i)⟩
  have hx : a * z = b * x := by
    apply Subtype.ext
    change d * (s / u) * (G.z i * u) = d * (G.z i * s)
    rw [mul_assoc, mul_left_comm (s / u), div_mul_cancel₀ _ hu]
  have hv : (j.J a).fst * (j.J z).fst = (j.J b).fst := by
    have h := congrArg (fun y ↦ (j.J y).fst) hx
    change (j.J x).fst = 1 at he
    simpa only [map_mul, TrivSqZeroExt.fst_mul, he, mul_one] using h
  have hn' : (j.J a).fst ≠ 0 := left_ne_zero_of_mul (hv.trans_ne hn)
  have hi' : (j.J a).fst⁻¹ ∈ A := by
    have h : (j.J a).fst * ((j.J z).fst * (j.J b).fst⁻¹) = 1 := by
      rw [← mul_assoc, hv, mul_inv_cancel₀ hn]
    rw [inv_eq_of_mul_eq_one_right h]
    exact A.mul_mem (j.mem z hz).1 hi
  refine ⟨_, ?_, a, b, mul_comm _ _, hn', hn, rfl⟩
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact A.sub_mem (A.mul_mem (j.mem a ha).2 hi') (A.mul_mem (j.mem b hd).2 hi)

end ParameterCurve.BaseJet
