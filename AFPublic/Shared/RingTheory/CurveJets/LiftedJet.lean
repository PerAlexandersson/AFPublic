/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveJets.MarkedJet
public import AFPublic.Shared.RingTheory.CurveJets.Logarithmic
import AFPublic.Shared.RingTheory.Derivation.ChartResidue

/-! # The change of logarithmic velocity under a change of generator -/

public section

namespace ParameterCurve.MarkedFrames

open Derivation.LineFrame

variable {K F E I : Type} [Field K] [Field F] [Field E]
  [Algebra K F] [Algebra K E] [Algebra F E] [IsScalarTower K F E]
  {w : I → F} {Z : Derivation ℤ F F} (M : MarkedFrames K w Z E)
  {p : M.U →ₐ[K] DualNumber K} {j : BaseJet F p}

theorem lift_ne_zero (l : I) (hl : w l ≠ 0) : (M.u l : E) ≠ 0 := by
  intro h
  exact hl (by rw [← M.value, show M.u l = 0 from Subtype.ext h, map_zero])

/-- Clearing a denominator on the first chart gives a logarithmic value
computed by the original column velocities. -/
theorem lifted_jet
    (hj : ∀ (z : chart (⊤ : Subalgebra K F) M.U.toSubring) (y : M.P),
      (z : E) = (y : E) → j.J z = M.stalkJet y)
    (i l : I) (hi : w i ≠ 0) (hl : w l ≠ 0)
    (d : M.P) (hd : M.ρ d ≠ 0)
    (hb : (d : E) ∈ chart (⊤ : Subalgebra K F) M.U.toSubring)
    (ha : (d : E) * ((M.u i : E) / (M.u l : E)) ∈ chart (⊤ : Subalgebra K F) M.U.toSubring) :
    HasLog j.J ((M.u i : E) / (M.u l : E)) (Z (w i) / w i - Z (w l) / w l) := by
  let C := chart (⊤ : Subalgebra K F) M.U.toSubring
  have hc : C ≤ M.P := (chart_residue (⊤ : Subalgebra K F) M.scalars M.mark
    (fun y hy ↦ M.residue y (M.overlap (M.bounds.first hy)))).1
  let a : C := ⟨_, ha⟩
  let b : C := ⟨_, hb⟩
  let u : M.P := ⟨_, hc ha⟩
  have he : u * M.u l = d * M.u i := by
    apply Subtype.ext
    change (d : E) * ((M.u i : E) / (M.u l : E)) * (M.u l : E) = (d : E) * (M.u i : E)
    rw [mul_assoc, div_mul_cancel₀ _ (M.lift_ne_zero l hl)]
  have hn : M.ρ u ≠ 0 := by
    have h := congrArg M.ρ he
    rw [map_mul, map_mul, M.value, M.value] at h
    exact fun hz ↦ mul_ne_zero hd hi (h.symm.trans (by rw [hz, zero_mul]))
  have hvel (r : I) : (M.stalkJet (M.u r)).snd = Z (w r) := by
    obtain ⟨v, hv, hv'⟩ := M.velocity r
    exact (congrArg M.ρ (show (⟨_, M.stable _ (M.u r).property⟩ : M.P) = v from
      Subtype.ext hv)).trans hv'
  have hx : HasLog M.stalkJet ((M.u i : E) / (M.u l : E)) (Z (w i) / w i - Z (w l) / w l) := by
    refine ⟨M.u i, M.u l, (div_mul_cancel₀ _ (M.lift_ne_zero l hl)).symm,
      (M.value i).trans_ne hi, (M.value l).trans_ne hl, ?_⟩
    rw [hvel, hvel]
    change Z (w i) / M.ρ (M.u i) - Z (w l) / M.ρ (M.u l) = _
    rw [M.value, M.value]
  have hmul : (a : E) = (M.u i : E) / (M.u l : E) * (b : E) := mul_comm _ _
  refine ⟨a, b, hmul, ?_, ?_, ?_⟩
  · rw [hj a u rfl]
    exact hn
  · rw [hj b d rfl]
    exact hd
  · rw [hj a u rfl, hj b d rfl]
    exact (hx.unique ⟨u, d, hmul, hn, hd, rfl⟩).symm

end ParameterCurve.MarkedFrames

namespace ParameterCurve.MovingFrames

open Derivation.LineFrame

variable {K F E I : Type} [Field K] [Field F] [Field E]
  [Algebra K F] [Algebra K E] [Algebra F E] [IsScalarTower K F E]
  {w : I → F} {Z : Derivation ℤ F F} (M : MovingFrames K w Z E)
  {p : M.U →ₐ[K] DualNumber K} {j : BaseJet F p}

theorem lift_ne_zero (l : I) (hl : w l ≠ 0) : (M.u l : E) ≠ 0 :=
  M.marked.lift_ne_zero l hl

theorem lifted_jet
    (hj : ∀ (z : chart (⊤ : Subalgebra K F) M.U.toSubring) (y : M.P),
      (z : E) = (y : E) → j.J z = M.stalkJet y)
    (i l : I) (hi : w i ≠ 0) (hl : w l ≠ 0)
    (d : M.P) (hd : M.ρ d ≠ 0)
    (hb : (d : E) ∈ chart (⊤ : Subalgebra K F) M.U.toSubring)
    (ha : (d : E) * ((M.u i : E) / (M.u l : E)) ∈ chart (⊤ : Subalgebra K F) M.U.toSubring) :
    HasLog j.J ((M.u i : E) / (M.u l : E)) (Z (w i) / w i - Z (w l) / w l) :=
  M.marked.lifted_jet hj i l hi hl d hd hb ha

end ParameterCurve.MovingFrames
