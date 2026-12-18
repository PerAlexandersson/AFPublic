/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveJets.BaseJet
public import AFPublic.Shared.RingTheory.CurveJets.PointJet
import AFPublic.Shared.RingTheory.Derivation.ChartResidue

/-! # The common jet of the marked stalk and the first affine chart -/

public section

namespace ParameterCurve.MarkedFrames

open Derivation.LineFrame

variable {K F E I : Type} [Field K] [Field F] [Field E]
  [Algebra K F] [Algebra K E] [Algebra F E] [IsScalarTower K F E]
  {w : I → F} {Z : Derivation ℤ F F} (M : MarkedFrames K w Z E)

/-- On the marked local ring we evaluate a function and its parameter derivative. -/
@[expose] def stalkJet : M.P →+* DualNumber F where
  toFun x := ⟨M.ρ x, M.ρ ⟨_, M.stable _ x.property⟩⟩
  map_zero' := by
    exact TrivSqZeroExt.ext (map_zero M.ρ)
      ((congrArg M.ρ (show (⟨_, M.stable _ (0 : M.P).property⟩ : M.P) = 0 from
        Subtype.ext (map_zero M.δ))).trans (map_zero M.ρ))
  map_one' := by
    exact TrivSqZeroExt.ext (map_one M.ρ)
      ((congrArg M.ρ (show (⟨_, M.stable _ (1 : M.P).property⟩ : M.P) = 0 from
        Subtype.ext M.δ.map_one_eq_zero)).trans (map_zero M.ρ))
  map_add' x y := by
    exact TrivSqZeroExt.ext (map_add M.ρ x y)
      ((congrArg M.ρ (show (⟨_, M.stable _ (x + y).property⟩ : M.P) =
        ⟨_, M.stable _ x.property⟩ + ⟨_, M.stable _ y.property⟩ from
        Subtype.ext (map_add M.δ _ _))).trans (map_add M.ρ _ _))
  map_mul' x y := by
    let d (a : M.P) : M.P := ⟨_, M.stable _ a.property⟩
    have he : d (x * y) = x * d y + d x * y := by
      apply Subtype.ext
      change M.δ ((x : E) * (y : E)) = (x : E) * M.δ (y : E) + M.δ (x : E) * (y : E)
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (y : E)]
    apply TrivSqZeroExt.ext
    · exact map_mul M.ρ x y
    · change M.ρ (d (x * y)) = M.ρ x * M.ρ (d y) + M.ρ (d x) * M.ρ y
      rw [he, map_add, map_mul, map_mul]

/-- On the first affine chart the stalk jet is the scalar extension of the
constant point jet. -/
theorem marked_jet :
    ∃ (p : M.U →ₐ[K] DualNumber K) (j : BaseJet F p),
      ∀ (z : chart (⊤ : Subalgebra K F) M.U.toSubring) (y : M.P),
        (z : E) = (y : E) → j.J z = M.stalkJet y := by
  obtain ⟨p, hp⟩ := M.point_jet
  have hc := (chart_residue (⊤ : Subalgebra K F) M.scalars M.mark
    (fun y hy ↦ M.residue y (M.overlap (M.bounds.first hy)))).1
  let ι := Subring.inclusion hc
  let J := M.stalkJet.comp ι
  have hs (a : F) (z : chart (⊤ : Subalgebra K F) M.U.toSubring)
      (hz : (z : E) = algebraMap F E a) : J z = ⟨a, 0⟩ := by
    obtain ⟨y, hy, hv⟩ := M.scalars a
    have he : ι z = y := Subtype.ext (hz.trans hy.symm)
    change M.stalkJet (ι z) = _
    rw [he]
    refine TrivSqZeroExt.ext hv ?_
    have h : (⟨_, M.stable _ y.property⟩ : M.P) = 0 :=
      Subtype.ext ((congrArg M.δ hy).trans (M.δ.map_algebraMap a))
    exact (congrArg M.ρ h).trans (map_zero M.ρ)
  refine ⟨p, ⟨J, hs, ?_⟩, ?_⟩
  · intro a z hz
    have he : ι z = ⟨_, M.mark a.property⟩ := Subtype.ext hz
    change M.stalkJet (ι z) = _
    rw [he]
    exact TrivSqZeroExt.ext (hp a).1.symm (hp a).2.symm
  · exact fun z y he ↦ congrArg M.stalkJet (show ι z = y from Subtype.ext he)

end ParameterCurve.MarkedFrames

namespace ParameterCurve.MovingFrames

open Derivation.LineFrame

variable {K F E I : Type} [Field K] [Field F] [Field E]
  [Algebra K F] [Algebra K E] [Algebra F E] [IsScalarTower K F E]
  {w : I → F} {Z : Derivation ℤ F F} (M : MovingFrames K w Z E)

/-- The stalk jet is independent of the moving points. -/
@[expose] def stalkJet : M.P →+* DualNumber F := M.marked.stalkJet

theorem marked_jet :
    ∃ (p : M.U →ₐ[K] DualNumber K) (j : BaseJet F p),
      ∀ (z : chart (⊤ : Subalgebra K F) M.U.toSubring) (y : M.P),
        (z : E) = (y : E) → j.J z = M.stalkJet y :=
  M.marked.marked_jet

end ParameterCurve.MovingFrames
