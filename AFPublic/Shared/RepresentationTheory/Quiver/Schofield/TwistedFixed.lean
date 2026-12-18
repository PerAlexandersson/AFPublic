/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.TwistedAction
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GaugeFixed
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.VertexEvaluation
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.LiftDegree
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # An equivariant numerator in the affine span of the orbit -/

public section

noncomputable section

namespace Quiver.RepSpace

open MvPolynomial
open TauCeti.Matrix.GeneralLinearGroup (rationalFunctions)

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a b : Q → ℕ}

local notation "PMat" => Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) ℂ)

private theorem twist_entry_mem [DecidableEq Q] (n : ℕ) (i : Q) (W : CoordRep ℂ Q b)
    (V : PMat) (j l : AIdx a b) :
    (fun g ↦ eval (arrowCoords b b ℂ W) (twistMap a n (vertexGauge b i g) V j l)) ∈
      rationalFunctions ℂ (b i) := by
  classical
  let F := rationalFunctions ℂ (b i)
  let L := fun g ↦ arrowFrameGauge a (vertexGauge b i g)
  let R := fun g ↦ arrowFrameGauge a (vertexGauge b i g)⁻¹
  let Z := fun g ↦ V.map (eval (arrowCoords b b ℂ ((vertexGauge b i g)⁻¹ • W)))
  have he (g) : eval (arrowCoords b b ℂ W) (twistMap a n (vertexGauge b i g) V j l) =
      χ_right a (vertexGauge b i g) ^ n * (L g * Z g * R g) j l :=
    congrArg (fun M ↦ M j l) (eval_twistMap n (vertexGauge b i g) V W)
  rw [funext he]
  change ((fun g ↦ χ_right a (vertexGauge b i g)) ^ n *
    (fun g ↦ (L g * Z g * R g) j l)) ∈ F
  apply F.mul_mem (F.pow_mem (vertexGauge_character_mem a b i) n)
  have hl (s t : AIdx a b) : (fun g ↦ L g s t) ∈ F := by
    simp only [L, arrowFrameGauge_apply]
    exact vertexGauge_apply_mem _ _ _ _ _
  have hr (s t : AIdx a b) : (fun g ↦ R g s t) ∈ F := by
    simp only [R, arrowFrameGauge_apply]
    exact vertexGauge_inv_apply_mem _ _ _ _ _
  have hsum : (fun g ↦ (L g * Z g * R g) j l) =
      ∑ t, (∑ s, (fun g ↦ L g j s) * (fun g ↦ Z g s t)) * (fun g ↦ R g t l) := by
    funext g
    simp only [Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply]
  rw [hsum]
  refine F.sum_mem fun t _ ↦ F.mul_mem (F.sum_mem fun s _ ↦ F.mul_mem (hl j s) ?_) (hr t l)
  exact vertexGauge_eval_mem b i W (V s t)

/-- For each lift we can retain an affine combination of translates that
transforms with the prescribed twist. -/
theorem exists_twistedLift_sub_mem (τ : AIdx a b ≃ VIdx a b) (n : ℕ) (V : PMat) :
    ∃ Z : PMat, IsTwistedLift τ n Z ∧
      Z - V ∈ Submodule.span ℂ (Set.range fun g ↦ twistedAction a b n g V - V) := by
  classical
  obtain ⟨D, hV⟩ := exists_liftDegree V
  let S : Subrepresentation (twistedAction a b n) :=
    { toSubmodule := liftDegree a b D
      apply_mem_toSubmodule := fun g _ h ↦ liftDegree_map g _ _ _ h }
  let e (x : CoordRep ℂ Q b × AIdx a b × AIdx a b) : Module.Dual ℂ S.toSubmodule :=
    { toFun := fun M ↦ aeval (arrowCoords b b ℂ x.1) (M.val x.2.1 x.2.2)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have he (M : S.toSubmodule) (h : ∀ i, e i M = 0) : M = 0 := by
    apply Subtype.ext
    apply liftMatrix_ext
    intro W
    refine Matrix.ext fun j l ↦ ?_
    change eval (arrowCoords b b ℂ W) (M.val j l) = eval (arrowCoords b b ℂ W) 0
    rw [map_zero]
    exact h (W, j, l)
  have hr (i : Q) : TauCeti.IsRationalRep (S.toRepresentation.comp (vertexGauge b i)) := by
    apply rational_of_separating _ e he
    rintro ⟨W, j, l⟩ M
    exact twist_entry_mem n i W M.val j l
  obtain ⟨Z, hZ, hd⟩ := exists_gauge_fixed_sub_mem S.toRepresentation hr ⟨V, hV⟩
  refine ⟨Z.val, isTwistedLift_of_fixed τ (fun g ↦ congrArg Subtype.val (hZ g)), ?_⟩
  let T := Submodule.span ℂ (Set.range fun g ↦ twistedAction a b n g V - V)
  change Z - (⟨V, hV⟩ : S.toSubmodule) ∈ T.comap S.toSubmodule.subtype
  refine Submodule.span_le.mpr ?_ hd
  rintro _ ⟨g, rfl⟩
  exact Submodule.subset_span ⟨g, rfl⟩

end Quiver.RepSpace
