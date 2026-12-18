/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveSections.FrameSplit
public import AFPublic.Shared.RingTheory.CurveSections.FrameProjective
public import AFPublic.Shared.RingTheory.CurveSections.CompatibleModules
import AFPublic.Shared.RingTheory.CurveSections.FrameBound
import AFPublic.Shared.LinearAlgebra.ProjectiveIntersection
import AFPublic.Shared.RingTheory.Derivation.ChartFraction

/-! # Finite projective section modules for high twists of a line -/

public section

namespace Derivation.LineFrame

variable {K E F : Type} [Field K] [Field E] [Field F] [Algebra K F] [Algebra F E]
  [Algebra K E] [IsScalarTower K F E] {B : Subalgebra K F} {A C : LineFrame E}
  {U V W : Subalgebra K E} {t : E}

/-- Above a common threshold the twisted section module is finite projective
over every larger coefficient algebra. The first generators are sections and the difference
map on chart modules surjects onto the overlap. -/
theorem uniform_sections (h : ParameterCurve.ReciprocalBounds U V W t)
    (h' : ParameterCurve.ReciprocalBounds V U W t⁻¹)
    (T : IntermediateField K E) (hd : T.LinearDisjoint F) (hw : W ≤ T.toSubalgebra)
    (g : A.Compatible A (chart B U.toSubring)) (k : C.Compatible C (chart B V.toSubring))
    (c : A.Compatible C (chart B W.toSubring)) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ L : Subalgebra K F, B ≤ L →
      let D := C.scale (t ^ m) (pow_ne_zero m h.ne)
      let I := A.frameModule L U.toSubring
      let J := D.frameModule L V.toSubring
      D.Compatible D (chart L V.toSubring) ∧ A.Compatible D (chart L W.toSubring) ∧
      (∀ i, A.w i ∈ J) ∧ I ⊔ J = A.frameModule L W.toSubring ∧
      Module.Projective L ↥(I ⊓ J) ∧ Module.Finite L ↥(I ⊓ J) := by
  obtain ⟨M, hM⟩ := uniform_frame_split h g k c
  refine ⟨M, fun m hm L hl ↦ ?_⟩
  let D := C.scale (t ^ m) (pow_ne_zero m h.ne)
  obtain ⟨hD, hc, ha, hsup⟩ := hM m hm L hl
  have hg (i j) : A.z i * A.w j ∈ chart L W.toSubring := chart_mono hl h.first (g.1 i j)
  let : Module.Projective L (A.frameModule L U.toSubring) :=
    frame_projective L U T hd (h.first.trans hw) (g.enlarge hl)
  let : Module.Projective L (D.frameModule L V.toSubring) :=
    frame_projective L V T hd (h.second.trans hw) hD
  let : Module.Projective L (A.frameModule L W.toSubring) :=
    frame_projective L W T hd hw ⟨hg, hg⟩
  refine ⟨hD, hc, ha, hsup, Submodule.projective_intersection _ _ _ hsup
    (frame_bound h L T hd hw (g.enlarge hl) hc) ?_⟩
  rw [inf_comm]
  exact frame_bound h' L T hd hw hD ⟨hc.2, hc.1⟩

end Derivation.LineFrame
