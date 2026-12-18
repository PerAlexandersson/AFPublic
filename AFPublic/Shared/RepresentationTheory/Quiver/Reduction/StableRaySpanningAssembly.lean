/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/

module

public import AFPublic.Shared.RepresentationTheory.Quiver.FintypeOpposite

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayAlgebraicDegree
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayAlgebraicLower

/-!
# Discharge the numerical stable-ray and local-quiver comparison inputs

## Main declarations

* `stableReciprocalRayDegreeLowerBound_proved`: the two DW spanning packages discharge
  the algebraic stable-ray degree bound, without a Hilbert or local quotient provider.
* `localQuiver_cycleDimension_le_lrDim_proved`: the finite one-copy argument supplies
  the exact numerical consumer formerly stated as a local slice input.

Source: companion revision 6b849680, `reduction-theorem-2`; issue142-7594087490.
The LR realization premise stays in the numerical proposition and is not constructed here.
-/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {Q : Type} [Fintype Q] [Quiver.{0} Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- Actual DW spanning on the two orientations supplies the entire stable-ray input. -/
theorem stableReciprocalRayDegreeLowerBound_proved :
    StableReciprocalRayDegreeLowerBound (Q := Q) := by
  intro height hQ
  exact stableReciprocalRayDegreeLowerBound_of_spanning
    (fun a ↦ Spanning.determinantalSpanning_charZero_of_acyclic (k := ℂ) a hQ)
    (fun a ↦ Spanning.determinantalSpanning_charZero_of_acyclic (k := ℂ) a
      (isAcyclicBy_opposite hQ)) height hQ

/-- The exact numerical local-quiver comparison follows without an étale slice provider. -/
theorem localQuiver_cycleDimension_le_lrDim_proved {height : Q → ℕ} (hQ : IsAcyclicBy height) :
    localQuiver_cycleDimension_le_lrDim (Q := Q) :=
  localQuiver_cycleDimension_le_lrDim_of_stableRay hQ stableReciprocalRayDegreeLowerBound_proved

end Quiver.RepSpace.Reduction
