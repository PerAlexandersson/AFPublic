/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FintypeOpposite

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.DescentAssembly
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRaySliceRestriction
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayAlgebraicLower
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegree
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableOneCopy
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Stable reciprocal-ray degree equality from DW spanning -/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

open Module LittlewoodRichardson

variable {Q : Type} [Fintype Q] [Quiver.{0} Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The reciprocal LR degree equals the expected stable quotient dimension,
using only DW spanning and explicit finite algebra. -/
theorem stable_reciprocal_lrDim_eq_eulerDegree_of_spanning
    {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (hD : ∀ a : Q → ℕ, DeterminantalSpanning ℂ a)
    (hDop : ∀ a : Qᵒᵖ → ℕ, DeterminantalSpanning ℂ a)
    {a b : Q → ℕ} {lam mu nu : YoungDiagram}
    (hstable : ∃ B : CoordRep ℂ Q b, IsDimensionStable (leftEulerWeight a) B)
    (hreal : ReciprocalLRRealization a b lam mu nu) :
    (lrDim lam.transpose mu.transpose nu.transpose : ℤ) =
      1 - eulerForm Q (fun i ↦ (b i : ℤ)) (fun i ↦ (b i : ℤ)) := by
  obtain ⟨B, hB⟩ := hstable
  apply le_antisymm
  · rw [stable_eulerDegree_eq_finrank_ext hB]
    exact_mod_cast lrDim_le_stable_ext_of_spanning hQ hD hDop hB hreal
  · exact stableReciprocalRayDegreeLowerBound_of_spanning hD hDop
      height hQ a b lam mu nu ⟨B, hB⟩ hreal

/-- The exact stable-ray lower-bound consumer from the narrower shared DW input. -/
theorem stableReciprocalRayDegreeLowerBound_of_algebraicallyClosedSincere
    (hS : Spanning.AlgebraicallyClosedSincereSpanningInput.{0, 0, 0}) :
    StableReciprocalRayDegreeLowerBound (Q := Q) := by
  intro height hQ
  exact stableReciprocalRayDegreeLowerBound_of_spanning
    (fun a ↦ Spanning.determinantalSpanning_of_algebraicallyClosedSincere_input hS a hQ)
    (fun a ↦ Spanning.determinantalSpanning_of_algebraicallyClosedSincere_input hS a
      (isAcyclicBy_opposite hQ)) height hQ

/-- Stable reciprocal-ray degree equality conditional only on the narrower
algebraically closed sincere DW spanning hypothesis. -/
theorem stable_reciprocal_lrDim_eq_eulerDegree_of_algebraicallyClosedSincere
    (hS : Spanning.AlgebraicallyClosedSincereSpanningInput.{0, 0, 0})
    {height : Q → ℕ} (hQ : IsAcyclicBy height)
    {a b : Q → ℕ} {lam mu nu : YoungDiagram}
    (hstable : ∃ B : CoordRep ℂ Q b, IsDimensionStable (leftEulerWeight a) B)
    (hreal : ReciprocalLRRealization a b lam mu nu) :
    (lrDim lam.transpose mu.transpose nu.transpose : ℤ) =
      1 - eulerForm Q (fun i ↦ (b i : ℤ)) (fun i ↦ (b i : ℤ)) := by
  exact stable_reciprocal_lrDim_eq_eulerDegree_of_spanning hQ
    (fun a ↦ Spanning.determinantalSpanning_of_algebraicallyClosedSincere_input hS a hQ)
    (fun a ↦ Spanning.determinantalSpanning_of_algebraicallyClosedSincere_input hS a
      (isAcyclicBy_opposite hQ)) hstable hreal

end Quiver.RepSpace.Reduction
