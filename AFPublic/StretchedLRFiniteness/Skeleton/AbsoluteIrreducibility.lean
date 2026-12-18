/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.TerminalTestRefinementProof
import AFPublic.StretchedLRFiniteness.Skeleton.ReducibleAssembly
import AFPublic.Shared.RingTheory.MvPolynomial.AbsoluteIrreducibilitySpecialization
import Mathlib.Tactic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Absolute irreducibility and terminal test refinement

See `AFPublic.Shared.RingTheory.MvPolynomial.AbsoluteIrreducibilitySpecialization`
for the polynomial theorem and its Apache-2.0 attribution.
-/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

private theorem map_parameterPolynomial_eval {σ τ : Type}
    (f : MvPolynomial (σ ⊕ τ) ℂ) (y : τ → ℂ) :
    MvPolynomial.map (MvPolynomial.eval y) (parameterPolynomial f) =
      MvPolynomial.specializeRight y f := by
  unfold parameterPolynomial MvPolynomial.specializeRight
  rw [MvPolynomial.map_eval₂Hom]
  apply MvPolynomial.eval₂Hom_congr
  · ext c : 1
    simp
  · funext i
    cases i <;> simp
  · rfl

/-- Stacks Project, Tag 0557, supplies the geometric generic specialization input without
any additional external hypothesis. -/
theorem absoluteIrreducibilitySpecializationInput :
    AbsoluteIrreducibilitySpecializationInput := by
  intro σ τ _ _ f hf
  let A := MvPolynomial τ ℂ
  let K := FractionRing A
  let L := AlgebraicClosure K
  have hP : Irreducible ((parameterPolynomial f).map
      ((algebraMap K L).comp (algebraMap A K))) := by
    rw [← MvPolynomial.map_map, map_parameterPolynomial]
    exact hf
  obtain ⟨s, hs, hspec⟩ :=
    MvPolynomial.exists_away_irreducible_map A K L σ (parameterPolynomial f) hP
  refine ⟨s, hs, fun y hy ↦ ?_⟩
  let φ : Localization.Away s →+* ℂ :=
    IsLocalization.Away.lift (g := MvPolynomial.eval y) s (isUnit_iff_ne_zero.mpr hy)
  have hφ : φ.comp (algebraMap A (Localization.Away s)) = MvPolynomial.eval y :=
    IsLocalization.Away.lift_comp (g := MvPolynomial.eval y) s (isUnit_iff_ne_zero.mpr hy)
  have hi := hspec ℂ φ
  rw [hφ, map_parameterPolynomial_eval] at hi
  exact hi

theorem terminalTestRefinementInput_of_determinantalSpanning
    (hDW : RefinementDeterminantalSpanningInput) : TerminalTestRefinementInput := by
  exact terminalTestRefinementInput_of_determinantalSpanning_and_specialization hDW
    absoluteIrreducibilitySpecializationInput

end StretchedLRFiniteness.Skeleton
