/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ReducedIrreducible
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.SingularColumn
import AFPublic.StretchedLRFiniteness.Skeleton.AbsoluteIrreducibility
import AFPublic.StretchedLRFiniteness.Skeleton.GlobalSpanningAdapters
import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma1SupportedProof
import AFPublic.StretchedLRFiniteness.Skeleton.SplitDiagonal
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import AFPublic.Shared.RingTheory.MvPolynomial.ComplexGenericOpen
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# An integral fixed determinant at a transcendental source

For `local-theorem-1` we use the whole source dimension as a single
terminal test. The complete system has unit gcd, so the irreducible
joint determinant itself is the reduced determinant. Specialization
gives integrality on an open, which we can intersect with any further
generic conditions before choosing coordinates independent over ℚ.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver Quiver.RepSpace Quiver.RepSpace.Reduction

variable {p : Pair}

open Classical in
/-- The determinant in the target variables is irreducible for general
sources whenever the joint determinant of a reduced pair is irreducible. -/
theorem generically_integral_source (hp : p.IsReduced)
    (τ : AIdx p.source p.target ≃ VIdx p.source p.target)
    (hi : Irreducible (determinantPolynomial τ)) :
    Generically ℂ fun x : RepVar p.source → ℂ ↦
      Irreducible (rightSchofieldMatrix τ ((arrowCoords p.source p.source ℂ).symm x)).det := by
  have hDW := refinementDeterminantalSpanningInput_of_globalSpanning
    (globalFactorDeterminantalSpanningInput_of_algebraicallyClosedSincere_input
      Spanning.algebraicallyClosedSincereSpanningInput)
  have hSpan (Q : FiniteAcyclicQuiver) : TargetDeterminantalSpanningInput ℂ Q.Vertex :=
    targetDeterminantalSpanningInput_of_acyclic Q.increasing (hDW Q).2.1
  have hterm := terminalMixedPrimeInput_of_spanning_and_specialization hSpan
    (fun q ↦ (hDW q.quiver).1 q.target) absoluteIrreducibilitySpecializationInput
  obtain ⟨g, hg⟩ := exists_determinant_gcd τ hp.1.1
  obtain ⟨B, hB⟩ : ∃ B, schofieldPolyLeft τ B ≠ 0 := by
    by_contra! h
    exact hg.1 (zero_dvd_iff.mp (hg.2.2 0 fun B ↦ zero_dvd_iff.mpr (h B)))
  have hg1 : IsDeterminantGcd τ 1 := by
    refine ⟨one_ne_zero, fun _ ↦ one_dvd _, fun _ hh ↦ ?_⟩
    exact (isUnit_of_dvd_all_schofield_of_characterGcdOne p.quiver.increasing
      (hDW p.quiver).1 hp.2.2.2.2.2.1 (fun _ _ ↦ rfl) τ B hB hh).dvd
  let D : ReducedDeterminant p.source p.target :=
    ⟨τ, 1, hg1, determinantPolynomial τ, by rw [map_one, one_mul]⟩
  let C : ParentTestContext p p.source :=
    ⟨1, one_ne_zero, mul_one _⟩
  have h := (hterm p hp _ hp.1.1 hp.2.2.2.1.1 C D hi).2
  apply h.mono
  intro x hx
  erw [rightSchofieldMatrix_det τ]
  exact hx

open Classical in
/-- For every reduced LR pair we can choose a stable source with integral
determinant and coordinates independent over the rationals. We retain
any prescribed additional generic property. -/
theorem exists_integral_source (hp : p.IsReduced) (hLR : HasLRSubpairRealizations p)
    {P : (RepVar p.source → ℂ) → Prop} (hP : Generically ℂ P) :
    ∃ (τ : AIdx p.source p.target ≃ VIdx p.source p.target)
      (U : CoordRep ℂ p.quiver.Vertex p.source),
      AlgebraicIndependent ℚ (arrowCoords p.source p.source ℂ U) ∧
      IsStable (eulerWeightRight p.target) U ∧ Irreducible (rightSchofieldMatrix τ U).det ∧
      P (arrowCoords p.source p.source ℂ U) := by
  obtain ⟨τ, hi⟩ := detIrreducible_of_reduced hp hLR
  have hs : Generically ℂ fun x : RepVar p.source → ℂ ↦
      IsStable (eulerWeightRight p.target) ((arrowCoords p.source p.source ℂ).symm x) := hp.1.2.1
  obtain ⟨f, hf, h⟩ := hs.and ((generically_integral_source hp τ hi).and hP)
  obtain ⟨x, hx, hx'⟩ := exists_independent_complex_of_ne_zero hf
  refine ⟨τ, (arrowCoords p.source p.source ℂ).symm x, ?_⟩
  rw [LinearEquiv.apply_symm_apply]
  exact ⟨hx, h x hx'⟩

end StretchedLRFiniteness.Skeleton
