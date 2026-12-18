/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FintypeOpposite

import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayGrowthAlgebra
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegree
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableOneCopy
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayTraceKernel
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayJacobianRank
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayAuxiliaryKernel
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-! # The algebraic stable reciprocal-ray lower bound -/

public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

open Module

variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]

open Classical in
/-- Stable inverse-Schofield word traces supply enough independent sections on
one positive multiple of the original character ray. -/
theorem exists_independent_stable_ray_sections {a b : Q → ℕ}
    (tau : AIdx a b ≃ VIdx a b) (A : CoordRep k Q a) (B : CoordRep k Q b)
    (hB : IsDimensionStable (leftEulerWeight a) B) (hs : schofieldDet tau A B ≠ 0)
    (hs0 : schofieldPolyRight tau A ≠ 0) :
    ∃ (M : ℕ) (p : Fin (finrank k (extSpace B B) + 1) → MvPolynomial (RepVar b) k),
      0 < M ∧ (∀ i, p i ∈ semiInvariants k b (M • leftEulerWeight a)) ∧
      AlgebraicIndependent k (fun i ↦ MvPolynomial.X none * MvPolynomial.rename some (p i)) := by
  obtain ⟨S, hS⟩ := exists_finite_word_trace_kernel_gauge tau A B hB hs
  obtain ⟨M, p, hM, hp0, hp, hnum⟩ := exists_same_ray_trace_numerators tau A hs0 S
  let s := schofieldPolyRight tau A
  let x := arrowCoords b b k B
  have hsx : MvPolynomial.eval x s ≠ 0 := by rwa [eval_schofieldPolyRight]
  let q := fun j ↦ MvPolynomial.X (none : Option (RepVar b)) * MvPolynomial.rename some (p j)
  let F := Matrix.mulVecLin (TauCeti.jacobiMatrixAt q (Option.elim' 1 x))
  let T := (LinearMap.range (homDifferential B B)).map (arrowCoords b b k).toLinearMap
  have hT (v : Option (RepVar b) → k) (hv : v ∈ F.ker) :
      (fun i ↦ v (some i)) ∈ T := by
    let dB := (arrowCoords b b k).symm (fun i ↦ v (some i))
    have hdB : arrowCoords b b k dB = (fun i ↦ v (some i)) :=
      LinearEquiv.apply_symm_apply _ _
    have htrace := MvPolynomial.principalJet_snd_eq_zero_of_auxiliary_kernel
      s x hsx M p hp0 (fun j : S ↦ localWordTrace tau A j) hnum v hv
    have hd : dB ∈ LinearMap.range (homDifferential B B) := by
      refine hS dB fun w hw ↦ ?_
      have h := htrace (⟨w, hw⟩ : S)
      simpa only [hdB] using h
    rw [← hdB]
    exact Submodule.mem_map_of_mem hd
  have hI : Function.Injective (fun v : F.ker ↦ fun i ↦ v.val (some i)) := by
    apply MvPolynomial.auxiliary_kernel_projection_injective p x none
    rw [hp0, map_pow]
    exact pow_ne_zero M hsx
  have hrange := LinearMap.finrank_range_ge_of_kernel_projection F T hT hI
  have hmap : finrank k T = finrank k (LinearMap.range (homDifferential B B)) :=
    LinearEquiv.finrank_map_eq (arrowCoords b b k) _
  have hquot := T.finrank_quotient_add_finrank
  have hext := (LinearMap.range (homDifferential B B)).finrank_quotient_add_finrank
  have hambient := (arrowCoords b b k).finrank_eq
  have hqe : finrank k ((RepVar b → k) ⧸ T) = finrank k (extSpace B B) := by lia
  rw [hqe] at hrange
  have hrank : finrank k (extSpace B B) + 1 ≤
      (TauCeti.jacobiMatrixAt q (Option.elim' 1 x)).rank := hrange
  obtain ⟨j, _, hj⟩ := MvPolynomial.exists_algebraicIndependent_subfamily_of_le_jacobian_rank
    q (Option.elim' 1 x) (finrank k (extSpace B B) + 1) hrank
  have hw : coordLeftEulerWeight a = leftEulerWeight a := by
    simpa using coordLeftEulerWeight_nsmul a 1
  refine ⟨M, fun i ↦ p (j i), hM, fun i ↦ ?_, hj⟩
  simpa only [hw] using hp (j i)

open Classical in
/-- The requested stable reciprocal-ray lower bound from the common DW package.
There is no Hilbert geometry input. -/
theorem stableReciprocalRayDegreeLowerBound_of_spanning
    (hD : ∀ a : Q → ℕ, DeterminantalSpanning ℂ a)
    (hDop : ∀ a : Qᵒᵖ → ℕ, DeterminantalSpanning ℂ a) :
    StableReciprocalRayDegreeLowerBound (Q := Q) := by
  intro height hQ a b lam mu nu hstable hreal
  obtain ⟨tau, A, B, hB, hs, hs0, _⟩ := exists_stable_schofield_nonvanishing hstable
  obtain ⟨M, p, hM, hp, hA⟩ := exists_independent_stable_ray_sections tau A B hB hs hs0
  exact stable_eulerDegree_le_lrDim_of_homogenized_sections
    (circleReciprocityInput_of_determinantalSpanning_acyclic hQ hD hDop)
    (hD b) hB hreal M hM p hp hA

end Quiver.RepSpace.Reduction
