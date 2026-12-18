/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.MixedKernel
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import AFPublic.Shared.RingTheory.Derivation.ParameterDirections
import AFPublic.Shared.RingTheory.FiniteParameters
import AFPublic.Shared.RingTheory.ParameterAdjunction
import AFPublic.Shared.RingTheory.ParameterConstants
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic.Choose

/-! # Decomposing all coefficient velocities into parameter curves -/

public section

namespace ParameterCurve

open Derivation

variable (B : Type) {K : Type} [Field B] [Field K] [Algebra B K]

/-- A tangent to a curve containing the coefficients. The other coordinates
lie in its algebraically closed constant field. -/
@[expose] def IsParameterDirection (S s : Set K) (i : s) (Y : Derivation ℤ K K) : Prop :=
  ∃ E : IntermediateField B K, IsAlgClosed E ∧ Transcendental E i.val ∧
    (∀ j : s, j ≠ i → j.val ∈ E) ∧ Y ∈ relative E K ∧ Y i.val = 1 ∧
    ∃ T : IntermediateField E K, S ⊆ T ∧ (∀ z ∈ T, Y z ∈ T) ∧
      ∃ _ : Algebra (RatFunc E) T, IsScalarTower E (RatFunc E) T ∧
        Module.Finite (RatFunc E) T ∧ (algebraMap (RatFunc E) T RatFunc.X : K) = i.val

variable [CharZero B] [IsAlgClosed K]

private theorem direction (S : Set K) (hS : S.Finite) {s : Set K} (hsub : s ⊆ S)
    (hs : AlgebraicIndependent B (Subtype.val : s → K))
    (ha : ∀ a ∈ S, IsAlgebraic (IntermediateField.adjoin B s) a) (i : s) :
    ∃ Y, IsParameterDirection B S s i Y := by
  obtain ⟨E, hE, ht, he⟩ := exists_parameter_constants hs i
  have hle : IntermediateField.adjoin B s ≤
      (IntermediateField.adjoin E {i.val}).restrictScalars B := by
    refine IntermediateField.adjoin_le_iff.mpr fun x hx ↦ ?_
    by_cases h : x = i.val
    · exact IntermediateField.subset_adjoin E _ (Set.mem_singleton_iff.mpr h)
    · have h' := he ⟨x, hx⟩ (fun e ↦ h (congrArg Subtype.val e))
      exact (IntermediateField.adjoin E {i.val}).algebraMap_mem ⟨x, h'⟩
  have halg (a : K) (h : a ∈ S) : IsAlgebraic (IntermediateField.adjoin E {i.val}) a :=
    IsAlgebraic.tower_top_of_subalgebra_le
      (show (IntermediateField.adjoin B s).toSubalgebra ≤
        ((IntermediateField.adjoin E {i.val}).restrictScalars B).toSubalgebra from hle) (ha a h)
  obtain ⟨T, hT, r, hr⟩ := exists_parameter_field S hS i.val ht halg
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap B E).injective
  obtain ⟨Y, hy, hv, hY⟩ := parameter_tangent T (hT (hsub i.property)) ht
  exact ⟨Y, E, hE, ht, he, hy, hv, T, hT, hY, r, hr⟩

/-- All derivations fixing the ground field have the same finite list of
parameter directions on the prescribed coefficients, with explicit weights. -/
theorem coefficient_split (S : Set K) (hS : S.Finite) :
    ∃ (s : Set K) (_ : Fintype s) (Y : s → Derivation ℤ K K),
      s ⊆ S ∧ AlgebraicIndependent B (Subtype.val : s → K) ∧
      (∀ i, IsParameterDirection B S s i (Y i)) ∧
      ∀ D ∈ relative B K, ∀ z ∈ S, D z = ∑ i : s, D i.val * Y i z := by
  obtain ⟨s, hfin, hsub, hs, ha⟩ := exists_finite_parameters B S hS
  let : Fintype s := hfin.fintype
  choose Y hy using direction B S hS hsub hs ha
  refine ⟨s, inferInstance, Y, hsub, hs, hy, ?_⟩
  intro D hd z hz
  refine parameter_expansion s Y ?_ ?_ ?_ D hd (ha z hz)
  · intro i
    obtain ⟨E, _, _, _, hE, _⟩ := hy i
    refine (mem_relative _).mpr fun b ↦ ?_
    rw [IsScalarTower.algebraMap_apply B E K]
    exact (mem_relative _).mp hE _
  · intro i
    obtain ⟨_, _, _, _, _, h, _⟩ := hy i
    exact h
  · intro i j h
    obtain ⟨E, _, _, he, hE, _⟩ := hy i
    exact (mem_relative _).mp hE (⟨j.val, he j h⟩ : E)

end ParameterCurve
