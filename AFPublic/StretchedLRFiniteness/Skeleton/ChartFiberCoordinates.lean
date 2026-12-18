/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.FiberJets
public import AFPublic.StretchedLRFiniteness.Skeleton.GeometricRelation
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.InteriorDeterminant
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# From independent chart coordinates to the injective degree estimate

We allow a field extension to restore graph and source frame coordinates.
The derivations are only needed on the original extension chart.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace MvPolynomial

variable {Q : FiniteAcyclicQuiver} {a c : Q.Vertex → ℕ}

local notation "R" => ChartDiagonalField ℂ a c
local notation "P" => MvPolynomial (AIdx c a) R
local notation "Ω" => FractionRing P
local notation "ρ" => algebraMap P Ω

variable (a c) in
/-- A target over the constants, and a source with all but one coordinate
independent over them. A common scalar allows a change of source frame.
The comparison with the constants is only required on the original field. -/
@[expose] def ChartFiberCoordinates : Prop :=
  ∃ (δ : Type) (D : δ → Derivation ℂ Ω Ω),
    (∀ j (r : R), ∃ q : P, q.totalDegree ≤ 1 ∧ D j (ρ (C r)) = ρ q) ∧
    (∀ j (i : AIdx c a), D j (ρ (X i)) = 0) ∧
    ∃ (F L : Type) (_ : Field F) (_ : Field L) (_ : Algebra ℂ F) (_ : Algebra F L)
      (_ : Algebra ℂ L) (_ : IsScalarTower ℂ F L) (φ : Ω →+* L)
      (y : RepVar (a + c) → F) (x : RepVar a → L) (j : RepVar a) (u : L),
      (∀ z : Ω, (∀ t, D t z = 0) ↔ ∃ r : F, φ z = algebraMap F L r) ∧
      AlgebraicIndependent ℂ y ∧
      AlgebraicIndependent F (fun i : {i : RepVar a // i ≠ j} => x i) ∧
      (∀ g ∈ semiInvariants ℂ (a + c) (eulerWeightLeft a),
        φ (ρ (chartExtensionRestriction ℂ a c g)) = algebraMap F L (aeval y g)) ∧
      ∀ f ∈ semiInvariants ℂ a (eulerWeightRight (a + c)),
        aeval x f = u * φ (ρ (C (aeval (diagonalSource ℂ a c) f)))

/-- The constants contribute no additional linear relation on the chart.
The determinant already accounts for the one missing source coordinate. -/
theorem ChartFiberCoordinates.separatesOnFiber (h : ChartFiberCoordinates a c)
    (hp : Pair.IsReduced ⟨Q, a, a + c⟩) (hi : ¬ InteriorMixedComponent ⟨Q, a, a + c⟩) :
    SeparatesOnFiber a c := by
  obtain ⟨n, τ, B, E, _, he, hir⟩ := exists_geometric_pairing_of_no_interior hp hi
  obtain ⟨δ, D, hd, hx, F, L, _, _, _, _, _, _, φ, y, x, j, u, hconst, hy, hx', ht, hs⟩ := h
  let w := fun i => chartExtensionRestriction ℂ a c (E i).val
  let z := fun i => aeval (diagonalSource ℂ a c) (B i).val
  have hw (i) : φ (ρ (w i)) = algebraMap F L (aeval y (E i).val) :=
    ht (E i).val (E i).property
  have hz (i) : aeval x (B i).val = u * φ (ρ (C (z i))) := hs (B i).val (B i).property
  refine ⟨n, τ, B, E, he, ?_, δ, D, hd, hx, ?_, ?_⟩
  · intro h0
    have hne : aeval y (E 0).val ≠ 0 := by
      intro h'
      exact E.ne_zero 0 (Subtype.ext (hy.eq_zero_of_aeval_eq_zero _ h'))
    apply (map_ne_zero_iff _ (algebraMap F L).injective).mpr hne
    rw [← hw, show w 0 = 0 from h0, map_zero, map_zero]
  · intro t i
    exact (hconst (ρ (w i))).mpr ⟨_, hw i⟩ t
  intro v hv hrel
  choose r hr using fun i => (hconst (v i)).mp (fun t => hv t i)
  have hpair := diagonalSource_pairing_zero hp.2.2.2.1.1 τ
    (fun i => (B i).val) (fun i => (E i).val) he
  rw [Fintype.linearCombination_apply] at hpair
  simp only [smul_eq_C_mul] at hpair
  change ∑ i, C (z i) * w i = 0 at hpair
  have hp' : ∑ i, algebraMap F L (aeval y (E i).val) * aeval x (B i).val = 0 := by
    simp_rw [hz, ← hw]
    rw [show (∑ i, φ (ρ (w i)) * (u * φ (ρ (C (z i))))) =
        u * φ (ρ (∑ i, C (z i) * w i)) by
      simp only [map_sum, map_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring, hpair, map_zero, map_zero, mul_zero]
  have hr' : ∑ i, aeval x (B i.succ).val * algebraMap F L (r i) = 0 := by
    simp_rw [hz, ← hr, mul_assoc, ← map_mul, ← Finset.mul_sum, ← map_sum]
    rw [hrel, map_zero, mul_zero]
  have hr0 := independent_tail_on_geometric_fiber τ B E he hir y hy x j hx' hp' r hr'
  intro i
  apply φ.injective
  rw [hr, hr0, map_zero, map_zero]

/-- The coordinate criterion bounds the full source degree without an
additional assumption on the first derivative divisor. -/
theorem ChartFiberCoordinates.sourceDegree_le (h : ChartFiberCoordinates a c)
    (hp : Pair.IsReduced ⟨Q, a, a + c⟩) (hi : ¬ InteriorMixedComponent ⟨Q, a, a + c⟩)
    (hExt : genericExt a c ℂ = 0) :
    Pair.sourceDegree ⟨Q, a, a + c⟩ ≤ (Pair.coeff ⟨Q, a, a + c⟩ - 1) ^ 2 + 1 :=
  sourceDegree_le_of_separatesOnFiber hp hi hExt (h.separatesOnFiber hp hi)

end StretchedLRFiniteness.Skeleton
