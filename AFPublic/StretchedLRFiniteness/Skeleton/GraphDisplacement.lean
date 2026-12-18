/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import AFPublic.StretchedLRFiniteness.Skeleton.GraphPoint
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import AFPublic.Shared.RingTheory.Derivation.LinearCoefficients

/-!
# Displacements of the diagonal blocks on the graph chart

The off-diagonal entries multiply the prescribed graph velocity to give the two diagonal
block velocities. These displacements are linear in the off-diagonal entries and fix
those entries.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace MvPolynomial

variable {Q : FiniteAcyclicQuiver} {a c : Q.Vertex → ℕ}
  {L : Type} [Field L] [Algebra ℂ L]

local notation "R" => ChartDiagonalField ℂ a c
local notation "P" => MvPolynomial (AIdx c a) R
local notation "Ω" => FractionRing P
local notation "ρ" => algebraMap P Ω
local notation "G" => VIdx a c
local notation "I" => MvPolynomial (ChartDiagonalVar a c) ℂ

/-- Prescribing a graph velocity gives diagonal displacements over the generic extension
field, fixing the off-diagonal block and sending coefficients to degree at most one. -/
theorem exists_graph_displacement (φ : Ω →ₐ[ℂ] L) (g : G → L)
    (h : ∀ i, Matrix (Fin (c i)) (Fin (a i)) R) :
    let p := chartPtEquiv (graphPoint φ g)
    let u := fun i ↦ (h i).map (fun r ↦ φ (ρ (C r)))
    ∃ D : Derivation ℂ Ω Ω,
      (∀ r : R, ∃ q : P, q.totalDegree ≤ 1 ∧ D (ρ (C r)) = ρ q) ∧
      (∀ i : AIdx c a, D (ρ (X i)) = 0) ∧
      ∀ E : Derivation ℂ L L, (∀ z, E (φ z) = φ (D z)) →
        (∀ i j e, (p.A i j e).map E = p.X i j e * u i) ∧
        (∀ i j e, (p.B i j e).map E = -(u j * p.X i j e)) ∧
        (∀ i j e, (p.X i j e).map E = 0) := by
  intro p u
  classical
  let v (z : AIdx c a) : ChartDiagonalVar a c → R := Sum.elim
    (fun t ↦ ∑ s : Fin (c t.1.1), if z = ⟨t.1, t.2.1, s⟩ then h t.1.1 s t.2.2 else 0)
    (fun t ↦ ∑ s : Fin (a t.1.2.1), if z = ⟨t.1, s, t.2.2⟩ then -h t.1.2.1 t.2.1 s else 0)
  obtain ⟨D, hlin, hfixed, hdiag⟩ := Derivation.exists_linear_displacement v
  refine ⟨D, hlin, hfixed, ?_⟩
  intro E hE
  let F : R →+* L := φ.toRingHom.comp (RingHom.comp ρ C)
  have hsum {κ : Type} [Fintype κ] (f : AIdx c a → L) (q : κ → AIdx c a) (b : κ → R) :
      (∑ z, f z * F (∑ s, if z = q s then b s else 0)) = ∑ s, f (q s) * F (b s) := by
    simp only [map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [apply_ite, map_zero, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  refine ⟨?_, ?_, ?_⟩
  · intro i j e
    ext r s
    rw [Matrix.map_apply, Matrix.mul_apply]
    change E (φ (ρ (C (algebraMap I R (X (Sum.inl ⟨⟨i, j, e⟩, r, s⟩)))))) =
      ∑ t : Fin (c i), φ (ρ (X ⟨⟨i, j, e⟩, r, t⟩)) * F (h i t s)
    rw [hE, hdiag, map_sum]
    simp only [map_mul]
    change (∑ z, φ (ρ (X z)) * F
      (∑ t : Fin (c i), if z = ⟨⟨i, j, e⟩, r, t⟩ then h i t s else 0)) = _
    exact hsum (fun z ↦ φ (ρ (X z))) (fun t ↦ ⟨⟨i, j, e⟩, r, t⟩) (fun t ↦ h i t s)
  · intro i j e
    ext r s
    rw [Matrix.map_apply, Matrix.neg_apply, Matrix.mul_apply]
    change E (φ (ρ (C (algebraMap I R (X (Sum.inr ⟨⟨i, j, e⟩, r, s⟩)))))) =
      -(∑ t : Fin (a j), F (h j r t) * φ (ρ (X ⟨⟨i, j, e⟩, t, s⟩)))
    rw [hE, hdiag, map_sum]
    simp only [map_mul]
    change (∑ z, φ (ρ (X z)) * F
      (∑ t : Fin (a j), if z = ⟨⟨i, j, e⟩, t, s⟩ then -h j r t else 0)) = _
    rw [hsum]
    simp only [map_neg, mul_neg, Finset.sum_neg_distrib]
    apply congrArg Neg.neg
    exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
  · intro i j e
    ext r s
    change E (φ (ρ (X ⟨⟨i, j, e⟩, r, s⟩))) = 0
    rw [hE, hfixed, map_zero]

end StretchedLRFiniteness.Skeleton
