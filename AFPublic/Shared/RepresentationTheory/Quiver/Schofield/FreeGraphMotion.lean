/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.FlatRestriction
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import AFPublic.Shared.RingTheory.Derivation.LinearCoefficients

/-!
# Free graph motion over the triangular extension field

The graph, diagonal, and extra coordinates are rational coefficients, with polynomial
parameters for the off-diagonal entries. We prescribe the graph and extra motions by a
coefficient derivation. A displacement linear in the off-diagonal entries gives the two
diagonal velocities.
-/

public section

namespace Quiver.RepSpace

open MvPolynomial

variable {Q : Type} [Quiver.{0} Q]

/-- Coefficient variables for the graph chart, with a separate set of extra coordinates. -/
abbrev FreeGraphVar (ε : Type) (b c : Q → ℕ) := ε ⊕ VIdx b c ⊕ ChartDiagonalVar b c

variable {k ε : Type} [Field k] {b c : Q → ℕ}

local notation "A" => MvPolynomial (FreeGraphVar ε b c) k
local notation "F" => FractionRing A
local notation "P" => MvPolynomial (AIdx c b) F
local notation "Ω" => FractionRing P
local notation "ρ" => algebraMap P Ω
local notation "ι" => (fun i : FreeGraphVar ε b c ↦ algebraMap A F (X i))

variable (k ε b c) in
/-- The chart over its fraction field, with the off-diagonal entries as polynomial variables. -/
@[expose] noncomputable def freeGraphPoint : ChartVar b c → Ω :=
  Sum.elim (fun t ↦ ρ (C (ι (.inr (.inl t)))))
    (Sum.elim (fun t ↦ ρ (C (ι (.inr (.inr (.inl t))))))
      (Sum.elim (fun t ↦ ρ (C (ι (.inr (.inr (.inr t)))))) (fun t ↦ ρ (X t))))

variable [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]

set_option maxHeartbeats 500000 in
-- The blockwise equalities require reductions through both fraction-field embeddings.
/-- Prescribe the graph and extra velocities, with the corresponding diagonal displacements
and fixed off-diagonal parameters. The derivation of each coefficient is at most linear in
the off-diagonal parameters. -/
theorem exists_free_graph_motion (v : ε → F) (h : ∀ i, Matrix (Fin (c i)) (Fin (b i)) F) :
    let p := chartPtEquiv (freeGraphPoint k ε b c)
    let u := fun i ↦ (h i).map (fun r ↦ ρ (C r))
    ∃ D : Derivation k Ω Ω,
      (∀ r : F, ∃ q : P, q.totalDegree ≤ 1 ∧ D (ρ (C r)) = ρ q) ∧
      (∀ i : AIdx c b, D (ρ (X i)) = 0) ∧
      (∀ i : ε, D (ρ (C (ι (.inl i)))) = ρ (C (v i))) ∧
      (∀ i, (p.C i).map D = u i) ∧
      (∀ i j e, (p.A i j e).map D = p.X i j e * u i) ∧
      (∀ i j e, (p.B i j e).map D = -(u j * p.X i j e)) ∧
      (∀ i j e, (p.X i j e).map D = 0) := by
  intro p u
  classical
  let : Fintype Q := Fintype.ofFinite Q
  let : ∀ i j : Q, Fintype (i ⟶ j) := fun i j ↦ Fintype.ofFinite (i ⟶ j)
  let dvel (z : AIdx c b) : FreeGraphVar ε b c → F := Sum.elim (fun _ ↦ 0)
    (Sum.elim (fun _ ↦ 0) (Sum.elim
      (fun t ↦ ∑ s : Fin (c t.1.1), if z = ⟨t.1, t.2.1, s⟩ then h t.1.1 s t.2.2 else 0)
      (fun t ↦ ∑ s : Fin (b t.1.2.1),
        if z = ⟨t.1, s, t.2.2⟩ then -h t.1.2.1 t.2.1 s else 0)))
  let cvel : FreeGraphVar ε b c → F :=
    Sum.elim v (Sum.elim (fun t ↦ h t.1 t.2.1 t.2.2) (fun _ ↦ 0))
  obtain ⟨D₁, hlin, hX₁, hdiag⟩ := Derivation.exists_linear_displacement dvel
  obtain ⟨d₂, hd₂⟩ := Derivation.exists_rational_derivation cvel
  obtain ⟨D₂, hconst, hX₂⟩ :=
    Derivation.exists_rational_extension d₂ (fun _ : AIdx c b ↦ 0)
  let D := D₁ + D₂
  let ψ : F →+* Ω := RingHom.comp ρ C
  have hD (j : FreeGraphVar ε b c) :
      D (ρ (C (ι j))) = (∑ z, ρ (X z) * ψ (dvel z j)) + ψ (cvel j) := by
    change D₁ (ρ (C (ι j))) + D₂ (ρ (C (ι j))) = _
    rw [hdiag, hconst, hd₂]
    rfl
  have hcoeff (r : F) : ∃ q : P, q.totalDegree ≤ 1 ∧ D (ρ (C r)) = ρ q := by
    obtain ⟨q, hq, hval⟩ := hlin r
    refine ⟨q + C (d₂ r), (totalDegree_add _ _).trans (by simpa using hq), ?_⟩
    change D₁ (ρ (C r)) + D₂ (ρ (C r)) = _
    rw [hval, hconst, map_add]
  have hfixed (i : AIdx c b) : D (ρ (X i)) = 0 := by
    change D₁ (ρ (X i)) + D₂ (ρ (X i)) = 0
    rw [hX₁, hX₂, add_zero]
  have hsum {κ : Type} [Fintype κ] (f : AIdx c b → Ω) (q : κ → AIdx c b) (w : κ → F) :
      (∑ z, f z * ψ (∑ s, if z = q s then w s else 0)) = ∑ s, f (q s) * ψ (w s) := by
    simp only [map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [apply_ite, map_zero, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine ⟨D, hcoeff, hfixed, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    change D (ρ (C (ι (.inl i)))) = ψ (v i)
    rw [hD]
    simp [dvel, cvel]
  · intro i
    ext r s
    change D (ρ (C (ι (.inr (.inl ⟨i, r, s⟩))))) = ψ (h i r s)
    rw [hD]
    simp [dvel, cvel]
  · intro i j e
    ext r s
    rw [Matrix.map_apply, Matrix.mul_apply]
    change D (ρ (C (ι (.inr (.inr (.inl ⟨⟨i, j, e⟩, r, s⟩)))))) =
      ∑ t : Fin (c i), ρ (X ⟨⟨i, j, e⟩, r, t⟩) * ψ (h i t s)
    rw [hD]
    change (∑ z, ρ (X z) * ψ
      (∑ t : Fin (c i), if z = ⟨⟨i, j, e⟩, r, t⟩ then h i t s else 0)) + ψ 0 = _
    rw [map_zero, add_zero]
    exact hsum (fun z ↦ ρ (X z)) (fun t ↦ ⟨⟨i, j, e⟩, r, t⟩) (fun t ↦ h i t s)
  · intro i j e
    ext r s
    rw [Matrix.map_apply, Matrix.neg_apply, Matrix.mul_apply]
    change D (ρ (C (ι (.inr (.inr (.inr ⟨⟨i, j, e⟩, r, s⟩)))))) =
      -(∑ t : Fin (b j), ψ (h j r t) * ρ (X ⟨⟨i, j, e⟩, t, s⟩))
    rw [hD]
    change (∑ z, ρ (X z) * ψ
      (∑ t : Fin (b j), if z = ⟨⟨i, j, e⟩, t, s⟩ then -h j r t else 0)) + ψ 0 = _
    rw [map_zero, add_zero, hsum]
    simp only [map_neg, mul_neg, Finset.sum_neg_distrib]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun t _ ↦ mul_comm _ _)
  · intro i j e
    ext r s
    exact hfixed ⟨⟨i, j, e⟩, r, s⟩

end Quiver.RepSpace
