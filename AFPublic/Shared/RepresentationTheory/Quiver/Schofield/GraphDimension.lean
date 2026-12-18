/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.FreeGraphMotion
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.SelectedDifferential
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Transcendence degree of the free graph field

The free graph field has one transcendence direction for every chart
coordinate. The Euler difference accounts for the excess graph directions
over the ambient representation coordinates.
-/

public section

namespace Quiver.RepSpace

private theorem trdeg_rational_var {σ k : Type} [Field k] :
    Algebra.trdeg k (FractionRing (MvPolynomial σ k)) = Cardinal.mk σ := by
  let P := MvPolynomial σ k
  let F := FractionRing P
  let : Algebra.IsAlgebraic P F := IsLocalization.isAlgebraic F (nonZeroDivisors P)
  calc
    Algebra.trdeg k F = Algebra.trdeg k P + Algebra.trdeg P F :=
      (trdeg_add_eq k P (A := F)).symm
    _ = Cardinal.mk σ := by
      simp only [trdeg_eq_zero (R := P) (A := F), add_zero, P,
        MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id]

/-- The ambient arrow coordinates, extra variables, and excess graph directions account
for the transcendence degree of the free graph field. -/
theorem trdeg_free_graph {ε Q k : Type} [Fintype ε] [Field k] [Quiver.{0} Q] [Fintype Q]
    [∀ i j : Q, Fintype (i ⟶ j)] {b c : Q → ℕ} {n : ℕ}
    (h : Fintype.card (AIdx b c) + n = Fintype.card (VIdx b c)) :
    Algebra.trdeg k
      (FractionRing (MvPolynomial (AIdx c b) (FractionRing (MvPolynomial (FreeGraphVar ε b c) k))))
      ≤ ↑(Fintype.card (RepVar (b + c)) + Fintype.card (ε ⊕ Fin n)) := by
  have hcard : Fintype.card (FreeGraphVar ε b c) + Fintype.card (AIdx c b) =
      Fintype.card (RepVar (b + c)) + Fintype.card (ε ⊕ Fin n) := by
    have hc := card_selectedChartVar (a := b) (b := c)
    change Fintype.card (SelectedChartVar b c) = Fintype.card (RepVar (b + c)) at hc
    rw [← hc]
    simp only [FreeGraphVar, ChartDiagonalVar, SelectedChartVar, Fintype.card_sum, Fintype.card_fin]
    lia
  let F := FractionRing (MvPolynomial (FreeGraphVar ε b c) k)
  let Ω := FractionRing (MvPolynomial (AIdx c b) F)
  calc
    Algebra.trdeg k Ω = Algebra.trdeg k F + Algebra.trdeg F Ω :=
      (trdeg_add_eq k F (A := Ω)).symm
    _ = ↑(Fintype.card (FreeGraphVar ε b c) + Fintype.card (AIdx c b)) := by
      rw [trdeg_rational_var, trdeg_rational_var, Cardinal.mk_fintype, Cardinal.mk_fintype,
        Nat.cast_add]
    _ ≤ _ := by rw [hcard]

end Quiver.RepSpace
