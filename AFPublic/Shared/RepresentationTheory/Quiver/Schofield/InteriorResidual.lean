/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ResidualSeparation
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.InteriorRank
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ChartResidual
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.FifthDimension
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ResidualWitness
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GenericRankTwo
import Mathlib.Tactic

/-!
# An interior common image followed by a second step

Two independent families on the two extension charts give four dimensions.
A further common image on the residual pair gives an extra functional
annihilating the first family and independent of the second.
-/

public section

noncomputable section

namespace Quiver.RepSpace

open MvPolynomial

variable {Q k ι : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  [Field k] [CharZero k] [IsAlgClosed k] [Fintype ι]
  {a b c u w : Q → ℕ} {θ η : Q → ℤ}

/-- An interior common image costs at least five dimensions if there
is a further common image on the residual pair. -/
theorem five_le_of_interior_residual
    (B : Module.Basis ι k (semiInvariants k (a + b) θ))
    (D : Module.Basis ι k (semiInvariants k (b + c) η))
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : genericExt a b k = 0) (hbc : genericExt b c k = 0)
    {A : CoordRep k Q (a + b)} (hA : Reduction.IsDimensionStable θ A)
    {W : CoordRep k Q (b + c)} (hW : Reduction.IsDimensionStable η W)
    (hV : semiInvariants k (a + b) θ ≠ ⊥)
    (hU : semiInvariants k (b + c) η ≠ ⊥)
    (hgcd : ∀ p : MvPolynomial (RepVar (a + b)) k,
      Irreducible p → ∃ f ∈ semiInvariants k (a + b) θ, ¬ p ∣ f)
    (hgcd' : ∀ p : MvPolynomial (RepVar (b + c)) k,
      Irreducible p → ∃ f ∈ semiInvariants k (b + c) η, ¬ p ∣ f)
    (hs : eulerForm Q (fun i ↦ ((a + b) i : ℤ)) (fun i ↦ ((b + c) i : ℤ)) = 0)
    (hr : eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (c i : ℤ)) = 0)
    (H : ResidualChain k u w a c 1)
    (hgen : Generically k fun x ↦ Generically k fun y ↦
      ∑ i, eval x (B i).val * eval y (D i).val ≠ 0)
    (hsound : ∀ x y, ∑ i, eval x (B i).val * eval y (D i).val ≠ 0 →
      homSpace ((arrowCoords (a + b) (a + b) k).symm x)
        ((arrowCoords (b + c) (b + c) k).symm y) = ⊥) : 5 ≤ Fintype.card ι := by
  have hl := generically_sum_swap
    (generically_two_le_rank_chart B ha hb hab hA hV hgcd)
  have ht := (generically_two_le_rank_chart D hb hc hbc hW hU hgcd').sum_elim
  obtain ⟨m, ⟨hleft, hright⟩, hgood⟩ :=
    ((hl.and ht).and (generically_chart_blocks hab hgen)).exists_point
  obtain ⟨_, x₀, _, hx₀, hg⟩ := hgood.exists_point
  obtain ⟨_, gr⟩ := hright.exists_point
  obtain ⟨_, _, gl, hy, hhom⟩ :=
    exists_residual_witness H hleft (generically_chart_blocks hbc hg)
  obtain ⟨_, y₀, _, hy₀, hne⟩ := hy.exists_point
  refine five_le_of_extra_column _ _ gl gr ?_
    (fun i ↦ eval (chartMap x₀) (B i).val) (fun i ↦ eval (chartMap y₀) (D i).val)
    ?_ ?_ hne
  · intro x y
    by_contra hn
    exact hom_ne_bot_of_shared_chart hb x.val y.val
      (fun t ↦ (x.property.2 t).trans (y.property.1 t).symm) (hsound _ _ hn)
  · intro x
    by_contra hn
    apply hhom
    have hh := residual_hom_eq_bot_of_charts hs hr x.val y₀ (hsound _ _ hn)
    rw [funext x.property.1, funext hy₀] at hh
    exact hh
  · intro y
    by_contra hn
    exact hom_ne_bot_of_shared_chart hb x₀ y.val
      (fun t ↦ (hx₀ t).trans (y.property.1 t).symm) (hsound _ _ hn)

end Quiver.RepSpace
