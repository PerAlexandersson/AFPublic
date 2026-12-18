/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.DominantJacobian
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces
import AFPublic.Shared.RingTheory.MvPolynomial.ThreeSquarefreeSections
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # Dominance of a three-dimensional squarefree weight space -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace MvPolynomial

private theorem exists_unit_zpow (n : ℤ) (hn : n ≠ 0) (t : ℂˣ) :
    ∃ u : ℂˣ, u ^ n = t := by
  have root (m : ℕ) (hm : 0 < m) : ∃ u : ℂˣ, u ^ m = t := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (t : ℂ) hm
    have hne : z ≠ 0 := by
      intro he
      rw [he, zero_pow hm.ne'] at hz
      exact t.ne_zero hz.symm
    exact ⟨Units.mk0 z hne, Units.ext (by simpa using hz)⟩
  match n with
  | (m : ℕ) =>
    obtain ⟨u, hu⟩ := root m (by lia)
    exact ⟨u, by rw [zpow_natCast, hu]⟩
  | .negSucc m =>
    obtain ⟨u, hu⟩ := root (m + 1) (Nat.succ_pos _)
    exact ⟨u⁻¹, by rw [zpow_negSucc, inv_pow, inv_inv, hu]⟩

variable {Q : FiniteAcyclicQuiver} {a : Q.Vertex → ℕ} {θ : Q.Vertex → ℤ}

private theorem exists_scalar_gauge (ha : Sincere a) (hθ : θ ≠ 0) (t : ℂˣ) :
    ∃ g : GaugeGroup ℂ Q.Vertex (fun i => Fin (a i) → ℂ), weightCharacter θ g = t := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hθ
  obtain ⟨u, hu⟩ := exists_unit_zpow (θ i) hi t
  let j : Fin (a i) := ⟨0, ha i⟩
  let g : GaugeGroup ℂ Q.Vertex (fun r => Fin (a r) → ℂ) :=
    Function.update 1 i (coordinateScale j u)
  have hd (r : Q.Vertex) : LinearEquiv.det (g r) = if r = i then u else 1 := by
    by_cases hr : r = i
    · subst r
      simp [g, det_coordinateScale]
    · simp [g, hr]
  refine ⟨g, ?_⟩
  simp only [weightCharacter]
  simp_rw [hd]
  simpa using hu

/-- Any three linearly independent sections of a squarefree character space
on sincere dimensions are algebraically independent. -/
theorem algebraicIndependent_triple_of_squarefree (ha : Sincere a)
    (hsq : characterSquarefree a θ) (B : Fin 3 → semiInvariants ℂ a θ)
    (hi : LinearIndependent ℂ B) :
    AlgebraicIndependent ℂ (fun i => (B i).val) := by
  have hθ : θ ≠ 0 := by
    intro hz
    have hpos : 0 < Module.finrank ℂ (semiInvariants ℂ a θ) := by
      rw [hz, finrank_semiInvariants_zero Q.increasing]
      exact zero_lt_one
    let _ := Module.finite_of_finrank_pos hpos
    have he := hi.fintype_card_le_finrank
    rw [hz, finrank_semiInvariants_zero Q.increasing, Fintype.card_fin] at he
    lia
  let V := semiInvariants ℂ a θ
  apply algebraicIndependent_of_squarefree_sections
  · exact hi.map' V.subtype (LinearMap.ker_eq_bot.mpr V.subtype_injective)
  · intro f hf
    have hv : Submodule.span ℂ (Set.range fun i => (B i).val) ≤ V := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact (B i).property
    exact hsq f (hv hf)
  · intro y t ht
    obtain ⟨g, hg⟩ := exists_scalar_gauge ha hθ (Units.mk0 t ht)
    refine ⟨inverseGaugeCoords a g y, fun i => ?_⟩
    rw [← eval_polynomialGaugePullback, (B i).property g, hg, smul_eq_C_mul, map_mul, eval_C]
    rfl

/-- A basis of a three-dimensional squarefree character space on sincere
dimensions of an acyclic quiver is algebraically independent. -/
theorem algebraicIndependent_three_of_squarefree (ha : Sincere a)
    (hsq : characterSquarefree a θ) (B : Module.Basis (Fin 3) ℂ (semiInvariants ℂ a θ)) :
    AlgebraicIndependent ℂ (fun i => (B i).val) := by
  exact algebraicIndependent_triple_of_squarefree ha hsq B B.linearIndependent

/-- A full Jacobian minor on either side of the three-section determinant. -/
theorem exists_jacobian_minor_three_of_squarefree (ha : Sincere a)
    (hsq : characterSquarefree a θ) (B : Module.Basis (Fin 3) ℂ (semiInvariants ℂ a θ)) :
    ∃ e : Fin 3 ↪ RepVar a,
      (Matrix.of fun i j : Fin 3 => pderiv (e j) (B i).val).det ≠ 0 :=
  AlgebraicGeometry.exists_det_submatrix_jacobiMatrix_ne_zero_of_algebraicIndependent _
    (algebraicIndependent_three_of_squarefree ha hsq B)

end StretchedLRFiniteness.Skeleton
