/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayJets
import Mathlib.Tactic
import AFPublic.Shared.RingTheory.MvPolynomial.JacobianAlgebraicIndependent
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayHomogenization
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Algebra.CharZero.Infinite

/-! # The polynomial Jacobian criterion for a common-denominator parametrization -/

@[expose] public section

noncomputable section

namespace MvPolynomial

variable {k σ I : Type*} [Field k]

/-- The extra coordinate is `z*d`; the remaining coordinates are `z*Nᵢ`. -/
def auxiliaryFamily (d : MvPolynomial σ k) (N : I → MvPolynomial σ k) :
    Option I → MvPolynomial (Option σ) k :=
  fun i ↦ X none * rename some (Option.elim' d N i)

/-- Renaming the original variables retains their first-order values. -/
theorem jetEval_rename_some (x v : σ → k) (z dz : k) (p : MvPolynomial σ k) :
    jetEval (Option.elim' z x) (Option.elim' dz v) (rename some p) = jetEval x v p := by
  exact jetEval_rename (Option.elim' z x) (Option.elim' dz v) some p

/-- If the normalized numerators realize every infinitesimal target value, then
one extra polynomial variable gives a surjective Jacobian, hence independent
polynomial coordinates. -/
theorem algebraicIndependent_auxiliaryFamily_of_jet_surjective
    [CharZero k] [Finite σ] [Finite I]
    (d : MvPolynomial σ k) (N : I → MvPolynomial σ k) (x : σ → k)
    (hd : eval x d ≠ 0) (f : I → k)
    (hN : ∀ w : I → k, ∃ v : σ → k, ∀ i,
      jetEval x v (N i) = jetEval x v d * DualNumber.firstOrder (f i) (w i)) :
    AlgebraicIndependent k (auxiliaryFamily d N) := by
  classical
  let : Fintype σ := Fintype.ofFinite σ
  apply algebraicIndependent_of_mulVec_surjective_jacobiMatrixAt_of_charZero
    (v := Option.elim' (1 / eval x d) x)
  intro w
  obtain ⟨v, hv⟩ := hN (fun i ↦ w (some i) - w none * f i)
  let u := jetEval x v d
  let z : DualNumber k := DualNumber.firstOrder 1 (w none) * u⁻¹
  have hu : u.fst ≠ 0 := by simpa [u] using hd
  have hz : z.fst = 1 / eval x d := by
    simp only [z, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inv,
      DualNumber.fst_firstOrder, u, fst_jetEval, one_mul, one_div]
  have hzu : z * u = DualNumber.firstOrder 1 (w none) := by
    dsimp [z]
    rw [mul_assoc, TrivSqZeroExt.inv_mul_cancel hu, mul_one]
  let v' : Option σ → k := Option.elim' z.snd v
  have hX : jetEval (Option.elim' (1 / eval x d) x) v'
      (X none : MvPolynomial (Option σ) k) = z := by
    rw [jetEval_X]
    apply TrivSqZeroExt.ext
    · simpa only [DualNumber.fst_firstOrder, Option.elim'_none] using hz.symm
    · rfl
  have hP (p : MvPolynomial σ k) :
      jetEval (Option.elim' (1 / eval x d) x) v' (rename some p) = jetEval x v p :=
    jetEval_rename_some x v _ _ p
  refine ⟨v', ?_⟩
  rw [jacobiMatrixAt_mulVec_eq_jet]
  funext i
  cases i with
  | none =>
    change (jetEval (Option.elim' (1 / eval x d) x) v'
      (X none * rename some d)).snd = w none
    rw [map_mul, hX, hP]
    change (z * u).snd = w none
    rw [hzu, DualNumber.snd_firstOrder]
  | some i =>
    change (jetEval (Option.elim' (1 / eval x d) x) v'
      (X none * rename some (N i))).snd = w (some i)
    rw [map_mul, hX, hP, hv i, ← mul_assoc]
    change ((z * u) * DualNumber.firstOrder (f i) (w (some i) - w none * f i)).snd = _
    rw [hzu]
    simp only [DualNumber.snd_mul, DualNumber.fst_firstOrder,
      DualNumber.snd_firstOrder, one_mul]
    ring

end MvPolynomial
