/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.MovingLine
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.TargetZeroProjection
public import AFPublic.Shared.RepresentationTheory.Quiver.ResidualEuler
public import Mathlib.RingTheory.Ideal.Height
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SemistableSpecialization
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableDecomposition
import AFPublic.Shared.RepresentationTheory.Quiver.SubrepVelocity
import AFPublic.Shared.RepresentationTheory.Quiver.MovingPair
import AFPublic.Shared.LinearAlgebra.Matrix.CorankOneDetection
import AFPublic.Shared.RingTheory.MvPolynomial.LargeGenericPoint
import Mathlib.Tactic

/-!
# The quadratic term at moving cofactor primes

For the corank-two part of `local-lemma-4`, the target coordinates at
the prime can depend on the independent source. We lift the source
and the target to a common field and use the height of the target
prime over the complex numbers.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction MvPolynomial Module

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a b : Q → ℕ} (τ : AIdx a b ≃ VIdx a b) {U : CoordRep ℂ Q a}
  {P : Ideal (MvPolynomial (RepVar b) ℂ)}

local notation "OpenAt" => ∃ W : CoordRep ℂ Q b, IsSemistable (coordLeftEulerWeight a) W ∧
  P ≤ RingHom.ker (eval (arrowCoords b b ℂ W))

include τ in
/-- A semistable specialization suffices for the subquotient inequalities
and the codimension estimate at the generic point. -/
theorem moving_pair_estimates {k : Type} [Field k] [IsAlgClosed k] [Algebra ℂ k]
    (A : CoordRep k Q a) (B : CoordRep k Q b)
    (hu : AlgebraicIndependent ℚ (arrowCoords a a ℂ U))
    (ha : arrowCoords a a k A = algebraMap ℂ k ∘ arrowCoords a a ℂ U)
    (hb : RingHom.ker (aeval (R := ℂ) (arrowCoords b b k B)).toRingHom = P)
    (hh : P.height ≤ 2) (ho : OpenAt) :
    pairCodim A B ≤ 2 ∧ SubquotientNonneg A B := by
  classical
  let : CharZero k := charZero_of_injective_algebraMap (algebraMap ℂ k).injective
  have hai : AlgebraicIndependent ℚ (arrowCoords a a k A) := by
    rw [ha]
    exact hu.map' (f := IsScalarTower.toAlgHom ℚ ℂ k) (algebraMap ℂ k).injective
  have hr : Set.range (arrowCoords a a k A) ⊆ Set.range (algebraMap ℂ k) := by
    rw [ha]
    exact Set.range_comp_subset_range _ _
  refine ⟨pairCodim_le_of_target_height (n := 2) hai hr (by rw [hb]; exact hh), ?_⟩
  apply subquotientNonneg_of_velocities (source_exists_pairVelocity hai)
  obtain ⟨W, hw, hP⟩ := ho
  have he : coordLeftEulerWeight a = leftEulerWeight a :=
    funext (coordLeftEulerWeight_eq_eulerForm a)
  rw [he] at hw
  have hs := isSemistable_of_specialization τ (B := B) hw (hb.le.trans hP)
  intro S
  let d := fun v ↦ finrank k (S.carrier v)
  let e := fun v ↦ finrank k ((Fin (b v) → k) ⧸ S.carrier v)
  let θ := leftEulerWeight a
  have ht : weight θ b = 0 := (weight_leftEulerWeight _ _).trans
    (eulerForm_eq_zero_of_schofieldIndex τ)
  have hd (v) : e v + d v = b v := by
    simpa [e, d] using (S.carrier v).finrank_quotient_add_finrank
  have hw' : weight θ e + weight θ d = 0 := by
    rw [← ht]
    simp only [weight, ← Finset.sum_add_distrib, ← mul_add, ← Nat.cast_add, hd]
  have hS : weight θ d ≤ 0 := hs S
  have h : 0 ≤ weight θ e := by lia
  rw [weight_leftEulerWeight] at h
  simpa only [pairEuler, Module.finrank_fin_fun] using h

private theorem hom_two_of_cofactors {k : Type} [Field k] [Infinite k] [DecidableEq (AIdx a b)]
    {A : CoordRep k Q a} {B : CoordRep k Q b}
    (hc : pairCodim A B ≤ 2) (h : SubquotientNonneg A B)
    (hz : schofieldDet τ A B = 0)
    (hadj : ((diffMatrix A B).submatrix id τ).adjugate = 0) :
    finrank k (homSpace A B) = 2 := by
  have he : pairEuler k (fun i ↦ Fin (a i) → k) (fun i ↦ Fin (b i) → k) = 0 := by
    simpa only [pairEuler, Module.finrank_fin_fun] using eulerForm_eq_zero_of_schofieldIndex τ
  have hx : homSpace A B ≠ ⊥ :=
    fun ht ↦ (schofieldDet_ne_zero_iff τ A B).mpr ht hz
  have hp : 0 < finrank k (homSpace A B) :=
    finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hx)
  have h₁ := h.ext_le_codim.trans hc
  have hr := finrank_homSpace_sub_finrank_extSpace A B
  change _ - _ = pairEuler k (fun i ↦ Fin (a i) → k) (fun i ↦ Fin (b i) → k) at hr
  by_contra hn
  have hd : finrank k (homSpace A B) = 1 := by lia
  refine Matrix.adjugate_ne_zero_of_corank_one _ ?_ hadj
  have ht := (homDifferential A B).finrank_range_add_finrank_ker
  have hf := (vertexCoords a b k).finrank_eq
  rw [Module.finrank_pi] at hf
  erw [Matrix.rank_submatrix _ (Equiv.refl _) τ, rank_diffMatrix, Fintype.card_congr τ]
  change finrank k (homDifferential A B).ker = 1 at hd
  lia

open Classical in
/-- At each prime of height at most two containing the determinant
and all cofactors, the determinant has an ordinary quadratic term
on a plane over an extension of the residue field. -/
theorem split_quadratic_of_cofactor_prime [P.IsPrime]
    (hu : AlgebraicIndependent ℚ (arrowCoords a a ℂ U))
    (hh : P.height ≤ 2) (ho : OpenAt)
    (hf : (rightSchofieldMatrix τ U).det ∈ P)
    (hc : ∀ i j, (rightSchofieldMatrix τ U).adjugate i j ∈ P) :
    ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (_ : Algebra ℂ k)
      (x y z : RepVar b → k) (u : kˣ),
      RingHom.ker (aeval (R := ℂ) x).toRingHom = P ∧ ∀ s t : k,
        let p := aeval (R := ℂ) (fun j ↦ Polynomial.C (x j) + Polynomial.X *
          Polynomial.C (s * y j + t * z j)) (rightSchofieldMatrix τ U).det
        p.coeff 0 = 0 ∧ p.coeff 1 = 0 ∧ p.coeff 2 = u.val * (s * t) := by
  obtain ⟨k, _, _, _, _, _, x, _, he, _⟩ :=
    exists_large_generic_point (K := ℚ) P Empty
  let : CharZero k := charZero_of_injective_algebraMap (algebraMap ℂ k).injective
  let A : CoordRep k Q a := (arrowCoords _ _ k).symm (algebraMap ℂ k ∘ arrowCoords a a ℂ U)
  let B : CoordRep k Q b := (arrowCoords _ _ k).symm x
  have ha : arrowCoords a a k A = algebraMap ℂ k ∘ arrowCoords a a ℂ U :=
    LinearEquiv.apply_symm_apply _ _
  have hb : arrowCoords b b k B = x := LinearEquiv.apply_symm_apply _ _
  rw [← hb] at he
  obtain ⟨hd, hs⟩ := moving_pair_estimates τ A B hu ha he hh ho
  have hi : AlgebraicIndependent ℚ (arrowCoords a a k A) := by
    rw [ha]
    exact hu.map' (f := IsScalarTower.toAlgHom ℚ ℂ k) (algebraMap ℂ k).injective
  have hmem (f : MvPolynomial (RepVar b) ℂ) :
      aeval (arrowCoords b b k B) f = 0 ↔ f ∈ P := by
    rw [← he]
    rfl
  have hz : schofieldDet τ A B = 0 := by
    have hh' := (hmem _).mpr hf
    rw [rightSchofieldMatrix_det, aeval_schofieldPolyRight] at hh'
    exact hh'
  have hadj : ((diffMatrix A B).submatrix id τ).adjugate = 0 := by
    have hmap := aeval_rightSchofieldMatrix τ U B
    change _ = (diffMatrix A B).submatrix id τ at hmap
    erw [← hmap, ← AlgHom.map_adjugate]
    ext i j
    exact (hmem _).mpr (hc i j)
  have ht := hom_two_of_cofactors τ hd hs hz hadj
  obtain ⟨Y, Z, u, h⟩ :=
    targetDetLine_quadratic_of_corank_two_moving τ hi hd hs ht
  refine ⟨k, inferInstance, inferInstance, inferInstance, _, arrowCoords b b k Y,
    arrowCoords b b k Z, u, he, fun s t ↦ ?_⟩
  have hl := aeval_rightSchofieldMatrix_det_line τ U B (s • Y + t • Z)
  erw [map_add, map_smul, map_smul] at hl
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hl
  dsimp only
  rw [hl]
  exact h s t

end StretchedLRFiniteness.Skeleton
