/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.MovingSingular
public import AFPublic.StretchedLRFiniteness.Skeleton.StationaryHomLine
import AFPublic.StretchedLRFiniteness.Skeleton.RationalSpecialization
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SemistableSpecialization
import AFPublic.Shared.LinearAlgebra.Matrix.DetDerivative
import AFPublic.Shared.RingTheory.MvPolynomial.GradientLine
import AFPublic.Shared.RingTheory.MvPolynomial.LargeGenericPoint
import AFPublic.Shared.RingTheory.Polynomial.FirstVariation
import Mathlib.Tactic

/-!
# Corank two at a singular prime of an integral source slice

In `local-lemma-4`, irreducibility on the fixed source implies that the
stationary line relations vanish to first order in all target directions
at a singular prime. The marked variation argument excludes corank one.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver Quiver.RepSpace Quiver.RepSpace.Reduction Module

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a b : Q → ℕ} (τ : AIdx a b ≃ VIdx a b) {U : CoordRep ℂ Q a}
  {k : Type} [Field k] [CharZero k] [Algebra ℂ k]
  {A : CoordRep k Q a} {B : CoordRep k Q b}

open Classical in
private theorem stationary_relations
    (ha : arrowCoords a a k A = algebraMap ℂ k ∘ arrowCoords a a ℂ U)
    (hi : Irreducible (rightSchofieldMatrix τ U).det)
    (hh : (RingHom.ker (aeval (R := ℚ) (coords A B)).toRingHom).height ≤ 2)
    (hz : schofieldDet τ A B = 0)
    (hl : ∀ Y, (targetDetLine τ A B Y).coeff 1 = 0)
    (p : CoordRep k Q a × CoordRep k Q b) (hp : p ∉ pairVelocity A B)
    (hd : pairLine A B p (rationalDiffMatrix τ).det = 0) (Y : CoordRep k Q b) :
    RingHom.ker (pairLine A B p).toRingHom ≤
      RingHom.ker (pairFirst A B (0, Y)).toRingHom := by
  let φ := rationalSourceEval b U
  have hn (q : MvPolynomial (RepVar a ⊕ RepVar b) ℚ) (hq : aeval (coords A B) q = 0) :
      ¬ IsUnit (φ q) := by
    intro hu
    have hu' := hu.map (aeval (R := ℂ) (arrowCoords b b k B))
    exact hu'.ne_zero ((aeval_target_specialization U B ha q).symm.trans hq)
  have hir : Irreducible (φ (rationalDiffMatrix τ).det) := by
    rwa [show φ = rationalSourceEval b U from rfl, rationalSourceEval_det]
  have hv : (arrowCoords a a k).symm (algebraMap ℂ k ∘ arrowCoords a a ℂ U) = A := by
    rw [← ha]
    exact (arrowCoords a a k).symm_apply_apply A
  have h0 : (targetDetLine τ A B Y).coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_targetDetLine, zero_smul, add_zero, hz]
  intro q hq
  have hdiv : φ (rationalDiffMatrix τ).det ∣ φ q :=
    pairLine_specialization hp hh φ.toRingHom hn hd hir q hq
  let L := aeval (R := ℂ) (fun j ↦ Polynomial.C (arrowCoords b b k B j) +
    Polynomial.X * Polynomial.C (arrowCoords b b k Y j))
  have hd' : targetDetLine τ A B Y ∣ pairLine A B (0, Y) q := by
    have he := map_dvd L hdiv
    change L (rationalSourceEval b U (rationalDiffMatrix τ).det) ∣ L (rationalSourceEval b U q)
      at he
    rw [rationalSourceEval_det] at he
    dsimp only [L] at he
    rw [aeval_rightSchofieldMatrix_det_line, hv, ← pairLine_target_specialization U B Y ha] at he
    exact he
  let e := Polynomial.aeval (R := k) (TrivSqZeroExt.inr (1 : k) : TrivSqZeroExt k k)
  change e (pairLine A B (0, Y) q) = 0
  have hzero : e (targetDetLine τ A B Y) = 0 := by
    dsimp only [e]
    rw [Polynomial.aeval_inr_one_eq, h0, hl]
    rfl
  exact zero_dvd_iff.mp (hzero ▸ map_dvd e hd')

open Classical in
/-- At the generic target over a prime of height at most two admitting a
semistable specialization, singularity of an integral independent-source
slice forces corank two. -/
theorem corank_two_of_moving_singular [IsAlgClosed k]
    (hu : AlgebraicIndependent ℚ (arrowCoords a a ℂ U))
    (ha : arrowCoords a a k A = algebraMap ℂ k ∘ arrowCoords a a ℂ U)
    (hi : Irreducible (rightSchofieldMatrix τ U).det)
    {P : Ideal (MvPolynomial (RepVar b) ℂ)}
    (hb : RingHom.ker (aeval (R := ℂ) (arrowCoords b b k B)).toRingHom = P)
    (hh : P.height ≤ 2)
    (ho : ∃ W : CoordRep ℂ Q b, IsSemistable (coordLeftEulerWeight a) W ∧
      P ≤ RingHom.ker (eval (arrowCoords b b ℂ W)))
    (hz : schofieldDet τ A B = 0)
    (hl : ∀ Y, (targetDetLine τ A B Y).coeff 1 = 0) :
    finrank k (homSpace A B) = 2 := by
  let : Infinite k := Infinite.of_injective _ (algebraMap ℚ k).injective
  obtain ⟨hc, h⟩ := moving_pair_estimates τ A B hu ha hb hh ho
  have hai : AlgebraicIndependent ℚ (arrowCoords a a k A) := by
    rw [ha]
    exact hu.map' (f := IsScalarTower.toAlgHom ℚ ℂ k) (algebraMap ℂ k).injective
  have hr : Set.range (arrowCoords a a k A) ⊆ Set.range (algebraMap ℂ k) := by
    rw [ha]
    exact Set.range_comp_subset_range _ _
  have hj := joint_height_le_of_target_height (B := B) (n := 2) hai hr (by rw [hb]; exact hh)
  have hn := not_hom_line_of_stationary_relations τ hai hc h hl
    (stationary_relations τ ha hi hj hz hl)
  have he : pairEuler k (fun i ↦ Fin (a i) → k) (fun i ↦ Fin (b i) → k) = 0 := by
    simpa only [pairEuler, Module.finrank_fin_fun] using eulerForm_eq_zero_of_schofieldIndex τ
  have hx : homSpace A B ≠ ⊥ :=
    fun ht ↦ (schofieldDet_ne_zero_iff τ A B).mpr ht hz
  have hp : 0 < finrank k (homSpace A B) :=
    finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hx)
  have h₁ := h.ext_le_codim.trans hc
  have ht := finrank_homSpace_sub_finrank_extSpace A B
  change _ - _ = pairEuler k (fun i ↦ Fin (a i) → k) (fun i ↦ Fin (b i) → k) at ht
  lia

open Classical in
/-- At every singular prime of height at most two admitting a semistable
specialization, all the cofactors vanish. -/
theorem cofactor_mem_of_singular_prime
    (hu : AlgebraicIndependent ℚ (arrowCoords a a ℂ U))
    (hi : Irreducible (rightSchofieldMatrix τ U).det)
    {P : Ideal (MvPolynomial (RepVar b) ℂ)} [P.IsPrime]
    (hh : P.height ≤ 2)
    (ho : ∃ W : CoordRep ℂ Q b, IsSemistable (coordLeftEulerWeight a) W ∧
      P ≤ RingHom.ker (eval (arrowCoords b b ℂ W)))
    (hf : (rightSchofieldMatrix τ U).det ∈ P)
    (hs : ∀ i, pderiv i (rightSchofieldMatrix τ U).det ∈ P) :
    ∀ i j, (rightSchofieldMatrix τ U).adjugate i j ∈ P := by
  obtain ⟨L, _, _, _, _, _, x, _, he, _⟩ :=
    exists_large_generic_point (K := ℚ) P Empty
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  let V : CoordRep L Q a := (arrowCoords _ _ L).symm (algebraMap ℂ L ∘ arrowCoords a a ℂ U)
  let W : CoordRep L Q b := (arrowCoords _ _ L).symm x
  have ha : arrowCoords a a L V = algebraMap ℂ L ∘ arrowCoords a a ℂ U :=
    LinearEquiv.apply_symm_apply _ _
  have hb : arrowCoords b b L W = x := LinearEquiv.apply_symm_apply _ _
  rw [← hb] at he
  have hmem (f : MvPolynomial (RepVar b) ℂ) :
      aeval (arrowCoords b b L W) f = 0 ↔ f ∈ P := by
    rw [← he]
    rfl
  have hz : schofieldDet τ V W = 0 := by
    have hh' := (hmem _).mpr hf
    rw [rightSchofieldMatrix_det, aeval_schofieldPolyRight] at hh'
    exact hh'
  have hl (Y : CoordRep L Q b) : (targetDetLine τ V W Y).coeff 1 = 0 := by
    have hy := coeff_one_eq_zero_of_gradient (arrowCoords b b L W)
      (arrowCoords b b L Y) (rightSchofieldMatrix τ U).det (fun i ↦ (hmem _).mpr (hs i))
    rw [aeval_rightSchofieldMatrix_det_line] at hy
    exact hy
  have hd := corank_two_of_moving_singular τ hu ha hi he hh ho hz hl
  have hadj : ((diffMatrix V W).submatrix id τ).adjugate = 0 := by
    apply Matrix.adjugate_eq_zero_of_rank_add_two_le
    have hr := (homDifferential V W).finrank_range_add_finrank_ker
    have hv := (vertexCoords a b L).finrank_eq
    rw [Module.finrank_pi] at hv
    erw [Matrix.rank_submatrix _ (Equiv.refl _) τ, rank_diffMatrix, Fintype.card_congr τ]
    change finrank L (homDifferential V W).ker = 2 at hd
    lia
  have hmap := aeval_rightSchofieldMatrix τ U W
  change _ = (diffMatrix V W).submatrix id τ at hmap
  erw [← hmap, ← AlgHom.map_adjugate] at hadj
  intro i j
  exact (hmem _).mp (congrArg (fun N ↦ N i j) hadj)

open Classical in
/-- The determinant and its gradient suffice for the split quadratic
conclusion of `local-lemma-4` on an integral independent-source slice. -/
theorem split_quadratic_of_singular_prime
    (hu : AlgebraicIndependent ℚ (arrowCoords a a ℂ U))
    (hi : Irreducible (rightSchofieldMatrix τ U).det)
    {P : Ideal (MvPolynomial (RepVar b) ℂ)} [P.IsPrime]
    (hh : P.height ≤ 2)
    (ho : ∃ W : CoordRep ℂ Q b, IsSemistable (coordLeftEulerWeight a) W ∧
      P ≤ RingHom.ker (eval (arrowCoords b b ℂ W)))
    (hf : (rightSchofieldMatrix τ U).det ∈ P)
    (hs : ∀ i, pderiv i (rightSchofieldMatrix τ U).det ∈ P) :
    ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (_ : Algebra ℂ k)
      (x y z : RepVar b → k) (u : kˣ),
      RingHom.ker (aeval (R := ℂ) x).toRingHom = P ∧ ∀ s t : k,
        let p := aeval (R := ℂ) (fun j ↦ Polynomial.C (x j) + Polynomial.X *
          Polynomial.C (s * y j + t * z j)) (rightSchofieldMatrix τ U).det
        p.coeff 0 = 0 ∧ p.coeff 1 = 0 ∧ p.coeff 2 = u.val * (s * t) :=
  split_quadratic_of_cofactor_prime τ hu hh ho hf
    (cofactor_mem_of_singular_prime τ hu hi hh ho hf hs)

end StretchedLRFiniteness.Skeleton
