/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant
import Mathlib.LinearAlgebra.Projection
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! # The easy direction of King's criterion -/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace

universe u v w t t' t''

variable {k : Type u} [Field k]

private def scalePair {U : Type t} {W : Type t'}
    [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
    (c : kˣ) : (U × W) ≃ₗ[k] (U × W) :=
  (LinearEquiv.smulOfUnit c).prodCongr (LinearEquiv.refl k W)

private theorem det_scalePair {U : Type t} {W : Type t'}
    [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
    [FiniteDimensional k U] [FiniteDimensional k W] (c : kˣ) :
    LinearEquiv.det (scalePair (U := U) (W := W) c) = c ^ Module.finrank k U := by
  apply Units.ext
  rw [LinearEquiv.coe_det]
  have he : (scalePair (U := U) (W := W) c).toLinearMap =
      ((c : k) • LinearMap.id : U →ₗ[k] U).prodMap (LinearMap.id : W →ₗ[k] W) := by
    ext x <;> rfl
  rw [he]
  simp [LinearMap.det_prodMap, LinearMap.det_smul]

section Split

variable {Q : Type v} [Quiver.{w} Q]
variable {U : Q → Type t} {W : Q → Type t'} {V : Q → Type t''}
variable [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]
variable [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
variable [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

private def splitGauge (e : ∀ i, (U i × W i) ≃ₗ[k] V i) (c : kˣ) :
    GaugeGroup k Q V :=
  fun i ↦ ((e i).symm.trans (scalePair c)).trans (e i)

private def splitArrow (e : ∀ i, (U i × W i) ≃ₗ[k] V i) (A : RepSpace k Q V)
    (i j : Q) (a : i ⟶ j) : (U i × W i) →ₗ[k] (U j × W j) :=
  (e j).symm.toLinearMap.comp ((A i j a).comp (e i).toLinearMap)

private def splitConstant (e : ∀ i, (U i × W i) ≃ₗ[k] V i)
    (A : RepSpace k Q V) : RepSpace k Q V :=
  fun i j a ↦ (e j).toLinearMap.comp
    ((((LinearMap.fst k (U j) (W j)).comp (splitArrow e A i j a)).comp
      (LinearMap.inl k (U i) (W i))).prodMap
     (((LinearMap.snd k (U j) (W j)).comp (splitArrow e A i j a)).comp
      (LinearMap.inr k (U i) (W i)))) |>.comp (e i).symm.toLinearMap

private def splitLinear (e : ∀ i, (U i × W i) ≃ₗ[k] V i)
    (A : RepSpace k Q V) : RepSpace k Q V :=
  fun i j a ↦ (e j).toLinearMap.comp
    (((((LinearMap.fst k (U j) (W j)).comp (splitArrow e A i j a)).comp
      (LinearMap.inr k (U i) (W i))).comp (LinearMap.snd k (U i) (W i))).prod 0)
      |>.comp (e i).symm.toLinearMap

private theorem splitGauge_smul (e : ∀ i, (U i × W i) ≃ₗ[k] V i)
    (A : RepSpace k Q V)
    (hA : ∀ (i j : Q) (a : i ⟶ j) (x : U i),
      (splitArrow e A i j a (x, 0)).2 = 0) (c : kˣ) :
    splitGauge e c • A = splitConstant e A + (c : k) • splitLinear e A := by
  ext i j a x
  apply (e j).symm.injective
  let y := (e i).symm x
  have hy : x = e i y := ((e i).apply_symm_apply x).symm
  rw [hy]
  have hadd : splitArrow e A i j a (((c⁻¹ : kˣ) : k) • y.1, y.2) =
      ((c⁻¹ : kˣ) : k) • splitArrow e A i j a (y.1, 0) +
        splitArrow e A i j a (0, y.2) := by
    rw [show (((c⁻¹ : kˣ) : k) • y.1, y.2) =
      ((c⁻¹ : kˣ) : k) • (y.1, 0) + (0, y.2) by simp, map_add, map_smul]
  simp only [gaugeSmul_apply, LinearMap.comp_apply, splitGauge, LinearEquiv.coe_coe,
    LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    LinearEquiv.symm_apply_apply]
  change scalePair c (splitArrow e A i j a ((scalePair c).symm y)) = _
  change ((c : k) • (splitArrow e A i j a
    (((c⁻¹ : kˣ) : k) • y.1, y.2)).1,
    (splitArrow e A i j a (((c⁻¹ : kˣ) : k) • y.1, y.2)).2) = _
  rw [hadd]
  change ((c : k) • (((c⁻¹ : kˣ) : k) • (splitArrow e A i j a (y.1, 0)).1 +
      (splitArrow e A i j a (0, y.2)).1),
    ((c⁻¹ : kˣ) : k) • (splitArrow e A i j a (y.1, 0)).2 +
      (splitArrow e A i j a (0, y.2)).2) = _
  rw [hA, smul_zero, zero_add]
  simp [splitConstant, splitLinear, splitArrow, LinearMap.prodMap_apply,
    smul_add, smul_smul]

private theorem prod_weight_pow {Q : Type v} [Fintype Q]
    (θ : Q → ℤ) (d : Q → ℕ) (c : kˣ) :
    ∏ i, (c ^ d i) ^ θ i = c ^ weight θ d := by
  classical
  have hi (i : Q) : (c ^ d i) ^ θ i = c ^ (θ i * (d i : ℤ)) := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm]
  simp only [hi, weight]
  simpa only [zpowersHom_apply, toAdd_prod, toAdd_ofAdd] using
    (map_prod (zpowersHom kˣ c)
      (fun i ↦ Multiplicative.ofAdd (θ i * (d i : ℤ))) Finset.univ).symm

omit [Quiver Q] in
private theorem weightCharacter_splitGauge [Fintype Q] {α : Q → ℕ}
    [∀ i, FiniteDimensional k (U i)] [∀ i, FiniteDimensional k (W i)]
    (e : ∀ i, (U i × W i) ≃ₗ[k] (Fin (α i) → k)) (θ : Q → ℤ) (c : kˣ) :
    weightCharacter (α := α) θ (splitGauge (U := U) (W := W) e c) =
      c ^ weight θ (fun i ↦ Module.finrank k (U i)) := by
  simp only [weightCharacter, splitGauge, LinearEquiv.det_conj, det_scalePair]
  exact prod_weight_pow θ _ c

end Split

private theorem constant_eq_zero_of_positive_weight [Infinite k] (P : Polynomial k)
    (n : ℕ) (hn : 0 < n) (c : k)
    (h : ∀ t : kˣ, (t : k) ^ n * P.eval (t : k) = c) : c = 0 := by
  have hp : Polynomial.X ^ n * P = Polynomial.C c := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.toFinite ({0} : Set k)).infinite_compl.mono
    intro x hx
    have hx' : x ≠ 0 := by simpa using hx
    simpa using h (Units.mk0 x hx')
  have hz := congrArg (Polynomial.eval (0 : k)) hp
  simpa [hn.ne'] using hz.symm

private theorem exists_polynomial_on_line {σ : Type*} (x y : σ → k)
    (s : MvPolynomial σ k) :
    ∃ P : Polynomial k, ∀ c : k, P.eval c = MvPolynomial.eval (x + c • y) s := by
  refine ⟨MvPolynomial.eval₂Hom Polynomial.C
    (fun r ↦ Polynomial.C (x r) + Polynomial.X * Polynomial.C (y r)) s, ?_⟩
  intro c
  change (Polynomial.evalRingHom c) (MvPolynomial.eval₂Hom _ _ s) = _
  rw [MvPolynomial.map_eval₂Hom]
  apply MvPolynomial.eval₂Hom_congr
  · ext a
    simp
  · funext r
    simp only [map_add, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · rfl

variable {Q : Type v} [Quiver.{w} Q]
variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
variable {α : Q → ℕ} {θ : Q → ℤ} {s : MvPolynomial (RepVar α) k}

private theorem eval_eq_character_mul_eval_gauge
    (hs : s ∈ semiInvariants k α θ) (A : CoordRep k Q α)
    (g : GaugeGroup k Q (fun i ↦ Fin (α i) → k)) :
    MvPolynomial.eval (arrowCoords α α k A) s =
      (weightCharacter θ g : k) * MvPolynomial.eval (arrowCoords α α k (g • A)) s := by
  have he := congrArg (MvPolynomial.eval (arrowCoords α α k (g • A))) (hs g)
  rw [eval_polynomialGaugePullback, inverseGaugeCoords_apply, inv_smul_smul] at he
  simpa [MvPolynomial.smul_eq_C_mul] using he

/-- A semi-invariant of weight `θ` vanishes at a point with a subrepresentation of positive
`θ`-weight (the easy half of King's criterion, DW Theorem 2.41). -/
theorem eval_eq_zero_of_mem_semiInvariants_of_weight_pos [Infinite k]
    (hs : s ∈ semiInvariants k α θ) (A : CoordRep k Q α) (J : Subrep A)
    (hJ : 0 < weight θ (fun i ↦ Module.finrank k (J.carrier i))) :
    MvPolynomial.eval (arrowCoords α α k A) s = 0 := by
  classical
  choose C hC using fun i ↦ (J.carrier i).exists_isCompl
  let e (i : Q) := (J.carrier i).prodEquivOfIsCompl (C i) (hC i)
  have htri : ∀ (i j : Q) (a : i ⟶ j) (x : J.carrier i),
      (splitArrow e A i j a (x, 0)).2 = 0 := by
    intro i j a x
    change ((e j).symm (A i j a (e i (x, 0)))).2 = 0
    rw [show e i (x, 0) = (x : Fin (α i) → k) by simp [e]]
    exact (Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero
      (J.carrier j) (C j) (hC j)).mpr (J.map_le i j a ⟨x, x.property, rfl⟩)
  obtain ⟨P, hP⟩ := exists_polynomial_on_line
    (arrowCoords α α k (splitConstant e A)) (arrowCoords α α k (splitLinear e A)) s
  let d := weight θ (fun i ↦ Module.finrank k (J.carrier i))
  have hd : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hJ.le
  apply constant_eq_zero_of_positive_weight P d.toNat (by lia)
  intro c
  have he := eval_eq_character_mul_eval_gauge hs A (splitGauge e c)
  rw [weightCharacter_splitGauge, splitGauge_smul e A htri] at he
  have hcoords : arrowCoords α α k (splitConstant e A + (c : k) • splitLinear e A) =
      arrowCoords α α k (splitConstant e A) +
        (c : k) • arrowCoords α α k (splitLinear e A) := by
    exact ((arrowCoords α α k).map_add _ _).trans
      (congrArg (fun z ↦ arrowCoords α α k (splitConstant e A) + z)
        ((arrowCoords α α k).map_smul (c : k) (splitLinear e A)))
  rw [hcoords] at he
  rw [← hP] at he
  have hc : ((c ^ d : kˣ) : k) = (c : k) ^ d.toNat := by
    rw [← hd, zpow_natCast, Units.val_pow_eq_pow_val, Int.toNat_natCast]
  simpa only [← hc] using he.symm

/-- Nonvanishing of a semi-invariant implies all the numerical subobject inequalities.
The total-weight equality is proved separately in `weight_eq_zero_of_eval_ne_zero`. -/
theorem isSemistable_of_eval_ne_zero [Infinite k]
    (hs : s ∈ semiInvariants k α θ) (A : CoordRep k Q α)
    (hA : MvPolynomial.eval (arrowCoords α α k A) s ≠ 0) :
    IsSemistable θ A := by
  intro J
  by_contra! hJ
  exact hA (eval_eq_zero_of_mem_semiInvariants_of_weight_pos hs A J hJ)

/-- A nonzero value forces the total weight to vanish, since simultaneous scalar changes
of bases act trivially on every arrow map. This supplies the equality in King's criterion. -/
theorem weight_eq_zero_of_eval_ne_zero [Infinite k]
    (hs : s ∈ semiInvariants k α θ) (A : CoordRep k Q α)
    (hA : MvPolynomial.eval (arrowCoords α α k A) s ≠ 0) :
    weight θ α = 0 := by
  classical
  let g (c : kˣ) : GaugeGroup k Q (fun i ↦ Fin (α i) → k) :=
    fun i ↦ LinearEquiv.smulOfNeZero k (Fin (α i) → k) (c : k) c.ne_zero
  have hdet (c : kˣ) (i : Q) : LinearEquiv.det (g c i) = c ^ α i := by
    apply Units.ext
    rw [LinearEquiv.coe_det]
    have he : (g c i).toLinearMap = (c : k) • LinearMap.id := by
      ext x
      rfl
    rw [he]
    simp [LinearMap.det_smul]
  have hchar (c : kˣ) : weightCharacter θ (g c) = c ^ weight θ α := by
    simp only [weightCharacter, hdet]
    exact prod_weight_pow θ α c
  have hfix (c : kˣ) : g c • A = A := by
    apply RepSpace.ext
    intro i j a
    apply LinearMap.ext
    intro x
    change (c : k) • A i j a (((c : k)⁻¹) • x) = A i j a x
    simp [smul_smul]
  have he (c : kˣ) : ((c ^ weight θ α : kˣ) : k) *
      MvPolynomial.eval (arrowCoords α α k A) s =
        MvPolynomial.eval (arrowCoords α α k A) s := by
    have hc := eval_eq_character_mul_eval_gauge hs A (g c)
    rw [hchar, hfix] at hc
    exact hc.symm
  have hpos (d : ℤ) (hd : 0 < d)
      (hdc : ∀ c : kˣ, ((c ^ d : kˣ) : k) *
        MvPolynomial.eval (arrowCoords α α k A) s =
          MvPolynomial.eval (arrowCoords α α k A) s) : False := by
    apply hA
    apply constant_eq_zero_of_positive_weight
      (Polynomial.C (MvPolynomial.eval (arrowCoords α α k A) s)) d.toNat (by lia)
    intro c
    have hd' : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd.le
    have hz : ((c ^ d : kˣ) : k) = (c : k) ^ d.toNat := by
      rw [← hd', zpow_natCast, Units.val_pow_eq_pow_val, Int.toNat_natCast]
    rw [Polynomial.eval_C, ← hz]
    exact hdc c
  by_contra hd
  rcases lt_or_gt_of_ne hd with hd | hd
  · apply hpos (-weight θ α) (by lia)
    intro c
    simpa only [inv_zpow, zpow_neg, Units.val_inv_eq_inv_val] using he c⁻¹
  · exact hpos (weight θ α) hd he

end Quiver.RepSpace
