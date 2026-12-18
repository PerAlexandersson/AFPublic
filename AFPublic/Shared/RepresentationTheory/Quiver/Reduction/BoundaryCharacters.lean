/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.TwoCharacterModel
public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeFactor
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Hypersurface
import Mathlib.Tactic
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Boundary characters from an ordinary chart -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]

/-- Base-field coefficients in the localized generic gauge ring. -/
def gaugeBaseMap (b : Q → ℕ) : k →+* GaugeRing k b :=
  (algebraMap (MvPolynomial (GaugeVar b) k) (GaugeRing k b)).comp MvPolynomial.C

/-- The exact coefficientwise separation lemma needed for boundary characters.
For a prime p, divisibility of every gauge specialization of F must imply divisibility
by the coefficient extension of p. This is a scalar-extension/quotient-kernel statement. -/
def GaugeSpecializationDivisibilityInput (b : Q → ℕ) : Prop :=
  ∀ (p : MvPolynomial (RepVar b) k) (F : MvPolynomial (RepVar b) (GaugeRing k b)),
    Irreducible p →
    (∀ (x : GaugeVar b → k)
      (hx : MvPolynomial.eval x (genericGaugeDenom (k := k) b) ≠ 0),
      p ∣ F.map (gaugeRingEval x hx)) → p.map (gaugeBaseMap b) ∣ F

/-- The Nullstellensatz and invariance of the actual open give all specialized divisibilities.
The chart polynomial has no assumed character. -/
theorem boundary_dvd_gauge_chart [IsAlgClosed k] {b : Q → ℕ} {ψ : Q → ℤ}
    (O : EulerPresentingOpen (k := k) b ψ)
    {p h : MvPolynomial (RepVar b) k} (hp : Irreducible p)
    (hmiss : ∀ B ∈ O.points, MvPolynomial.eval (arrowCoords b b k B) p ≠ 0)
    (hchart : ∀ B, MvPolynomial.eval (arrowCoords b b k B) h ≠ 0 → B ∈ O.points)
    (g : GaugeGroup k Q (fun i ↦ Fin (b i) → k)) :
    p ∣ polynomialGaugePullback b g h := by
  refine MvPolynomial.dvd_of_forall_eval_eq_zero hp fun x hx ↦ ?_
  by_contra hn
  let B : CoordRep k Q b := (arrowCoords b b k).symm x
  have hB : arrowCoords b b k B = x := LinearEquiv.apply_symm_apply _ _
  have htrans : g⁻¹ • B ∈ O.points :=
    hchart _ (by rwa [← hB, eval_polynomialGaugePullback, inverseGaugeCoords_apply] at hn)
  have hmem : B ∈ O.points := by
    simpa using O.gauge_invariant g (g⁻¹ • B) htrans
  exact hmiss B hmem (by rwa [hB])

/-- Universal gauge divisibility, without a semi-invariant ambient polynomial, is enough
for the factor-preservation and generic-unit argument of PrimeFactor. -/
theorem exists_weight_of_universal_gauge_divisor [Infinite k] {b : Q → ℕ}
    {p h : MvPolynomial (RepVar b) k} (hp : Irreducible p) (hh : h ≠ 0)
    (hd : matrixGaugePullback (genericGaugeUnit (k := k) b) (p.map (gaugeBaseMap b)) ∣
      h.map (gaugeBaseMap b)) : ∃ χ : Q → ℤ, p ∈ semiInvariants k b χ := by
  classical
  let f := gaugeBaseMap (k := k) b
  let U₁ : ∀ i, Matrix.GeneralLinearGroup (Fin (b i)) k := 1
  let ev : GaugeRing k b →+* k := gaugeRingEval
    (fun a : GaugeVar b ↦ (U₁ a.1).val a.2.1 a.2.2) (eval_genericGaugeDenom_ne_zero U₁)
  let Φ := matrixGaugePullbackEquiv (genericGaugeUnit (k := k) b)
  have hf (q : MvPolynomial (RepVar b) k) (hq : Irreducible q) :
      Irreducible (q.map f) := by
    apply MvPolynomial.irreducible_map_localization
      (Submonoid.powers (genericGaugeDenom (k := k) b)) _ hq
    exact IsLocalization.injective _ (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr genericGaugeDenom_ne_zero))
  have hprime : Prime (Φ (p.map f)) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp
      ((MulEquiv.irreducible_iff Φ.toMulEquiv).mpr (hf p hp))
  obtain ⟨q, _, _, hΦq⟩ :=
    UniqueFactorizationMonoid.exists_associated_factor_of_dvd_map
      (MvPolynomial.map f) hf hh hprime hd
  have hef : ev.comp f = RingHom.id k := gaugeRingEval_comp_C _ _
  have hΦev : (Φ (p.map f)).map ev = p := map_matrixGaugePullback_generic_one p
  have hpq : Associated p q := by
    have hs := hΦq.map (MvPolynomial.map ev)
    simpa only [hΦev, MvPolynomial.map_map, hef, MvPolynomial.map_id] using hs
  have hassoc : Associated (p.map f) (Φ (p.map f)) :=
    (hpq.map (MvPolynomial.map f)).trans hΦq.symm
  obtain ⟨u, hu⟩ := hassoc
  obtain ⟨a, ha, hau⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  obtain ⟨a, rfl⟩ := ha
  have haΦ : Φ (p.map f) = MvPolynomial.C (a : GaugeRing k b) * p.map f := by
    rw [← hu, hau, mul_comm]
  obtain ⟨c, χ, hχ⟩ := exists_scalar_mul_genericWeightUnit a
  have hχ₁ : ev (genericWeightUnit (k := k) b χ : GaugeRing k b) = 1 := by
    change gaugeRingEval _ _ _ = _
    rw [gaugeRingEval_genericWeightUnit_matrices U₁]
    simp [weightCharacter, det_linearGaugeOfMatrices, U₁]
  have hec : ev (a : GaugeRing k b) = c := by
    rw [hχ, map_mul, hχ₁, mul_one]
    simp [ev]
  have hid := congrArg (MvPolynomial.map ev) haΦ
  rw [hΦev, map_mul, MvPolynomial.map_C, MvPolynomial.map_map, hef,
    MvPolynomial.map_id, hec] at hid
  have hc : (c : k) = 1 := by
    apply MvPolynomial.C_injective (RepVar b) k
    apply mul_right_cancel₀ hp.ne_zero
    simpa only [map_one, one_mul] using hid.symm
  have hc' : c = 1 := Units.ext hc
  have haχ : (a : GaugeRing k b) = genericWeightUnit (k := k) b χ := by
    simpa only [hc', Units.val_one, map_one, one_mul] using hχ
  refine ⟨χ, fun g ↦ ?_⟩
  let U := matricesOfLinearGauge g
  let e := gaugeRingEval (fun a : GaugeVar b ↦ (U a.1).val a.2.1 a.2.2)
    (eval_genericGaugeDenom_ne_zero U)
  have hspec := congrArg (MvPolynomial.map e) haΦ
  change (matrixGaugePullback (genericGaugeUnit (k := k) b) (p.map f)).map e = _ at hspec
  rw [haχ, map_matrixGaugePullback] at hspec
  simp only [f, gaugeBaseMap, e, MvPolynomial.map_map, gaugeRingEval_comp_C,
    MvPolynomial.map_id, map_mul, MvPolynomial.map_C,
    gaugeRingEval_genericWeightUnit_matrices] at hspec
  rw [map_genericGaugeUnit_matrices U, matrixGaugePullback_eq_polynomialGaugePullback,
    linearGaugeOfMatrices_matricesOfLinearGauge] at hspec
  simpa only [MvPolynomial.smul_eq_C_mul] using hspec

/-- The boundary-character input reduces to coefficientwise gauge specialization.
The ordinary principal chart is taken from the actual open's generic membership field. -/
theorem boundarySemiInvariantCharacterInput_of_specialization [IsAlgClosed k]
    {b : Q → ℕ} {ψ : Q → ℤ} (O : EulerPresentingOpen (k := k) b ψ)
    (hsep : GaugeSpecializationDivisibilityInput (k := k) b) :
    BoundarySemiInvariantCharacterInput b ψ O := by
  classical
  intro p hp hmiss
  obtain ⟨h, hh, hmem⟩ := O.generic_mem
  have hchart : ∀ B, MvPolynomial.eval (arrowCoords b b k B) h ≠ 0 → B ∈ O.points :=
    fun B hB ↦ by simpa only [LinearEquiv.symm_apply_apply] using hmem (arrowCoords b b k B) hB
  let Φ := matrixGaugePullbackEquiv (genericGaugeUnit (k := k) b)
  let F := Φ.symm (h.map (gaugeBaseMap b))
  have hdiv : p.map (gaugeBaseMap b) ∣ F := by
    refine hsep p F hp fun x hx ↦ ?_
    let ev := gaugeRingEval x hx
    change (p ∣ (matrixGaugePullback
      ((genericGaugeUnit (k := k) b)⁻¹) (h.map (gaugeBaseMap b))).map ev)
    rw [map_matrixGaugePullback, MvPolynomial.map_map]
    have hev : ev.comp (gaugeBaseMap b) = RingHom.id k := gaugeRingEval_comp_C x hx
    rw [hev, MvPolynomial.map_id, matrixGaugePullback_eq_polynomialGaugePullback]
    exact boundary_dvd_gauge_chart O hp hmiss hchart _
  have hd := map_dvd Φ hdiv
  rw [show Φ F = h.map (gaugeBaseMap b) from Φ.apply_symm_apply _] at hd
  exact exists_weight_of_universal_gauge_divisor hp hh hd

end Quiver.RepSpace.Reduction
