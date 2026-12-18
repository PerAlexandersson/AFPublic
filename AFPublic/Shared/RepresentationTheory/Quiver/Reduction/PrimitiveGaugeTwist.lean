/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalLattice
import all AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.King
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant

/-!
# Scalar-neutral tautological actions for primitive dimensions

## Main declarations

* `exists_primitive_framing`: actual integral Bezout coefficients for a primitive dimension.
* `scalarGauge`, `determinantCharacter`: the actual scalar subgroup and determinant character.
* `neutralGauge`: twist every tautological fiber by the same inverse character.
* `neutralGauge_scalar`, `neutralGauge_smul`: scalars act trivially on the twisted fibers,
  while the action on the representation space is unchanged.

Source: companion `sec:models`, preceding `models-proposition-1`; King Proposition 5.3.
These are actual linear actions over the field. Descent to bundles on the quotient
scheme is a separate geometric assertion, not inferred from scalar cancellation alone.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Fintype Q] [Quiver.{0} Q]
variable (b : Q → ℕ)

omit [Quiver Q] in
/-- A primitive dimension supplies actual integers with weighted sum one. -/
theorem exists_primitive_framing (hb : IsPrimitiveDimension b) :
    ∃ n : Q → ℤ, ∑ i, n i * (b i : ℤ) = 1 := by
  classical
  let g : ℤ := Finset.univ.gcd (fun i ↦ (b i : ℤ))
  have hg (i : Q) : g.natAbs ∣ b i := by
    have h := Finset.gcd_dvd (Finset.mem_univ i) (f := fun i ↦ (b i : ℤ))
    simpa using Int.natAbs_dvd_natAbs.mpr h
  have hdim : b = g.natAbs • (fun i ↦ b i / g.natAbs) := by
    ext i
    exact (Nat.mul_div_cancel' (hg i)).symm
  have h1 := hb.2 g.natAbs ⟨_, hdim⟩
  have hg1 : g = 1 := by
    have hnonneg : 0 ≤ g := Finset.Int.finsetGcd_nonneg
    have h := Int.natCast_natAbs g
    rw [abs_of_nonneg hnonneg, h1] at h
    exact h.symm
  obtain ⟨n, hn⟩ := Finset.gcd_eq_sum_mul Finset.univ (fun i ↦ (b i : ℤ))
  refine ⟨n, ?_⟩
  rw [← hg1]
  simpa only [mul_comm] using hn.symm

/-- Simultaneous scalar changes of bases, as an actual group homomorphism. -/
def scalarGauge : kˣ →* GaugeGroup k Q (fun i ↦ Fin (b i) → k) where
  toFun c i := LinearEquiv.smulOfNeZero k (Fin (b i) → k) (c : k) c.ne_zero
  map_one' := by
    funext i
    exact LinearEquiv.ext fun x ↦ one_smul k x
  map_mul' c d := by
    funext i
    exact LinearEquiv.ext fun x ↦ mul_smul (c : k) (d : k) x

omit [Fintype Q] [Quiver Q] in
theorem scalarGauge_det (c : kˣ) (i : Q) : LinearEquiv.det (scalarGauge b c i) = c ^ b i := by
  apply Units.ext
  rw [LinearEquiv.coe_det]
  have he : (scalarGauge b c i).toLinearMap = (c : k) • LinearMap.id :=
    LinearMap.ext fun _ ↦ rfl
  rw [he]
  simp [LinearMap.det_smul]

/-- The determinant character as a genuine multiplicative map. -/
def determinantCharacter (n : Q → ℤ) : GaugeGroup k Q (fun i ↦ Fin (b i) → k) →* kˣ where
  toFun := weightCharacter n
  map_one' := by simp [weightCharacter]
  map_mul' g h := by
    simp [weightCharacter, mul_zpow, Finset.prod_mul_distrib]

omit [Quiver Q] in
theorem determinantCharacter_scalar (n : Q → ℤ) (c : kˣ) :
    determinantCharacter (k := k) b n (scalarGauge b c) = c ^ (∑ i, n i * (b i : ℤ)) := by
  classical
  change (∏ i, LinearEquiv.det (scalarGauge b c i) ^ n i) = _
  simp_rw [scalarGauge_det]
  exact prod_weight_pow n b c

/-- Twist all tautological vertex actions by the same inverse determinant character. -/
def neutralGauge (n : Q → ℤ) : GaugeGroup k Q (fun i ↦ Fin (b i) → k) →*
    GaugeGroup k Q (fun i ↦ Fin (b i) → k) where
  toFun g := scalarGauge b ((determinantCharacter b n g)⁻¹) * g
  map_one' := by simp
  map_mul' g h := by
    refine funext fun i ↦ LinearEquiv.ext fun x ↦ ?_
    change (((determinantCharacter b n (g * h))⁻¹ : kˣ) : k) • (g i (h i x)) =
      (((determinantCharacter b n g)⁻¹ : kˣ) : k) •
        (g i ((((determinantCharacter b n h)⁻¹ : kˣ) : k) • (h i x)))
    rw [map_mul, mul_inv, Units.val_mul, map_smul, smul_smul]

omit [Quiver Q] in
/-- With the Bezout character, diagonal scalars act as the identity on the twisted fibers. -/
theorem neutralGauge_scalar (n : Q → ℤ) (hn : ∑ i, n i * (b i : ℤ) = 1) (c : kˣ) :
    neutralGauge b n (scalarGauge b c) = 1 := by
  change scalarGauge b ((determinantCharacter b n (scalarGauge b c))⁻¹) * scalarGauge b c = 1
  rw [determinantCharacter_scalar, hn, zpow_one, ← map_mul, inv_mul_cancel, map_one]

omit [Fintype Q] in
/-- The scalar subgroup fixes every arrow representation. -/
theorem scalarGauge_smul (c : kˣ) (B : CoordRep k Q b) : scalarGauge b c • B = B := by
  refine Quiver.RepSpace.ext fun i j a ↦ LinearMap.ext fun x ↦ ?_
  change (c : k) • (B i j a ((c : k)⁻¹ • x)) = B i j a x
  rw [map_smul, smul_smul, mul_inv_cancel₀ c.ne_zero, one_smul]

/-- Twisting tautological fibers does not change the actual base action. -/
theorem neutralGauge_smul (n : Q → ℤ)
    (g : GaugeGroup k Q (fun i ↦ Fin (b i) → k)) (B : CoordRep k Q b) :
    neutralGauge b n g • B = g • B := by
  change (scalarGauge b ((determinantCharacter b n g)⁻¹) * g) • B = g • B
  rw [mul_smul, scalarGauge_smul]

end Quiver.RepSpace.Reduction
