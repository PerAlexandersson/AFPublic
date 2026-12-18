/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! # A derivation with unit uniformizer derivative detects poles -/

public section

namespace Derivation

private theorem log_eq_neg_mul_inv_derivative {K : Type} [Field K]
    (D : Derivation ℤ K K) (x : K) (hx : x ≠ 0) : D x / x = -(x * D (x⁻¹)) := by
  have h : x * D (x⁻¹) + x⁻¹ * D x = 0 := by
    simpa only [D.leibniz, smul_eq_mul, D.map_one_eq_zero] using congrArg D (mul_inv_cancel₀ hx)
  rw [div_eq_mul_inv, mul_comm (D x), ← zero_sub]
  exact eq_sub_of_add_eq ((add_comm _ _).trans h)

/-- A derivation preserving a DVR and sending its uniformizer to one gives a pole
in the logarithmic derivative of every nonzero nonunit. -/
theorem log_not_mem_of_pole {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
    (S : Subalgebra k K) [IsDiscreteValuationRing S] {π : S} (hp : Irreducible π)
    (D : Derivation ℤ K K) (hd : D π.val = 1) (hs : ∀ a : S, D a.val ∈ S)
    {t : S} (ht : t ≠ 0) (hn : ¬ IsUnit t) : D t.val / t.val ∉ S := by
  obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ht hp
  have he₀ : e ≠ 0 := fun he ↦ hn (by simp [hu, he])
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he₀
  let v : S := ↑u⁻¹
  have htv : t.val = (u : S).val * π.val ^ (n + 1) := by
    simpa only [Subalgebra.coe_mul, Subalgebra.coe_pow] using congrArg Subtype.val hu
  have huv : (u : S).val * v.val = 1 := congrArg Subtype.val (Units.mul_inv u)
  have ht₀ : t.val ≠ 0 := fun h ↦ ht (Subtype.ext h)
  have hinv : t.val⁻¹ * π.val ^ (n + 1) = v.val := by
    apply mul_left_cancel₀ ht₀
    calc
      t.val * (t.val⁻¹ * π.val ^ (n + 1)) = π.val ^ (n + 1) := by
        rw [← mul_assoc, mul_inv_cancel₀ ht₀, one_mul]
      _ = t.val * v.val := by rw [htv, mul_right_comm, huv, one_mul]
  have hpow : D (π.val ^ (n + 1)) = ((n + 1 : ℕ) : K) * π.val ^ n := by
    rw [D.leibniz_pow, hd]
    simp only [Nat.add_sub_cancel, smul_eq_mul, mul_one, nsmul_eq_mul]
  have hdif : t.val⁻¹ * (((n + 1 : ℕ) : K) * π.val ^ n) +
      π.val ^ (n + 1) * D (t.val⁻¹) = D v.val := by
    simpa only [D.leibniz, smul_eq_mul, hpow] using congrArg D hinv
  have hmul : ((n + 1 : ℕ) : K) * v.val =
      π.val * (D v.val - π.val ^ (n + 1) * D (t.val⁻¹)) := by
    calc
      _ = π.val * (t.val⁻¹ * (((n + 1 : ℕ) : K) * π.val ^ n)) := by
        rw [← hinv, pow_succ]
        ac_rfl
      _ = _ := congrArg (π.val * ·) (eq_sub_of_add_eq hdif)
  intro hlog
  have hD : π.val ^ (n + 1) * D (t.val⁻¹) ∈ S := by
    have he : π.val ^ (n + 1) * D (t.val⁻¹) = -(v.val * (D t.val / t.val)) := by
      calc
        _ = (v.val * t.val) * D (t.val⁻¹) := by
          rw [← hinv, mul_right_comm (t.val⁻¹) _ t.val, inv_mul_cancel₀ ht₀, one_mul]
        _ = _ := by
          rw [log_eq_neg_mul_inv_derivative D _ ht₀, mul_neg, neg_neg, mul_assoc]
    rw [he]
    exact S.neg_mem (S.mul_mem v.property hlog)
  have hw : D v.val - π.val ^ (n + 1) * D (t.val⁻¹) ∈ S :=
    S.sub_mem (hs v) hD
  let w : S := ⟨_, hw⟩
  have hdiv : π ∣ ((n + 1 : ℕ) : S) * v := by
    refine ⟨w, Subtype.ext ?_⟩
    change S.val (((n + 1 : ℕ) : S) * v) = S.val (π * w)
    rwa [map_mul, _root_.map_natCast, map_mul]
  have hc : IsUnit ((n + 1 : ℕ) : k) :=
    (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)).isUnit
  have hc' : IsUnit ((n + 1 : ℕ) : S) := by
    simpa only [_root_.map_natCast] using hc.map (algebraMap k S)
  exact hp.not_isUnit (isUnit_of_dvd_unit hdiv (hc'.mul (u⁻¹).isUnit))

/-- A derivation preserving a DVR and sending its uniformizer to one cannot take the
inverse of a nonzero nonunit into the DVR. -/
theorem not_mem_of_pole {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
    (S : Subalgebra k K) [IsDiscreteValuationRing S] {π : S} (hp : Irreducible π)
    (D : Derivation ℤ K K) (hd : D π.val = 1) (hs : ∀ a : S, D a.val ∈ S)
    {t : S} (ht : t ≠ 0) (hn : ¬ IsUnit t) : D (t.val⁻¹) ∉ S := by
  refine fun hD ↦ log_not_mem_of_pole S hp D hd hs ht hn ?_
  rw [log_eq_neg_mul_inv_derivative D _ (fun h ↦ ht (Subtype.ext h))]
  exact S.neg_mem (S.mul_mem t.property hD)

end Derivation
