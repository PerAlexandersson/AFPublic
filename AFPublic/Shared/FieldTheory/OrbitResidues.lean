/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.Trace.Basic
import AFPublic.Shared.RingTheory.MvPolynomial.MomentCollision

/-! # Residue collisions in a Galois orbit -/

public section

namespace IsGalois

open MvPolynomial

/-- When multiples of base-field elements by `d` vanish under specialization,
the weighted monomial sums of the specialized orbit vanish by the trace formula.
Thus the coordinates at the identity also occur at an automorphism whose
specialized weight is different from one. -/
theorem exists_residue_collision {F N K σ : Type} [Field F] [Field N] [Algebra F N]
    [FiniteDimensional F N] [IsGalois F N] [Field K] [CharZero K]
    (A : Subring N) (r : A →+* K) (d : N) (hd : d ≠ 0)
    (hbase : ∀ a : A, ∀ b : F, (a : N) = d * algebraMap F N b → r a = 0)
    (w : Gal(N/F) → A) (hw : ∀ g, (w g : N) = d / g d)
    (z : Gal(N/F) → σ → A) (hz : ∀ g i, (z g i : N) = g (z 1 i)) :
    ∃ g, (∀ i, r (z g i) = r (z 1 i)) ∧ r (w g) ≠ 1 := by
  classical
  have hmono (a : σ →₀ ℕ) :
      ∑ g, r (w g) * a.prod (fun i n ↦ r (z g i) ^ n) = 0 := by
    let m (g : Gal(N/F)) : A := a.prod fun i n ↦ z g i ^ n
    let t : A := ∑ g, w g * m g
    let b : F := Algebra.trace F N ((m 1 : N) / d)
    have hm (g : Gal(N/F)) : (m g : N) = g (m 1 : N) := by
      change A.subtype (m g) = g (A.subtype (m 1))
      simp only [m, map_finsuppProd, map_pow]
      simp only [Subring.subtype_apply, hz g]
    have ht : (t : N) = d * algebraMap F N b := by
      change A.subtype t = _
      simp only [t, map_sum, map_mul, b, trace_eq_sum_automorphisms, Finset.mul_sum]
      simp only [Subring.subtype_apply]
      apply Finset.sum_congr rfl
      intro g _
      rw [hw g, hm g, map_div₀]
      simp only [div_eq_mul_inv]
      ac_rfl
    simpa only [t, m, map_sum, map_mul, map_finsuppProd, map_pow] using hbase t b ht
  have hm (f : MvPolynomial σ K) : ∑ g, r (w g) * aeval (fun i ↦ r (z g i)) f = 0 := by
    induction f using MvPolynomial.induction_on' with
    | monomial a c =>
      simp only [aeval_monomial, Algebra.algebraMap_self_apply]
      calc
        _ = c * ∑ g, r (w g) * a.prod (fun i n ↦ r (z g i) ^ n) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro g _
          ac_rfl
        _ = 0 := by rw [hmono, mul_zero]
    | add f g hf hg => simp only [map_add, mul_add, Finset.sum_add_distrib, hf, hg, zero_add]
  have hw1 : r (w 1) = 1 := by
    have h : w 1 = (1 : A) := by
      apply Subtype.ext
      simpa only [AlgEquiv.one_apply, div_self hd, Subring.coe_one] using hw 1
    rw [h, map_one]
  obtain ⟨g, hg, hgw⟩ :=
    exists_collision_of_moments_eq_zero (k := K)
      (fun g i ↦ r (z g i)) (fun g ↦ r (w g)) 1 hw1 hm
  exact ⟨g, fun i ↦ congrFun hg i, hgw⟩

/-- For a valuation subring, agreement on the residues of elements with integral
Galois orbit forces residue agreement whenever both the element and its image lie
in the ring. -/
theorem exists_inertia_collision {F N K : Type} [Field F] [Field N] [Algebra F N]
    [FiniteDimensional F N] [IsGalois F N] [Field K] [CharZero K]
    (A : Subring N) (r : A →+* K) (d : N) (hd : d ≠ 0)
    (hbase : ∀ a : A, ∀ b : F, (a : N) = d * algebraMap F N b → r a = 0)
    (w : Gal(N/F) → A) (hw : ∀ g, (w g : N) = d / g d)
    (hu : ∀ a, r a ≠ 0 → IsUnit a) (hv : ∀ z : N, z ∈ A ∨ z⁻¹ ∈ A) :
    ∃ g : Gal(N/F), (∀ a b : A, g (a : N) = (b : N) → r b = r a) ∧ r (w g) ≠ 1 := by
  classical
  let I := {a : N // ∀ g : Gal(N/F), g a ∈ A}
  let z (g : Gal(N/F)) (a : I) : A := ⟨g a.val, a.2 g⟩
  have hz (g : Gal(N/F)) (a : I) : (z g a : N) = g (z 1 a) := by
    change g a.val = g ((1 : Gal(N/F)) a.val)
    rw [AlgEquiv.one_apply]
  obtain ⟨g, hg, hgw⟩ := exists_residue_collision A r d hd hbase w hw z hz
  refine ⟨g, ?_, hgw⟩
  intro a b hab
  let v (σ : Gal(N/F)) : K :=
    if h : σ (a : N) ∈ A then -r ⟨σ (a : N), h⟩ else 0
  have hinf : (Set.range fun n : ℕ ↦ (n : K)).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hinf.exists_notMem_finite (Set.finite_range v)
  have hunit (σ : Gal(N/F)) (h : σ (a : N) ∈ A) :
      IsUnit ((⟨σ (a : N), h⟩ : A) + (n : A)) := by
    apply hu
    rw [map_add, map_natCast]
    intro he
    apply hn
    refine ⟨σ, ?_⟩
    dsimp only [v]
    rw [dite_eq_left h]
    exact neg_eq_of_add_eq_zero_right he
  let x : I := ⟨((a : N) + (n : N))⁻¹, fun σ ↦ by
    rw [map_inv₀, map_add, map_natCast]
    by_cases h : σ (a : N) ∈ A
    · exact Submonoid.inv_mem_of_isUnit (hunit σ h)
    · apply (hv (σ (a : N) + (n : N))).resolve_left
      intro hm
      apply h
      simpa only [add_sub_cancel_right] using A.sub_mem hm (natCast_mem A n)⟩
  have hprod (σ : Gal(N/F)) (b : A) (h : σ (a : N) = (b : N)) :
      r (z σ x) * (r b + (n : K)) = 1 := by
    have hb : σ (a : N) ∈ A := h.symm ▸ b.2
    have hu' := hunit σ hb
    rw [show (⟨σ (a : N), hb⟩ : A) = b from Subtype.ext h] at hu'
    have hm : z σ x * (b + (n : A)) = 1 := by
      apply Subtype.ext
      change σ (((a : N) + (n : N))⁻¹) * ((b : N) + (n : N)) = 1
      rw [map_inv₀, map_add, map_natCast, h]
      exact inv_mul_cancel₀ ((hu'.map A.subtype).ne_zero)
    simpa only [map_mul, map_add, map_natCast, map_one] using congrArg r hm
  have ha := hprod 1 a (AlgEquiv.one_apply (a : N))
  have hb := hprod g b hab
  rw [hg x] at hb
  have hne : r (z 1 x) ≠ 0 := by
    intro h
    rw [h, zero_mul] at ha
    exact zero_ne_one ha
  exact add_right_cancel (mul_left_cancel₀ hne (hb.trans ha.symm))

end IsGalois
