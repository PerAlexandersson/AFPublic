/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.NodeParameters
public import AFPublic.Shared.RingTheory.QuotientConductor
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import AFPublic.Shared.RingTheory.PairLocalization
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.Tactic

/-!
# The local conductor at a split quadratic prime

For `local-lemma-4`, the split quadratic over an extension of the
residue field suffices. The two parameters and the local equation
are defined over the original coefficient field.
-/

public section

namespace MvPolynomial

open IsLocalRing

/-- In a local domain obtained by imposing the equation of the divisor,
multiplying by its maximal ideal clears every integral element. -/
theorem local_node_conductor {σ K k R L : Type} [Finite σ] [Field K] [Field k]
    [Algebra K k] [CommRing R] [IsDomain R] [IsLocalRing R]
    [Field L] [Algebra R L] [IsFractionRing R L]
    {P : Ideal (MvPolynomial σ K)} [P.IsPrime] (hh : P.height ≤ 2)
    {F : MvPolynomial σ K} (hne : F ≠ 0) (hF : F ∈ P) (hg : ∀ i, pderiv i F ∈ P)
    (x y z : σ → k) (u : kˣ) (hx : RingHom.ker (aeval (R := K) x).toRingHom = P)
    (hs : ∀ s t : k, let p := aeval (R := K) (fun i ↦ Polynomial.C (x i) +
        Polynomial.X * Polynomial.C (s * y i + t * z i)) F
      p.coeff 0 = 0 ∧ p.coeff 1 = 0 ∧ p.coeff 2 = u.val * (s * t))
    (π : Localization.AtPrime P →+* R) (hπ : Function.Surjective π)
    (hk : RingHom.ker π =
      Ideal.span {algebraMap (MvPolynomial σ K) (Localization.AtPrime P) F})
    {v : L} (hv : IsIntegral R v) {w : R} (hw : w ∈ maximalIdeal R) :
    ∃ r ∈ maximalIdeal R, algebraMap R L r = v * algebraMap R L w := by
  let S := Localization.AtPrime P
  let φ := algebraMap (MvPolynomial σ K) S
  have hm (p : MvPolynomial σ K) : aeval x p = 0 ↔ p ∈ P := by
    rw [← hx]
    rfl
  have hl (s t : k) : lineAt x (s • y + t • z) (map (algebraMap K k) F) =
      aeval (R := K) (fun i ↦ Polynomial.C (x i) +
        Polynomial.X * Polynomial.C (s * y i + t * z i)) F :=
    aeval_map_algebraMap k _ _
  obtain ⟨a, b, ha, hb, _, hi, d, r, s, t, hd, he, hdisc⟩ :=
    exists_node_parameters x y z F u (by rw [hx]; exact hh)
      ((hm F).mpr hF) (fun i ↦ (hm _).mpr (hg i)) (fun m n ↦ by rw [hl]; exact hs m n)
  have hlin : ∀ i j, i * a + j * b ∈ P ^ 2 → i ∈ P ∧ j ∈ P := by
    intro i j hij
    rw [← hx] at hij
    obtain ⟨hi', hj'⟩ := hi i j hij
    exact ⟨(hm i).mp hi', (hm j).mp hj'⟩
  have hgen : maximalIdeal S = Ideal.span {φ a, φ b} := by
    have h := Ideal.map_eq_pair_of_independent P ((hm a).mp ha) ((hm b).mp hb) hh hlin
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal, Ideal.map_span,
      Set.image_insert_eq, Set.image_singleton] at h
    exact h
  have hu (q : MvPolynomial σ K) (hq : aeval x q ≠ 0) : IsUnit (φ q) :=
    IsLocalization.map_units S (⟨q, mt (hm q).mpr hq⟩ : P.primeCompl)
  have hd' : ringKrullDim S ≤ 2 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P S]
    have h := WithBot.coe_le_coe.mpr hh
    simpa only [← one_add_one_eq_two, WithBot.coe_add, WithBot.coe_one] using h
  have hne' : φ F ≠ 0 := (map_ne_zero_iff φ
    (IsLocalization.injective S P.primeCompl_le_nonZeroDivisors)).mpr hne
  have he' := congrArg φ he
  simp only [map_add, map_mul, map_pow] at he'
  have hu' := hu _ hdisc
  rw [map_sub, map_pow, map_mul, map_mul, map_ofNat] at hu'
  exact quotient_node_conductor π hπ hd' hne' hk hgen
    (Localization.AtPrime.pair_independent P hlin) (hu d hd) he' hu' hv hw

end MvPolynomial
