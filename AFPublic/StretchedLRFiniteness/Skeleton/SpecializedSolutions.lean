/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ChartMonodromy
import AFPublic.Shared.RingTheory.MvPolynomial.ValuationDifference
import AFPublic.Shared.RingTheory.MvPolynomial.UnramifiedDifference
import AFPublic.Shared.RingTheory.MvPolynomial.CriticalDifference
import Mathlib.Tactic

/-!
# Lifts of the critical and ordinary solutions

For `factors-proposition-3` consider simultaneous integral lifts in a
graph chart over a valuation ring. A collision must occur at the
critical graph. The two branches there have opposite leading terms.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver.RepSpace

variable {Q : FiniteAcyclicQuiver} {s t : Q.Vertex → ℕ}
  {A K : Type} [CommRing A] [IsDomain A] [Field K]

local notation "R₀" => MvPolynomial (ChartVar s t) ℂ
local notation "P" => chartPoly s t ℂ

variable (hp : Pair.IsReduced ⟨Q, s, t⟩)
  (ι : AIdx s t ≃ VIdx s t) (hir : Irreducible (determinantPolynomial ι))

local notation "D" => criticalEquation ι

include hp hir in
/-- Every critical specialization with the given base values is
the same as the distinguished one. -/
theorem critical_specialization_unique (x y : R₀ →+* K)
    (hs : ∀ t, x (C t) = y (C t)) (he : ∀ j, x (P j) = y (P j))
    (hx : ∀ f, x f = 0 ↔ D ∣ f) (hy : y D = 0) : x = y := by
  let _ := (x.comp C).toAlgebra
  have ha (z : R₀ →+* K) (hz : ∀ t, x (C t) = z (C t)) :
      (aeval (R := ℂ) (z ∘ X : ChartVar s t → K)).toRingHom = z := by
    apply ringHom_ext
    · intro t
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C]
      exact hz t
    · simp
  have hx' (f) : aeval (x ∘ X : ChartVar s t → K) f = x f :=
    RingHom.congr_fun (ha x fun _ ↦ rfl) f
  have hy' (f) : aeval (y ∘ X : ChartVar s t → K) f = y f :=
    RingHom.congr_fun (ha y hs) f
  have ht := critical_fiber_unique ι hp hir (x ∘ X) (fun f ↦ by rw [hx', hx]) (y ∘ X)
    ((hy' _).trans hy) (fun j ↦ by rw [hy', hx', he])
  exact ringHom_ext hs fun j ↦ (congrFun ht j).symm

variable (ht : ∀ a b : A, a ∣ b ∨ b ∣ a)
  (r : A →+* K) (hu : ∀ a, r a ≠ 0 → IsUnit a)

include ht in
/-- A collision of distinct lifts forces the Schofield determinant to vanish. -/
theorem collision_is_critical (p q : R₀ →+* A)
    (hs : ∀ z, p (C z) = q (C z)) (he : ∀ j, p (P j) = q (P j))
    (hn : p ≠ q) (hr : ∀ f, r (p f) = r (q f)) : r (p D) = 0 := by
  classical
  let e := (Fintype.equivOfCardEq (card_chartVar_eq ι)).symm
  obtain ⟨δ, Δ, hδ, hΔ, hw⟩ := exists_normalized_difference ht p q hs hn
  have hh := jacobian_eq_zero_of_normalized_difference P e p q hs he r hr δ hδ Δ hΔ hw
  have ha : Associated (polynomialJacobianMinor P e) D := by
    rw [criticalEquation_eq]
    exact chartJacobian_associated ι e
  by_contra hn
  exact (ha.map (r.comp p)).ne_zero_iff.mpr hn hh

include hp hir ht hu in
/-- Distinct lifts at a generic critical point have opposite leading
terms in the parameter cutting out the critical divisor. -/
theorem opposite_critical_lifts (p q : R₀ →+* A)
    (hs : ∀ z, p (C z) = q (C z)) (he : ∀ j, p (P j) = q (P j))
    (hn : p ≠ q) (hr : ∀ f, r (p f) = r (q f))
    (hd : ∀ f, r (p f) = 0 ↔ D ∣ f) : ∃ c : A, r c = -1 ∧ p D = c * q D := by
  obtain ⟨δ, Δ, hδ, hΔ, hw⟩ := exists_normalized_difference ht p q hs hn
  obtain ⟨g, _, _, h₂, h₃⟩ := critical_divisor_double ι hp hir
  exact opposite_of_normalized_difference P D (critical_divisor_image ι hp hir).2 g h₂ h₃
    p q hs he r hu hr hd δ hδ Δ hΔ hw

variable {I : Type} (p : I → (MvPolynomial (ChartVar s t) ℂ →+* A))
    (hi : Function.Injective p) (hs : ∀ i j, ∀ z : ℂ, p i (C z) = p j (C z))
    (he : ∀ i j, ∀ a : RepVar (s + t), p i (chartPoly s t ℂ a) =
      p j (chartPoly s t ℂ a)) (x : I)
    (hn : p x (criticalEquation ι) ≠ 0)
    (hd : ∀ f : MvPolynomial (ChartVar s t) ℂ, r (p x f) = 0 ↔ criticalEquation ι ∣ f)

omit [IsDomain A] in
include hp hir hs he hd in
theorem residue_eq_of_critical (i : I) (h : r (p i D) = 0) (f : R₀) :
    r (p i f) = r (p x f) := by
  have hh := critical_specialization_unique hp ι hir (r.comp (p x)) (r.comp (p i))
    (fun z ↦ congrArg r (hs x i z)) (fun a ↦ congrArg r (he x i a)) hd h
  exact (RingHom.congr_fun hh f).symm

include hp hir hs he hd ht hu hi in
theorem residue_ratio_of_critical {i j : I} (hne : i ≠ j)
    (hi' : r (p i D) = 0) (hj' : r (p j D) = 0) :
    ∃ c : A, r c = -1 ∧ p i D = c * p j D := by
  have ha := residue_eq_of_critical hp ι hir r p hs he x hd i hi'
  have hb := residue_eq_of_critical hp ι hir r p hs he x hd j hj'
  exact opposite_critical_lifts hp ι hir ht r hu (p i) (p j) (hs i j) (he i j) (hi.ne hne)
    (fun f ↦ (ha f).trans (hb f).symm) (fun f ↦ by rw [ha, hd])

include hp hir hs he hd ht hu hi hn in
/-- There are at most two distinct lifts of the critical graph. -/
theorem critical_lifts_unique_other [CharZero K] {i j : I} (hix : i ≠ x) (hjx : j ≠ x)
    (hi' : r (p i D) = 0) (hj' : r (p j D) = 0) : i = j := by
  have hx := (hd _).mpr (dvd_refl D)
  by_contra hij
  have h := fun {i j} ↦ residue_ratio_of_critical hp ι hir ht r hu p hi hs he x hd
    (i := i) (j := j)
  obtain ⟨a, ha, ea⟩ := h hix hi' hx
  obtain ⟨b, hb, eb⟩ := h hjx hj' hx
  obtain ⟨c, hc, ec⟩ := h hij hi' hj'
  rw [ea, eb, ← mul_assoc] at ec
  have heq := congrArg r (mul_right_cancel₀ hn ec)
  rw [ha, map_mul, hb, hc] at heq
  norm_num at heq

include hp hir hs he hd ht hu hi hn in
/-- A permutation preserving the specialized tuple and moving the first
graph interchanges the two lifts at the critical graph. -/
theorem isSwap_of_same_residues [CharZero K] [DecidableEq I] (π : Equiv.Perm I)
    (hm : π x ≠ x) (hr : ∀ i, ∀ f : R₀, r (p (π i) f) = r (p i f)) :
    π.IsSwap := by
  have hc (i) (h : π i ≠ i) : r (p i D) = 0 :=
    collision_is_critical ι ht r (p i) (p (π i)) (hs _ _) (he _ _) (hi.ne (Ne.symm h))
      (fun f ↦ (hr i f).symm)
  have hπ : r (p (π x) D) = 0 := (hr x D).trans (hc x hm)
  have hother (i) (hne : i ≠ x) (h : π i ≠ i) : i = π x :=
    critical_lifts_unique_other hp ι hir ht r hu p hi hs he x hn hd hne hm (hc i h) hπ
  refine ⟨x, π x, Ne.symm hm, Equiv.ext fun i ↦ ?_⟩
  by_cases hx : i = x
  · rw [hx, Equiv.swap_apply_left]
  by_cases hy : i = π x
  · rw [hy, Equiv.swap_apply_right]
    by_contra hh
    have hh' : π (π x) ≠ π x := π.injective.ne hm
    exact hh' (hother (π (π x)) hh (π.injective.ne hh'))
  rw [Equiv.swap_apply_of_ne_of_ne hx hy]
  exact Classical.byContradiction fun h ↦ hy (hother i hx h)

include hp hir hs he hd ht hu hi in
/-- The critical parameter of the first graph divides by that of every
other lift in the valuation ring. -/
theorem critical_ratio_integral (i : I) : p i D ∣ p x D := by
  by_cases h : r (p i D) = 0
  · by_cases hh : x = i
    · rw [hh]
    have hx := (hd _).mpr (dvd_refl D)
    obtain ⟨c, _, hc⟩ :=
      residue_ratio_of_critical hp ι hir ht r hu p hi hs he x hd hh hx h
    exact ⟨c, hc.trans (mul_comm _ _)⟩
  exact (hu _ h).dvd

include hp hir hs he hd ht hu hi hn in
/-- A fixed point of the branch swap has algebraically independent
diagonal entries after specialization. -/
theorem diagonal_nonzero_of_fixed [CharZero K] (π : Equiv.Perm I)
    (hm : π x ≠ x) (hr : ∀ i, ∀ f : R₀, r (p (π i) f) = r (p i f))
    (i : I) (hfix : π i = i) (f : MvPolynomial (RepVar s ⊕ RepVar t) ℂ) (hf : f ≠ 0) :
    r (p i (rename Sum.inr (rename diagonalEntry f))) ≠ 0 := by
  have hix : i ≠ x := by rintro rfl; exact hm hfix
  have hx := (hd _).mpr (dvd_refl D)
  have hne : r (p i D) ≠ 0 := by
    intro hz
    have hh := critical_lifts_unique_other hp ι hir ht r hu p hi hs he x hn hd
      hix hm hz ((hr x D).trans hx)
    exact hix (π.injective (hfix.trans hh))
  let _ := ((r.comp (p x)).comp C).toAlgebra
  let v (j) := (r.comp (p j)) ∘ (X : ChartVar s t → R₀)
  have hev (j) (g : R₀) : aeval (v j) g = r (p j g) := by
    have heq : (aeval (R := ℂ) (v j)).toRingHom = r.comp (p j) := by
      apply ringHom_ext
      · intro t
        simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C]
        exact congrArg r (hs x j t)
      · intro l
        change aeval (v j) (X l) = _
        rw [aeval_X]
        rfl
    exact RingHom.congr_fun heq g
  have hv : GenericCriticalMark ι (chartPtEquiv (v x)) :=
    criticalMark_of_kernel ι _ fun g ↦ by rw [hev, hd]
  have hmap : chartMap (v x) = chartMap (v i) := by
    funext j
    rw [← aeval_chartPoly (k := ℂ), ← aeval_chartPoly (k := ℂ), hev, hev, he x i]
  have hdif : chartPtEquiv (v x) ≠ chartPtEquiv (v i) := by
    intro heq
    have hh := hev x D
    rw [chartPtEquiv.injective heq, hev] at hh
    exact hne (hh.trans hx)
  have hi' := other_graph_independent hp ι hir _ _ hv
    (by simpa only [Equiv.symm_apply_apply] using hmap :
      chartMap (chartPtEquiv.symm (chartPtEquiv (v x))) =
        chartMap (chartPtEquiv.symm (chartPtEquiv (v i)))) hdif
  intro hz
  apply hf
  apply hi'.eq_zero_of_aeval_eq_zero
  rw [markPair_eq, framedCoords, Equiv.symm_apply_apply, ← aeval_rename, ← aeval_rename, hev]
  exact hz

end StretchedLRFiniteness.Skeleton
