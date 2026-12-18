/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
import AFPublic.Shared.RingTheory.TraceModule
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Set.Defs
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

/-! # Filtration comparison for cyclic differential modules -/

public section

noncomputable section

namespace DifferentialModule

/-- Finite filtered generators with bounded cyclic degrees give a uniform shift.
`F` is the order filtration on coefficients/operators, `H` the cyclic filtration and `G`
the induced filtration. The operator action need not be linear over the coefficient field. -/
theorem bounded_shift_of_finite_filtered_spanning
    {K R M : Type*} [Field K] [AddCommGroup M] [Module K M] [SMul R M]
    (F : ℤ → Set R) (H G : ℤ → Submodule K M) (hH : Monotone H)
    (hact : ∀ p q r, r ∈ F p → ∀ x ∈ H q, r • x ∈ H (p + q))
    {t : ℕ} (v : Fin t → M) (d e : Fin t → ℤ)
    (hv : ∀ i, v i ∈ H (e i))
    (hspan : ∀ j, G j ≤ Submodule.span K
      {x | ∃ i : Fin t, ∃ r ∈ F (j - d i), x = r • v i}) :
    ∃ C : ℕ, ∀ j, G j ≤ H (j + C) := by
  obtain ⟨C, hC⟩ := (Set.finite_range (fun i ↦ e i - d i)).bddAbove
  refine ⟨C.toNat, fun j ↦ (hspan j).trans ?_⟩
  apply Submodule.span_le.mpr
  rintro x ⟨i, r, hr, rfl⟩
  have he : e i - d i ≤ C := hC (Set.mem_range_self i)
  have hC' := Int.self_le_toNat C
  exact hH (show j - d i + e i ≤ j + (C.toNat : ℤ) by lia)
    (hact (j - d i) (e i) r hr (v i) (hv i))

/-- Iteration of an operator lowering expected order by one. Integer indices handle
negative filtration levels without truncated-subtraction errors. -/
theorem iterate_mem_filtration {M : Type*} (G : ℤ → Set M) (P : M → M) (d : ℤ)
    (hP : ∀ j x, x ∈ G j → P x ∈ G (j + d - 1)) :
    ∀ k : ℕ, ∀ j x, x ∈ G j → P^[k] x ∈ G (j + (k : ℤ) * (d - 1)) := by
  intro k
  induction k with
  | zero => intro j x hx; simpa using hx
  | succ k ih =>
    intro j x hx
    rw [Function.iterate_succ_apply']
    have heq : j + (k : ℤ) * (d - 1) + d - 1 =
        j + ((k + 1 : ℕ) : ℤ) * (d - 1) := by push_cast; ring
    simpa only [heq] using hP _ _ (ih j x hx)

/-- If `H_j ⊆ G_j ⊆ H_(j+C)`, and `P` lowers the expected order on `G` by one,
then `P^(C+1)` lowers the expected order on `H` by one. -/
theorem filtered_power_order_drop {M : Type*} (H G : ℤ → Set M)
    (C : ℕ) (hHG : ∀ j, H j ⊆ G j) (hGH : ∀ j, G j ⊆ H (j + C))
    (P : M → M) (d : ℤ) (hP : ∀ j x, x ∈ G j → P x ∈ G (j + d - 1)) :
    ∀ j x, x ∈ H j → P^[C + 1] x ∈ H (j + ((C + 1 : ℕ) : ℤ) * d - 1) := by
  intro j x hx
  have hiter := iterate_mem_filtration G P d hP (C + 1) j x (hHG j hx)
  have heq : j + ((C + 1 : ℕ) : ℤ) * (d - 1) + C =
      j + ((C + 1 : ℕ) : ℤ) * d - 1 := by push_cast; ring
  simpa only [heq] using hGH _ hiter

/-- The ideal-theoretic minimal-prime transfer in the cyclic-filtration argument. -/
theorem minimalPrime_of_radical_comparison {A : Type*} [CommRing A]
    (I J : Ideal A) {p : Ideal A} (hp : p ∈ I.minimalPrimes)
    (hIJ : I ≤ J.radical) (hJp : J ≤ p) : p ∈ J.minimalPrimes := by
  refine ⟨⟨hp.isPrime, hJp⟩, ?_⟩
  intro q hq hqp
  apply hp.2 ⟨hq.1, ?_⟩ hqp
  exact hIJ.trans (hq.1.radical_le_iff.mpr hq.2)

/-- Exhaustive filtrations stationary after `N` are already exhaustive at `N`. -/
theorem filtration_eq_top_of_stationary {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (F : ℕ → Submodule K M) (hmono : Monotone F) (hexhaust : iSup F = ⊤)
    (N : ℕ) (hstationary : ∀ j, N ≤ j → F (j + 1) = F j) : F N = ⊤ := by
  have htail (k : ℕ) : F (N + k) = F N := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.add_succ, hstationary (N + k) (by lia), ih]
  apply top_unique
  rw [← hexhaust]
  apply iSup_le
  intro j
  by_cases hj : j ≤ N
  · exact hmono hj
  · have hNj : N + (j - N) = j := by lia
    rw [← hNj, htail]

/-- The last finite-dimensionality step after a symbol-support argument has supplied a
stationary bound. Stationarity itself is not assumed to follow from the trace relations here. -/
theorem finiteDimensional_of_stationary_filtration {K M : Type*}
    [Field K] [AddCommGroup M] [Module K M]
    (F : ℕ → Submodule K M) (hmono : Monotone F) (hexhaust : iSup F = ⊤)
    (N : ℕ) (hstationary : ∀ j, N ≤ j → F (j + 1) = F j)
    [FiniteDimensional K (F N)] : FiniteDimensional K M := by
  have htop := filtration_eq_top_of_stationary F hmono hexhaust N hstationary
  exact FiniteDimensional.of_surjective (F N).subtype (fun x ↦
    ⟨⟨x, by rw [htop]; trivial⟩, rfl⟩)

end DifferentialModule
