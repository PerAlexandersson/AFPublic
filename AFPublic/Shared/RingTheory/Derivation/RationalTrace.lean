/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.InvariantTrace
public import AFPublic.Shared.RingTheory.Derivation.RegularDeterminant
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.CharP.Algebra
import AFPublic.Shared.LinearAlgebra.AlternatingTrace
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

/-! # Exterior trace identities on a rational quotient -/

public section

namespace Derivation

variable {k K J ρ : Type} [Field k] [Field K] [Algebra k K] [Fintype J]

local notation "T" => Derivation ℤ K K
local notation "Ω" => Module.Dual K (Derivation ℤ K K)

/-- Each automorphism permutes all the labels simultaneously. -/
def PermutedForms (G : Set (K ≃ₐ[k] K)) (α : J → ρ → Ω) : Prop :=
  ∀ g ∈ G, ∃ π : Equiv.Perm J, ∀ j r X, X ∈ relative k K →
    α (π j) r (conjDeriv g X) = g (α j r X)

variable [CharZero k] {G : Set (K ≃ₐ[k] K)} {α : J → ρ → Module.Dual K (Derivation ℤ K K)}

/-- The sum over all labels of any nonempty exterior product vanishes. -/
theorem RationalQuotient.det_trace (hG : RationalQuotient G)
    (hα : PermutedForms G α) (hr : ∀ j r, RegularForm k (α j r))
    {n : ℕ} [Nonempty (Fin n)] (u : Fin n → ρ)
    (X : Fin n → T) (hx : ∀ i, X i ∈ relative k K) :
    ∑ j, (Matrix.of fun i l ↦ α j (u l) (X i)).det = 0 := by
  obtain ⟨ω, hω, he⟩ := exists_regular_determinant (fun j l ↦ α j (u l))
    (fun j l ↦ hr j (u l))
  rw [← he]
  refine hG.vanishes hω ?_ X hx
  intro Y hy g hg hfix
  obtain ⟨π, hπ⟩ := hα g hg
  rw [he, map_sum]
  refine Fintype.sum_equiv π _ _ ?_
  intro j
  rw [AlgEquiv.map_det]
  congr 1
  ext i l
  exact ((congrArg (α (π j) (u l)) (hfix i)).symm.trans (hπ j (u l) _ (hy i))).symm

theorem RationalQuotient.trace (hG : RationalQuotient G)
    (hα : PermutedForms G α) (hr : ∀ j r, RegularForm k (α j r))
    (X : T) (hx : X ∈ relative k K) (r : ρ) : ∑ j, α j r X = 0 := by
  simpa only [Matrix.det_fin_one, Matrix.of_apply] using
    hG.det_trace hα hr (fun _ : Fin 1 ↦ r) (fun _ ↦ X) (fun _ ↦ hx)

/-- The two columns may come from different projections. -/
theorem RationalQuotient.mixed {σ : Type} {β : J → σ → Ω} (hG : RationalQuotient G)
    (hα : PermutedForms G (fun j ↦ Sum.elim (α j) (β j)))
    (ha : ∀ j r, RegularForm k (α j r)) (hb : ∀ j s, RegularForm k (β j s))
    (X : T) (hx : X ∈ relative k K) (Y : T) (hy : Y ∈ relative k K) (r : ρ) (s : σ) :
    ∑ j, (α j r X * β j s Y - α j r Y * β j s X) = 0 := by
  have hr (j) (l : ρ ⊕ σ) : RegularForm k (Sum.elim (α j) (β j) l) := by
    cases l with
    | inl a => exact ha j a
    | inr b => exact hb j b
  have he (i : Fin 2) : ![X, Y] i ∈ relative k K := by
    fin_cases i
    · exact hx
    · exact hy
  have h := hG.det_trace hα hr ![Sum.inl r, Sum.inr s] ![X, Y] he
  simp only [Matrix.det_fin_two, Matrix.of_apply] at h
  simp only [mul_comm (α _ r Y)]
  exact h

/-- The alternating trace identity used after freezing any set of labels. -/
theorem RationalQuotient.wedge [Finite ρ] (hG : RationalQuotient G)
    (hα : PermutedForms G α) (hr : ∀ j r, RegularForm k (α j r))
    (q : ℕ) (γ : (ρ → K) [⋀^Fin q]→ₗ[K] K) (X : Fin (q + 1) → T)
    (hx : ∀ i, X i ∈ relative k K) :
    ∑ j, ∑ l : Fin (q + 1),
      ((-1 : K) ^ l.val * γ (fun p r ↦ α j r (X (l.succAbove p)))) •
        (fun r ↦ α j r (X l)) = 0 := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  funext r
  let f : (ρ → K) →ₗ[K] (ρ → K) [⋀^Fin q]→ₗ[K] K := (LinearMap.proj r).smulRight γ
  let H := AlternatingMap.alternatizeUncurryFin f
  let A (j : J) (i : Fin (q + 1)) (s : ρ) := α j s (X i)
  have he := H.sum_eq_zero_of_det A (fun u ↦ hG.det_trace hα hr u X hx)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [← he]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  unfold H
  rw [AlternatingMap.alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [f, A, LinearMap.smulRight_apply, LinearMap.proj_apply,
    _root_.smul_apply, smul_eq_mul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one]
  ac_rfl

end Derivation
