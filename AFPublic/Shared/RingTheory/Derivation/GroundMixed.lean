/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.MixedKernel

/-! # Mixed traces for combinations over the ground field -/

public section

namespace Derivation

variable {k K J ρ : Type} [Field k] [Field K] [Algebra k K] [Fintype ρ]

local notation "D" => Derivation ℤ K K
local notation "Ω" => Module.Dual K (Derivation ℤ K K)

/-- Take the same ground-field linear combination of forms at every label. -/
@[expose] noncomputable def groundFormCombination (α : J → ρ → Ω)
    (c : ρ → k) : J → Ω :=
  fun j ↦ ∑ r, algebraMap k K (c r) • α j r

/-- The common kernel of the combined forms on the ground-relative tangent space. -/
@[expose] noncomputable def groundFormKernel (α : J → ρ → Ω)
    (c : ρ → k) : Submodule K D :=
  relative k K ⊓ ⨅ j, LinearMap.ker (groundFormCombination α c j)

/-- The common kernel of a nonzero ground-field combination is annihilated by the second
family when the traces vanish and the mixed-kernel hypotheses hold for that combination. -/
theorem vanishes_on_ground_mixed_kernel [Fintype J] [CharZero k] [Fact (algebraicClosure k K = ⊥)]
    (α : J → ρ → Ω) (β : J → Ω)
    (ha : ∀ j r, IsClosedFormOn (relative k K) (α j r))
    (hb : ∀ j, IsClosedFormOn (relative k K) (β j))
    (hne : ∀ c : ρ → k, c ≠ 0 →
      ∃ X ∈ relative k K, ∃ j, groundFormCombination α c j X ≠ 0)
    (hαtrace : ∀ X ∈ relative k K, ∀ r, ∑ j, α j r X = 0)
    (hβtrace : ∀ X ∈ relative k K, ∑ j, β j X = 0)
    (hm : ∀ X ∈ relative k K, ∀ Y ∈ relative k K, ∀ r,
      ∑ j, (α j r X * β j Y - α j r Y * β j X) = 0)
    (hreg : ∀ c : ρ → k, c ≠ 0 →
      NoExactForms (firstIntegrals (groundFormKernel α c)
        (fun X hX ↦ (mem_relative X).mp hX.1)) β (groundFormCombination α c))
    (hsym : ∀ c : ρ → k, c ≠ 0 → ∀ d : J → k,
      (∀ X ∈ groundFormKernel α c, ∑ j, algebraMap k K (d j) * β j X = 0) →
      ∀ π : Equiv.Perm J, ∀ X ∈ groundFormKernel α c,
        ∑ j, algebraMap k K (d j) * β (π j) X = 0) :
    ∀ c : ρ → k, c ≠ 0 → ∀ X ∈ relative k K,
      (∀ j, ∑ r, algebraMap k K (c r) * α j r X = 0) → ∀ j, β j X = 0 := by
  intro c hc
  let θ := groundFormCombination α c
  let W := groundFormKernel α c
  have hWrel : W ≤ relative k K := inf_le_left
  let L := firstIntegrals W (fun X hX ↦ (mem_relative X).mp (hWrel hX))
  have hL (a : K) : a ∈ L ↔ ∀ X ∈ W, X a = 0 := Iff.rfl
  have hbr (X : D) (hX : X ∈ W) (Y : D) (hY : Y ∈ relative k K) :
      ⁅X, Y⁆ ∈ relative k K :=
    vertical_bracket (⊥ : IntermediateField k K) X (hWrel hX) Y hY
  have hker (X : D) (hX : X ∈ vertical L) : X ∈ W ↔ ∀ j, θ j X = 0 := by
    change X ∈ relative k K ⊓ ⨅ j, LinearMap.ker (θ j) ↔ _
    simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
    exact and_iff_right (vertical_le_relative L hX)
  have hθ (j : J) : IsClosedFormOn (relative k K) (θ j) :=
    isClosedForm_sum_on _ (α j) (ha j) (fun r ↦ algebraMap k K (c r))
      (fun X hX r ↦ (mem_relative X).mp hX (c r))
  have heval (j : J) (X : D) : θ j X = ∑ r, algebraMap k K (c r) * α j r X := by
    simp only [θ, groundFormCombination, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have htrace (X : D) (hX : X ∈ relative k K) : ∑ j, θ j X = 0 := by
    simp only [heval]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hαtrace X hX, mul_zero, Finset.sum_const_zero]
  have hsum (X Y : D) : ∑ j, θ j X * β j Y =
      ∑ r, algebraMap k K (c r) * ∑ j, α j r X * β j Y := by
    simp only [heval, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have hmix (X : D) (hX : X ∈ relative k K) (Y : D) (hY : Y ∈ W) :
      ∑ j, θ j X * β j Y = 0 := by
    have hYθ (j : J) : θ j Y = 0 :=
      LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hY.2 j)
    have he (r : ρ) : ∑ j, α j r X * β j Y = ∑ j, α j r Y * β j X := by
      apply sub_eq_zero.mp
      rw [← Finset.sum_sub_distrib]
      exact hm X hX Y (hWrel hY) r
    rw [hsum X Y]
    simp only [he]
    rw [← hsum Y X]
    simp only [hYθ, zero_mul, Finset.sum_const_zero]
  intro X hX hz
  have hXW : X ∈ W := ⟨hX, (Submodule.mem_iInf _).mpr
    (fun j ↦ LinearMap.mem_ker.mpr ((heval j X).trans (hz j)))⟩
  exact vanishes_on_mixed_kernel (relative k K) W L hL le_rfl hbr β θ hb hθ hker
    (hreg c hc) (hne c hc) htrace (fun Y hY ↦ hβtrace Y (hWrel hY)) hmix (hsym c hc) X hXW

end Derivation
