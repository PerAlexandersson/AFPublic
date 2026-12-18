/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.NumericalPoleCancellation
public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces
import Mathlib.Tactic

/-! # Exact boundary multiplication on the full numerical open -/

public section

noncomputable section

namespace Quiver.RepSpace

variable {k Q : Type} [Field k] [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)] {b : Q → ℕ}

/-- Multiplication by the specified polynomial is bijective, including M=0. -/
@[expose] def numerical_boundary_mul_equiv [IsAlgClosed k] {χ σ ε : Q → ℤ}
    {s P : MvPolynomial (RepVar b) k} (hs0 : s ≠ 0) (hP0 : P ≠ 0)
    (M N : ℕ) (hN : 0 < N) (hs : s ∈ semiInvariants k b (N • χ))
    (hP : P ∈ semiInvariants k b ε)
    (hsign : ∀ d : Q → ℕ, d ≤ b → 0 < weight χ d → 0 ≤ weight σ d)
    (hmiss : ∀ x ∈ numericalLocus χ, MvPolynomial.eval x P ≠ 0) :
    semiInvariants k b (M • σ) ≃ₗ[k] semiInvariants k b (M • σ + ε) := by
  let L : semiInvariants k b (M • σ) →ₗ[k] semiInvariants k b (M • σ + ε) := {
    toFun q := ⟨P * q, by simpa only [add_comm] using mul_mem_semiInvariants hP q.property⟩
    map_add' _ _ := by apply Subtype.ext; exact mul_add _ _ _
    map_smul' _ _ := by apply Subtype.ext; exact mul_smul_comm _ _ _ }
  exact LinearEquiv.ofBijective L ⟨fun x y he ↦ Subtype.ext
    (mul_left_cancel₀ hP0 (congrArg Subtype.val he)), fun u ↦ by
      obtain ⟨q, hq, he⟩ :=
        numerical_multiplication_surjective hs0 hP0 M N hN hs hP hsign hmiss u.val u.property
      exact ⟨⟨q, hq⟩, Subtype.ext he.symm⟩⟩

@[simp] theorem numerical_boundary_mul_equiv_apply [IsAlgClosed k] {χ σ ε : Q → ℤ}
    {s P : MvPolynomial (RepVar b) k} (hs0 : s ≠ 0) (hP0 : P ≠ 0)
    (M N : ℕ) (hN : 0 < N) (hs : s ∈ semiInvariants k b (N • χ))
    (hP : P ∈ semiInvariants k b ε)
    (hsign : ∀ d : Q → ℕ, d ≤ b → 0 < weight χ d → 0 ≤ weight σ d)
    (hmiss : ∀ x ∈ numericalLocus χ, MvPolynomial.eval x P ≠ 0)
    (q : semiInvariants k b (M • σ)) :
    (numerical_boundary_mul_equiv hs0 hP0 M N hN hs hP hsign hmiss q).val = P * q := rfl

/-- The displayed prime powers are handled simultaneously in the original degree M. -/
@[expose] def numerical_boundary_pow_equiv [IsAlgClosed k] {χ σ ε : Q → ℤ}
    {s P : MvPolynomial (RepVar b) k} (hs0 : s ≠ 0) (hP0 : P ≠ 0)
    (M n N : ℕ) (hN : 0 < N) (hs : s ∈ semiInvariants k b (N • χ))
    (hP : P ∈ semiInvariants k b ε)
    (hsign : ∀ d : Q → ℕ, d ≤ b → 0 < weight χ d → 0 ≤ weight σ d)
    (hmiss : ∀ x ∈ numericalLocus χ, MvPolynomial.eval x P ≠ 0) :
    semiInvariants k b (M • σ) ≃ₗ[k] semiInvariants k b (M • σ + n • ε) :=
  numerical_boundary_mul_equiv hs0 (pow_ne_zero n hP0) M N hN hs
    (pow_mem_semiInvariants hP n) hsign (fun x hx ↦ by
      rw [map_pow]
      exact pow_ne_zero n (hmiss x hx))

/-- Boundary rigidity follows from degree zero, without a projective quotient or generators. -/
theorem numerical_boundary_ray_eq_span [IsAlgClosed k] {χ σ ε : Q → ℤ}
    {s P : MvPolynomial (RepVar b) k} (hs0 : s ≠ 0) (hP0 : P ≠ 0)
    (n N : ℕ) (hN : 0 < N) (hs : s ∈ semiInvariants k b (N • χ))
    (hP : P ∈ semiInvariants k b ε)
    (hsign : ∀ d : Q → ℕ, d ≤ b → 0 < weight χ d → 0 ≤ weight σ d)
    (hmiss : ∀ x ∈ numericalLocus χ, MvPolynomial.eval x P ≠ 0)
    {height : Q → ℕ} (hQ : IsAcyclicBy height) :
    semiInvariants k b (n • ε) = Submodule.span k {P ^ n} := by
  apply le_antisymm
  · intro q hq
    have hq' : q ∈ semiInvariants k b ((0 : ℕ) • σ + n • ε) := by simpa using hq
    obtain ⟨t, ht, he⟩ := numerical_multiplication_surjective hs0 (pow_ne_zero n hP0)
      0 N hN hs (pow_mem_semiInvariants hP n) hsign
      (fun x hx ↦ by rw [map_pow]; exact pow_ne_zero n (hmiss x hx)) q hq'
    have ht' : t ∈ Set.range (MvPolynomial.C : k → MvPolynomial (RepVar b) k) := by
      rw [← semiInvariants_zero_eq_range_C (k := k) (α := b) hQ]
      change t ∈ semiInvariants k b 0
      simpa only [zero_nsmul] using ht
    obtain ⟨c, hc⟩ := ht'
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c, ?_⟩
    rw [he, ← hc, MvPolynomial.smul_eq_C_mul, mul_comm]
  · apply Submodule.span_le.mpr
    intro q hq
    rw [Set.mem_singleton_iff] at hq
    rw [hq]
    exact pow_mem_semiInvariants hP n

end Quiver.RepSpace
