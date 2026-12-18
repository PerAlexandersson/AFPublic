/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A rank-one operator and a transitive space of endomorphisms

Composing a nonzero rank-one operator on both sides by a transitive space
of endomorphisms produces every rank-one operator, hence spans all endomorphisms
in finite dimension.
-/

public section

namespace Submodule

/-- A submodule containing all composites through a nonzero rank-one operator
with outer factors from a transitive submodule is the whole endomorphism space. -/
theorem eq_top_of_transitive_rankOne {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (E D : Submodule k (Module.End k V))
    (h : ∀ x : V, x ≠ 0 → ∀ y : V, ∃ T ∈ E, T x = y)
    (R : Module.End k V) (hne : R ≠ 0)
    (hr : ∀ x y, R x ≠ 0 → ∃ t : k, R y = t • R x)
    (hD : ∀ A ∈ E, ∀ B ∈ E, A * R * B ∈ D) : D = ⊤ := by
  classical
  obtain ⟨x₀, hx₀⟩ : ∃ x : V, R x ≠ 0 := by
    by_contra! hzero
    exact (hne (LinearMap.ext hzero)).elim
  obtain ⟨ρ, hρ⟩ := Module.Projective.exists_dual_eq_one k hx₀
  let φ : Module.Dual k V := ρ.comp R
  have hφ : φ x₀ = 1 := hρ
  have hR : R = φ.smulRight (R x₀) := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨t, ht⟩ := hr x₀ x hx₀
    have hφx : φ x = t := by
      change ρ (R x) = t
      rw [ht, map_smul, hρ, smul_eq_mul, mul_one]
    rw [LinearMap.smulRight_apply, hφx]
    exact ht
  let P : Submodule k (Module.Dual k V) := E.map (LinearMap.compRight k φ)
  have hPbot : P.dualCoannihilator = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro x hx
    rw [Submodule.mem_bot]
    by_contra hnx
    obtain ⟨B, hBE, hBx⟩ := h x hnx x₀
    have hB : φ.comp B ∈ P := ⟨B, hBE, rfl⟩
    have hzero := (Submodule.mem_dualCoannihilator x).mp hx (φ.comp B) hB
    change φ (B x) = 0 at hzero
    rw [hBx, hφ] at hzero
    exact one_ne_zero hzero
  have hP : P = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := P), hPbot,
      Submodule.dualAnnihilator_bot]
  have hrankOne (ψ : Module.Dual k V) (w : V) : ψ.smulRight w ∈ D := by
    obtain ⟨A, hAE, hAw⟩ := h (R x₀) hx₀ w
    have hψ : ψ ∈ P := by simp [hP]
    change ψ ∈ E.map (LinearMap.compRight k φ) at hψ
    obtain ⟨B, hBE, hBψ⟩ := Submodule.mem_map.mp hψ
    change φ.comp B = ψ at hBψ
    have hab : A * R * B = ψ.smulRight w := by
      refine LinearMap.ext fun x ↦ ?_
      change A (R (B x)) = ψ x • w
      rw [hR, LinearMap.smulRight_apply, map_smul, hAw]
      exact congrArg (fun s : k ↦ s • w) (LinearMap.congr_fun hBψ x)
    exact hab ▸ hD A hAE B hBE
  apply top_unique
  intro T _
  let b := Module.finBasis k V
  have hT : (∑ i, (b.coord i).smulRight (T (b i))) = T := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, Module.Basis.coord_apply,
      ← T.map_smul]
    rw [← map_sum]
    exact congrArg T (b.sum_repr x)
  rw [← hT]
  exact D.sum_mem fun i _ ↦ hrankOne (b.coord i) (T (b i))

end Submodule
