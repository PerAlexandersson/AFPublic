/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Choose
import AFPublic.Shared.RingTheory.Derivation.PrescribedValues

/-! # Independent blocks of derivation values -/

public section

namespace Derivation

/-- Among more independent blocks than linear constraints, one block can take
arbitrary values under derivations satisfying all the constraints. -/
theorem independent_blocks {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
    {d : ℕ} {ι : Fin (d + 1) → Type} [∀ a, Finite (ι a)] (x : ∀ a, ι a → K)
    (hx : AlgebraicIndependent k (Sigma.uncurry x))
    (β : Derivation k K K →ₗ[K] (Fin d → K)) :
    ∃ a, ∀ u : ι a → K, ∃ D : Derivation k K K, β D = 0 ∧ ∀ i, D (x a i) = u i := by
  classical
  by_contra hn
  have hb (a : Fin (d + 1)) : ∃ u : ι a → K,
      ¬ ∃ D : Derivation k K K, β D = 0 ∧ ∀ i, D (x a i) = u i :=
    not_forall.mp fun ha ↦ hn ⟨a, ha⟩
  choose u hu using hb
  choose D hD using fun a : Fin (d + 1) ↦
    hx.exists_derivation (Function.extend (Sigma.mk a : ι a → Sigma ι) (u a) 0)
  let ev (z : K) : Derivation k K K →ₗ[K] K :=
    { toFun := fun D ↦ D z
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hd (a : Fin (d + 1)) (i : ι a) : D a (x a i) = u a i :=
    (hD a ⟨a, i⟩).trans (sigma_mk_injective.extend_apply _ _ _)
  have hzero (a b : Fin (d + 1)) (i : ι b) (hab : a ≠ b) : D a (x b i) = 0 := by
    refine (hD a ⟨b, i⟩).trans ?_
    apply Function.extend_apply'
    exact fun ⟨j, h⟩ ↦ hab (congrArg Sigma.fst h)
  have hnot : ¬ LinearIndependent K (fun a ↦ β (D a)) := by
    intro hi
    have hle := hi.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at hle
    exact Nat.not_succ_le_self _ hle
  obtain ⟨c, hc, a, hca⟩ := Fintype.not_linearIndependent_iff.mp hnot
  let Z := (c a)⁻¹ • ∑ b, c b • D b
  have hZ : β Z = 0 := by simp only [Z, LinearMap.map_smul, _root_.map_sum, hc, smul_zero]
  refine hu a ⟨Z, hZ, fun i ↦ ?_⟩
  change ev (x a i) ((c a)⁻¹ • ∑ b, c b • D b) = _
  simp only [LinearMap.map_smul, _root_.map_sum]
  change (c a)⁻¹ * (∑ b, c b * D b (x a i)) = _
  rw [Finset.sum_eq_single a]
  · rw [hd, ← mul_assoc, inv_mul_cancel₀ hca, one_mul]
  · intro b _ hb
    rw [hzero b a i hb, mul_zero]
  · exact fun ha ↦ (ha (Finset.mem_univ a)).elim

end Derivation
