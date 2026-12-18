/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Field.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Dual functionals for classes modulo regular and diagonal terms -/

public section

namespace CechCube

/-- Linear independence modulo diagonal and regular terms yields dual functionals
which annihilate both kinds of terms. -/
theorem exists_chart_dual {n : ℕ} {I F k : Type*} [Fintype I] [Field k] [Field F]
    [Algebra k F] (A : I → Subalgebra k F) (h : I → Fin n → F)
    (hi : ∀ c : Fin n → k, (∃ t : F, ∀ a, (∑ j, c j • h a j) - t ∈ A a) → c = 0) :
    ∃ ℓ : Fin n → I → F →ₗ[k] k, (∀ i, ∑ a, ℓ i a = 0) ∧
      (∀ i a r, r ∈ A a → ℓ i a r = 0) ∧
      ∀ i j, (∑ a, ℓ i a (h a j)) = if i = j then 1 else 0 := by
  classical
  let S : Submodule k (I → F) :=
    { carrier := {u | ∃ t : F, ∀ a, u a - t ∈ A a}
      zero_mem' := ⟨0, fun a ↦ by
        simpa only [Pi.zero_apply, sub_zero] using (A a).zero_mem⟩
      add_mem' := by
        rintro u v ⟨s, hs⟩ ⟨t, ht⟩
        refine ⟨s + t, fun a ↦ ?_⟩
        change u a + v a - (s + t) ∈ A a
        rw [add_sub_add_comm]
        exact (A a).add_mem (hs a) (ht a)
      smul_mem' := by
        rintro c u ⟨t, ht⟩
        refine ⟨c • t, fun a ↦ ?_⟩
        change c • u a - c • t ∈ A a
        rw [← smul_sub]
        exact (A a).smul_mem (ht a) c }
  let H : (Fin n → k) →ₗ[k] (I → F) :=
    ∑ j : Fin n, (LinearMap.proj j).smulRight (fun a ↦ h a j)
  have hH (c : Fin n → k) (a : I) : H c a = ∑ j, c j • h a j := by
    simp only [H, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply, Pi.smul_apply]
  let f := S.mkQ.comp H
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    apply hi c
    obtain ⟨t, ht⟩ : H c ∈ S := (Submodule.ker_mkQ S) ▸ LinearMap.mem_ker.mpr hc
    exact ⟨t, fun a ↦ by rw [← hH]; exact ht a⟩
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f hf
  let L := g.comp S.mkQ
  let ℓ (i : Fin n) (a : I) : F →ₗ[k] k :=
    (LinearMap.proj i).comp (L.comp (LinearMap.single k (fun _ : I ↦ F) a))
  have hL (u : I → F) (hu : u ∈ S) : L u = 0 := by
    simp [L, (Submodule.Quotient.mk_eq_zero S).mpr hu]
  have hℓ (i : Fin n) (u : I → F) : (∑ a, ℓ i a (u a)) = L u i := by
    calc
      (∑ a, ℓ i a (u a)) = L (∑ a, Pi.single a (u a)) i := by
        simp only [ℓ, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply,
          map_sum, Finset.sum_apply]
      _ = L u i := by rw [LinearMap.sum_single_apply]
  refine ⟨ℓ, ?_, ?_, ?_⟩
  · intro i
    ext r
    rw [LinearMap.sum_apply, LinearMap.zero_apply, hℓ i (fun _ ↦ r)]
    have hr : (fun _ : I ↦ r) ∈ S := ⟨r, fun a ↦ by rw [sub_self]; exact (A a).zero_mem⟩
    exact congrFun (hL _ hr) i
  · intro i a r hr
    change L (Pi.single a r) i = 0
    have hreg : (Pi.single a r : I → F) ∈ S := by
      refine ⟨0, fun a' ↦ ?_⟩
      rw [sub_zero, Pi.single_apply]
      split_ifs with ha
      exacts [ha ▸ hr, (A a').zero_mem]
    exact congrFun (hL _ hreg) i
  · intro i j
    have hj : H (Pi.single j (1 : k)) = fun a ↦ h a j := by
      funext a
      simp [hH, Pi.single_apply]
    have hgj := LinearMap.congr_fun hg (Pi.single j (1 : k))
    change L (H (Pi.single j (1 : k))) = Pi.single j (1 : k) at hgj
    rw [hj] at hgj
    rw [hℓ i (fun a ↦ h a j), hgj, Pi.single_apply]

end CechCube
