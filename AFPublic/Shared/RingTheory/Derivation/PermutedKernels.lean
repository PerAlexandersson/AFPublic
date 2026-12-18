/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.FormKernels
public import AFPublic.Shared.LinearAlgebra.LabelKernels
import Mathlib.Algebra.Group.End
import Mathlib.Logic.Equiv.Fintype
import Mathlib.LinearAlgebra.Dimension.Basic

/-! # Symmetry of kernels under semilinear permutations -/

public section

namespace Derivation

open Module Submodule Finset

variable {k K J ρ : Type} [Field k] [Field K] [Algebra k K]

local notation "D" => Derivation ℤ K K
local notation "Ω" => Module.Dual K (Derivation ℤ K K)

attribute [local instance] RingHomInvPair.of_ringEquiv

private theorem finrank_map_semilinear {g : K ≃ₐ[k] K}
    (f : D ≃ₛₗ[(g.toRingEquiv : K →+* K)] D) (P : Submodule K D) :
    finrank K P = finrank K (P.map f.toLinearMap) :=
  congrArg Cardinal.toNat (rank_eq_of_equiv_equiv g (f.submoduleMap P).toAddEquiv
    g.bijective (fun c X ↦ (f.submoduleMap P).map_smulₛₗ c X))

private theorem map_formKernel (α : J → ρ → Ω) {g : K ≃ₐ[k] K}
    (f : D ≃ₛₗ[(g.toRingEquiv : K →+* K)] D) (π : Equiv.Perm J)
    (hrel : ∀ X, f X ∈ relative k K ↔ X ∈ relative k K)
    (ha : ∀ j r X, X ∈ relative k K → α (π j) r (f X) = g (α j r X)) (S : Finset J) :
    (formKernel k α S).map f.toLinearMap = formKernel k α (S.map π.toEmbedding) := by
  ext Y
  obtain ⟨X, rfl⟩ := f.surjective Y
  rw [Submodule.mem_map]
  refine ⟨?_, fun hY ↦ ?_⟩
  · rintro ⟨Z, hZ, he⟩
    have he' : Z = X := f.injective he
    subst Z
    obtain ⟨hr, hz⟩ := (mem_formKernel k α S X).mp hZ
    refine (mem_formKernel k α _ _).mpr ⟨(hrel X).mpr hr, ?_⟩
    intro j hj r
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    change α (π i) r (f X) = 0
    rw [ha i r X hr, hz i hi r, map_zero]
  · obtain ⟨hr, hz⟩ := (mem_formKernel k α _ _).mp hY
    have hr' := (hrel X).mp hr
    refine ⟨X, (mem_formKernel k α S X).mpr ⟨hr', ?_⟩, rfl⟩
    intro i hi r
    apply g.injective
    rw [map_zero, ← ha i r X hr']
    exact hz (π i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩) r

/-- Equal numbers of labels give kernels of the same dimension. -/
theorem formKernel_symmetric (α : J → ρ → Ω)
    (h : ∀ π : Equiv.Perm J,
      ∃ (g : K ≃ₐ[k] K) (f : D ≃ₛₗ[(g.toRingEquiv : K →+* K)] D),
        (∀ X, f X ∈ relative k K ↔ X ∈ relative k K) ∧
          ∀ j r X, X ∈ relative k K → α (π j) r (f X) = g (α j r X)) :
    ∀ S U : Finset J, S.card = U.card → finrank K (formKernel k α S) =
      finrank K (formKernel k α U) := by
  intro S U hSU
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_map_finset_eq S U hSU
  obtain ⟨g, f, hrel, ha⟩ := h π
  rw [← hπ, ← map_formKernel α f π hrel ha S]
  exact finrank_map_semilinear f _

/-- The ranks of sums of one-label enlargements depend only on the number of summands. -/
theorem formKernel_labels [Fintype J] [DecidableEq J] (α : J → ρ → Ω)
    (h : ∀ π : Equiv.Perm J,
      ∃ (g : K ≃ₐ[k] K) (f : D ≃ₛₗ[(g.toRingEquiv : K →+* K)] D),
        (∀ X, f X ∈ relative k K ↔ X ∈ relative k K) ∧
          ∀ j r X, X ∈ relative k K → α (π j) r (f X) = g (α j r X)) :
    ∀ (S : Finset J) {m : ℕ} (e : Fin m ≃ ↥(Sᶜ : Finset J)),
      ∀ U V : Finset (Fin m), U.card = V.card →
        finrank K (labelSum (fun i ↦ formKernel k α (insert (e i).val S)) U) =
          finrank K (labelSum (fun i ↦ formKernel k α (insert (e i).val S)) V) := by
  intro S m e U V hUV
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq U V hUV
  let σ' : Equiv.Perm ↥(Sᶜ : Finset J) := e.symm.trans (σ.trans e)
  let π : Equiv.Perm J := Equiv.Perm.ofSubtype σ'
  have hπe (i : Fin m) : π (e i).val = (e (σ i)).val := by
    change Equiv.Perm.ofSubtype σ' (e i).val = _
    rw [Equiv.Perm.ofSubtype_apply_coe]
    change (e (σ (e.symm (e i)))).val = _
    rw [e.symm_apply_apply]
  have hfix (j : J) (hj : j ∈ S) : π j = j :=
    Equiv.Perm.ofSubtype_apply_of_not_mem σ' (fun hc ↦ (Finset.mem_compl.mp hc) hj)
  have hπS : S.map π.toEmbedding = S := by
    ext j
    refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
    · obtain ⟨i, hi, he⟩ := Finset.mem_map.mp hj
      have he' : π i = j := he
      rw [hfix i hi] at he'
      exact he' ▸ hi
    · exact Finset.mem_map.mpr ⟨j, hj, hfix j hj⟩
  obtain ⟨g, f, hrel, ha⟩ := h π
  let A (i : Fin m) := formKernel k α (insert (e i).val S)
  have hA (i : Fin m) : (A i).map f.toLinearMap = A (σ i) := by
    have he : (insert (e i).val S).map π.toEmbedding = insert (e (σ i)).val S := by
      rw [Finset.map_insert, hπS]
      exact congrArg (fun j ↦ insert j S) (hπe i)
    dsimp only [A]
    rw [map_formKernel α f π hrel ha, he]
  have hmap : (labelSum A U).map f.toLinearMap = labelSum A (U.map σ.toEmbedding) := by
    unfold labelSum
    rw [Submodule.map_iSup]
    exact (Finset.equivMap σ.toEmbedding U).iSup_congr fun i ↦ ((hA i.val).symm)
  change finrank K (labelSum A U) = finrank K (labelSum A V)
  rw [← hσ, ← hmap]
  exact finrank_map_semilinear f _

end Derivation
