/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.LinearAlgebra.LabelKernels
public import AFPublic.Shared.RingTheory.TraceCompactness
import AFPublic.StretchedLRFiniteness.Skeleton.TraceRestriction
public import AFPublic.Shared.RingTheory.Derivation.FormKernels
import AFPublic.Shared.LinearAlgebra.RankStep
import Mathlib.Tactic

/-!
# Freezing labels in the trace bound

In `albanese-theorem-1` we retain a subset of the labels after passing to
the kernel of the others. The mixed kernel condition gives independence
on the kernel of any additional label whenever another rank increase remains.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open DifferentialModule Derivation Module Submodule Finset

variable {K k ρ J : Type} [Field K] [Field k] [Algebra k K] [Fintype ρ] [Fintype J]
  [DecidableEq J] {n : ℕ}

local notation "D" => Derivation ℤ K K
local notation "Ω" => Module.Dual K (Derivation ℤ K K)

private theorem sum_unfrozen {E : Type} [AddCommMonoid E] (S : Finset J)
    (e : Fin n ≃ ↥(Sᶜ : Finset J)) (g : J → E) (hg : ∀ j ∈ S, g j = 0) :
    ∑ i, g (e i).val = ∑ j, g j := by
  refine Fintype.sum_of_injective (fun i ↦ (e i).val) (Subtype.val_injective.comp e.injective)
    _ _ ?_ (fun _ ↦ rfl)
  intro j hj
  apply hg
  by_contra hn
  let x : ↥(Sᶜ : Finset J) := ⟨j, mem_compl.mpr hn⟩
  exact hj ⟨e.symm x, congrArg Subtype.val (e.apply_symm_apply x)⟩

private theorem kernel_ground_independent
    (α : J → ρ → Ω) (S : Finset J) (e : Fin n ≃ ↥(Sᶜ : Finset J))
    (i : Fin n) (hproper : ¬formKernel k α (insert (e i).val S) ≤ formKernel k α univ)
    (hdetect : ∀ c : ρ → k, c ≠ 0 → ∀ X ∈ relative k K,
      (∀ j, ∑ r, algebraMap k K (c r) * α j r X = 0) → ∀ j r, α j r X = 0)
    (c : ρ → k) (hc : ∀ j, ∀ X ∈ formKernel k α (insert (e i).val S),
      ∑ r, algebraMap k K (c r) * α (e j).val r X = 0) : c = 0 := by
  by_contra hne
  apply hproper
  intro X hx
  obtain ⟨hx', hh⟩ := (mem_formKernel (k := k) (α := α) (S := insert (e i).val S) X).mp hx
  refine (mem_formKernel (k := k) (α := α) (S := univ) X).mpr
    ⟨hx', fun j _ ↦ hdetect c hne X hx' ?_ j⟩
  intro l
  by_cases hl : l ∈ S
  · simp [hh l (mem_insert_of_mem hl)]
  let x : ↥(Sᶜ : Finset J) := ⟨l, mem_compl.mpr hl⟩
  simpa only [e.apply_symm_apply, x] using hc (e.symm x) X hx

/-- Select the rank increments and freeze the preceding labels.
The ordered rank is positive and at least twice the single-label rank. -/
theorem card_le_of_ordered_rank_bound [CharZero k] [Fact (algebraicClosure k K = ⊥)]
    [FiniteDimensional K (relative k K)]
    (α : J → ρ → Ω) (ha : ∀ j r, IsClosedFormOn (relative k K) (α j r))
    (v t : ℕ) (hnv : Fintype.card J ≤ v)
    (ht : ∀ j, finrank K (formKernel k α {j}) + t = finrank K (formKernel k α ∅))
    (hd : finrank K (formKernel k α univ) + 2 * t ≤ finrank K (formKernel k α ∅))
    (hp : finrank K (formKernel k α univ) < finrank K (formKernel k α ∅))
    (hv : finrank K (formKernel k α ∅) ≤ finrank K (formKernel k α univ) + v)
    (hsym : ∀ S U : Finset J, S.card = U.card →
      finrank K (formKernel k α S) = finrank K (formKernel k α U))
    (hlabels : ∀ (S : Finset J) {m : ℕ} (e : Fin m ≃ ↥(Sᶜ : Finset J)),
      ∀ U V : Finset (Fin m), U.card = V.card →
        finrank K (labelSum (fun i ↦ formKernel k α (insert (e i).val S)) U) =
          finrank K (labelSum (fun i ↦ formKernel k α (insert (e i).val S)) V))
    (hreg : ∀ (L : IntermediateField k K) (S : Finset J) (i : J),
      NoExactForms L (α i) (fun p : ↥S × ρ ↦ α p.1.val p.2))
    (hdetect : ∀ c : ρ → k, c ≠ 0 → ∀ X ∈ relative k K,
      (∀ j, ∑ r, algebraMap k K (c r) * α j r X = 0) → ∀ j r, α j r X = 0)
    (hsum : ∀ X ∈ relative k K, ∀ r, ∑ j, α j r X = 0)
    (hwedge : ∀ q : ℕ, ∀ (β : (ρ → K) [⋀^Fin q]→ₗ[K] K) (X : Fin (q + 1) → D),
      (∀ i, X i ∈ relative k K) → ∑ j, ∑ l : Fin (q + 1),
        ((-1 : K) ^ l.val * β (fun p r ↦ α j r (X (l.succAbove p)))) •
          (fun r ↦ α j r (X l)) = 0)
    {R : ℕ} (hR : IsTraceBound.{0, 0} v R) : Fintype.card ρ ≤ R := by
  let P := formKernel k α
  have hP (S) : FiniteDimensional K (P S) := finiteDimensional_of_le (formKernel_le k α S)
  have hm : Antitone (fun S ↦ finrank K (P S)) :=
    fun _ _ h ↦ Submodule.finrank_mono (formKernel_antitone k α h)
  obtain ⟨S, s, a, hn, hs, h₁, h₂⟩ := exists_rank_step _ hm hsym t ht hd hp
  let m := Sᶜ.card
  let _ : NeZero m := ⟨by unfold m; lia⟩
  let e : Fin m ≃ ↥(Sᶜ : Finset J) := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let A (i : Fin m) := P (insert (e i).val S)
  have he (i) : (e i).val ∉ S := mem_compl.mp (e i).property
  have hp' (i j) (hij : i ≠ j) :
      finrank K (A i ⊓ A j : Submodule K D) + s + a = finrank K (P S) := by
    unfold A P
    rw [formKernel_inf]
    exact h₂ _ (he i) _ (he j) (fun h ↦ hij (e.injective (Subtype.ext h)))
  let i₀ : Fin m := ⟨0, by unfold m; lia⟩
  let j₀ : Fin m := ⟨1, by unfold m; lia⟩
  have hproper : ¬A i₀ ≤ P univ := by
    intro h
    have hh := hp' i₀ j₀ (by simp [i₀, j₀])
    have hle : A i₀ ≤ A i₀ ⊓ A j₀ :=
      le_inf le_rfl (h.trans (formKernel_antitone k α (subset_univ _)))
    rw [le_antisymm inf_le_left hle] at hh
    have h' : finrank K (A i₀) + s = finrank K (P S) := h₁ _ (he i₀)
    lia
  let U := insert (e i₀).val S
  let L : IntermediateField k K := firstIntegrals (A i₀)
    (fun X hx ↦ (mem_relative X).mp (formKernel_le k α U hx))
  have hcut (X) (hx : X ∈ vertical L) :
      X ∈ A i₀ ↔ ∀ p : ↥U × ρ, α p.1.val p.2 X = 0 := by
    change X ∈ formKernel k α U ↔ _
    rw [mem_formKernel, and_iff_right (vertical_le_relative L hx)]
    exact ⟨fun h p ↦ h _ p.1.property p.2, fun h j hj r ↦ h (⟨j, hj⟩, r)⟩
  refine card_le_of_symmetric_kernels_bound (P S) (formKernel_involutive k α ha S)
    (formKernel_le k α S) (fun i ↦ α (e i).val) (fun i ↦ ha _) A
    (fun i ↦ mem_formKernel_insert k α S (e i).val)
    s a v hs hn ((card_le_univ _).trans hnv) ?_ (fun i ↦ h₁ _ (he i)) hp'
    (hlabels S e) i₀ L (fun _ ↦ Iff.rfl) (fun p : ↥U × ρ ↦ α p.1.val p.2)
    (fun p ↦ ha _ _) hcut (fun i ↦ hreg L U _) (kernel_ground_independent α S e i₀
      hproper hdetect) ?_ ?_ hR
  · change finrank K (P S) ≤ finrank K (⨅ i, A i : Submodule K D) + v
    unfold A P
    rw [formKernel_iInf k α S e]
    exact (hm (empty_subset S)).trans hv
  · intro X hx r
    obtain ⟨hx', hh⟩ := (mem_formKernel (k := k) (α := α) (S := S) X).mp hx
    exact (sum_unfrozen S e (fun j ↦ α j r X) fun j hj ↦ hh j hj r).trans (hsum X hx' r)
  · intro q _ β X hx
    let g (j : J) := ∑ l : Fin (q + 1),
      ((-1 : K) ^ l.val * β (fun p r ↦ α j r (X (l.succAbove p)))) •
        (fun r ↦ α j r (X l))
    have hg (j) (hj : j ∈ S) : g j = 0 := by
      have hh (l) : (fun r ↦ α j r (X l)) = 0 :=
        funext ((mem_formKernel (k := k) (α := α) (S := S) _).mp (hx l) |>.2 j hj)
      simp only [g, hh, smul_zero, sum_const_zero]
    exact (sum_unfrozen S e g hg).trans
      (hwedge q β X fun i ↦ formKernel_le k α S (hx i))

end StretchedLRFiniteness.Skeleton
