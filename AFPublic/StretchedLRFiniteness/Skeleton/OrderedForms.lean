/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.LinearAlgebra.LabelKernels
public import AFPublic.Shared.RingTheory.TraceCompactness
public import AFPublic.Shared.RingTheory.Derivation.FormKernels
import AFPublic.StretchedLRFiniteness.Skeleton.FrozenTrace
public import AFPublic.Shared.RingTheory.Derivation.DoubleMixed
import Mathlib.Tactic

/-!
# Bounding the smaller family of forms in a symmetric residual cover

For `albanese-theorem-1` we compare the common kernels of the two projections
by mixed traces. Independence of the two projections at a single label then
gives the lower bound on the ordered rank needed for the smaller side.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open DifferentialModule Derivation Module Submodule Finset

variable {K k ρ σ J : Type} [Field K] [Field k] [Algebra k K] [Fintype ρ] [Fintype σ]
  [Fintype J] [DecidableEq J]

local notation "D" => Derivation ℤ K K
local notation "Ω" => Module.Dual K (Derivation ℤ K K)

/-- Single-label rank, permutation symmetry, relative exactness and exterior trace. -/
structure OrderedForms (k : Type) [Field k] [Algebra k K] (α : J → ρ → Ω) (t : ℕ) : Prop where
  single : ∀ j, finrank K (formKernel k α {j}) + t = finrank K (relative k K)
  symmetric : ∀ S U : Finset J, S.card = U.card →
    finrank K (formKernel k α S) = finrank K (formKernel k α U)
  labels : ∀ (S : Finset J) {m : ℕ} (e : Fin m ≃ ↥(Sᶜ : Finset J)),
    ∀ U V : Finset (Fin m), U.card = V.card →
      finrank K (labelSum (fun i ↦ formKernel k α (insert (e i).val S)) U) =
        finrank K (labelSum (fun i ↦ formKernel k α (insert (e i).val S)) V)
  regular : ∀ (L : IntermediateField k K) (S : Finset J) (i : J),
    NoExactForms L (α i) (fun p : ↥S × ρ ↦ α p.1.val p.2)
  wedge : ∀ q : ℕ, ∀ (γ : (ρ → K) [⋀^Fin q]→ₗ[K] K) (X : Fin (q + 1) → D),
    (∀ i, X i ∈ relative k K) → ∑ j, ∑ l : Fin (q + 1),
      ((-1 : K) ^ l.val * γ (fun p r ↦ α j r (X (l.succAbove p)))) •
        (fun r ↦ α j r (X l)) = 0

variable [CharZero k] [Fact (algebraicClosure k K = ⊥)] [FiniteDimensional K (relative k K)]
  {α : J → ρ → Module.Dual K (Derivation ℤ K K)}
  {β : J → σ → Module.Dual K (Derivation ℤ K K)} {t u : ℕ}

omit [DecidableEq J] in
/-- A single form evaluated at all partners detects the common kernel.
Its evaluations sum to zero, so the joint rank is strictly less than the
number of partners. See the trace estimate in Section 9.2. -/
theorem ordered_rank_lt_partner_count [Nonempty σ] (hα : MixedForms k α β)
    (hβ : MixedForms k β α) (r : ρ) (j : J) :
    finrank K (relative k K) < finrank K (formKernel k α univ) + Fintype.card J := by
  classical
  let V := relative k K
  let f : V →ₗ[K] (J → K) := LinearMap.pi fun i ↦ (α i r).comp V.subtype
  have hker : (LinearMap.ker f).map V.subtype ≤ formKernel k α univ := by
    rintro _ ⟨X, hX, rfl⟩
    refine (mem_formKernel k α _ _).mpr ⟨X.property, fun i _ ↦
      hα.detect hβ (Pi.single r 1) (by simp) _ X.property (fun l ↦ ?_) i⟩
    have hz : α l r X.val = 0 := congrFun (LinearMap.mem_ker.mp hX) l
    simp [Pi.single_apply, hz]
  have hr : LinearMap.range f < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun he ↦ ?_
    obtain ⟨X, hX⟩ := LinearMap.range_eq_top.mp he (Pi.single j 1)
    have hz : ∑ i, f X i = 0 := hα.trace X X.property r
    simp [hX, Pi.single_apply] at hz
  have h₁ := Submodule.finrank_lt_finrank_of_lt hr
  rw [finrank_top, finrank_fintype_fun_eq_card] at h₁
  let _ : FiniteDimensional K (formKernel k α univ) :=
    finiteDimensional_of_le (formKernel_le k α _)
  have h₂ := Submodule.finrank_mono hker
  rw [finrank_map_subtype_eq] at h₂
  rw [← f.finrank_range_add_finrank_ker, add_comm]
  exact Nat.add_lt_add_of_le_of_lt h₂ h₁

private theorem OrderedForms.card_le [Nonempty ρ] [Nonempty σ]
    (h : OrderedForms k α t)
    (hα : MixedForms k α β) (hβ : MixedForms k β α)
    (j : J) (hpair : finrank K (formKernel k α {j} ⊓ formKernel k β {j} : Submodule K D)
      + t + u = finrank K (relative k K))
    (htu : t ≤ u) {v : ℕ} (hn : Fintype.card J ≤ v)
    {R : ℕ} (hR : IsTraceBound.{0, 0} v R) : Fintype.card ρ ≤ R := by
  have he : formKernel k α ∅ = relative k K := by
    ext X
    simp [mem_formKernel]
  have hle : formKernel k α univ ≤ formKernel k α {j} ⊓ formKernel k β {j} := by
    refine le_inf (formKernel_antitone k α (subset_univ _)) ?_
    intro X hx
    obtain ⟨hr, hz⟩ := (mem_formKernel k α _ _).mp hx
    exact (mem_formKernel k β _ _).mpr ⟨hr, fun i _ ↦
      hα.vanishes X hr (fun l ↦ hz l (mem_univ l)) i⟩
  have hd : finrank K (formKernel k α univ) + 2 * t ≤ finrank K (relative k K) := by
    let _ : FiniteDimensional K (formKernel k α {j} ⊓ formKernel k β {j} : Submodule K D) :=
      finiteDimensional_of_le (inf_le_left.trans (formKernel_le k α {j}))
    have := Submodule.finrank_mono hle
    lia
  have hp : finrank K (formKernel k α univ) < finrank K (relative k K) := by
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_not_ge (formKernel_le k α _) ?_
    intro hle'
    obtain ⟨X, hx, i, hi⟩ := hα.independent (fun _ ↦ 1) (by
      intro hh
      exact one_ne_zero (congrFun hh (Classical.arbitrary ρ)))
    have hz := ((mem_formKernel k α _ X).mp (hle' hx)).2 i (mem_univ i)
    apply hi
    simp [groundFormCombination, LinearMap.sum_apply, hz]
  apply card_le_of_ordered_rank_bound α hα.closed v t hn _ _ _ _ h.symmetric h.labels h.regular
    (hα.detect hβ) hα.trace h.wedge hR
  · rw [he]
    exact h.single
  · rwa [he]
  · rwa [he]
  · rw [he]
    exact (ordered_rank_lt_partner_count hα hβ (Classical.arbitrary ρ) j).le.trans
      (Nat.add_le_add_left hn _)

/-- The partner count alone bounds the smaller family. Independence at one
label supplies the lower rank bound, and the trace gives the upper bound. -/
theorem min_card_le_of_partner_bound
    (h : OrderedForms k α t) (h' : OrderedForms k β u)
    (hα : MixedForms k α β) (hβ : MixedForms k β α)
    (j : J) (hpair : finrank K (formKernel k α {j} ⊓ formKernel k β {j} : Submodule K D)
      + t + u = finrank K (relative k K))
    {v : ℕ} (hn : Fintype.card J ≤ v) {R : ℕ} (hR : IsTraceBound.{0, 0} v R) :
    min (Fintype.card ρ) (Fintype.card σ) ≤ R := by
  cases isEmpty_or_nonempty ρ with
  | inl hρ => simp
  | inr hρ =>
    cases isEmpty_or_nonempty σ with
    | inl hσ => simp
    | inr hσ =>
      rcases le_total t u with hle | hle
      · exact min_le_of_left_le (h.card_le hα hβ j hpair hle hn hR)
      · rw [inf_comm, add_right_comm] at hpair
        exact min_le_of_right_le (h'.card_le hβ hα j hpair hle hn hR)

end StretchedLRFiniteness.Skeleton
