/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.ClosedDescent
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AFPublic.Shared.LinearAlgebra.SymmetricMixedTrace
import AFPublic.Shared.RingTheory.Derivation.ConstantRelation
import AFPublic.Shared.RingTheory.Derivation.KernelFrame
public import AFPublic.Shared.RingTheory.Derivation.NormalizerConstants
import Mathlib.Tactic

/-!
# Comparing kernels by a mixed trace of closed forms

For `quotients-lemma-1` we differentiate the relations on a common
kernel and descend a separating row to the ground field.
-/

public section

namespace Derivation

variable {K k ι σ : Type} [Field K] [Field k] [Algebra k K]

local notation "D" => Derivation ℤ K K
local notation "Ω" => Module.Dual K (Derivation ℤ K K)

/-- Derivations annihilating the given field of constants. -/
@[expose] def vertical (L : IntermediateField k K) : Submodule K D where
  carrier := {X | ∀ c ∈ L, X c = 0}
  add_mem' hx hy a ha := by rw [_root_.add_apply, hx a ha, hy a ha, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' r X hx a ha := by rw [_root_.smul_apply, hx a ha, smul_zero]

/-- Tangent space over the ground field, with no variations of its parameters. -/
@[expose] def relative (k K : Type) [Field k] [Field K] [Algebra k K] :
    Submodule K (Derivation ℤ K K) :=
  vertical (⊥ : IntermediateField k K)

theorem mem_relative (X : D) : X ∈ relative k K ↔ ∀ a : k, X (algebraMap k K a) = 0 := by
  refine ⟨fun h a ↦ h _ (IntermediateField.mem_bot.mpr ⟨a, rfl⟩), fun h a ha ↦ ?_⟩
  obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp ha
  exact h c

theorem vertical_le_relative (L : IntermediateField k K) : vertical L ≤ relative k K :=
  fun _ hx _ ha ↦ hx _ (bot_le (a := L) ha)

theorem vertical_bracket (L : IntermediateField k K) (X : D) (hx : X ∈ vertical L)
    (Y : D) (hy : Y ∈ vertical L) : ⁅X, Y⁆ ∈ vertical L := by
  intro c hc
  rw [commutator_apply, hx c hc, hy c hc, map_zero, map_zero, sub_zero]

/-- First integrals of a distribution over the ground field. -/
@[expose] def firstIntegrals (W : Submodule K D)
    (hw : ∀ X ∈ W, ∀ c, X (algebraMap k K c) = 0) : IntermediateField k K where
  carrier := {c | ∀ X ∈ W, X c = 0}
  algebraMap_mem' c X hX := hw X hX c
  add_mem' ha hb X hx := by simp [ha X hx, hb X hx]
  mul_mem' ha hb X hx := by simp [leibniz, ha X hx, hb X hx]
  inv_mem' a ha X hx := by simp [leibniz_inv, ha X hx]

/-- The only exact combinations over the relative constants are zero. -/
def NoExactForms (L : IntermediateField k K) (α : ι → Ω) (θ : σ → Ω) : Prop :=
  ∀ (β : Ω) (f : K), β ∈ Submodule.span L (Set.range α ∪ Set.range θ) →
    (∀ X ∈ vertical L, β X = X f) → ∀ X ∈ vertical L, X f = 0

variable [Fintype ι]

theorem vanishes_of_permuted_trace [CharZero K] [Nonempty ι] (l x : ι → K)
    (hl : ∃ i j, l i ≠ l j) (hx : ∑ i, x i = 0)
    (h : ∀ π : Equiv.Perm ι, ∑ i, l i * x (π i) = 0) : x = 0 :=
  Fintype.eq_zero_of_permuted_sum l x hl hx h

private theorem mem_of_constant_sum (L : IntermediateField k K) (S : Set Ω)
    (α : ι → Ω) (ha : ∀ i, α i ∈ S) (c : ι → K) (hc : ∀ i, c i ∈ L) :
    (∑ i, c i • α i) ∈ Submodule.span L S :=
  Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ (⟨c i, hc i⟩ : L) (Submodule.subset_span (ha i))

private theorem apply_mem_of_normalizer (W : Submodule K D) (L : IntermediateField k K)
    (hL : ∀ a, a ∈ L ↔ ∀ X ∈ W, X a = 0) (Y : D)
    (hy : ∀ X ∈ vertical L, ⁅Y, X⁆ ∈ vertical L) (a : K) (ha : a ∈ L) : Y a ∈ L := by
  refine (hL _).mpr fun X hx ↦ ?_
  have hh := hy X (fun b h ↦ (hL b).mp h X hx) _ ha
  simpa only [commutator_apply, (hL _).mp ha X hx, map_zero, zero_sub, neg_eq_zero] using hh

omit [Fintype ι] in
/-- A nonzero family of closed forms supplies a nonzero row of
evaluations constant along its common kernel. -/
theorem exists_constant_evaluation [Finite ι] (T W : Submodule K D)
    (hwT : W ≤ relative k K)
    (hrel : T ≤ relative k K)
    (hT : ∀ X ∈ W, ∀ Y ∈ T, ⁅X, Y⁆ ∈ T)
    (θ : ι → Ω) (ht : ∀ i, IsClosedFormOn (relative k K) (θ i))
    (hw : ∀ X ∈ W, ∀ i, θ i X = 0)
    (hne : ∃ X ∈ T, ∃ i, θ i X ≠ 0) :
    ∃ c : ι → K, (∃ X ∈ T, ∀ i, c i = θ i X) ∧ c ≠ 0 ∧ ∀ X ∈ W, ∀ i, X (c i) = 0 := by
  let P (c : ι → K) := ∃ X ∈ T, ∀ i, c i = θ i X
  apply exists_constant_relation (W : Set D) P
  · rintro c ⟨X, hX, he⟩ i
    exact ⟨_, T.smul_mem (c i)⁻¹ hX, fun j ↦ by rw [Pi.smul_apply, _root_.map_smul, he j]⟩
  · rintro Y hY c ⟨X, hX, he⟩
    refine ⟨_, hT Y hY X hX, fun i ↦ ?_⟩
    change Y (c i) = _
    rw [he i, ← ht i Y (hwT hY) X (hrel hX), hw Y hY i, map_zero, sub_zero]
  · obtain ⟨X, hX, i, hi⟩ := hne
    exact ⟨fun j ↦ θ j X, ⟨X, hX, fun _ ↦ rfl⟩, fun h ↦ hi (congrFun h i)⟩

/-- Relations with coefficients in the first integrals are preserved
by every ground-linear derivation normalizing the relative tangent space. -/
theorem derivative_of_relation [Finite σ] (W : Submodule K D)
    (L : IntermediateField k K) (hL : ∀ a, a ∈ L ↔ ∀ X ∈ W, X a = 0)
    (α : ι → Ω) (θ : σ → Ω) (ha : ∀ i, IsClosedFormOn (relative k K) (α i))
    (ht : ∀ i, IsClosedFormOn (relative k K) (θ i))
    (hw : ∀ X ∈ vertical L, X ∈ W ↔ ∀ i, θ i X = 0)
    (hreg : NoExactForms L α θ)
    (Y : D) (hYr : Y ∈ relative k K) (hy : ∀ X ∈ vertical L, ⁅Y, X⁆ ∈ vertical L)
    (c : ι → K) (hc : ∀ i, c i ∈ L) (he : ∀ X ∈ W, ∑ i, c i * α i X = 0) :
    (∀ i, Y (c i) ∈ L) ∧ ∀ X ∈ W, ∑ i, Y (c i) * α i X = 0 := by
  classical
  have hle : W ≤ vertical L := fun X hX a ha ↦ (hL a).mp ha X hX
  have hconst (a : K) (h : ∀ X ∈ W, X a = 0) (X) (hx : X ∈ vertical L) : X a = 0 :=
    hx a ((hL a).mpr h)
  refine ⟨fun i ↦ apply_mem_of_normalizer W L hL Y hy _ (hc i), ?_⟩
  obtain ⟨s, hs, hi, hsp⟩ := exists_kernel_frame W _ θ hw
  apply derivative_relation_on_kernel W _ hle _ (vertical_le_relative L) (vertical_bracket L)
    hconst α (fun i : s ↦ θ i)
    ha (fun _ ↦ ht _) (fun i X hx ↦ (hw X (hle hx)).mp hx i) hi hsp _ Y hYr hy c
    (fun X hx i ↦ (hL _).mp (hc i) X hx) he
  intro u d f hu hd hf
  let S := Set.range α ∪ Set.range θ
  have hu' := mem_of_constant_sum L S α (fun i ↦ Or.inl ⟨i, rfl⟩) u
    (fun i ↦ (hL _).mpr (fun X hx ↦ hu X (hle hx) i))
  have hd' := mem_of_constant_sum L S (fun i : s ↦ θ i) (fun i ↦ Or.inr ⟨i, rfl⟩) d
    (fun i ↦ (hL _).mpr (fun X hx ↦ hd X (hle hx) i))
  refine hreg _ f (Submodule.sub_mem _ hu' hd') fun X hx ↦ ?_
  simpa only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    using hf X hx

/-- A mixed trace gives a nonzero relation of sum zero on the kernel.
Its coefficients are invariant under every derivation of the base
that lifts to the normalizer of the relative tangent space. -/
theorem exists_normalizer_relation (T W : Submodule K D)
    (L : IntermediateField k K) (hL : ∀ a, a ∈ L ↔ ∀ X ∈ W, X a = 0)
    (hrel : T ≤ relative k K)
    (hT : ∀ X ∈ W, ∀ Y ∈ T, ⁅X, Y⁆ ∈ T)
    (α θ : ι → Ω) (ha : ∀ i, IsClosedFormOn (relative k K) (α i))
    (ht : ∀ i, IsClosedFormOn (relative k K) (θ i))
    (hw : ∀ X ∈ vertical L, X ∈ W ↔ ∀ i, θ i X = 0) (hreg : NoExactForms L α θ)
    (hne : ∃ X ∈ T, ∃ i, θ i X ≠ 0) (hs : ∀ X ∈ T, ∑ i, θ i X = 0)
    (hm : ∀ X ∈ T, ∀ Y ∈ W, ∑ i, θ i X * α i Y = 0) :
    ∃ c : ι → K, (∀ i, c i ∈ L) ∧ (∑ i, c i) = 0 ∧
      (∀ X ∈ W, ∑ i, c i * α i X = 0) ∧ c ≠ 0 ∧
      ∀ Y ∈ relative k K, (∀ X ∈ vertical L, ⁅Y, X⁆ ∈ vertical L) → ∀ i, Y (c i) = 0 := by
  let U := {Y : D | Y ∈ relative k K ∧ ∀ X ∈ vertical L, ⁅Y, X⁆ ∈ vertical L}
  let P (c : ι → K) := (∀ i, c i ∈ L) ∧ (∑ i, c i) = 0 ∧
    ∀ X ∈ W, ∑ i, c i * α i X = 0
  have hp (c) (hc : P c) (i : ι) : P ((c i)⁻¹ • c) := by
    refine ⟨fun j ↦ L.mul_mem (L.inv_mem (hc.1 i)) (hc.1 j), ?_, fun X hx ↦ ?_⟩
    · simp only [Pi.smul_apply, ← Finset.smul_sum, hc.2.1, smul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hc.2.2 X hx, mul_zero]
  have hd (Y) (hY : Y ∈ U) (c) (hc : P c) : P (fun i ↦ Y (c i)) := by
    obtain ⟨h₁, h₂⟩ := derivative_of_relation W L hL α θ ha ht hw hreg Y hY.1 hY.2 c hc.1 hc.2.2
    exact ⟨h₁, by rw [← map_sum, hc.2.1, map_zero], h₂⟩
  have hz (X) (hx : X ∈ W) : ∀ i, θ i X = 0 :=
    (hw X (fun a h ↦ (hL a).mp h X hx)).mp hx
  have hwT : W ≤ relative k K :=
    fun X hx ↦ vertical_le_relative L (show X ∈ vertical L from fun a h ↦ (hL a).mp h X hx)
  obtain ⟨c, ⟨X, hX, he⟩, hn, hc⟩ := exists_constant_evaluation T W hwT hrel hT θ ht hz hne
  have hpc : P c :=
    ⟨fun i ↦ (hL _).mpr (fun Y hY ↦ hc Y hY i), by simp only [he, hs X hX],
      fun Y hY ↦ by simp only [he, hm X hX Y hY]⟩
  obtain ⟨d, ⟨hl, hsum, hzero⟩, hd', hd''⟩ := exists_constant_relation U P hp hd ⟨c, hpc, hn⟩
  exact ⟨d, hl, hsum, hzero, hd', fun Y hY hy ↦ hd'' Y ⟨hY, hy⟩⟩

/-- The common kernel of one nonzero family of closed forms lies
in the kernel of the other, under the two trace identities and
permutation invariance of relations over the ground field. -/
theorem vanishes_on_mixed_kernel [CharZero k] [Fact (algebraicClosure k K = ⊥)]
    (T W : Submodule K D) (L : IntermediateField k K)
    (hL : ∀ a, a ∈ L ↔ ∀ X ∈ W, X a = 0)
    (hrel : T ≤ relative k K)
    (hT : ∀ X ∈ W, ∀ Y ∈ T, ⁅X, Y⁆ ∈ T)
    (α θ : ι → Ω) (ha : ∀ i, IsClosedFormOn (relative k K) (α i))
    (ht : ∀ i, IsClosedFormOn (relative k K) (θ i))
    (hw : ∀ X ∈ vertical L, X ∈ W ↔ ∀ i, θ i X = 0) (hreg : NoExactForms L α θ)
    (hne : ∃ X ∈ T, ∃ i, θ i X ≠ 0) (hs : ∀ X ∈ T, ∑ i, θ i X = 0)
    (hs' : ∀ X ∈ W, ∑ i, α i X = 0)
    (hm : ∀ X ∈ T, ∀ Y ∈ W, ∑ i, θ i X * α i Y = 0)
    (hsym : ∀ c : ι → k, (∀ X ∈ W, ∑ i, algebraMap k K (c i) * α i X = 0) →
      ∀ π : Equiv.Perm ι, ∀ X ∈ W, ∑ i, algebraMap k K (c i) * α (π i) X = 0) :
    ∀ X ∈ W, ∀ i, α i X = 0 := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨c, hc, hsum, he, hn, hd⟩ :=
    exists_normalizer_relation T W L hL hrel hT α θ ha ht hw hreg hne hs hm
  choose d hd' using fun i ↦ mem_base_of_relative_normalizer_constant L (vertical L)
    (fun _ ↦ Iff.rfl)
    (c i) (hc i) (fun Y hY hy ↦ hd Y ((mem_relative Y).mpr hY) hy i)
  intro X hx i
  let _ : Nonempty ι := ⟨i⟩
  have hdiff : ∃ i j, c i ≠ c j := by
    by_contra! h
    have hz : (Fintype.card ι : K) * c i = 0 := by
      simpa only [fun j ↦ h j i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum
    have hi := (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    exact hn (funext fun j ↦ (h j i).trans hi)
  have he' : ∀ X ∈ W, ∑ i, algebraMap k K (d i) * α i X = 0 := by
    simpa only [hd'] using he
  have hp (π : Equiv.Perm ι) : ∑ j, c j * α (π j) X = 0 := by
    simpa only [hd'] using hsym d he' π X hx
  exact congrFun (vanishes_of_permuted_trace c (fun j ↦ α j X) hdiff (hs' X hx) hp) i

/-- A dependence on a common kernel over its field of first integrals
already gives a dependence over the ground field. A single coefficient
row is used simultaneously for every label. -/
theorem exists_ground_relation [CharZero k] [Fact (algebraicClosure k K = ⊥)] [Finite σ] {J : Type}
    (W : Submodule K D) (L : IntermediateField k K)
    (hL : ∀ a, a ∈ L ↔ ∀ X ∈ W, X a = 0)
    (α : J → ι → Ω) (θ : σ → Ω) (ha : ∀ j i, IsClosedFormOn (relative k K) (α j i))
    (ht : ∀ i, IsClosedFormOn (relative k K) (θ i))
    (hw : ∀ X ∈ vertical L, X ∈ W ↔ ∀ i, θ i X = 0)
    (hreg : ∀ j, NoExactForms L (α j) θ)
    (h : ∃ c : ι → K, (∀ i, c i ∈ L) ∧ c ≠ 0 ∧
      ∀ j, ∀ X ∈ W, ∑ i, c i * α j i X = 0) :
    ∃ c : ι → k, c ≠ 0 ∧ ∀ j, ∀ X ∈ W, ∑ i, algebraMap k K (c i) * α j i X = 0 := by
  let U := {Y : D | Y ∈ relative k K ∧ ∀ X ∈ vertical L, ⁅Y, X⁆ ∈ vertical L}
  let P (c : ι → K) := (∀ i, c i ∈ L) ∧ ∀ j, ∀ X ∈ W, ∑ i, c i * α j i X = 0
  have hp (c) (hc : P c) (i : ι) : P ((c i)⁻¹ • c) := by
    refine ⟨fun j ↦ L.mul_mem (L.inv_mem (hc.1 i)) (hc.1 j), fun j X hx ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hc.2 j X hx, mul_zero]
  have hd (Y) (hY : Y ∈ U) (c) (hc : P c) : P (fun i ↦ Y (c i)) :=
    ⟨fun i ↦ apply_mem_of_normalizer W L hL Y hY.2 _ (hc.1 i),
      fun j ↦ (derivative_of_relation W L hL (α j) θ (ha j) ht hw
        (hreg j) Y hY.1 hY.2 c hc.1 (hc.2 j)).2⟩
  obtain ⟨c, hc, hn, he⟩ := h
  obtain ⟨d, ⟨hl, hh⟩, hd', hd''⟩ := exists_constant_relation U P hp hd ⟨c, ⟨hc, he⟩, hn⟩
  choose e he' using fun i ↦ mem_base_of_relative_normalizer_constant L (vertical L)
    (fun _ ↦ Iff.rfl)
    (d i) (hl i) (fun Y hY hy ↦ hd'' Y ⟨(mem_relative Y).mpr hY, hy⟩ i)
  refine ⟨e, fun h ↦ hd' (funext fun i ↦ ?_), ?_⟩
  · rw [← he', h, Pi.zero_apply, map_zero, Pi.zero_apply]
  · simpa only [he'] using hh

end Derivation
