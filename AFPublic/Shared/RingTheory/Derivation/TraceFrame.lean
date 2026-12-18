/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.TraceModule
public import AFPublic.Shared.LinearAlgebra.LabelKernels
public import AFPublic.Shared.RingTheory.Derivation.TransverseBracket
public import AFPublic.Shared.RingTheory.Derivation.CommutingFrame
public import AFPublic.Shared.RingTheory.TraceModuleFrame
import Mathlib.Tactic

/-!
# Passing the trace geometry to a commuting frame

For `albanese-theorem-1` we remove the common kernel of the forms.
Individual ranks drop by the codimension of the bracket distribution,
whereas the increment from the first to the second label is unchanged.
-/

public section

namespace DifferentialModule

open Module

variable {K E V : Type} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup V] [Module K V] {m n : ℕ}

private theorem split_comap (f : (Fin m → K) →ₗ[K] E) (C A : Submodule K E)
    (hc : C ≤ A) (ha : A ≤ C ⊔ LinearMap.range f) :
    C ⊔ (A.comap f).map f = A := by
  refine le_antisymm (sup_le hc (Submodule.map_comap_le _ _)) ?_
  intro x hx
  obtain ⟨z, hz, _, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_sup.mp (ha hx)
  have hy : f y ∈ A := A.add_mem_iff_right (hc hz) |>.mp hx
  exact Submodule.mem_sup.mpr ⟨z, hz, f y, ⟨y, hy, rfl⟩, rfl⟩

/-- The rank in frame coordinates is the codimension of the kernel
in the distribution spanned by the frame and common kernel. -/
theorem rank_on_complement (f : (Fin m → K) →ₗ[K] E) (hf : Function.Injective f)
    (C A : Submodule K E) [FiniteDimensional K C] (hi : Disjoint C (LinearMap.range f))
    (hc : C ≤ A) (ha : A ≤ C ⊔ LinearMap.range f)
    (b : (Fin m → K) →ₗ[K] V) (hb : ∀ x, b x = 0 ↔ f x ∈ A) :
    finrank K (LinearMap.range b) + finrank K A = finrank K C + m := by
  have he : LinearMap.ker b = A.comap f := Submodule.ext hb
  have hdis : Disjoint C ((LinearMap.ker b).map f) := hi.mono_right (LinearMap.map_le_range)
  have h := C.finrank_sup_add_finrank_inf_eq ((LinearMap.ker b).map f)
  rw [hdis.eq_bot, finrank_bot, add_zero, ← (Submodule.equivMapOfInjective f hf _).finrank_eq,
    he, split_comap f C A hc ha] at h
  have h' := b.finrank_range_add_finrank_ker
  rw [he, finrank_pi, Fintype.card_fin] at h'
  lia

open Submodule

/-- The number of independent frame directions is the codimension of the
common kernel in their joint span. -/
theorem finrank_of_disjoint_frame (f : (Fin m → K) →ₗ[K] E) (hf : Function.Injective f)
    {C W : Submodule K E} [FiniteDimensional K C] (hs : W = C ⊔ LinearMap.range f)
    (hi : Disjoint C (LinearMap.range f)) : finrank K W = finrank K C + m := by
  have h := C.finrank_sup_add_finrank_inf_eq (LinearMap.range f)
  rwa [hi.eq_bot, finrank_bot, add_zero, ← hs, LinearMap.finrank_range_of_inj hf,
    finrank_pi, Fintype.card_fin] at h

/-- Sums of kernels commute with restriction to the complement, since
each of the subspaces already contains the discarded common kernel. -/
theorem kernel_sum_on_complement {ι : Type} (f : (Fin m → K) →ₗ[K] E) (hf : Function.Injective f)
    (C : Submodule K E) (hi : Disjoint C (LinearMap.range f))
    (A : ι → Submodule K E) (hc : ∀ i, C ≤ A i) (ha : ∀ i, A i ≤ C ⊔ LinearMap.range f)
    (b : ι → (Fin m → K) →ₗ[K] V) (hb : ∀ i x, b i x = 0 ↔ f x ∈ A i)
    (S : Finset ι) (hS : labelSum A S = ⨆ i, A i) :
    (⨆ i : S, LinearMap.ker (b i.val)) = ⨆ i, LinearMap.ker (b i) := by
  let B := ⨆ i : S, LinearMap.ker (b i.val)
  have he : ∀ i, LinearMap.ker (b i) = (A i).comap f := fun i ↦ Submodule.ext (hb i)
  have hle : labelSum A S ≤ C ⊔ B.map f := by
    refine iSup_le fun i ↦ ?_
    have hh := split_comap f C (A i.val) (hc _) (ha _)
    rw [← he] at hh
    exact hh.ge.trans (sup_le_sup_left (map_mono (le_iSup (fun i : S ↦
      LinearMap.ker (b i.val)) i)) _)
  rw [hS] at hle
  refine le_antisymm (iSup_le fun i ↦ le_iSup (fun j ↦ LinearMap.ker (b j)) i.val) ?_
  refine iSup_le fun i x hx ↦ ?_
  obtain ⟨z, hz, _, ⟨y, hy, rfl⟩, hz'⟩ := Submodule.mem_sup.mp
    (hle (le_iSup A i ((hb i x).mp hx)))
  have hz0 := Submodule.disjoint_def.mp hi z hz
    (show z ∈ LinearMap.range f from ⟨x - y, by rw [map_sub, ← hz', add_sub_cancel_right]⟩)
  rw [hz0, zero_add] at hz'
  exact hf hz' ▸ hy

/-- Dimension growth in the original space of directions bounds the number
of kernels needed to span their sum. -/
theorem labelSum_eq_of_subspace (T : Submodule K E) [FiniteDimensional K T]
    (A : Fin n → Submodule K E) (hle : ∀ i, A i ≤ T)
    (s a : ℕ) (hs : s < 2 * a)
    (hsingle : ∀ i, finrank K (A i) + s = finrank K T)
    (hpair : ∀ i j, i ≠ j → finrank K (A i ⊓ A j : Submodule K E) + s + a = finrank K T)
    (hsym : ∀ S U : Finset (Fin n), S.card = U.card →
      finrank K (labelSum A S) = finrank K (labelSum A U))
    (S : Finset (Fin n)) (hS : a + 1 ≤ S.card) : labelSum A S = ⨆ i, A i :=
  labelSum_eq_of_pair_ranks T A hle s a hsingle hpair hsym S (by lia)

open Derivation

local notation "D" => Derivation ℤ K K

theorem range_vectorFieldLinear (δ : Fin m → D) :
    LinearMap.range (vectorFieldLinear δ) = span K (Set.range δ) :=
  Fintype.range_linearCombination K δ

/-- Sufficient rank data before taking the transverse frame.
The expected rank increment `a` survives restriction to the Lie span. -/
theorem geometry_of_kernel_ranks (T W C : Submodule K D) [FiniteDimensional K T]
    (A : Fin n → Submodule K D) (hw : W ≤ T) (hc : C ≤ W)
    (hca : ∀ i, C ≤ A i) (ha : ∀ i, A i ≤ W)
    (hinv : ∀ i, IsInvolutive (A i)) (hC : IsInvolutive C)
    (hg : ∀ B : Submodule K D, IsInvolutive B → (∀ i, A i ≤ B) → W ≤ B)
    (s a : ℕ) (hs : s < 2 * a) (hn : 2 ≤ n)
    (hsingle : ∀ i, finrank K (A i) + s = finrank K T)
    (hpair : ∀ i j, i ≠ j → finrank K (A i ⊓ A j : Submodule K D) + s + a = finrank K T)
    (hsym : ∀ S U : Finset (Fin n), S.card = U.card →
      finrank K (labelSum A S) = finrank K (labelSum A U))
    (δ : Fin m → D) (hind : LinearIndependent K δ)
    (hδ : ∀ i j x, δ i (δ j x) = δ j (δ i x))
    (hspan : W = C ⊔ span K (Set.range δ)) (hdis : Disjoint C (span K (Set.range δ)))
    (b : Fin n → (Fin m → K) →ₗ[K] V) (hb : ∀ i x, b i x = 0 ↔ vectorField δ x ∈ A i) :
    ∃ u, TraceKernelGeometry δ b u a := by
  let f := vectorFieldLinear δ
  have hf : Function.Injective f := vectorField_injective δ hind
  rw [← range_vectorFieldLinear] at hspan hdis
  let _ : FiniteDimensional K C := Submodule.finiteDimensional_of_le (hc.trans hw)
  have he (i) := rank_on_complement f hf C (A i) hdis (hca i)
    ((ha i).trans hspan.le) (b i) (hb i)
  have he' (i j) := rank_on_complement f hf C (A i ⊓ A j) hdis (le_inf (hca i) (hca j))
    (inf_le_left.trans ((ha i).trans hspan.le)) ((b i).prod (b j))
    (fun x ↦ by
      rw [← LinearMap.mem_ker, LinearMap.ker_prod, mem_inf, LinearMap.mem_ker,
        LinearMap.mem_ker, hb, hb]
      rfl)
  let i₀ : Fin n := ⟨0, by lia⟩
  let j₀ : Fin n := ⟨1, by lia⟩
  let u := finrank K (LinearMap.range (b i₀))
  let _ : FiniteDimensional K W := finiteDimensional_of_le hw
  have hwc := finrank_of_disjoint_frame f hf hspan hdis
  -- Restricting to W subtracts the same codimension from single and pair ranks.
  have shift : finrank K W + s = finrank K T + u := by
    have := hsingle i₀
    have := he i₀
    unfold u
    lia
  have one (i) : finrank K (A i) + u = finrank K W := by
    have := hsingle i
    lia
  have two (i j) (hij : i ≠ j) :
      finrank K (A i ⊓ A j : Submodule K D) + u + a = finrank K W := by
    have := hpair i j hij
    lia
  have hau : a ≤ u := by
    have finite (i) : FiniteDimensional K (A i) := finiteDimensional_of_le (ha i)
    have := finrank_mono (sup_le (ha i₀) (ha j₀))
    have := finrank_sup_add_finrank_inf_eq (A i₀) (A j₀)
    have := one i₀
    have := one j₀
    have := two i₀ j₀ (by simp [i₀, j₀])
    lia
  have := finrank_mono hw
  refine ⟨u, by lia, hau, by lia, fun i ↦ ?_, fun i j hij ↦ ?_,
    fun S hS ↦ ?_, fun B hB hLie i ↦ ?_⟩
  · have := he i
    have := one i
    lia
  · have := he' i j
    have := two i j hij
    lia
  · exact kernel_sum_on_complement f hf C hdis A hca (fun i ↦ (ha i).trans hspan.le) b hb S
      (labelSum_eq_of_pair_ranks W A ha u a one two hsym S (by lia))
  · have hH : IsInvolutive (LinearMap.range f) := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      exact ⟨_, vectorField_vectorBracket δ hδ x y⟩
    apply transverse_bracket W C (LinearMap.range f) A hca ha hinv hC hH hspan hdis hg B hLie
    · rintro j _ ⟨⟨x, rfl⟩, hx⟩
      exact hB j x ((hb j x).mpr hx)
    · rw [show LinearMap.range f = _ from range_vectorFieldLinear δ]
      exact subset_span (Set.mem_range_self i)

end DifferentialModule
