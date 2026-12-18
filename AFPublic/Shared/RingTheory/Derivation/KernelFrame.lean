/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Frames for a common kernel of derivations -/

namespace Derivation

variable {K : Type} [Field K]

local notation "D" => Derivation ℤ K K
local notation "Ω" => Module.Dual K D

/-- A subfamily is independent on `V` and spans the restrictions of all forms
annihilating the common kernel in `V`. -/
public theorem exists_kernel_frame {σ : Type} [Finite σ] (W V : Submodule K D)
    (θ : σ → Ω) (hw : ∀ X ∈ V, X ∈ W ↔ ∀ i, θ i X = 0) :
    ∃ (s : Set σ) (_ : Fintype s),
      (∀ d : s → K, (∀ X ∈ V, ∑ i, d i * θ i X = 0) → ∀ i, d i = 0) ∧
      (∀ β : Ω, (∀ X ∈ W, β X = 0) →
        ∃ d : s → K, ∀ X ∈ V, β X = ∑ i, d i * θ i X) := by
  classical
  let v (i : σ) : Module.Dual K V := (θ i).comp V.subtype
  obtain ⟨s, -, -, hsp, hli⟩ := exists_linearIndepOn_extension (K := K) (v := v)
    (linearIndepOn_empty K v) (Set.empty_subset Set.univ)
  let : Fintype s := Fintype.ofFinite s
  let v' (i : s) : Module.Dual K V := v i
  have hli' : LinearIndependent K v' := hli
  have hspan : Submodule.span K (Set.range v) ≤ Submodule.span K (Set.range v') := by
    apply Submodule.span_le.mpr
    rwa [Set.image_univ, Set.image_eq_range] at hsp
  refine ⟨s, inferInstance, fun d hd ↦ ?_, ?_⟩
  · apply (Fintype.linearIndependent_iff.mp hli') d
    refine LinearMap.ext fun X ↦ ?_
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
      v', v, LinearMap.comp_apply, Submodule.subtype_apply] using hd X X.property
  · intro β hβ
    have hmem : β.comp V.subtype ∈ Submodule.span K (Set.range v) := by
      refine mem_span_of_iInf_ker_le_ker fun X hX ↦ ?_
      have hzeros (i : σ) : θ i X = 0 :=
        LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hX i)
      exact LinearMap.mem_ker.mpr (hβ X ((hw X X.property).mpr hzeros))
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hspan hmem)
    refine ⟨d, fun X hX ↦ ?_⟩
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      v', v, LinearMap.comp_apply, Submodule.subtype_apply] using
      (LinearMap.congr_fun hd ⟨X, hX⟩).symm

end Derivation
