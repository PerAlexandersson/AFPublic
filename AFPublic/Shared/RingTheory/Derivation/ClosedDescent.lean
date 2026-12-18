/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.ClosedRestriction
import Mathlib.Tactic

/-!
# Descent along a common kernel of closed forms

For `quotients-lemma-1`, let W be the common kernel of a collection
of closed forms. Enlarge it to the derivations V killing its field of
constants. If the forms have no nonzero exact combination on V, the
coefficient relations on W are stable under base differentiation.
This step does not require an algebraic leaf tangent to W.
-/

public section

namespace Derivation

variable {K ι σ : Type*} [Field K] [Fintype ι] [Fintype σ]

local notation "D" => Derivation ℤ K K
local notation "Ω" => Module.Dual K (Derivation ℤ K K)

private theorem differentiate_forms (V U : Submodule K D) (hVU : V ≤ U)
    (α : ι → Ω) (ha : ∀ i, IsClosedFormOn U (α i)) (c : ι → K)
    (hc : ∀ X ∈ V, ∀ i, X (c i) = 0)
    (Y : D) (hYU : Y ∈ U) (X : D) (hx : X ∈ V) :
    Y (∑ i, c i * α i X) - ∑ i, c i * α i ⁅Y, X⁆ =
      (∑ i, Y (c i) * α i X) + X (∑ i, c i * α i Y) := by
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [leibniz, leibniz X, hc X hx i, ← ha i Y hYU X (hVU hx)]
  simp only [smul_eq_mul]
  ring

/-- Differentiate a relation on the smaller distribution by a derivation
normalizing the larger one. Only the exactness test on the larger one is needed. -/
theorem derivative_relation_on_kernel (W V : Submodule K D) (hw : W ≤ V)
    (U : Submodule K D) (hVU : V ≤ U)
    (hv : ∀ X ∈ V, ∀ Y ∈ V, ⁅X, Y⁆ ∈ V)
    (hconst : ∀ c : K, (∀ X ∈ W, X c = 0) → ∀ X ∈ V, X c = 0)
    (α : ι → Ω) (θ : σ → Ω) (ha : ∀ i, IsClosedFormOn U (α i))
    (ht : ∀ i, IsClosedFormOn U (θ i)) (hz : ∀ i, ∀ X ∈ W, θ i X = 0)
    (hi : ∀ d : σ → K, (∀ X ∈ V, ∑ i, d i * θ i X = 0) → ∀ i, d i = 0)
    (hspan : ∀ β : Ω, (∀ X ∈ W, β X = 0) →
      ∃ d : σ → K, ∀ X ∈ V, β X = ∑ i, d i * θ i X)
    (hreg : ∀ (c : ι → K) (d : σ → K) (f : K),
      (∀ X ∈ V, ∀ i, X (c i) = 0) → (∀ X ∈ V, ∀ i, X (d i) = 0) →
      (∀ X ∈ V, (∑ i, c i * α i X) - ∑ i, d i * θ i X = X f) →
      ∀ X ∈ V, X f = 0)
    (Y : D) (hYU : Y ∈ U) (hy : ∀ X ∈ V, ⁅Y, X⁆ ∈ V)
    (c : ι → K) (hc : ∀ X ∈ W, ∀ i, X (c i) = 0)
    (he : ∀ X ∈ W, ∑ i, c i * α i X = 0) :
    ∀ X ∈ W, ∑ i, Y (c i) * α i X = 0 := by
  have hc' (X) (hx : X ∈ V) (i) := hconst _ (fun Z hZ ↦ hc Z hZ i) X hx
  let β := ∑ i, c i • α i
  have hβ (X : D) : β X = ∑ i, c i * α i X := by
    simp only [β, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  obtain ⟨d, hd⟩ := hspan β fun X hx ↦ (hβ X).trans (he X hx)
  have haV (i : ι) : IsClosedFormOn V (α i) :=
    fun X hX Z hZ ↦ ha i X (hVU hX) Z (hVU hZ)
  have htV (i : σ) : IsClosedFormOn V (θ i) :=
    fun X hX Z hZ ↦ ht i X (hVU hX) Z (hVU hZ)
  have hcθ := closed_coefficients W V hw (fun X hX ↦ hv X (hw hX)) β θ
    (fun X hX ↦ isClosedForm_sum_on V α haV c hc' X (hw hX)) htV hz hi d hd
  have hd' (X) (hx : X ∈ V) (i) := hconst _ (fun Z hZ ↦ hcθ Z hZ i) X hx
  have hY (a : K) (h : ∀ X ∈ V, X a = 0) (X) (hX : X ∈ V) : X (Y a) = 0 := by
    have hh := h _ (hy X hX)
    simpa only [commutator_apply, h X hX, map_zero, zero_sub, neg_eq_zero] using hh
  let f := (∑ i, d i * θ i Y) - ∑ i, c i * α i Y
  have heq (X) (hX : X ∈ V) :
      (∑ i, Y (c i) * α i X) - ∑ i, Y (d i) * θ i X = X f := by
    have h₁ := differentiate_forms V U hVU α ha c hc' Y hYU X hX
    have h₂ := differentiate_forms V U hVU θ ht d hd' Y hYU X hX
    rw [← hβ, ← hβ, hd X hX, hd _ (hy X hX)] at h₁
    unfold f
    rw [map_sub]
    linear_combination h₂ - h₁
  have hr := hreg _ _ f (fun X hx i ↦ hY _ (fun Z hZ ↦ hc' Z hZ i) X hx)
    (fun X hx i ↦ hY _ (fun Z hZ ↦ hd' Z hZ i) X hx) heq
  intro X hx
  simpa only [hz _ X hx, mul_zero, Finset.sum_const_zero, sub_zero, hr X (hw hx)]
    using heq X (hw hx)

end Derivation
