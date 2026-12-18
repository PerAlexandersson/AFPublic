/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.RegularAlternating
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import AFPublic.Shared.RingTheory.Derivation.ChartDirections
import AFPublic.Shared.RingTheory.Derivation.ChartLine
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Regular alternating forms descending to a rational chart -/

public section

namespace Derivation

open IntermediateField

variable {k K I J : Type} [Field k] [Field K] [Algebra k K] [Finite I] [Finite J]

local notation "T" => Derivation ℤ K K

private theorem zero_on_span (ω : T [⋀^I]→ₗ[K] K) (Y : J → T)
    (h : ∀ b : I → J, ω (Y ∘ b) = 0)
    (X : I → T) (hX : ∀ i, X i ∈ Submodule.span K (Set.range Y)) : ω X = 0 := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let _ : Fintype J := Fintype.ofFinite J
  choose c hc using fun i ↦ (Submodule.mem_span_range_iff_exists_fun K).mp (hX i)
  let M := ω.toMultilinearMap
  change M X = 0
  rw [← funext hc, M.map_sum (fun i j ↦ c i j • Y j)]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [M.map_smul_univ (fun i ↦ c i (b i)) (fun i ↦ Y (b i))]
  rw [show M (fun i ↦ Y (b i)) = 0 from h b, smul_zero]

/-- If a positive-degree regular alternating form has rational coefficients
in a rational coordinate frame, then it vanishes on all relative derivations. -/
theorem RegularAlternating.zero_of_chart [CharZero k] [Nonempty I]
    {ω : T [⋀^I]→ₗ[K] K} (h : RegularAlternating k ω)
    {x : J → K} (hx : AlgebraicIndependent k x)
    [FiniteDimensional (adjoin k (Set.range x)) K]
    (hr : ∀ X : I → T, (∀ i, X i ∈ relative k K) →
      (∀ i j, X i (x j) ∈ adjoin k (Set.range x)) → ω X ∈ adjoin k (Set.range x))
    (X : I → T) (hX : ∀ i, X i ∈ relative k K) : ω X = 0 := by
  classical
  obtain ⟨Y, hY, hv, hs⟩ := exists_chart_directions hx
  refine zero_on_span ω Y ?_ X (fun i ↦ hs (hX i))
  intro b
  let i : I := Classical.arbitrary I
  obtain ⟨E, ht, hfin, he, hi, he'⟩ := chart_line hx hY hv (b i)
  have hy (j) : (Y ∘ b) j ∈ relative k K := hY _
  apply h.line E ht (Y ∘ b) i hy hi (by simp [hv]) (fun j ↦ he' (b j))
  change ω (Y ∘ b) ∈ (adjoin E ({x (b i)} : Set K)).restrictScalars k
  rw [he]
  refine hr _ hy fun j l ↦ ?_
  simp only [Function.comp_apply, hv]
  split
  · exact one_mem _
  · exact zero_mem _

end Derivation
