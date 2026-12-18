/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Field.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Detecting the range over a smaller scalar field -/

public section

namespace LinearMap

/-- Dual functionals detect both membership in the extended span and descent of its coordinates. -/
theorem mem_range_of_dual_values {L K V W I : Type} [Field L] [Field K] [Algebra L K]
    [AddCommGroup V] [Module L V] [AddCommGroup W] [Module L W] [Module K W]
    [IsScalarTower L K W] (f : V →ₗ[L] W) (b : Module.Basis I L V)
    (hi : LinearIndependent K (fun i ↦ f (b i))) (w : W)
    (hz : ∀ g : W →ₗ[K] K, (∀ v, g (f v) = 0) → g w = 0)
    (hc : ∀ g : W →ₗ[K] K, (∀ v, g (f v) ∈ (algebraMap L K).range) →
      g w ∈ (algebraMap L K).range) : w ∈ LinearMap.range f := by
  classical
  let S := Submodule.span K (Set.range fun i ↦ f (b i))
  have hw : w ∈ S := by
    by_contra hn
    obtain ⟨g, hg, hker⟩ := Submodule.exists_le_ker_of_notMem hn
    have he : (g.restrictScalars L).comp f = 0 := by
      apply b.ext
      intro i
      exact hker (Submodule.subset_span (Set.mem_range_self i))
    exact hg (hz g (LinearMap.congr_fun he))
  let d : Module.Basis I K S := Module.Basis.span hi
  have hd (i : I) : (d i).val = f (b i) := Module.Basis.coe_span_apply hi i
  let c := d.repr ⟨w, hw⟩
  have hcoord (i : I) : c i ∈ (algebraMap L K).range := by
    obtain ⟨g, hg⟩ := (d.coord i).exists_extend
    have hg' (s : S) : g s.val = d.coord i s := LinearMap.congr_fun hg s
    have he : (g.restrictScalars L).comp f = (Algebra.linearMap L K).comp (b.coord i) := by
      apply b.ext
      intro j
      change g (f (b j)) = algebraMap L K (b.coord i (b j))
      rw [← hd j, hg']
      simp only [Module.Basis.coord_apply, Module.Basis.repr_self]
      by_cases hj : j = i <;> simp [hj]
    change d.coord i ⟨w, hw⟩ ∈ (algebraMap L K).range
    rw [← hg']
    apply hc g
    intro v
    exact ⟨b.coord i v, (LinearMap.congr_fun he v).symm⟩
  choose a ha using hcoord
  refine ⟨∑ i ∈ c.support, a i • b i, ?_⟩
  calc
    f (∑ i ∈ c.support, a i • b i) = ∑ i ∈ c.support, c i • f (b i) := by
      simp only [map_sum, map_smul]
      apply Finset.sum_congr rfl
      intro i _
      rw [← ha i, IsScalarTower.algebraMap_smul K]
    _ = w := by
      have hr := congrArg S.subtype (d.linearCombination_repr ⟨w, hw⟩)
      change S.subtype (∑ i ∈ c.support, c i • d i) = w at hr
      simpa only [map_sum, map_smul, Submodule.subtype_apply, hd] using hr

end LinearMap
