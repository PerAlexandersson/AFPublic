/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Field.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Separating independent coefficients after scalar extension -/

public section

namespace Submodule

/-- Independent scalar coefficients detect individual membership in the original subspace. -/
theorem mem_of_sum_smul_mem_span {k C I W Y : Type} [Field k] [Field C] [Algebra k C]
    [Fintype I] [AddCommGroup W] [Module k W] [AddCommGroup Y] [Module C Y] [Module k Y]
    [IsScalarTower k C Y] (U : Submodule k W) (f : W →ₗ[k] Y)
    (hf : ∀ {J : Type} (v : J → W), LinearIndependent k v → LinearIndependent C (f ∘ v))
    {c : I → C} (hc : LinearIndependent k c) (w : I → W)
    (hw : (∑ i, c i • f (w i)) ∈ Submodule.span C (f '' (U : Set W))) (i : I) :
    w i ∈ U := by
  by_contra hn
  obtain ⟨g, hg, hker⟩ := Submodule.exists_le_ker_of_notMem hn
  let b := Module.Free.chooseBasis k W
  have hb := hf b b.linearIndependent
  let e := Module.Basis.span hb
  let g' := e.constr C (fun j ↦ algebraMap k C (g (b j)))
  obtain ⟨q, hq⟩ := g'.exists_extend
  have he : (q.restrictScalars k).comp f = (Algebra.linearMap k C).comp g := by
    apply b.ext
    intro j
    change q (f (b j)) = algebraMap k C (g (b j))
    calc
      q (f (b j)) = q (e j).val := congrArg q (Module.Basis.coe_span_apply hb j).symm
      _ = g' (e j) := LinearMap.congr_fun hq (e j)
      _ = algebraMap k C (g (b j)) := Module.Basis.constr_basis _ _ _ _
  have heval (x : W) : q (f x) = algebraMap k C (g x) := LinearMap.congr_fun he x
  have hU : Submodule.span C (f '' (U : Set W)) ≤ LinearMap.ker q := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    change q (f x) = 0
    rw [heval, LinearMap.mem_ker.mp (hker hx), map_zero]
  have hsum : ∑ j, c j * algebraMap k C (g (w j)) = 0 := by
    simpa only [map_sum, map_smul, smul_eq_mul, heval] using LinearMap.mem_ker.mp (hU hw)
  have hsum' : ∑ j, g (w j) • c j = 0 := by
    simpa only [Algebra.smul_def, mul_comm] using hsum
  exact hg (Fintype.linearIndependent_iff.mp hc _ hsum' i)

end Submodule
