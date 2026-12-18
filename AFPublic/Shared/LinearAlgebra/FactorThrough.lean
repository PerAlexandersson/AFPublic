/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Factoring a linear map through another over a field -/

public section

namespace LinearMap

variable {k U V Y : Type*} [Field k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup Y] [Module k Y]

/-- A map annihilating the kernel factors through the given map, after extending off its range. -/
theorem exists_comp_of_ker_le (f : U →ₗ[k] V) (h : U →ₗ[k] Y)
    (hh : LinearMap.ker f ≤ LinearMap.ker h) :
    ∃ b : V →ₗ[k] Y, b.comp f = h := by
  obtain ⟨b, hb⟩ :=
    (((LinearMap.ker f).liftQ h hh).comp f.quotKerEquivRange.symm.toLinearMap).exists_extend
  refine ⟨b, ?_⟩
  ext x
  have he := LinearMap.congr_fun hb (f.rangeRestrict x)
  change b (f x) = (f.ker.liftQ h hh) (f.quotKerEquivRange.symm ⟨f x, _⟩) at he
  simpa only [LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply,
    Submodule.liftQ_apply, LinearMap.comp_apply] using he

end LinearMap
