/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Independent lifts with image in a specified line -/

namespace LinearMap

/-- In a section of a surjective linear map, imposing that the image under a second
map belongs to a nonzero line costs at most the codimension of that line. -/
public theorem exists_projective_kernel {k V W I : Type} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] [Fintype I] (q : V →ₗ[k] W) (hq : Function.Surjective q)
    (f : V →ₗ[k] (I → k)) (x : I → k) (hx : x ≠ 0) :
    ∃ (R : Type) (_ : Fintype R) (u : R → V), LinearIndependent k (q ∘ u) ∧
      (∀ r, ∃ c : k, f (u r) = c • x) ∧
      Module.finrank k W ≤ Fintype.card I - 1 + Fintype.card R := by
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (range_eq_top.mpr hq)
  let P := Submodule.span k ({x} : Set (I → k))
  let T := P.mkQ.comp (f.comp s)
  let n := Module.finrank k T.ker
  let b := Module.finBasis k T.ker
  let u (r : Fin n) : V := s (b r).val
  refine ⟨Fin n, inferInstance, u, ?_, ?_, ?_⟩
  · have he : q ∘ u = T.ker.subtype ∘ b := funext fun r ↦ LinearMap.congr_fun hs (b r).val
    rw [he]
    exact b.linearIndependent.map_injOn T.ker.subtype Subtype.val_injective.injOn
  · intro r
    have hz : P.mkQ (f (u r)) = 0 := LinearMap.mem_ker.mp (b r).property
    have hm : f (u r) ∈ P := (Submodule.Quotient.mk_eq_zero P).mp hz
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    exact ⟨c, hc.symm⟩
  · have hP := P.finrank_quotient_add_finrank
    rw [finrank_span_singleton hx, Module.finrank_fintype_fun_eq_card] at hP
    have hT := T.finrank_range_add_finrank_ker
    have hle := Submodule.finrank_le T.range
    rw [Fintype.card_fin]
    change Module.finrank k W ≤ Fintype.card I - 1 + Module.finrank k T.ker
    lia

end LinearMap
