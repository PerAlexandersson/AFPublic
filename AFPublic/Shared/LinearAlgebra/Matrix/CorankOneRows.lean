/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Subtype
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis

/-!
# Coordinate projection for a subspace of codimension at most one

Deleting one suitable coordinate from such a subspace gives a surjective projection.
-/

public section

namespace Submodule

/-- A subspace of codimension at most one surjects onto the coordinates complementary to
some coordinate `j`. -/
theorem exists_surjective_complement {L ι : Type*} [Field L] [Fintype ι] [Nonempty ι]
    (S : Submodule L (ι → L)) (hr : Fintype.card ι ≤ Module.finrank L S + 1) :
    ∃ j : ι, ∀ v : ({i : ι // i ≠ j} → L), ∃ w ∈ S, ∀ i : {i : ι // i ≠ j},
      w i.val = v i := by
  classical
  have hspan : ∃ j : ι, S ⊔ span L {Pi.single j (1 : L)} = ⊤ := by
    by_cases hS : S = ⊤
    · obtain ⟨j⟩ := ‹Nonempty ι›
      exact ⟨j, by simp [hS]⟩
    have hmissing : ∃ j : ι, Pi.single j (1 : L) ∉ S := by
      by_contra h
      push Not at h
      apply hS
      apply top_unique
      rw [← (Pi.basisFun L ι).span_eq, span_le]
      rintro _ ⟨i, rfl⟩
      simpa only [Pi.basisFun_apply, SetLike.mem_coe] using h i
    obtain ⟨j, hj⟩ := hmissing
    let T := S ⊔ span L {Pi.single j (1 : L)}
    have hlt : S < T := by
      refine lt_of_le_of_ne le_sup_left ?_
      intro he
      apply hj
      rw [he]
      exact mem_sup_right (mem_span_singleton_self _)
    have hd := finrank_lt_finrank_of_lt hlt
    refine ⟨j, eq_top_of_finrank_eq ((finrank_le T).antisymm ?_)⟩
    rw [Module.finrank_fintype_fun_eq_card]
    lia
  obtain ⟨j, hj⟩ := hspan
  refine ⟨j, fun v => ?_⟩
  let x : ι → L := Subtype.val.extend v (fun _ => 0)
  have hx : x ∈ S ⊔ span L {Pi.single j (1 : L)} := by
    rw [hj]
    exact mem_top
  obtain ⟨w, hw, y, hy, he⟩ := mem_sup.mp hx
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp hy
  refine ⟨w, hw, fun i => ?_⟩
  have hxi : x i.val = v i :=
    Function.extend_val_apply (p := fun i : ι => i ≠ j) (g := v) (j := fun _ => 0) i.property
  simpa only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne i.property, smul_zero, add_zero,
    hxi] using congrFun he i.val

end Submodule
