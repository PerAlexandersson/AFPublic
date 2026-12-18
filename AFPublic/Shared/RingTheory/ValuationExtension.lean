/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Field.Defs
import Mathlib.RingTheory.Valuation.LocalSubring

/-! # Extending valuation subalgebras to larger fields -/

public section

namespace Subalgebra

/-- Every valuation subalgebra extends to a valuation subalgebra in a field extension,
with the original subalgebra as its inverse image. -/
theorem exists_valuation_extension {k L M : Type} [Field k] [Field L] [Field M]
    [Algebra k L] [Algebra L M] [Algebra k M] [IsScalarTower k L M]
    (A : Subalgebra k L) (ha : ∀ x : L, x ∈ A ∨ x⁻¹ ∈ A) :
    ∃ V : Subalgebra k M, (∀ x : M, x ∈ V ∨ x⁻¹ ∈ V) ∧
      ∀ x : L, algebraMap L M x ∈ V ↔ x ∈ A := by
  let B : ValuationSubring L := ⟨A.toSubring, ha⟩
  let : IsLocalRing A.toSubring := B.isLocalRing
  let f : A.toSubring →+* M := (algebraMap L M).comp A.toSubring.subtype
  obtain ⟨W, hW, hlocal⟩ := IsLocalRing.exists_factor_valuationRing f
  let V : Subalgebra k M :=
    { W.toSubring with
      algebraMap_mem' c := by
        rw [IsScalarTower.algebraMap_apply k L M]
        exact hW ⟨algebraMap k L c, A.algebraMap_mem c⟩ }
  refine ⟨V, W.mem_or_inv_mem, fun x ↦ ⟨?_, fun hx ↦ hW ⟨x, hx⟩⟩⟩
  intro hx
  by_contra hn
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hn A.zero_mem
  let a : A.toSubring := ⟨x⁻¹, (ha x).resolve_left hn⟩
  have haW : IsUnit (f.codRestrict W.toSubring hW a) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨algebraMap L M x, hx⟩, Subtype.ext ?_⟩
    change algebraMap L M (x⁻¹) * algebraMap L M x = 1
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp (hlocal.1 a haW)
  have hbx : (b : L) = x := by
    have he := congrArg (fun z : A.toSubring ↦ (z : L)) hb
    change x⁻¹ * (b : L) = 1 at he
    apply mul_left_cancel₀ (inv_ne_zero hx0)
    rw [he, inv_mul_cancel₀ hx0]
  exact hn (hbx ▸ b.property)

end Subalgebra
