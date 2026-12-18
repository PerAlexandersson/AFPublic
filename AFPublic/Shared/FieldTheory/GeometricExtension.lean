/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.FieldTheory.MarkedClosure
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import AFPublic.Shared.FieldTheory.CompositumGenerators
import AFPublic.Shared.FieldTheory.ConstantCompositum
import AFPublic.Shared.FieldTheory.GeometricGalois
import Mathlib.Tactic

/-! # The geometric field of a marked chart -/

public section

open Cardinal IntermediateField

/-- Relative algebraic closedness passes to each chart subfield. -/
theorem IntermediateField.constants_eq_bot {k N : Type} [Field k] [Field N] [Algebra k N]
    (h : algebraicClosure k N = ⊥) (L : IntermediateField k N) :
    algebraicClosure k L = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  have he := (map_mem_algebraicClosure_iff L.val).mpr hx
  rw [h] at he
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp he
  exact IntermediateField.mem_bot.mpr ⟨a, Subtype.ext ha⟩

/-- After matching the marked coordinates, form the compositum with an algebraic
closure of the constants. It is Galois over the old field and essentially of finite
type over the new constants. -/
theorem IsAlgClosed.exists_geometric_extension {k C I : Type} [Field k] [CharZero k]
    [Field C] [CharZero C] [IsAlgClosed C] [Finite I]
    (hC : ℵ₀ < #C) (hk : #k = #C) {x : I → k} {y : I → C}
    (hx : AlgebraicIndependent ℚ x) (hy : AlgebraicIndependent ℚ y)
    (L : Type) [Field L] [Algebra k L] [Algebra.EssFiniteType k L] :
    ∃ (_ : Algebra k C) (_ : IsAlgClosure k C), (∀ i, algebraMap k C (x i) = y i) ∧
      ∃ (M : Type) (_ : Field M) (_ : Algebra k M) (_ : Algebra C M) (_ : Algebra L M)
        (_ : IsScalarTower k C M) (_ : IsScalarTower k L M), IsGalois L M ∧
        Algebra.EssFiniteType C M ∧ adjoin L (Set.range (algebraMap C M)) = ⊤ := by
  obtain ⟨_, _, he⟩ := exists_marked_closure hC hk hx hy
  obtain ⟨M, _, _, _, _, _, _, hg⟩ := IsAlgClosure.exists_compositum k C L
  obtain ⟨s, hs⟩ := fg_top_iff.mpr (inferInstance : Algebra.EssFiniteType k L)
  have he' : adjoin k (Set.range (fun i : s ↦ i.val)) = ⊤ := by
    rw [show Set.range (fun i : s ↦ i.val) = (s : Set L) from Set.ext fun x ↦
      ⟨by rintro ⟨i, rfl⟩; exact i.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩, hs]
  have hgen := compositum_generators hg _ he'
  have hf : Algebra.EssFiniteType C M := fg_top_iff.mp
    (hgen ▸ fg_adjoin_of_finite (Set.finite_range _))
  exact ⟨inferInstance, inferInstance, he, M, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    IsAlgClosure.isGalois_compositum (k := k) hg, hf, hg⟩
