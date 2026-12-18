/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Derivation.Lie
import AFPublic.Shared.RingTheory.Derivation.FieldLift
import AFPublic.Shared.RingTheory.Derivation.PrescribedValues
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! # Constants of the normalizer of the relative derivations -/

public section

namespace Derivation

/-- A transcendental parameter can move at unit speed under a derivation
preserving the chosen intermediate field. See Sections 8.1 and 9.2. -/
theorem exists_tangent_preserving {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
    (L : IntermediateField k K) {c : K} (hc : c ∈ L) (ht : Transcendental k c) :
    ∃ Y : Derivation k K K, Y c = 1 ∧ ∀ a ∈ L, Y a ∈ L := by
  let t : L := ⟨c, hc⟩
  have hi : AlgebraicIndependent k (fun _ : Unit ↦ t) :=
    (algebraicIndependent_singleton_iff ()).mpr (fun ha ↦ ht (ha.algHom L.val))
  obtain ⟨d, hd⟩ := hi.exists_derivation (fun _ ↦ 1)
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨Y, hY⟩ := exists_field_extension ((Algebra.linearMap L K).compDer d)
  have he (z : L) : Y (z : K) = (d z : K) := hY z
  refine ⟨Y, (he t).trans (congrArg (fun z : L ↦ (z : K)) (hd ())), fun a ha ↦ ?_⟩
  exact (he ⟨a, ha⟩).symm ▸ (d ⟨a, ha⟩).property

/-- An element of the intermediate field killed by every normalizing derivation
that vanishes on the base belongs to the relatively algebraically closed base field. -/
theorem mem_base_of_relative_normalizer_constant {k K : Type}
    [Field k] [CharZero k] [Field K] [Algebra k K] [Fact (algebraicClosure k K = ⊥)]
    (L : IntermediateField k K) (V : Submodule K (Derivation ℤ K K))
    (hv : ∀ X, X ∈ V ↔ ∀ a ∈ L, X a = 0) (c : K) (hc : c ∈ L)
    (h : ∀ Y : Derivation ℤ K K, (∀ a : k, Y (algebraMap k K a) = 0) →
      (∀ X ∈ V, ⁅Y, X⁆ ∈ V) → Y c = 0) :
    ∃ t : k, algebraMap k K t = c := by
  by_contra hn
  have ht : Transcendental k c := by
    intro ha
    have hm : c ∈ algebraicClosure k K := mem_algebraicClosure_iff.mpr ha
    rw [show algebraicClosure k K = ⊥ from Fact.out] at hm
    exact hn (IntermediateField.mem_bot.mp hm)
  obtain ⟨Y, he, hp⟩ := exists_tangent_preserving L hc ht
  let Y' := Y.restrictScalars ℤ
  have hnorm (X : Derivation ℤ K K) (hX : X ∈ V) : ⁅Y', X⁆ ∈ V := by
    refine (hv _).mpr fun a ha ↦ ?_
    rw [commutator_apply, (hv X).mp hX a ha, map_zero, zero_sub, neg_eq_zero]
    exact (hv X).mp hX _ (hp a ha)
  have hbase (a : k) : Y' (algebraMap k K a) = 0 := Y.map_algebraMap a
  exact one_ne_zero (he.symm.trans (h Y' hbase hnorm))

/-- An element of the intermediate field killed by every derivation normalizing the
relative derivations belongs to the algebraically closed base field. -/
theorem mem_base_of_normalizer_constant {k K : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field K] [Algebra k K] (L : IntermediateField k K) (V : Submodule K (Derivation ℤ K K))
    (hv : ∀ X, X ∈ V ↔ ∀ a ∈ L, X a = 0) (c : K) (hc : c ∈ L)
    (h : ∀ Y : Derivation ℤ K K, (∀ X ∈ V, ⁅Y, X⁆ ∈ V) → Y c = 0) :
    ∃ t : k, algebraMap k K t = c := by
  let : Fact (algebraicClosure k K = ⊥) :=
    ⟨IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k K)⟩
  exact mem_base_of_relative_normalizer_constant L V hv c hc (fun Y _ hnorm ↦ h Y hnorm)

end Derivation
