/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.RegularForm
public import Mathlib.LinearAlgebra.Alternating.Basic
import AFPublic.Shared.LinearAlgebra.AlternatingShear
import Mathlib.Algebra.CharP.Algebra
import AFPublic.Shared.RingTheory.Derivation.RationalPole
import AFPublic.Shared.RingTheory.Derivation.RationalDirection

/-! # Vanishing of regular alternating forms along a rational line -/

public section

namespace Derivation

open IntermediateField Function

variable {k K I : Type} [Field k] [Field K] [Algebra k K]

local notation "T" => Derivation ℤ K K

/-- We test regularity on tuples of derivations preserving a common local ring. -/
def RegularAlternating (k : Type) [Field k] [Algebra k K] (ω : T [⋀^I]→ₗ[K] K) : Prop :=
  ∀ (S : Subalgebra k K) [IsDiscreteValuationRing S] [IsFractionRing S K]
    (X : I → T), (∀ i, X i ∈ relative k K) → (∀ i, ∀ a : S, X i a.val ∈ S) → ω X ∈ S

/-- A rational coefficient in a frame of derivations vanishes if one
direction is a rational parameter and all others preserve its coefficient field. -/
theorem RegularAlternating.line [CharZero k] [Finite I]
    {ω : T [⋀^I]→ₗ[K] K} (h : RegularAlternating k ω)
    (E : IntermediateField k K) {t : K} (ht : Transcendental E t)
    [FiniteDimensional (adjoin E ({t} : Set K)) K] (Y : I → T) (i : I)
    (hY : ∀ j, Y j ∈ relative k K) (hi : ∀ a ∈ E, Y i a = 0)
    (h₁ : Y i t = 1) (he : ∀ j, ∀ a ∈ E, Y j a ∈ E)
    (hr : ω Y ∈ adjoin E ({t} : Set K)) : ω Y = 0 := by
  classical
  by_contra hn
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨S, hd, hq, D, π, hp, hbad⟩ := exists_rational_pole ht hr hn
  have heq : D = D t • Y i :=
    eq_smul_of_relative t hp.base (fun a ↦ hi a.val a.property) h₁
  have hrel : D ∈ relative k K := heq.symm ▸ (relative k K).smul_mem (D t) (hY i)
  let Z := update Y i D
  let c (j : I) := if j = i then 0 else Y j π.val
  have hval : ω Z = D t * ω Y := by
    unfold Z
    conv_lhs => rw [heq]
    rw [AlternatingMap.map_update_smul, update_eq_self, smul_eq_mul]
  let _ : IsDiscreteValuationRing (S.restrictScalars k) := hd
  let _ : IsFractionRing (S.restrictScalars k) K := hq
  apply hbad
  rw [← hval, ← ω.shear_eq Z i c (by simp [c])]
  apply h (S.restrictScalars k)
  · intro j
    by_cases hj : j = i
    · simpa [Z, hj, c] using hrel
    simpa [Z, hj, c] using (relative k K).sub_mem (hY j)
      ((relative k K).smul_mem (Y j π.val) hrel)
  · intro j a
    by_cases hj : j = i
    · simpa [Z, hj, c] using hp.integral a
    have hu (b : E) : Y j (algebraMap E K b) ∈ S :=
      S.algebraMap_mem (⟨Y j b.val, he j b.val b.property⟩ : E)
    simpa [Z, hj, c] using hp.adjust (Y j) hu a

end Derivation
