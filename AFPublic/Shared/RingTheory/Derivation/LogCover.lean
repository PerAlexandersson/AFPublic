/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.LinearAlgebra.CechLocalCover
public import AFPublic.Shared.RingTheory.Derivation.LogClass
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Tactic

/-! # Bounding a linear family of scalar logarithmic classes by a cover -/

public section

namespace Derivation

open Module

variable (k : Type) {F P E : Type} [Field k] [CharZero k] [Field F] [Algebra k F]
  (R : P → Subring F) (hr : ∀ p x, algebraMap k F x ∈ R p) (c : P → F)
  [AddCommGroup E] [Module k E] [FiniteDimensional k E] (δ : E →ₗ[k] Derivation ℤ F F)

/-- Choose velocities lifting a basis of the image. For this single list
any cover of the logarithmic derivatives bounds the rank of the whole family. -/
theorem exists_log_cover_test :
    let κ := (logClass k R hr c).comp δ
    let n := finrank k (LinearMap.range κ)
    ∃ v : Fin n → E, ∀ d : ℕ,
      CechCube.HasLocalCover k (fun p ↦ (integralClosure (R p) F).toSubring)
        (fun p j ↦ δ (v j) (c p) / c p) d → n ≤ d := by
  intro κ n
  let B := finBasis k (LinearMap.range κ)
  choose v hv using fun i : Fin n ↦ (B i).property
  refine ⟨v, fun d hc ↦ hc.bound k ?_ ?_⟩
  · intro p x
    exact isIntegral_algebraMap (x := (⟨algebraMap k F x, hr p x⟩ : R p))
  intro a ha
  obtain ⟨t, ht⟩ := ha
  have he : ∑ i, a i • B i = 0 := by
    apply Subtype.ext
    change (LinearMap.range κ).subtype (∑ i, a i • B i) = 0
    rw [map_sum]
    simp only [LinearMap.map_smul, Submodule.subtype_apply, ← hv]
    let q := (principalParts k R hr).mkQ
    let u (i : Fin n) (p : P) := δ (v i) (c p) / c p
    change ∑ i, a i • q (u i) = 0
    simp_rw [← LinearMap.map_smul, ← map_sum]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨t, fun p ↦ ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply]
    exact ht p
  exact funext (Fintype.linearIndependent_iff.mp B.linearIndependent a he)

end Derivation
