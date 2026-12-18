/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Tactic.Abel

/-! # The obstruction to a simultaneous integral scalar adjustment -/

public section

namespace Derivation

variable (k : Type) {F I : Type} [Field k] [Field F] [Algebra k F]
  (R : I → Subring F) (hR : ∀ i c, algebraMap k F c ∈ R i)

/-- Families that become integral at every chart after subtracting one common scalar. -/
@[expose] def principalParts : Submodule k (I → F) where
  carrier := {x | ∃ t : F, ∀ i, IsIntegral (R i) (x i - t)}
  zero_mem' := by
    refine ⟨0, fun i ↦ ?_⟩
    change IsIntegral (R i) ((0 : F) - 0)
    rw [sub_zero]
    exact isIntegral_zero
  add_mem' := by
    rintro x y ⟨t, ht⟩ ⟨u, hu⟩
    refine ⟨t + u, fun i ↦ ?_⟩
    change IsIntegral (R i) (x i + y i - (t + u))
    rw [show x i + y i - (t + u) = (x i - t) + (y i - u) by abel]
    exact (ht i).add (hu i)
  smul_mem' := by
    rintro a x ⟨t, ht⟩
    refine ⟨algebraMap k F a * t, fun i ↦ ?_⟩
    change IsIntegral (R i) (a • x i - algebraMap k F a * t)
    rw [Algebra.smul_def, ← mul_sub]
    have ha : IsIntegral (R i) (algebraMap k F a) :=
      isIntegral_algebraMap (x := (⟨algebraMap k F a, hR i a⟩ : R i))
    exact ha.mul (ht i)

/-- The class of a family of logarithmic derivatives modulo common integral adjustments. -/
@[expose] noncomputable def logClass (c : I → F) :
    Derivation ℤ F F →ₗ[k] ((I → F) ⧸ principalParts k R hR) :=
  (principalParts k R hR).mkQ.comp
    ({
        toFun := fun δ i ↦ δ (c i) / c i
        map_add' := by
          intro δ ε
          funext i
          change (δ + ε) (c i) / c i = δ (c i) / c i + ε (c i) / c i
          rw [_root_.add_apply, add_div]
        map_smul' := by
          intro a δ
          funext i
          change (a • δ) (c i) / c i = a • (δ (c i) / c i)
          simp only [_root_.smul_apply, Algebra.smul_def, mul_div_assoc] } :
      Derivation ℤ F F →ₗ[k] (I → F))

/-- Vanishing of the logarithmic class is exactly the existence of one scalar adjustment. -/
theorem logClass_eq_zero_iff (c : I → F) (δ : Derivation ℤ F F) :
    logClass k R hR c δ = 0 ↔ ∃ t : F,
      ∀ i, IsIntegral (R i) (δ (c i) / c i - t) := by
  rw [logClass, LinearMap.comp_apply]
  exact Submodule.Quotient.mk_eq_zero _

end Derivation
