/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.RingTheory.Artinian.Ring
import Mathlib.Tactic
import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Radical.Basic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.HereditaryRelationLayer
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Combinatorics.Quiver.Basic
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Basic
public import TauCeti.RepresentationTheory.Quiver.Radical
public import Mathlib.RingTheory.Ideal.Defs
public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Basic
public import TauCeti.RingTheory.GlobalDimension

/-!
# A hereditary bound path algebra has no admissible relations

## Main declarations

* `eq_zero_of_mem_all_arrowIdeal_pow`: the actual path-length filtration is separated.
* `admissibleIdeal_eq_bot_of_globalDimension_le_one`: admissible relations vanish under heredity.

Source: companion revision 6b849680, `models-proposition-1`, the hereditary perpendicular
category paragraph. We prove relation elimination algebraically: projectivity of J/I forces
I = IJ, hence I lies in every path-length filtration step. No geometric provider is used.
TauCeti `RepresentationTheory/Quiver/Radical.lean` and `AdmissibleIdeal/Radical/Basic.lean`,
d91980bd (Apache-2.0), supply the filtration and radical comparison.
-/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

open TauCeti

variable {k Q : Type} [Field k] [Finite Q] [Quiver.{0} Q]

/-- An actual path-algebra element supported in every path-length step is zero. -/
theorem eq_zero_of_mem_all_arrowIdeal_pow (x : pathAlgebra k Q)
    (hx : ∀ n : ℕ, x ∈ arrowIdeal k Q ^ n) : x = 0 := by
  apply (pathAlgebraBasis k Q).repr.injective
  ext p
  simp only [map_zero, Finsupp.zero_apply]
  by_contra hp
  have hlen := mem_pathSpan_iff.mp (mem_arrowIdeal_pow.mp (hx (p.2.2.length + 1))) p hp
  lia

/-- An admissible ideal with hereditary quotient is zero. In particular, admissibility and
heredity suffice; relation elimination is not an extra input to the perpendicular construction. -/
theorem admissibleIdeal_eq_bot_of_globalDimension_le_one [∀ i j : Q, Finite (i ⟶ j)]
    (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided] (hI : IsAdmissibleIdeal I)
    (hA : globalDimension.{0} (pathAlgebra k Q ⧸ I) ≤ 1) : I = ⊥ := by
  let J := arrowIdeal k Q
  let : FiniteDimensional k (pathAlgebra k Q ⧸ I) := hI.finiteDimensional_quotient
  let : IsArtinianRing (pathAlgebra k Q ⧸ I) := IsArtinianRing.of_finite k _
  have hnil : IsNilpotent (J.map (Ideal.Quotient.mk I)) := by
    rw [← hI.jacobson_eq_map_arrowIdeal]
    exact IsArtinianRing.isNilpotent_jacobson _
  have heq : I = I * J := ideal_eq_mul_of_hereditary_quotient I J hA hI.le_arrowIdeal_sq hnil
  have hpow : ∀ n : ℕ, I ≤ J ^ (n + 1) := by
    intro n
    induction n with
    | zero => simpa only [Nat.zero_add, Submodule.pow_one] using hI.le_arrowIdeal
    | succ n ih =>
      calc
        I = I * J := heq
        _ ≤ J ^ (n + 1) * J := Submodule.smul_mono_left ih
        _ = J ^ (n + 1 + 1) := rfl
  apply le_antisymm _ bot_le
  intro x hx
  change x = 0
  apply eq_zero_of_mem_all_arrowIdeal_pow x
  intro n
  cases n with
  | zero => simp only [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ n => exact hpow n hx

end Quiver.RepSpace.Reduction
