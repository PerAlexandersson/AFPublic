/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.RayStabilityDescent
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SliceInput
public import Mathlib.Basic.Complex.Basic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableNegativeOpposite
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SourceRigidity
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRaySchofield
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerBookkeeping
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableDecomposition
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegree
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.OppositeStability
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularProjectives
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# A negative stable source has bounded ray multiplicity

## Main declarations

* `circ_two_le_of_stable_negative_target`: coefficient one contradicts stable-ray rigidity.
* `source_ray_multiplicity_le_circ_sub_one`: an actual source divisor has multiplicity at most k-1.

Source: `simp-P3/IDEAS.md`, Section 2; companion `models-proposition-1`.
The proof uses opposite duality, stability descent, generalized Fulton, complete
determinantal spanning and mixed-product growth. No LR or geometric provider is assumed.
-/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {Q : Type} [Fintype Q] [Quiver.{0} Q] [∀ i j : Q, Fintype (i ⟶ j)]

local instance multiplicityOppositeVertices {X : Type} [Fintype X] : Fintype Xᵒᵖ :=
  Fintype.ofEquiv X Opposite.equivToOpposite
local instance multiplicityOppositeArrows (i j : Qᵒᵖ) : Fintype (i ⟶ j) := by
  change Fintype (j.unop ⟶ i.unop)ᵒᵖ
  infer_instance

theorem circ_two_le_of_stable_negative_target {height : Q → ℕ} (hQ : IsAcyclicBy height)
    {a b : Q → ℕ}
    (hstable : ∃ B : CoordRep ℂ Q b, IsDimensionStable (leftEulerWeight a) B)
    (hneg : eulerForm Q (fun i ↦ (b i : ℤ)) (fun i ↦ (b i : ℤ)) < 0) :
    2 ≤ circ ℂ a b := by
  classical
  have hD (c : Q → ℕ) := Spanning.determinantalSpanning_charZero_of_acyclic (k := ℂ) c hQ
  have hDop (c : Qᵒᵖ → ℕ) := Spanning.determinantalSpanning_charZero_of_acyclic
    (k := ℂ) c (isAcyclicBy_opposite hQ)
  obtain ⟨tau, A, B, hB, hs, _, _⟩ := exists_stable_schofield_nonvanishing hstable
  have hpos := circ_pos_of_stable (hD a) B hB
  have hnotone : circ ℂ a b ≠ 1 := by
    intro h1
    have hF := reciprocalFultonAt_of_determinantalSpanning_acyclic hQ hD hDop a b h1
    have hR := circleReciprocityInput_of_determinantalSpanning_acyclic hQ hD hDop
    have hray (M : ℕ) (hM : 0 < M) :
        Module.finrank ℂ (semiInvariants ℂ b (M • leftEulerWeight a)) = 1 := by
      have hh := hF M hM
      rwa [hR, coordLeftEulerWeight_nsmul] at hh
    let := stable_rigid_of_one_dimensional_character_ray (hD b) tau A B hB hs hray
    have hself := finrank_homSpace_sub_finrank_extSpace B B
    simp only [Module.finrank_zero_of_subsingleton, Module.finrank_pi_fintype,
      Module.finrank_self] at hself
    have hn : (0 : ℤ) ≤ Module.finrank ℂ (homSpace B B) := by positivity
    have hdim : eulerForm Q (fun i ↦ (b i : ℤ)) (fun i ↦ (b i : ℤ)) =
        Module.finrank ℂ (homSpace B B) := by simpa using hself.symm
    lia
  lia

theorem source_ray_multiplicity_le_circ_sub_one {height : Q → ℕ} (hQ : IsAcyclicBy height)
    {a b a0 : Q → ℕ} {t : ℕ} (ht : 0 < t) (ha : a = t • a0)
    (hstable : ∃ A : CoordRep ℂ Q a, IsDimensionStable (eulerWeightRight b) A)
    (hneg : eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (a i : ℤ)) < 0) :
    t ≤ circ ℂ a b - 1 := by
  classical
  let aop : Qᵒᵖ → ℕ := fun i ↦ a i.unop
  let bop : Qᵒᵖ → ℕ := fun i ↦ b i.unop
  let a0op : Qᵒᵖ → ℕ := fun i ↦ a0 i.unop
  have hdim : aop = t • a0op := by
    ext i
    simpa only [aop, a0op, Pi.smul_apply] using congrFun ha i.unop
  obtain ⟨A, hA⟩ := hstable
  have hw : (fun i : Qᵒᵖ ↦ -eulerWeightRight b i.unop) = leftEulerWeight bop :=
    funext fun i ↦ (leftEulerWeight_op b i).symm
  have hAop : IsDimensionStable (leftEulerWeight bop) (opCoordRep A) :=
    hw ▸ isDimensionStable_opCoordRep hA
  have hst : ∃ B : CoordRep ℂ Qᵒᵖ (t • a0op),
      IsDimensionStable (leftEulerWeight bop) B := hdim ▸ ⟨opCoordRep A, hAop⟩
  obtain ⟨A0, hA0⟩ := exists_stable_of_stable_nsmul ht hst
  have hscale : eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (a i : ℤ)) =
      (t : ℤ) ^ 2 * eulerForm Q (fun i ↦ (a0 i : ℤ)) (fun i ↦ (a0 i : ℤ)) := by
    rw [ha]
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
    rw [eulerForm_mul_left, eulerForm_mul_right]
    ring
  have hneg0 : eulerForm Q (fun i ↦ (a0 i : ℤ)) (fun i ↦ (a0 i : ℤ)) < 0 := by
    rw [hscale] at hneg
    exact neg_of_mul_neg_right hneg (sq_nonneg _)
  have hnegop : eulerForm Qᵒᵖ (fun i ↦ (a0op i : ℤ)) (fun i ↦ (a0op i : ℤ)) < 0 := by
    simpa only [a0op, eulerForm_opposite_nat] using hneg0
  have hbase := circ_two_le_of_stable_negative_target (isAcyclicBy_opposite hQ)
    ⟨A0, hA0⟩ hnegop
  have hD := Spanning.determinantalSpanning_charZero_of_acyclic
    (k := ℂ) bop (isAcyclicBy_opposite hQ)
  have hgrow := circ_ray_dimension_bound hD (by lia : 0 < circ ℂ bop a0op) t
  have hcoeff : circ ℂ bop (t • a0op) = circ ℂ a b := by
    rw [← hdim]
    exact circ_opposite_of_acyclic hQ a b
  rw [hcoeff] at hgrow
  have hm : t ≤ t * (circ ℂ bop a0op - 1) := by
    simpa only [mul_one] using Nat.mul_le_mul_left t (by lia : 1 ≤ circ ℂ bop a0op - 1)
  lia

end Quiver.RepSpace.Reduction
