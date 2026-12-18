/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.RayStabilityDescent

import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeOrder

import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Submodule
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.King
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EffectiveDecomposition
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Reciprocity
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Connectivity
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.DirectSum
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerBookkeeping
import AFPublic.Shared.RingTheory.MvPolynomial.ProductDimension
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Closed
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Generically
import AFPublic.Shared.RingTheory.MvPolynomial.BigradedSubalgebra
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-! # Proper generic weight-zero splits and complete-space multiplication -/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {Q k : Type} [Fintype Q] [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)]
variable [Field k] [IsAlgClosed k] [CharZero k]

omit [CharZero k] in
/-- If an effective nonzero dimension has no stable representative, one proper
weight-zero subdimension occurs in every representation. In particular it is
not just a subdimension of one chosen semistable representation. -/
theorem exists_proper_generalSub_of_no_stable {d : Q → ℕ} {θ : Q → ℤ}
    (hd : d ≠ 0) {s : MvPolynomial (RepVar d) k}
    (hs : s ∈ semiInvariants k d θ) (hs0 : s ≠ 0)
    (hnot : ¬ ∃ A : CoordRep k Q d, IsDimensionStable θ A) :
    ∃ e : Q → ℕ, e ≤ d ∧ e ≠ 0 ∧ e ≠ d ∧ weight θ e = 0 ∧ GeneralSub k e d := by
  classical
  by_contra! hfail
  let D := ∀ v, Fin (d v + 1)
  let Bad := {e : D // (fun v ↦ (e v).val) ≠ 0 ∧
    (fun v ↦ (e v).val) ≠ d ∧ weight θ (fun v ↦ (e v).val) = 0}
  have hbad (e : Bad) : MvPolynomial.Generically k fun x : RepVar d → k ↦
      ¬ HasSubrepOfDim ((arrowCoords d d k).symm x) (fun v ↦ (e.val v).val) := by
    have hng : ¬ GeneralSub k (fun v ↦ (e.val v).val) d :=
      hfail _ (fun v ↦ Nat.le_of_lt_succ (e.val v).isLt)
        e.property.1 e.property.2.1 e.property.2.2
    obtain ⟨A, hA⟩ := not_forall.mp
      (fun hall ↦ hng (generalSub_iff_forall_hasSubrepOfDim.mpr hall))
    apply MvPolynomial.generically_iff_exists_isOpen_nonempty.mpr
    refine ⟨_, (isClosed_setOf_hasSubrepOfDim _ _).isOpen_compl,
      ⟨arrowCoords d d k A, ?_⟩, fun _ hx ↦ hx⟩
    change ¬ HasSubrepOfDim ((arrowCoords d d k).symm (arrowCoords d d k A)) _
    exact ((arrowCoords d d k).symm_apply_apply A).symm ▸ hA
  have hfinite : ∀ t : Finset Bad, MvPolynomial.Generically k
      fun x : RepVar d → k ↦ ∀ e ∈ t,
        ¬ HasSubrepOfDim ((arrowCoords d d k).symm x) (fun v ↦ (e.val v).val) := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact MvPolynomial.Generically.of_forall (by simp)
    | @insert e t _ ih =>
      apply ((hbad e).and ih).mono
      intro x hx f hf
      rcases Finset.mem_insert.mp hf with hf | hf
      · subst f
        exact hx.1
      · exact hx.2 f hf
  have hopen : MvPolynomial.Generically k fun x : RepVar d → k ↦
      MvPolynomial.eval x s ≠ 0 := ⟨s, hs0, fun _ hx ↦ hx⟩
  obtain ⟨x, hxs, hx⟩ := (hopen.and (hfinite Finset.univ)).exists_point
  let A := (arrowCoords d d k).symm x
  have hA : MvPolynomial.eval (arrowCoords d d k A) s ≠ 0 := by
    simpa only [A, LinearEquiv.apply_symm_apply] using hxs
  obtain ⟨K, hK0, hKd, hKw⟩ := exists_proper_weight_zero_subrep_of_not_stable A hd
    (isSemistable_of_eval_ne_zero hs A hA) (weight_eq_zero_of_eval_ne_zero hs A hA)
    (fun h ↦ hnot ⟨A, h⟩)
  have hle (v : Q) : Module.finrank k (K.carrier v) ≤ d v := by
    simpa using Submodule.finrank_le (K.carrier v)
  let e : Bad := ⟨fun v ↦ ⟨Module.finrank k (K.carrier v), by have := hle v; lia⟩,
    hK0, hKd, hKw⟩
  exact hx e (Finset.mem_univ _) ⟨K, fun _ ↦ rfl⟩

/-- The generic weight-zero subdimension and its complement give two genuinely
smaller dimensions and an Ext-zero cut. This is the proper split consumed by recursion. -/
theorem exists_proper_genericExt_split_of_no_stable {d : Q → ℕ} {θ : Q → ℤ}
    (hd : d ≠ 0) {s : MvPolynomial (RepVar d) k}
    (hs : s ∈ semiInvariants k d θ) (hs0 : s ≠ 0)
    (hnot : ¬ ∃ A : CoordRep k Q d, IsDimensionStable θ A) :
    ∃ b c : Q → ℕ, b + c = d ∧ b ≠ 0 ∧ c ≠ 0 ∧
      weight θ b = 0 ∧ weight θ c = 0 ∧ genericExt b c k = 0 ∧
      (∑ v, b v) < ∑ v, d v ∧ (∑ v, c v) < ∑ v, d v := by
  classical
  obtain ⟨b, hbd, hb0, hbdne, hbw, hgen⟩ :=
    exists_proper_generalSub_of_no_stable hd hs hs0 hnot
  let c := d - b
  have hbc : b + c = d := by
    funext v
    exact Nat.add_sub_of_le (hbd v)
  have hc0 : c ≠ 0 := fun hz ↦ hbdne (by simpa only [hz, add_zero] using hbc)
  obtain ⟨x, hx⟩ := (show MvPolynomial.Generically k
    (fun x : RepVar d → k ↦ MvPolynomial.eval x s ≠ 0) from
      ⟨s, hs0, fun _ hx ↦ hx⟩).exists_point
  have hw : weight θ d = 0 := weight_eq_zero_of_eval_ne_zero hs
    ((arrowCoords d d k).symm x) (by simpa using hx)
  have hcw : weight θ c = 0 := by
    have he : weight θ (b + c) = weight θ b + weight θ c := by
      simp only [weight, Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]
    rw [hbc, hw, hbw, zero_add] at he
    exact he.symm
  have hext : genericExt b c k = 0 :=
    forall_hasSubrepOfDim_iff_genericExt_eq_zero.mp fun A ↦
      (hbc.symm ▸ hgen : GeneralSub k b (b + c)).forall_hasSubrepOfDim A
  have hsum : (∑ v, b v) + (∑ v, c v) = ∑ v, d v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ congrFun hbc v
  have hbp : 0 < ∑ v, b v := Nat.pos_of_ne_zero fun h ↦
    hb0 (funext fun v ↦ Finset.sum_eq_zero_iff.mp h v (Finset.mem_univ v))
  have hcp : 0 < ∑ v, c v := Nat.pos_of_ne_zero fun h ↦
    hc0 (funext fun v ↦ Finset.sum_eq_zero_iff.mp h v (Finset.mem_univ v))
  exact ⟨b, c, hbc, hb0, hc0, hbw, hcw, hext, by lia, by lia⟩

/-- The linear span of all products is the complete space at the sum character.
The generic target subdimension occurs at every point by Schofield closedness. -/
theorem semiInvariants_add_eq_mul_of_genericExt_zero
    (hS : SourceDeterminantalSpanningInput k Q) {a b d : Q → ℕ}
    (hb : eulerForm Q (fun v ↦ (a v : ℤ)) (fun v ↦ (b v : ℤ)) = 0)
    (hd : eulerForm Q (fun v ↦ (a v : ℤ)) (fun v ↦ (d v : ℤ)) = 0)
    (hExt : genericExt b d k = 0) :
    semiInvariants k a (eulerWeightRight (b + d)) =
      semiInvariants k a (eulerWeightRight b) *
        semiInvariants k a (eulerWeightRight d) := by
  classical
  let τb := schofieldIndexOfEulerZero a b hb
  let τd := schofieldIndexOfEulerZero a d hd
  let τ := schofieldIndexOfEulerZero a (b + d)
    (by rw [eulerForm_add_right_nat, hb, hd, add_zero])
  apply le_antisymm
  · rw [hS a (b + d) τ]
    apply Submodule.span_le.mpr
    rintro _ ⟨C, rfl⟩
    obtain ⟨K, hK⟩ := forall_hasSubrepOfDim_iff_genericExt_eq_zero.mpr hExt C
    obtain ⟨B, D, z, hz⟩ := schofieldPolyLeft_mul_of_subrep C K hK τ τb τd
    change schofieldPolyLeft τ C ∈ _
    rw [hz]
    exact Submodule.smul_mem _ (z : k) (Submodule.mul_mem_mul
      (schofieldPolyLeft_mem_semiInvariants τb B)
      (schofieldPolyLeft_mem_semiInvariants τd D))
  · apply Submodule.mul_le.mpr
    intro f hf g hg
    rw [eulerWeightRight_add]
    exact mul_mem_semiInvariants hf hg

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] [IsAlgClosed k] [CharZero k] in
/-- The multiplication map from a tensor product bounds product-space dimension. -/
theorem finrank_mul_le {a : Q → ℕ} (U V : Submodule k (MvPolynomial (RepVar a) k))
    [Module.Finite k U] [Module.Finite k V] :
    Module.finrank k ↥(U * V) ≤ Module.finrank k U * Module.finrank k V := by
  rw [← Submodule.mulMap_range]
  exact (LinearMap.finrank_range_le _).trans_eq Module.finrank_tensorProduct

/-- The upper product bound also holds when the parent space is zero. -/
theorem circ_add_le_mul_of_genericExt_zero {a b d : Q → ℕ}
    (hD : DeterminantalSpanning k a) (hS : SourceDeterminantalSpanningInput k Q)
    (hb : eulerForm Q (fun v ↦ (a v : ℤ)) (fun v ↦ (b v : ℤ)) = 0)
    (hd : eulerForm Q (fun v ↦ (a v : ℤ)) (fun v ↦ (d v : ℤ)) = 0)
    (hExt : genericExt b d k = 0) :
    circ k a (b + d) ≤ circ k a b * circ k a d := by
  have := hD.finiteDimensional (eulerWeightRight b)
  have := hD.finiteDimensional (eulerWeightRight d)
  unfold circ
  rw [semiInvariants_add_eq_mul_of_genericExt_zero hS hb hd hExt]
  exact finrank_mul_le _ _

/-- A generic weight-zero target split gives both the product upper bound and
an additive coefficient budget. Positivity of the parent forces positive children. -/
theorem circ_add_split_bounds {a b d : Q → ℕ}
    (hD : DeterminantalSpanning k a) (hS : SourceDeterminantalSpanningInput k Q)
    (hb : eulerForm Q (fun v ↦ (a v : ℤ)) (fun v ↦ (b v : ℤ)) = 0)
    (hd : eulerForm Q (fun v ↦ (a v : ℤ)) (fun v ↦ (d v : ℤ)) = 0)
    (hExt : genericExt b d k = 0) (hpos : 0 < circ k a (b + d)) :
    0 < circ k a b ∧ 0 < circ k a d ∧
      circ k a b + circ k a d ≤ circ k a (b + d) + 1 ∧
      circ k a (b + d) ≤ circ k a b * circ k a d := by
  have := hD.finiteDimensional (eulerWeightRight b)
  have := hD.finiteDimensional (eulerWeightRight d)
  have heq := semiInvariants_add_eq_mul_of_genericExt_zero hS hb hd hExt
  have hmul : circ k a (b + d) ≤ circ k a b * circ k a d := by
    unfold circ
    rw [heq]
    exact finrank_mul_le _ _
  have hbp : 0 < circ k a b := by nlinarith
  have hdp : 0 < circ k a d := by nlinarith
  refine ⟨hbp, hdp, ?_, hmul⟩
  have hb0 : semiInvariants k a (eulerWeightRight b) ≠ ⊥ := fun hz ↦ by
    rw [circ, hz, finrank_bot] at hbp
    exact hbp.false
  have hd0 : semiInvariants k a (eulerWeightRight d) ≠ ⊥ := fun hz ↦ by
    rw [circ, hz, finrank_bot] at hdp
    exact hdp.false
  have h := MvPolynomial.finrank_add_finrank_le_finrank_mul_add_one
    (semiInvariants k a (eulerWeightRight b)) (semiInvariants k a (eulerWeightRight d))
    hb0 hd0
  rwa [← heq] at h

end Quiver.RepSpace.Reduction
