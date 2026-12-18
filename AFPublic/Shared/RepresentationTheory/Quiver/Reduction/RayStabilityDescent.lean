/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RingTheory.MvPolynomial.ProductDimension
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Connectivity
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.DirectSum
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeOrder
import AFPublic.Shared.RepresentationTheory.Quiver.FixedDivisor.EqualDimensional
public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Closed
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalStability
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-! # Stability descends along a dimension ray -/

public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k : Type*} [Field k] [IsAlgClosed k]
variable {Q : Type} [Fintype Q] [Quiver Q] [∀ i j : Q, Finite (i ⟶ j)]

omit [Quiver Q] [∀ i j : Q, Finite (i ⟶ j)] in
/-- Weight is linear under repetition of the dimension. -/
theorem weight_nsmul_dimension (θ : Q → ℤ) (d : Q → ℕ) (t : ℕ) :
    weight θ (t • d) = (t : ℤ) * weight θ d := by
  simp only [weight, Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

omit [Quiver Q] [∀ i j : Q, Finite (i ⟶ j)] in
/-- Weight is linear under repetition of the character. -/
theorem weight_nsmul_character (θ : Q → ℤ) (d : Q → ℕ) (t : ℕ) :
    weight (t • θ) d = (t : ℤ) * weight θ d := by
  simp only [weight, Pi.smul_apply, nsmul_eq_mul, Finset.mul_sum, mul_assoc]

omit [IsAlgClosed k] [∀ i j : Q, Finite (i ⟶ j)] in
/-- Positive character scaling is distinct from scaling the representation dimension. -/
theorem isDimensionStable_nsmul_character_iff {d : Q → ℕ} (θ : Q → ℤ)
    (A : CoordRep k Q d) {t : ℕ} (ht : 0 < t) :
    IsDimensionStable (t • θ) A ↔ IsDimensionStable θ A := by
  have ht' : (0 : ℤ) < t := by exact_mod_cast ht
  constructor
  · rintro ⟨hd, hw, hs⟩
    refine ⟨hd, ?_, ?_⟩
    · rw [weight_nsmul_character] at hw
      exact (mul_eq_zero.mp hw).resolve_left (ne_of_gt ht')
    · intro e he hed hsub
      have hh := hs e he hed hsub
      rw [weight_nsmul_character] at hh
      exact (mul_lt_mul_iff_right₀ ht').mp (by simpa [mul_comm] using hh)
  · rintro ⟨hd, hw, hs⟩
    refine ⟨hd, by rw [weight_nsmul_character, hw, mul_zero], ?_⟩
    intro e he hed hsub
    rw [weight_nsmul_character]
    exact mul_neg_of_pos_of_neg ht' (hs e he hed hsub)

/-- Actual direct sums of a minimizing pair suffice; no family of direct sums is needed. -/
theorem genericExt_nsmul_eq_zero {d e : Q → ℕ} (h : genericExt d e k = 0)
    (m n : ℕ) : genericExt (m • d) (n • e) k = 0 := by
  obtain ⟨A, B, _, hE⟩ := exists_pair_finrank_homSpace_extSpace_eq d e k
  have hrep := finrank_extSpace_repeated A B m n
  rw [hE, h, mul_zero] at hrep
  have hle := genericExt_le_of_finrank
    (α := m • d) (β := n • e)
    (piRep (fun _ : Fin m ↦ A)) (piRep (fun _ : Fin n ↦ B))
    (fun i ↦ by simp [Module.finrank_pi_fintype])
    (fun i ↦ by simp [Module.finrank_pi_fintype])
  lia

/-- Failure of stability everywhere forces a single nonnegative-weight proper dimension
to occur in every representation. This is the finite closed-cover step. -/
theorem exists_universal_destabilizing_dimension {d : Q → ℕ} {θ : Q → ℤ}
    (hd : d ≠ 0) (hw : weight θ d = 0)
    (hno : ¬ ∃ A : CoordRep k Q d, IsDimensionStable θ A) :
    ∃ e : Q → ℕ, e ≠ 0 ∧ e ≠ d ∧ e ≤ d ∧ 0 ≤ weight θ e ∧
      ∀ A : CoordRep k Q d, HasSubrepOfDim A e := by
  classical
  let _ := AlgebraicGeometry.affineZariskiTopology k (RepVar d)
  let D := ∀ v, Fin (d v + 1)
  let Bad := {e : D // (fun v ↦ (e v).val) ≠ 0 ∧
    (fun v ↦ (e v).val) ≠ d ∧ 0 ≤ weight θ (fun v ↦ (e v).val)}
  let Z (e : Bad) : Set (RepVar d → k) :=
    {x | HasSubrepOfDim ((arrowCoords d d k).symm x) (fun v ↦ (e.val v).val)}
  have hcover : (Set.univ : Set (RepVar d → k)) ⊆
      ⋃₀ (↑(Finset.univ.image Z) : Set (Set (RepVar d → k))) := by
    intro x _
    have hbad : ∃ e : Q → ℕ, e ≠ 0 ∧ e ≠ d ∧
        HasSubrepOfDim ((arrowCoords d d k).symm x) e ∧ 0 ≤ weight θ e := by
      by_contra! hn'
      exact hno ⟨_, hd, hw, hn'⟩
    obtain ⟨e, he0, hed, ⟨K, hK⟩, hew⟩ := hbad
    have hle (v : Q) : e v ≤ d v := by
      rw [← hK v]
      simpa using Submodule.finrank_le (K.carrier v)
    let b : Bad := ⟨fun v ↦ ⟨e v, by have := hle v; lia⟩, he0, hed, hew⟩
    exact Set.mem_sUnion.mpr ⟨Z b, by simp, ⟨K, hK⟩⟩
  obtain ⟨T, hT, hsub⟩ := isIrreducible_iff_sUnion_isClosed.mp
    AlgebraicGeometry.isIrreducible_affineZariski_univ (Finset.univ.image Z)
    (by
      intro T hT
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hT
      exact isClosed_setOf_hasSubrepOfDim _ _) hcover
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hT
  refine ⟨_, e.property.1, e.property.2.1, ?_, e.property.2.2, ?_⟩
  · intro v
    have := (e.val v).isLt
    lia
  · intro A
    have hA := hsub (Set.mem_univ (arrowCoords d d k A))
    change HasSubrepOfDim ((arrowCoords d d k).symm (arrowCoords d d k A)) _ at hA
    exact (arrowCoords d d k).symm_apply_apply A ▸ hA

/-- The universal bad subdimension has generic Ext zero against its complement. -/
theorem exists_destabilizing_ext_zero [CharZero k] {d : Q → ℕ} {θ : Q → ℤ}
    (hd : d ≠ 0) (hw : weight θ d = 0)
    (hno : ¬ ∃ A : CoordRep k Q d, IsDimensionStable θ A) :
    ∃ e f : Q → ℕ, e ≠ 0 ∧ f ≠ 0 ∧ d = e + f ∧
      0 ≤ weight θ e ∧ genericExt e f k = 0 := by
  obtain ⟨e, he0, hed, hle, hew, hall⟩ :=
    exists_universal_destabilizing_dimension hd hw hno
  have hsum : d = e + (d - e) := by
    ext v
    have := hle v
    simp only [Pi.add_apply, Pi.sub_apply]
    lia
  refine ⟨e, d - e, he0, ?_, hsum, hew, ?_⟩
  · intro hz
    apply hed
    simpa [hz] using hsum.symm
  · apply forall_hasSubrepOfDim_iff_genericExt_eq_zero.mp
    have hdim : d = (fun i ↦ e i + (d - e) i) := hsum
    exact hdim ▸ hall

/-- Stability existence descends to every positive integral divisor of the dimension.
This is unconditional on moduli, determinant spanning, and stable-ray degree comparison. -/
theorem exists_stable_of_stable_nsmul [CharZero k] {d : Q → ℕ} {θ : Q → ℤ}
    {t : ℕ} (ht : 0 < t)
    (h : ∃ A : CoordRep k Q (t • d), IsDimensionStable θ A) :
    ∃ A : CoordRep k Q d, IsDimensionStable θ A := by
  classical
  obtain ⟨A, hA⟩ := h
  have ht' : (0 : ℤ) < t := by exact_mod_cast ht
  have hd : d ≠ 0 := fun hz ↦ hA.1 (by simp [hz])
  have hw : weight θ d = 0 := by
    have hh := hA.2.1
    rw [weight_nsmul_dimension] at hh
    exact (mul_eq_zero.mp hh).resolve_left (ne_of_gt ht')
  by_contra hn
  obtain ⟨e, f, he, hf, hsum, hew, hExt⟩ := exists_destabilizing_ext_zero hd hw hn
  have he' : t • e ≠ 0 := by
    intro hz
    apply he
    ext v
    have hh := congrFun hz v
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hh ⊢
    exact (Nat.mul_eq_zero.mp hh).resolve_left (Nat.ne_of_gt ht)
  have hproper : t • e ≠ t • d := by
    intro hz
    apply hf
    ext v
    have hh := congrFun hz v
    have hv := congrFun hsum v
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hh hv
    have hev : e v = d v := Nat.eq_of_mul_eq_mul_left ht hh
    change f v = 0
    lia
  have hExt' := genericExt_nsmul_eq_zero hExt t t
  have hall := forall_hasSubrepOfDim_iff_genericExt_eq_zero.mpr hExt'
  have hdim : (fun v ↦ (t • e) v + (t • f) v) = t • d := by
    rw [hsum, smul_add]
    rfl
  have hsub : HasSubrepOfDim A (t • e) :=
    (hdim ▸ hall : ∀ B : CoordRep k Q (t • d), HasSubrepOfDim B (t • e)) A
  have hneg := hA.2.2 _ he' hproper hsub
  rw [weight_nsmul_dimension] at hneg
  exact (not_lt_of_ge (mul_nonneg ht'.le hew)) hneg

end Quiver.RepSpace.Reduction

namespace Quiver.RepSpace.Reduction

open scoped Pointwise

variable {k Q : Type*} [Field k] [Fintype Q] [Quiver Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]

/-- The power is the span of all mixed products, not just individual polynomial powers. -/
theorem semiInvariants_pow_le (a : Q → ℕ) (θ : Q → ℤ) (t : ℕ) :
    semiInvariants k a θ ^ t ≤ semiInvariants k a (t • θ) := by
  induction t with
  | zero =>
    rw [pow_zero, zero_smul]
    exact Submodule.one_le.mpr one_mem_semiInvariants
  | succ t ih =>
    rw [pow_succ]
    apply Submodule.mul_le.mpr
    intro f hf g hg
    simpa only [add_nsmul, one_nsmul] using mul_mem_semiInvariants (ih hf) hg

/-- Product-space growth gives a linear bound for the full character ray. -/
theorem character_ray_dimension_bound {a : Q → ℕ} (hDS : DeterminantalSpanning k a)
    {θ : Q → ℤ} (hpos : 0 < Module.finrank k (semiInvariants k a θ)) (t : ℕ) :
    t * (Module.finrank k (semiInvariants k a θ) - 1) + 1 ≤
      Module.finrank k (semiInvariants k a (t • θ)) := by
  let _ := hDS.finiteDimensional θ
  let _ := hDS.finiteDimensional (t • θ)
  have hne : semiInvariants k a θ ≠ ⊥ := by
    intro hz
    rw [hz, finrank_bot] at hpos
    lia
  exact (MvPolynomial.mul_finrank_sub_one_add_one_le_finrank_pow _ hne t).trans
    (Submodule.finrank_mono (semiInvariants_pow_le a θ t))

/-- Target-dimension division obeys the full mixed-product coefficient bound. -/
theorem circ_ray_dimension_bound {a b : Q → ℕ} (hDS : DeterminantalSpanning k a)
    (hpos : 0 < circ k a b) (t : ℕ) :
    t * (circ k a b - 1) + 1 ≤ circ k a (t • b) := by
  unfold circ at *
  rw [eulerWeightRight_nsmul]
  exact character_ray_dimension_bound hDS hpos t

/-- A proper dimension divisor strictly decreases any coefficient greater than one.
Only generalized Fulton and mixed-product growth enter, not a stable-ray degree theorem. -/
theorem circ_divisor_strict_drop [IsAlgClosed k] [CharZero k]
    {a b : Q → ℕ} {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (hDS : DeterminantalSpanning k a) {t : ℕ} (ht : 2 ≤ t)
    (hpos : 0 < circ k a b) (hlarge : 1 < circ k a (t • b)) :
    2 ≤ circ k a b ∧ circ k a b < circ k a (t • b) ∧
      t ≤ circ k a (t • b) - 1 := by
  have hne : circ k a b ≠ 1 := by
    intro h1
    have hh := circ_nsmul_eq_one hQ hDS h1 (by lia : 0 < t)
    lia
  have hbase : 2 ≤ circ k a b := by lia
  have hbound := circ_ray_dimension_bound hDS hpos t
  have hsub : 1 ≤ circ k a b - 1 := by lia
  have hmul : t ≤ t * (circ k a b - 1) := by nlinarith
  refine ⟨hbase, ?_, by lia⟩
  have heq : circ k a b = (circ k a b - 1) + 1 := by lia
  nlinarith

end Quiver.RepSpace.Reduction
