/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PolarizationCoefficients
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic

/-!
# Polarization in independent variable blocks

## Main declarations

* `fold_blockPolarization`: the diagonal specialization is the product of block factorials
  times the original block homogeneous component.
* `normalizedBlockPolarization_homogeneous`, `fold_normalizedBlockPolarization`: in
  characteristic zero the multilinear polynomial recovers that component exactly.

This is the coefficient part of worksheet A2, SVdB arXiv:math/9907174v1,
proof of Theorem 2.3. The copy maps are explicit; their two identities below are
coordinate identities, not external invariant-theory assumptions.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial

variable {R σ I τ : Type*} [CommSemiring R] [Fintype I]
variable (δ : I → ℕ) (block : σ → I)

/-- A finite block multidegree as a finitely supported exponent vector. -/
def blockDegree : I →₀ ℕ := Finsupp.onFinset Finset.univ δ (by simp)

@[simp] theorem blockDegree_apply (i : I) : blockDegree δ i = δ i := rfl

/-- One degree in every arrow copy. -/
def copyDegree : (Σ i, Fin (δ i)) →₀ ℕ :=
  sigmaExponent (fun i ↦ squarefreeExponent (Fin (δ i)))

@[simp] theorem copyDegree_apply (x : Σ i, Fin (δ i)) : copyDegree δ x = 1 := by
  cases x
  simp [copyDegree]

/-- Replace a variable by the sum of its independent copies. -/
def copyExpansion (lift : ∀ x : σ, Fin (δ (block x)) → τ) :
    MvPolynomial σ R →ₐ[R] MvPolynomial τ R :=
  MvPolynomial.aeval (fun x ↦ ∑ j, X (lift x j))

/-- The component linear in every copy block. -/
def blockPolarization (tag : τ → Σ i, Fin (δ i))
    (lift : ∀ x : σ, Fin (δ (block x)) → τ) (p : MvPolynomial σ R) :
    MvPolynomial τ R :=
  weightedHomogeneousComponent (fun x ↦ Finsupp.single (tag x) 1) (copyDegree δ)
    (copyExpansion δ block lift p)

/-- The polarization really has one degree in each copy block. -/
theorem blockPolarization_homogeneous (tag : τ → Σ i, Fin (δ i))
    (lift : ∀ x : σ, Fin (δ (block x)) → τ) (p : MvPolynomial σ R) :
    (blockPolarization δ block tag lift p).IsWeightedHomogeneous
      (fun x ↦ Finsupp.single (tag x) 1) (copyDegree δ) :=
  weightedHomogeneousComponent_isWeightedHomogeneous _ _

/-- Tagging the copies and then folding the entries keeps their scalar copy variables. -/
def foldedTaggedSubstitution :
    MvPolynomial σ R →+* MvPolynomial (Σ i, Fin (δ i)) (MvPolynomial σ R) :=
  eval₂Hom (C.comp C) (fun x ↦
    ∑ j, monomial (Finsupp.single (⟨block x, j⟩ : Σ i, Fin (δ i)) 1) (X x))

omit [Fintype I] in
/-- Two explicit copy-coordinate identities identify the folded tagged polynomial. -/
theorem map_tagged_copyExpansion (tag : τ → Σ i, Fin (δ i))
    (lift : ∀ x : σ, Fin (δ (block x)) → τ) (fold : τ → σ)
    (htag : ∀ x j, tag (lift x j) = ⟨block x, j⟩)
    (hfold : ∀ x j, fold (lift x j) = x) (p : MvPolynomial σ R) :
    map (rename fold).toRingHom (taggedSubstitution tag (copyExpansion δ block lift p)) =
      foldedTaggedSubstitution δ block p := by
  have he : (map (rename (R := R) fold).toRingHom).comp
      ((taggedSubstitution (R := R) tag).comp (copyExpansion δ block lift).toRingHom) =
        foldedTaggedSubstitution (R := R) δ block := by
    refine MvPolynomial.ringHom_ext
      (fun c ↦ by simp [taggedSubstitution, copyExpansion, foldedTaggedSubstitution]) fun x ↦ ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      copyExpansion, aeval_X, map_sum, foldedTaggedSubstitution, eval₂Hom_X']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hx : taggedSubstitution tag (X (lift x j) : MvPolynomial τ R) =
        monomial (Finsupp.single (tag (lift x j)) 1) (X (lift x j)) := by
      simp [taggedSubstitution]
    rw [hx, map_monomial]
    simp [htag, hfold]
  exact RingHom.congr_fun he p

/-- After diagonal specialization, the block tags factor from the original monomial. -/
theorem foldedTaggedSubstitution_monomial (e : σ →₀ ℕ) (c : R) :
    foldedTaggedSubstitution δ block (monomial e c) =
      C (monomial e c) *
        ∏ i, (∑ j : Fin (δ i), X (⟨i, j⟩ : Σ i, Fin (δ i))) ^ (e.mapDomain block i) := by
  classical
  have hx (x : σ) : (∑ j : Fin (δ (block x)),
      monomial (Finsupp.single (⟨block x, j⟩ : Σ i, Fin (δ i)) 1) (X x)) =
      C (X x : MvPolynomial σ R) * ∑ j : Fin (δ (block x)), X ⟨block x, j⟩ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [C_mul_X_eq_monomial]
  rw [foldedTaggedSubstitution, eval₂Hom_monomial]
  simp_rw [hx, mul_pow]
  rw [Finsupp.prod_mul]
  have hc : e.prod (fun x n ↦ C (X x : MvPolynomial σ R) ^ n) =
      (C (e.prod (fun x n ↦ (X x : MvPolynomial σ R) ^ n)) :
        MvPolynomial (Σ i, Fin (δ i)) (MvPolynomial σ R)) := by
    simp only [Finsupp.prod, map_prod, map_pow]
  rw [hc, RingHom.comp_apply, ← mul_assoc, ← map_mul, ← monomial_eq]
  congr 1
  let L (i : I) : MvPolynomial (Σ i, Fin (δ i)) (MvPolynomial σ R) := ∑ j, X ⟨i, j⟩
  have hprod : (e.mapDomain block).prod (fun i n ↦ L i ^ n) =
      e.prod (fun x n ↦ L (block x) ^ n) :=
    Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
  exact hprod.symm.trans (Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _))

/-- The diagonal of the polarization is the factorial multiple of the requested component.
The formula also handles zero block degrees and empty copy sets. -/
theorem fold_blockPolarization (tag : τ → Σ i, Fin (δ i))
    (lift : ∀ x : σ, Fin (δ (block x)) → τ) (fold : τ → σ)
    (htag : ∀ x j, tag (lift x j) = ⟨block x, j⟩)
    (hfold : ∀ x j, fold (lift x j) = x) (p : MvPolynomial σ R) :
    rename fold (blockPolarization δ block tag lift p) =
      ((∏ i, (δ i).factorial : ℕ) : R) •
        weightedHomogeneousComponent (fun x ↦ Finsupp.single (block x) 1) (blockDegree δ) p := by
  classical
  have he : rename fold (blockPolarization δ block tag lift p) =
      (foldedTaggedSubstitution δ block p).coeff (copyDegree δ) := by
    rw [blockPolarization, ← taggedSubstitution_coeff]
    have hm := congrArg (fun q : MvPolynomial (Σ i, Fin (δ i)) (MvPolynomial σ R) ↦
      q.coeff (copyDegree δ)) (map_tagged_copyExpansion δ block tag lift fold htag hfold p)
    simpa only [coeff_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using hm
  rw [he]
  clear he
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [foldedTaggedSubstitution_monomial, coeff_C_mul]
    have hp : (monomial e c).IsWeightedHomogeneous
        (fun x ↦ Finsupp.single (block x) 1) (e.mapDomain block) :=
      isWeightedHomogeneous_monomial _ _ _ (weight_single_labels block e)
    rw [weightedHomogeneousComponent_of_mem hp]
    change monomial e c *
      (∏ i, (∑ j : Fin (δ i), X (⟨i, j⟩ : Σ i, Fin (δ i))) ^ (e.mapDomain block i)).coeff
        (copyDegree δ) = _
    rw [copyDegree, coeff_copyBlockPowers]
    have hd : (fun i ↦ e.mapDomain block i) = δ ↔ blockDegree δ = e.mapDomain block := by
      refine ⟨fun h ↦ Finsupp.ext fun i ↦ (congrFun h i).symm,
        fun h ↦ funext fun i ↦ (congrArg (fun f : I →₀ ℕ ↦ f i) h).symm⟩
    by_cases h : blockDegree δ = e.mapDomain block
    · rw [ite_eq_left (hd.mpr h), ite_eq_left h]
      rw [MvPolynomial.smul_eq_C_mul, map_natCast, mul_comm]
    · rw [ite_eq_right (not_congr hd |>.mpr h), ite_eq_right h, smul_zero, Nat.cast_zero, mul_zero]
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, smul_add]

section CharacteristicZero

variable {k : Type*} [Field k] [CharZero k]

/-- The scalar divided out by polarization is nonzero in characteristic zero. -/
theorem blockFactorial_ne_zero : ((∏ i, (δ i).factorial : ℕ) : k) ≠ 0 := by
  exact_mod_cast Finset.prod_ne_zero_iff.mpr (fun i _ ↦ Nat.factorial_ne_zero (δ i))

/-- Factorially normalized polarization. -/
def normalizedBlockPolarization (tag : τ → Σ i, Fin (δ i))
    (lift : ∀ x : σ, Fin (δ (block x)) → τ) (p : MvPolynomial σ k) : MvPolynomial τ k :=
  (((∏ i, (δ i).factorial : ℕ) : k)⁻¹) • blockPolarization δ block tag lift p

omit [CharZero k] in
/-- Normalization preserves multilinearity in every copy. -/
theorem normalizedBlockPolarization_homogeneous (tag : τ → Σ i, Fin (δ i))
    (lift : ∀ x : σ, Fin (δ (block x)) → τ) (p : MvPolynomial σ k) :
    (normalizedBlockPolarization δ block tag lift p).IsWeightedHomogeneous
      (fun x ↦ Finsupp.single (tag x) 1) (copyDegree δ) := by
  rw [normalizedBlockPolarization, MvPolynomial.smul_eq_C_mul]
  exact (blockPolarization_homogeneous δ block tag lift p).C_mul _

/-- The normalized multilinear polynomial recovers the original homogeneous component. -/
theorem fold_normalizedBlockPolarization (tag : τ → Σ i, Fin (δ i))
    (lift : ∀ x : σ, Fin (δ (block x)) → τ) (fold : τ → σ)
    (htag : ∀ x j, tag (lift x j) = ⟨block x, j⟩)
    (hfold : ∀ x j, fold (lift x j) = x) (p : MvPolynomial σ k) :
    rename fold (normalizedBlockPolarization δ block tag lift p) =
      weightedHomogeneousComponent (fun x ↦ Finsupp.single (block x) 1) (blockDegree δ) p := by
  rw [normalizedBlockPolarization, map_smul,
    fold_blockPolarization δ block tag lift fold htag hfold, smul_smul,
    inv_mul_cancel₀ (blockFactorial_ne_zero (k := k) δ), one_smul]

end CharacteristicZero

end Quiver.RepSpace.Spanning
