/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Algebra for the reduced form of core lemma 1

## Main declarations

* `MvPolynomial.squarefree_eval₂_of_squarefree_specializations`: squarefree nonzero
  constant-field fibres imply squarefreeness at any extension-field point where the fibre
  is nonzero.
* `Quiver.RepSpace.exists_nsmul_of_eulerWeightRight_eq_nsmul`: the acyclic Euler matrix
  reflects divisibility of dimension vectors by positive integers.

Source: companion `core-lemma-1`. The squarefreeness argument uses finite coefficient
specialization over an algebraically closed field, avoiding the incidence argument when
squarefreeness of every nonzero unit section is already available.
-/

public section

noncomputable section

namespace MvPolynomial

variable {k K σ τ : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]

private theorem exists_specialization (S : Subalgebra k K) (hS : S.FG) :
    Nonempty (S →ₐ[k] k) := by
  let : Algebra.FiniteType k S := S.fg_iff_finiteType.mp hS
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let : m.IsMaximal := hm
  let : Field (S ⧸ m) := Ideal.Quotient.field m
  let : Module.Finite k (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (S ⧸ m)
  exact ⟨(IsAlgClosed.lift : (S ⧸ m) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k m)⟩

/-- Squarefree constant-field fibres stay squarefree at extension-field points, provided
that the fibre is nonzero. A hypothetical square factor and its cofactor descend to a
finitely generated coefficient algebra; inverses preserve a nonconstant coefficient and
one nonzero cofactor coefficient under a closed-point specialization. -/
theorem squarefree_eval₂_of_squarefree_specializations [Finite τ]
    (P : MvPolynomial (σ ⊕ τ) k)
    (hP : ∀ y : τ → k,
      eval₂Hom C (Sum.elim X (fun j ↦ C (y j))) P ≠ 0 →
        Squarefree (eval₂Hom C (Sum.elim X (fun j ↦ C (y j))) P))
    (y : τ → K)
    (hy : eval₂Hom (algebraMap k _) (Sum.elim X (fun j ↦ C (y j))) P ≠ 0) :
    Squarefree (eval₂Hom (algebraMap k _) (Sum.elim X (fun j ↦ C (y j))) P) := by
  classical
  let := Fintype.ofFinite τ
  intro p hp
  by_contra hpu
  obtain ⟨q, hq⟩ := hp
  have hprod0 : p * p * q ≠ 0 := hq ▸ hy
  have hp0 : p ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hprod0)
  have hq0 : q ≠ 0 := right_ne_zero_of_mul hprod0
  have hpc : p ≠ C (p.coeff 0) := by
    intro h
    apply hpu
    rw [h]
    exact (show IsUnit (p.coeff 0) from isUnit_iff_ne_zero.mpr
      (fun hz ↦ hp0 (by rw [h, hz, map_zero]))).map C
  have hcoeff : (fun d ↦ p.coeff d) ≠ (fun d ↦ (C (p.coeff 0)).coeff d) := by
    exact fun h ↦ hpc (MvPolynomial.ext _ _ (congrFun h))
  obtain ⟨d, hd⟩ := Function.ne_iff.mp hcoeff
  have hd0 : d ≠ 0 := by
    intro h
    subst d
    simp at hd
  have hpd : p.coeff d ≠ 0 := by simpa [coeff_C_of_ne_zero hd0] using hd
  obtain ⟨e, hqe⟩ := exists_coeff_ne_zero hq0
  let s : Finset K := p.coeffs ∪ q.coeffs ∪ Finset.univ.image y ∪
    {(p.coeff d)⁻¹, (q.coeff e)⁻¹}
  let S : Subalgebra k K := Algebra.adjoin k (s : Set K)
  have hmem {z : K} (hz : z ∈ s) : z ∈ S := Algebra.subset_adjoin hz
  have hpS : ∃ p' : MvPolynomial σ S, map S.val.toRingHom p' = p := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    exact ⟨⟨c, hmem (by simp only [s, Finset.mem_union]; exact Or.inl (Or.inl
      (Or.inl hc)))⟩, rfl⟩
  have hqS : ∃ q' : MvPolynomial σ S, map S.val.toRingHom q' = q := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    exact ⟨⟨c, hmem (by simp only [s, Finset.mem_union]; exact Or.inl (Or.inl
      (Or.inr hc)))⟩, rfl⟩
  obtain ⟨p', hp'⟩ := hpS
  obtain ⟨q', hq'⟩ := hqS
  let y' : τ → S := fun j ↦ ⟨y j, hmem (by simp [s])⟩
  obtain ⟨v⟩ := exists_specialization S (Subalgebra.fg_adjoin_finset s)
  have hunit (r : MvPolynomial σ S) (i : σ →₀ ℕ)
      (hi : (r.coeff i : K) ≠ 0) (hinv : ((r.coeff i : K)⁻¹) ∈ S) :
      v (r.coeff i) ≠ 0 := by
    let z : S := ⟨(r.coeff i : K)⁻¹, hinv⟩
    have he : r.coeff i * z = 1 := by
      exact Subtype.ext (mul_inv_cancel₀ hi)
    have hv := congrArg v he
    intro h
    simp [h] at hv
  have hpd' : (p'.coeff d : K) = p.coeff d := by
    change S.val.toRingHom (p'.coeff d) = p.coeff d
    rw [← coeff_map, hp']
  have hqe' : (q'.coeff e : K) = q.coeff e := by
    change S.val.toRingHom (q'.coeff e) = q.coeff e
    rw [← coeff_map, hq']
  have hvp : v (p'.coeff d) ≠ 0 :=
    hunit p' d (hpd' ▸ hpd) (hpd' ▸ hmem (by simp [s]))
  have hvq : v (q'.coeff e) ≠ 0 :=
    hunit q' e (hqe' ▸ hqe) (hqe' ▸ hmem (by simp [s]))
  have hfactor :
      eval₂Hom (algebraMap k _) (Sum.elim X (fun j ↦ C (y' j))) P = p' * p' * q' := by
    apply map_injective S.val.toRingHom Subtype.val_injective
    have he : (map (σ := σ) S.val.toRingHom).comp
        (eval₂Hom (algebraMap k _) (Sum.elim X (fun j ↦ C (y' j)))) =
        eval₂Hom (algebraMap k _) (Sum.elim X (fun j ↦ C (y j))) := by
      ext a : 1
      · ext a : 1
        simp only [RingHom.comp_apply, eval₂Hom_C, algebraMap_apply, map_C]
        exact congrArg C (S.val.commutes a)
      · cases a <;> simp [y']
    simpa only [map_mul, hp', hq', ← RingHom.comp_apply, he] using hq
  have hspec : eval₂Hom C (Sum.elim X (fun j ↦ C (v (y' j)))) P =
      map v.toRingHom p' * map v.toRingHom p' * map v.toRingHom q' := by
    have he : (map (σ := σ) v.toRingHom).comp
        (eval₂Hom (algebraMap k _) (Sum.elim X (fun j ↦ C (y' j)))) =
        eval₂Hom C (Sum.elim X (fun j ↦ C (v (y' j)))) := by
      ext a : 1
      · ext a : 1
        simp only [RingHom.comp_apply, eval₂Hom_C, algebraMap_apply, map_C]
        exact congrArg C (v.commutes a)
      · cases a <;> simp
    have hmap := congrArg (map v.toRingHom) hfactor
    simpa only [← RingHom.comp_apply, he, map_mul] using hmap
  have hpv0 : map v.toRingHom p' ≠ 0 := by
    intro h
    apply hvp
    change v.toRingHom (p'.coeff d) = 0
    rw [← coeff_map, h]
    simp
  have hqv0 : map v.toRingHom q' ≠ 0 := by
    intro h
    apply hvq
    change v.toRingHom (q'.coeff e) = 0
    rw [← coeff_map, h]
    simp
  have hsquare := hP (fun j ↦ v (y' j)) (hspec ▸ mul_ne_zero (mul_ne_zero hpv0 hpv0) hqv0)
  have hu : IsUnit (map v.toRingHom p') := hsquare _ ⟨map v.toRingHom q', hspec⟩
  have hc := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
  have he := totalDegree_eq_zero_iff_eq_C.mp hc
  have he' := congrArg (fun r ↦ r.coeff d) he
  apply hvp
  change v.toRingHom (p'.coeff d) = 0
  simpa only [coeff_map, coeff_C_of_ne_zero hd0] using he'

end MvPolynomial

namespace Quiver.RepSpace

variable {Q : Type*} [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The triangular Euler matrix of an acyclic quiver reflects integral divisibility.
Consequently a primitive dimension vector has primitive right Euler character. -/
theorem exists_nsmul_of_eulerWeightRight_eq_nsmul {height : Q → ℕ}
    (hQ : IsAcyclicBy height) (β : Q → ℕ) (χ : Q → ℤ) (M : ℕ)
    (hweight : eulerWeightRight β = M • χ) : ∃ δ : Q → ℕ, β = M • δ := by
  classical
  have hdiv : ∀ i, M ∣ β i := by
    by_contra hn
    push Not at hn
    let S := Finset.univ.filter fun i ↦ ¬ M ∣ β i
    have hS : S.Nonempty := by obtain ⟨i, hi⟩ := hn; exact ⟨i, by simp [S, hi]⟩
    obtain ⟨i, hi, hmax⟩ := S.exists_max_image height hS
    have hd : (M : ℤ) ∣ ∑ j, (Fintype.card (i ⟶ j) : ℤ) * β j := by
      apply Finset.dvd_sum
      intro j _
      by_cases hj : M ∣ β j
      · exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hj) _
      · have hji := hmax j (by simp [S, hj])
        have : IsEmpty (i ⟶ j) := ⟨fun f ↦ by have := hQ i j ⟨f⟩; lia⟩
        simp
    have hw := congrFun hweight i
    simp only [eulerWeightRight_apply, Pi.smul_apply] at hw
    have hb : (M : ℤ) ∣ (β i : ℤ) := by
      have hm : (M : ℤ) ∣ (M : ℤ) * χ i := dvd_mul_right _ _
      convert hd.sub hm using 1
      lia
    exact (Finset.mem_filter.mp hi).2 (Int.natCast_dvd_natCast.mp hb)
  choose δ hδ using fun i ↦ hdiv i
  exact ⟨δ, funext fun i ↦ by simpa only [Pi.smul_apply, smul_eq_mul] using hδ i⟩

end Quiver.RepSpace
