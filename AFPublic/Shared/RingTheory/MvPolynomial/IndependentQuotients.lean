/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic
import TauCeti.RingTheory.TensorProduct.IsDomain
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Quotients in independent polynomial variables -/

@[expose] public section

noncomputable section

namespace MvPolynomial

open scoped TensorProduct

variable {σ τ K : Type*} [Field K]

/-- Extend the two ideals into disjoint blocks of variables. -/
def independentIdeal (I : Ideal (MvPolynomial σ K)) (J : Ideal (MvPolynomial τ K)) :
    Ideal (MvPolynomial (σ ⊕ τ) K) :=
  I.map (rename Sum.inl) ⊔ J.map (rename Sum.inr)

variable (I : Ideal (MvPolynomial σ K)) (J : Ideal (MvPolynomial τ K))

/-- The first quotient embeds canonically into the quotient in both variable blocks. -/
def independentLeft : (MvPolynomial σ K ⧸ I) →ₐ[K]
    (MvPolynomial (σ ⊕ τ) K ⧸ independentIdeal I J) :=
  Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ K _).comp (rename Sum.inl))
    fun _ hp ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
      ((show I.map (rename Sum.inl) ≤ independentIdeal I J from le_sup_left)
        (Ideal.mem_map_of_mem (rename Sum.inl) hp))

/-- The second quotient embeds canonically into the quotient in both variable blocks. -/
def independentRight : (MvPolynomial τ K ⧸ J) →ₐ[K]
    (MvPolynomial (σ ⊕ τ) K ⧸ independentIdeal I J) :=
  Ideal.Quotient.liftₐ J ((Ideal.Quotient.mkₐ K _).comp (rename Sum.inr))
    fun _ hp ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
      ((show J.map (rename Sum.inr) ≤ independentIdeal I J from le_sup_right)
        (Ideal.mem_map_of_mem (rename Sum.inr) hp))

def toIndependent : (MvPolynomial σ K ⧸ I) ⊗[K] (MvPolynomial τ K ⧸ J) →ₐ[K]
    (MvPolynomial (σ ⊕ τ) K ⧸ independentIdeal I J) :=
  Algebra.TensorProduct.lift (independentLeft I J) (independentRight I J)
    (fun _ _ ↦ Commute.all _ _)

def independentEval : MvPolynomial (σ ⊕ τ) K →ₐ[K]
    (MvPolynomial σ K ⧸ I) ⊗[K] (MvPolynomial τ K ⧸ J) :=
  aeval (Sum.elim
    (fun i ↦ Algebra.TensorProduct.includeLeft (S := K) (B := MvPolynomial τ K ⧸ J)
      (Ideal.Quotient.mk I (X i)))
    (fun i ↦ Algebra.TensorProduct.includeRight (A := MvPolynomial σ K ⧸ I)
      (Ideal.Quotient.mk J (X i))))

private theorem independentEval_left (p : MvPolynomial σ K) :
    independentEval I J (rename Sum.inl p) =
      Algebra.TensorProduct.includeLeft (S := K) (Ideal.Quotient.mk I p) := by
  have h : (independentEval I J).comp (rename Sum.inl) =
      (Algebra.TensorProduct.includeLeft (S := K) (B := MvPolynomial τ K ⧸ J)).comp
        (Ideal.Quotient.mkₐ K I) := by
    ext i
    simp [independentEval]
  exact AlgHom.congr_fun h p

private theorem independentEval_right (p : MvPolynomial τ K) :
    independentEval I J (rename Sum.inr p) =
      Algebra.TensorProduct.includeRight (Ideal.Quotient.mk J p) := by
  have h : (independentEval I J).comp (rename Sum.inr) =
      Algebra.TensorProduct.includeRight.comp (Ideal.Quotient.mkₐ K J) := by
    ext i
    simp [independentEval]
  exact AlgHom.congr_fun h p

def fromIndependent : (MvPolynomial (σ ⊕ τ) K ⧸ independentIdeal I J) →ₐ[K]
    (MvPolynomial σ K ⧸ I) ⊗[K] (MvPolynomial τ K ⧸ J) :=
  Ideal.Quotient.liftₐ _ (independentEval I J) (by
    change I.map (rename Sum.inl) ⊔ J.map (rename Sum.inr) ≤ RingHom.ker (independentEval I J)
    refine sup_le (Ideal.map_le_iff_le_comap.mpr fun p hp ↦ ?_)
      (Ideal.map_le_iff_le_comap.mpr fun p hp ↦ ?_)
    · change independentEval I J (rename Sum.inl p) = 0
      rw [independentEval_left, Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
    · change independentEval I J (rename Sum.inr p) = 0
      rw [independentEval_right, Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero])

set_option backward.isDefEq.respectTransparency false in
/-- The product coordinate ring is the tensor product of its factor coordinate rings. -/
def independentQuotientEquiv : (MvPolynomial (σ ⊕ τ) K ⧸ independentIdeal I J) ≃ₐ[K]
    (MvPolynomial σ K ⧸ I) ⊗[K] (MvPolynomial τ K ⧸ J) :=
  AlgEquiv.ofAlgHom (fromIndependent I J) (toIndependent I J)
    (by
      apply Algebra.TensorProduct.ext
      · ext p
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
        simp [toIndependent, independentLeft, fromIndependent, independentEval_left]
      · ext q
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
        simp [toIndependent, independentRight, fromIndependent, independentEval_right])
    (by
      apply Ideal.Quotient.algHom_ext
      ext i
      cases i <;> simp [toIndependent, fromIndependent, independentEval,
        independentLeft, independentRight])

/-- Primeness of independent product components is algebraic, using algebraic
closedness of the common coefficient field. No smoothness assumption is needed. -/
theorem independentIdeal_isPrime [IsAlgClosed K] [I.IsPrime] [J.IsPrime] :
    (independentIdeal I J).IsPrime :=
  (Ideal.Quotient.isDomain_iff_prime (I := independentIdeal I J)).mp
    ((independentQuotientEquiv I J).toRingEquiv.toMulEquiv.isDomain _)

set_option backward.isDefEq.respectTransparency false in
/-- Adding a proper independent factor does not kill a function on the first factor. -/
theorem independentLeft_injective [I.IsPrime] [J.IsPrime] :
    Function.Injective (independentLeft I J) := by
  have h (x : MvPolynomial σ K ⧸ I) : independentQuotientEquiv I J
      (independentLeft I J x) = Algebra.TensorProduct.includeLeft (S := K) x := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change independentEval I J (rename Sum.inl p) = _
    exact independentEval_left I J p
  intro x y heq
  apply Algebra.TensorProduct.includeLeft_injective (S := K)
    (algebraMap K (MvPolynomial τ K ⧸ J)).injective
  rw [← h, ← h, heq]

set_option backward.isDefEq.respectTransparency false in
/-- Adding a proper independent factor does not kill a function on the second factor. -/
theorem independentRight_injective [I.IsPrime] [J.IsPrime] :
    Function.Injective (independentRight I J) := by
  have h (x : MvPolynomial τ K ⧸ J) : independentQuotientEquiv I J
      (independentRight I J x) = Algebra.TensorProduct.includeRight x := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change independentEval I J (rename Sum.inr p) = _
    exact independentEval_right I J p
  intro x y heq
  apply Algebra.TensorProduct.includeRight_injective
    (algebraMap K (MvPolynomial σ K ⧸ I)).injective
  rw [← h, ← h, heq]

set_option backward.isDefEq.respectTransparency false in
/-- Exact contraction of the independent product ideal to its first coordinate block. -/
theorem rename_mem_independentIdeal_left_iff [I.IsPrime] [J.IsPrime]
    (p : MvPolynomial σ K) : rename Sum.inl p ∈ independentIdeal I J ↔ p ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
  change independentLeft I J (Ideal.Quotient.mk I p) = 0 ↔ Ideal.Quotient.mk I p = 0
  exact (independentLeft_injective I J).eq_iff' (map_zero _)

set_option backward.isDefEq.respectTransparency false in
/-- Exact contraction of the independent product ideal to its second coordinate block. -/
theorem rename_mem_independentIdeal_right_iff [I.IsPrime] [J.IsPrime]
    (p : MvPolynomial τ K) : rename Sum.inr p ∈ independentIdeal I J ↔ p ∈ J := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
  change independentRight I J (Ideal.Quotient.mk J p) = 0 ↔ Ideal.Quotient.mk J p = 0
  exact (independentRight_injective I J).eq_iff' (map_zero _)

end MvPolynomial
