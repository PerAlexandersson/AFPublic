/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCyclePaths
import Mathlib.Tactic
import AFPublic.Shared.RingTheory.MvPolynomial.FiniteIndependentQuotients
public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleRelations
import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleAlgebra
import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleCochains
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-! # Integral label products and simultaneous actual residue witnesses -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

namespace ResiduePolynomial

variable {σ τ K : Type*} [Field K]

/-- The pair-label quotient is a domain over the common algebraically closed field. -/
theorem pairIdeal_isPrime [IsAlgClosed K] {f : MvPolynomial σ K} {g : MvPolynomial τ K}
    (hf : Irreducible f) (hg : Irreducible g) : (pairIdeal f g).IsPrime := by
  let := Ideal.isPrime_span_singleton_of_prime hf.prime
  let := Ideal.isPrime_span_singleton_of_prime hg.prime
  have h := MvPolynomial.independentIdeal_isPrime (Ideal.span {f}) (Ideal.span {g})
  simpa only [MvPolynomial.independentIdeal, Ideal.map_span, Set.image_singleton,
    pairIdeal] using h

/-- A selected label divides the full test determinant, not just its reduced part. -/
theorem label_dvd_full_test {p : Pair} (D : TestDecomposition p)
    (labels : ∀ t, GeometricFactorLabels (D.test t).polynomial)
    (t : Fin D.count) (i : Fin (labels t).count) :
    (labels t).factor i ∣ atGeometricGenericTarget
      (determinantPolynomial (D.test t).indexing) := by
  classical
  have hdiv : (labels t).factor i ∣ atGeometricGenericTarget (D.test t).polynomial :=
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans (labels t).complete.symm.dvd
  have heq : atGeometricGenericTarget (determinantPolynomial (D.test t).indexing) =
      atGeometricGenericTarget (MvPolynomial.rename Sum.inl (D.test t).gcd) *
        atGeometricGenericTarget (D.test t).polynomial := by
    rw [(D.test t).factorization]
    simp only [atGeometricGenericTarget, atGenericTarget, map_mul]
  exact hdiv.trans (heq ▸ dvd_mul_left _ _)

/-- Finitely many edge witnesses on distinct pairs remain nonzero in the product
coordinate ring and have one simultaneous tuple. Opposite edges in a two-cycle
are allowed and are not assumed independent as functions. -/
theorem exists_simultaneous_component_values [IsAlgClosed K] {n : ℕ}
    (σ : Fin n → Type*) [∀ i, Finite (σ i)]
    (f : ∀ i, MvPolynomial (σ i) K) (hf : ∀ i, Irreducible (f i))
    (next : Fin n → Fin n) (hne : ∀ i, i ≠ next i)
    (P : ∀ i, MvPolynomial (σ i ⊕ σ (next i)) K)
    (hP : ∀ i, P i ∉ pairIdeal (f i) (f (next i))) :
    ∃ x : ∀ i, σ i → K,
      (∀ i, MvPolynomial.aeval (x i) (f i) = 0) ∧
      ∀ i, MvPolynomial.aeval (Sum.elim (x i) (x (next i))) (P i) ≠ 0 := by
  classical
  let I i : Ideal (MvPolynomial (σ i) K) := Ideal.span {f i}
  have hI i : (I i).IsPrime := Ideal.isPrime_span_singleton_of_prime (hf i).prime
  let J := MvPolynomial.finiteIndependentIdeal σ I
  let := MvPolynomial.finiteIndependentIdeal_isPrime σ I hI
  let F (i : Fin n) : MvPolynomial (Σ i, σ i) K :=
    MvPolynomial.rename (Sum.elim (Sigma.mk i) (Sigma.mk (next i))) (P i)
  have hF (i : Fin n) : F i ∉ J := by
    intro hi
    have he := (MvPolynomial.rename_mem_finiteIndependentIdeal_pair_iff σ I hI
      i (next i) (hne i) (P i)).mp hi
    apply hP i
    simpa only [I, MvPolynomial.independentIdeal, Ideal.map_span, Set.image_singleton,
      pairIdeal] using he
  obtain ⟨x, hx, hFx⟩ := MvPolynomial.exists_simultaneous_nonvanishing_mod_prime J F hF
  refine ⟨fun i a ↦ x ⟨i, a⟩, ?_, ?_⟩
  · intro i
    have hm : MvPolynomial.rename (Sigma.mk i) (f i) ∈ J :=
      (le_iSup (fun i ↦ (I i).map (MvPolynomial.rename (Sigma.mk i))) i)
        (Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp)))
    simpa only [MvPolynomial.aeval_rename, Function.comp_def] using hx _ hm
  · intro i
    have hfun : x ∘ Sum.elim (Sigma.mk i) (Sigma.mk (next i)) =
        Sum.elim (fun a ↦ x ⟨i, a⟩) (fun a ↦ x ⟨next i, a⟩) := by
      funext a
      cases a <;> rfl
    simpa only [F, MvPolynomial.aeval_rename, hfun] using hFx i

end ResiduePolynomial

open Quiver.RepSpace

end StretchedLRFiniteness.Skeleton
