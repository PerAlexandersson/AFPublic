/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-! # The common fixed field of automorphisms of an algebraically closed extension -/

public section

namespace IsAlgClosed

private theorem extend_automorphism {k K A : Type} [Field k] [Field K] [CommRing A]
    [IsDomain A] [Algebra k K] [Algebra A K] [Module.IsTorsionFree A K] [IsAlgClosure A K]
    (j : k →+* A) (hj : ∀ a, algebraMap A K (j a) = algebraMap k K a)
    (e : A ≃+* A) (he : ∀ a, e (j a) = j a) :
    ∃ σ : K ≃ₐ[k] K, ∀ a, σ (algebraMap A K a) = algebraMap A K (e a) := by
  let g := IsAlgClosure.equivOfEquiv K K e
  let σ : K ≃ₐ[k] K :=
    { toRingEquiv := g
      commutes' := fun a ↦ by
        change g (algebraMap k K a) = algebraMap k K a
        rw [← hj a]
        exact (IsAlgClosure.equivOfEquiv_algebraMap K K e (j a)).trans
          (congrArg (algebraMap A K) (he a)) }
  exact ⟨σ, IsAlgClosure.equivOfEquiv_algebraMap K K e⟩

open MvPolynomial in
private theorem isAlgebraic_of_fixed {k K : Type} [Field k] [Field K] [IsAlgClosed K]
    [Algebra k K] (x : K) (h : ∀ σ : K ≃ₐ[k] K, σ x = x) : IsAlgebraic k x := by
  classical
  by_contra ht
  have hs : AlgebraicIndepOn k id ({x} : Set K) :=
    (algebraicIndependent_singleton_iff (⟨x, by simp⟩ : ({x} : Set K))).mpr ht
  obtain ⟨s, hxs, hb⟩ := exists_isTranscendenceBasis_superset hs
  let v : s → K := Subtype.val
  let i : s := ⟨x, hxs (by simp)⟩
  let A := Algebra.adjoin k (Set.range v)
  let f : MvPolynomial s k ≃ₐ[k] A := hb.1.aevalEquiv
  let a (c : k) : MvPolynomial s k →ₐ[k] MvPolynomial s k :=
    aeval fun j : s ↦ X j + C (if j = i then c else 0)
  have ha (c : k) : (a c).comp (a (-c)) = AlgHom.id k (MvPolynomial s k) := by
    apply MvPolynomial.algHom_ext
    intro j
    by_cases hj : j = i
    · subst j
      simp [a, MvPolynomial.algebraMap_eq, add_assoc]
    · simp [a, hj]
  let t := AlgEquiv.ofAlgHom (a 1) (a (-1)) (ha 1) (by simpa only [neg_neg] using ha (-1))
  let e := f.symm.trans (t.trans f)
  let : IsAlgClosure A K := isAlgClosure_of_transcendence_basis _ hb
  obtain ⟨σ, hσ⟩ := extend_automorphism (K := K) (algebraMap k A) (fun _ ↦ rfl)
    e.toRingEquiv e.commutes
  have he : e (f (X i)) = f (X i + C 1) := by
    change f (a 1 (f.symm (f (X i)))) = _
    rw [f.symm_apply_apply]
    simp [a]
  have hf (p : MvPolynomial s k) : algebraMap A K (f p) = aeval v p :=
    hb.1.algebraMap_aevalEquiv p
  have hmove := hσ (f (X i))
  change σ (algebraMap A K (f (X i))) = algebraMap A K (e (f (X i))) at hmove
  simp only [hf, he, map_add, aeval_X, map_one] at hmove
  change σ x = x + 1 at hmove
  have h1 : x + 1 = x + 0 := (hmove.symm.trans (h σ)).trans (add_zero x).symm
  exact one_ne_zero (add_left_cancel h1)

/-- In characteristic zero, the elements fixed by all automorphisms of an algebraically
closed extension over the base field are the base scalars. -/
theorem fixed_scalars {k K : Type} [Field k] [CharZero k] [Field K] [IsAlgClosed K]
    [Algebra k K] (x : K) (h : ∀ σ : K ≃ₐ[k] K, σ x = x) :
    x ∈ Set.range (algebraMap k K) := by
  let L := algebraicClosure k K
  let z : L := ⟨x, mem_algebraicClosure_iff.mpr (isAlgebraic_of_fixed x h)⟩
  let : IsGalois k L := ⟨⟩
  suffices z ∈ Set.range (algebraMap k L) by
    obtain ⟨b, hb⟩ := this
    exact ⟨b, congrArg Subtype.val hb⟩
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed z).mpr
  intro τ
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis L K
  let v : s → K := Subtype.val
  let A := Algebra.adjoin L (Set.range v)
  let f : MvPolynomial s L ≃ₐ[L] A := hs.1.aevalEquiv
  let t := MvPolynomial.mapEquiv s τ.toRingEquiv
  let e := f.toRingEquiv.symm.trans (t.trans f.toRingEquiv)
  have he (a : L) : e (algebraMap L A a) = algebraMap L A (τ a) := by
    change f (t (f.symm (algebraMap L A a))) = _
    have hf : f.symm (algebraMap L A a) = MvPolynomial.C a := f.symm.commutes a
    rw [hf, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
    exact f.commutes (τ a)
  let : IsAlgClosure A K := isAlgClosure_of_transcendence_basis _ hs
  obtain ⟨σ, hσ⟩ := extend_automorphism (K := K) ((algebraMap L A).comp (algebraMap k L))
    (fun _ ↦ rfl) e (fun b ↦ by rw [RingHom.comp_apply, he, τ.commutes])
  have hz := (hσ (algebraMap L A z)).trans (congrArg (algebraMap A K) (he z))
  change σ x = (τ z : K) at hz
  exact Subtype.ext (hz.symm.trans (h σ))

end IsAlgClosed
