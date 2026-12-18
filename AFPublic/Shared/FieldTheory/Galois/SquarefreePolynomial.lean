/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeFactor
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic
import AFPublic.Shared.RingTheory.MvPolynomial.ScalarDescent
import AFPublic.Shared.FieldTheory.Galois.InvariantFactors
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.FieldTheory.Galois.Basic

/-!
# Squarefreeness of an irreducible polynomial over a Galois extension

## Main declarations

* `MvPolynomial.squarefree_map_of_irreducible_of_isGalois`: distinct geometric factors
  already exhaust a base irreducible equation; their invariant product descends.

Source: companion `factors-lemma-2`, its primitive/geometric generic fiber argument.
The proof uses finite normalized factor support and coefficient retraction, rather than
assuming a geometric reducedness theorem. No finiteness of the Galois extension is needed.
-/

public section

noncomputable section

namespace MvPolynomial

variable {k L σ : Type*} [Field k] [Field L] [Algebra k L] [IsGalois k L]

set_option backward.isDefEq.respectTransparency false in
/-- An irreducible polynomial is geometrically squarefree over a Galois extension.
The product of distinct factors is invariant up to scalar and descends to a nonunit
divisor of the original irreducible polynomial, hence to the whole polynomial. -/
theorem squarefree_map_of_irreducible_of_isGalois {P : MvPolynomial σ k}
    (hP : Irreducible P) : Squarefree (map (algebraMap k L) P) := by
  classical
  let : NormalizedGCDMonoid (MvPolynomial σ L) := Classical.choice inferInstance
  let Q := map (algebraMap k L) P
  have hQ : Q ≠ 0 := fun hz ↦ hP.ne_zero
    (map_injective _ (algebraMap k L).injective (hz.trans (map_zero _).symm))
  have hQu : ¬ IsUnit Q := not_isUnit_map_of_irreducible _ (algebraMap k L).injective hP
  let S := (UniqueFactorizationMonoid.normalizedFactors Q).toFinset
  have hmem {f : MvPolynomial σ L} (hf : f ∈ S) :
      f ∈ UniqueFactorizationMonoid.normalizedFactors Q := Multiset.mem_toFinset.mp hf
  have hirr (f) (hf : f ∈ S) : Irreducible f :=
    UniqueFactorizationMonoid.irreducible_of_normalized_factor f (hmem hf)
  have hsep (f) (hf : f ∈ S) (g) (hg : g ∈ S) (hfg : Associated f g) : f = g :=
    UniqueFactorizationMonoid.mem_normalizedFactors_eq_of_associated (hmem hf) (hmem hg) hfg
  have hpair : (S : Set (MvPolynomial σ L)).Pairwise IsRelPrime := by
    intro f hf g hg hfg
    apply (hirr f hf).isRelPrime_iff_not_dvd.mpr
    intro hd
    exact hfg (hsep f hf g hg ((hirr f hf).associated_of_dvd (hirr g hg) hd))
  have hprod : (∏ f ∈ S, f) ∣ Q := by
    apply Finset.prod_dvd_of_isRelPrime hpair
    intro f hf
    exact UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (hmem hf)
  have hfix (g : L ≃ₐ[k] L) : map g.toRingHom Q = Q := by
    ext d
    simp only [Q, coeff_map]
    exact g.commutes _
  have hinv (g : L ≃ₐ[k] L) (f) (hf : f ∈ S) :
      ∃ q ∈ S, Associated (map g.toRingHom f) q := by
    have hi : Irreducible (map g.toRingHom f) :=
      (MulEquiv.irreducible_iff (mapEquiv σ g.toRingEquiv).toMulEquiv).mpr (hirr f hf)
    have hd := map_dvd (map g.toRingHom)
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (hmem hf))
    rw [hfix] at hd
    obtain ⟨q, hq, ha⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hQ hi hd
    exact ⟨q, Multiset.mem_toFinset.mpr hq, ha⟩
  obtain ⟨A, c, hA⟩ := exists_map_eq_smul_prod_of_invariant S
    (fun f hf ↦ (hirr f hf).ne_zero) hsep hinv
  have ha : Associated (map (algebraMap k L) A) (∏ f ∈ S, f) := by
    rw [hA, Units.smul_def, smul_eq_C_mul]
    exact associated_unit_mul_left _ _ (c.isUnit.map C)
  have hAd : A ∣ P := (map_dvd_map_iff_of_field (L := L) A P).mp (ha.dvd.trans hprod)
  have hAu : ¬ IsUnit A := by
    intro hu
    have hprodUnit : IsUnit (∏ f ∈ S, f) := ha.isUnit (hu.map (map (algebraMap k L)))
    obtain ⟨f, hf⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors hQ hQu
    have hfS : f ∈ S := Multiset.mem_toFinset.mpr hf
    exact (hirr f hfS).not_isUnit
      (isUnit_of_dvd_unit (Finset.dvd_prod_of_mem id hfS) hprodUnit)
  have hPA : Associated P A := (hP.dvd_iff.mp hAd).resolve_left hAu
  apply ((hPA.map (map (algebraMap k L))).trans ha).squarefree_iff.mpr
  exact Finset.squarefree_prod_of_pairwise_isCoprime hpair (fun f hf ↦ (hirr f hf).squarefree)

end MvPolynomial
