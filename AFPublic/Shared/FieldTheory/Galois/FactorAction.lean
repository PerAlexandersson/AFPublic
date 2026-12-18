/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic
import AFPublic.Shared.FieldTheory.Galois.InvariantFactors
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.FieldTheory.Galois.Basic

/-!
# Transitivity on finite geometric factor sets

## Main declarations

* `MvPolynomial.isPretransitive_factorAction_of_irreducible`: irreducibility over a Galois
  fixed field implies transitivity on any finite complete set of distinct factors.

Source: companion, the paragraph before `core-lemma-3`. The extension and its Galois group
may be infinite. Finiteness of the factor set replaces finite dimensionality of the extension
in `exists_galois_map_associated_of_irreducible`.
-/

public section

namespace MvPolynomial

variable {σ F L I : Type*} [Field F] [Field L] [Algebra F L] [IsGalois F L]
  [Fintype I] [MulAction (L ≃ₐ[F] L) I]

/-- A finite complete equivariant set of distinct geometric factors is transitive. -/
theorem isPretransitive_factorAction_of_irreducible
    (P : MvPolynomial σ F) (hP : Irreducible P) (factor : I → MvPolynomial σ L)
    (hirr : ∀ i, Irreducible (factor i))
    (hsep : ∀ i j, Associated (factor i) (factor j) → i = j)
    (hcomplete : Associated (map (algebraMap F L) P) (∏ i, factor i))
    (hact : ∀ (g : L ≃ₐ[F] L) i, Associated (map g.toRingHom (factor i)) (factor (g • i))) :
    MulAction.IsPretransitive (L ≃ₐ[F] L) I := by
  classical
  refine ⟨fun i j ↦ ?_⟩
  let S : Finset I := Finset.univ.filter (fun a ↦ ∃ g : L ≃ₐ[F] L, g • i = a)
  let T : Finset (MvPolynomial σ L) := S.image factor
  have hmem (g : L ≃ₐ[F] L) : g • i ∈ S := by simp [S]
  have hfi : Function.Injective factor := fun a b hab ↦ hsep a b (hab ▸ Associated.refl _)
  have hTirr : ∀ r ∈ T, Irreducible r := by
    grind
  have hTsep : ∀ r ∈ T, ∀ s ∈ T, Associated r s → r = s := by
    grind
  have hTinv : ∀ (g : L ≃ₐ[F] L), ∀ r ∈ T,
      ∃ s ∈ T, Associated (map g.toRingHom r) s := by
    intro g r hr
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨h, rfl⟩ := (Finset.mem_filter.mp ha).2
    refine ⟨factor ((g * h) • i), Finset.mem_image.mpr ⟨_, hmem (g * h), rfl⟩, ?_⟩
    simpa only [mul_smul] using hact g (h • i)
  have hTd : (∏ r ∈ T, r) ∣ map (algebraMap F L) P := by
    have he : (∏ r ∈ T, r) = ∏ a ∈ S, factor a := by
      exact Finset.prod_image hfi.injOn
    rw [he]
    exact (Finset.prod_dvd_prod_of_subset S Finset.univ factor
      (Finset.subset_univ S)).trans hcomplete.symm.dvd
  obtain ⟨A, c, hA⟩ := exists_map_eq_smul_prod_of_invariant T
    (fun r hr ↦ (hTirr r hr).ne_zero) hTsep hTinv
  have hAT : Associated (map (algebraMap F L) A) (∏ r ∈ T, r) := by
    rw [hA, Units.smul_def, smul_eq_C_mul]
    exact associated_unit_mul_left _ _ (c.isUnit.map C)
  have hA₀ : map (algebraMap F L) A ≠ 0 :=
    hAT.ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr (fun r hr ↦ (hTirr r hr).ne_zero))
  obtain ⟨B, hB⟩ := hAT.dvd.trans hTd
  have hfixed (g : L ≃ₐ[F] L) (Q : MvPolynomial σ F) :
      map g.toRingHom (map (algebraMap F L) Q) = map (algebraMap F L) Q := by
    ext d
    simp [coeff_map]
  have hBfixed (g : L ≃ₐ[F] L) : map g.toRingHom B = B := by
    apply mul_left_cancel₀ hA₀
    calc
      map (algebraMap F L) A * map g.toRingHom B =
          map g.toRingHom (map (algebraMap F L) P) := by rw [hB, map_mul, hfixed]
      _ = map (algebraMap F L) A * B := (hfixed g P).trans hB
  have hdescent : ∃ B₀ : MvPolynomial σ F, map (algebraMap F L) B₀ = B := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro a ha
    obtain ⟨d, _, hd⟩ := mem_coeffs_iff.mp ha
    subst a
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro g
    simpa [coeff_map] using congrArg (fun Q ↦ Q.coeff d) (hBfixed g)
  obtain ⟨B₀, hB₀⟩ := hdescent
  have hfactor : P = A * B₀ := by
    apply map_injective (algebraMap F L) (algebraMap F L).injective
    rw [map_mul, hB₀]
    exact hB
  have hAnu : ¬ IsUnit A := by
    intro hu
    have hi : factor i ∈ T := Finset.mem_image.mpr ⟨i, by simpa using hmem 1, rfl⟩
    have hd := (Finset.dvd_prod_of_mem id hi).trans hAT.symm.dvd
    exact (hirr i).not_isUnit (isUnit_of_dvd_unit hd (hu.map (map (algebraMap F L))))
  have hBu : IsUnit B₀ := (hP.isUnit_or_isUnit hfactor).resolve_left hAnu
  have hPAT : Associated (map (algebraMap F L) P) (∏ r ∈ T, r) := by
    apply Associated.trans _ hAT
    rw [hfactor, map_mul]
    exact associated_mul_unit_left _ _ (hBu.map (map (algebraMap F L)))
  have hjd : factor j ∣ ∏ r ∈ T, r :=
    ((Finset.dvd_prod_of_mem factor (Finset.mem_univ j)).trans hcomplete.symm.dvd).trans hPAT.dvd
  obtain ⟨r, hr, hjr⟩ := (hirr j).prime.exists_mem_finset_dvd hjd
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
  have hja : j = a := hsep j a ((hirr j).associated_of_dvd (hirr a) hjr)
  obtain ⟨g, hg⟩ := (Finset.mem_filter.mp ha).2
  exact ⟨g, hg.trans hja.symm⟩

end MvPolynomial
