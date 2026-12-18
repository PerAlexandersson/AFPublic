/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic
public import Mathlib.FieldTheory.Galois.Basic

/-!
# Galois descent of invariant factors

## Main declarations

* `MvPolynomial.exists_map_eq_smul_prod_of_invariant`: the product of a finite invariant
  set of pairwise nonassociated nonzero polynomials descends up to a scalar.
* `MvPolynomial.exists_galois_map_associated_of_irreducible`: for a finite Galois extension,
  the Galois group acts transitively on the irreducible factors of an irreducible base polynomial.

Source: the companion to LR finiteness, `core-lemma-2`, where the neighbors are distinct
geometric factor labels. Pairwise nonassociation is essential: a finset of polynomials can
contain distinct representatives of the same associate class. Descent uses normalization
of one nonzero coefficient and the Galois fixed-field theorem.
Transitivity is the factor-label argument used before `core-lemma-3`: the normalized orbit
product and its complementary factor both descend, so base-field irreducibility forces the
orbit product to contain every irreducible factor. These are direct proofs, with no ports
from Tau Ceti or PaperLib.
-/

public section

namespace MvPolynomial

variable {σ F L : Type*} [Field F] [Field L] [Algebra F L] [IsGalois F L]

theorem exists_map_eq_of_fixed (P : MvPolynomial σ L)
    (hP : ∀ g : L ≃ₐ[F] L, map g.toRingHom P = P) :
    ∃ G : MvPolynomial σ F, map (algebraMap F L) G = P := by
  apply mem_range_map_iff_coeffs_subset.mpr
  intro a ha
  obtain ⟨d, _, hd⟩ := mem_coeffs_iff.mp ha
  subst a
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro g
  simpa [coeff_map] using congrArg (fun Q => Q.coeff d) (hP g)

private theorem exists_const_mul_of_associated {P Q : MvPolynomial σ L}
    (h : Associated P Q) : ∃ a : L, a ≠ 0 ∧ Q = C a * P := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨a, ha, hau⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  exact ⟨a, ha.ne_zero, by rw [← hu, hau, mul_comm]⟩

private theorem associated_eq_of_coeff_eq_one {P Q : MvPolynomial σ L}
    {d : σ →₀ ℕ} (hP : P.coeff d = 1) (hQ : Q.coeff d = 1)
    (h : Associated P Q) : P = Q := by
  obtain ⟨a, _, ha⟩ := exists_const_mul_of_associated h
  have ha1 : a = 1 := by
    simp_all
  simpa [ha1] using ha.symm

omit [IsGalois F L] in
private theorem associated_map_prod_of_invariant (S : Finset (MvPolynomial σ L))
    (hsep : ∀ p ∈ S, ∀ q ∈ S, Associated p q → p = q)
    (g : L ≃ₐ[F] L)
    (hS : ∀ p ∈ S, ∃ q ∈ S, Associated (map g.toRingHom p) q) :
    Associated (map g.toRingHom (∏ p ∈ S, p)) (∏ p ∈ S, p) := by
  classical
  let e := mapEquiv σ g.toRingEquiv
  choose f hf ha using hS
  let t : S → S := fun p => ⟨f p p.property, hf p p.property⟩
  have ht (p : S) : Associated (e p.val) (t p).val := ha p p.property
  have hinj : Function.Injective t := by
    intro p q hpq
    apply Subtype.ext
    apply hsep p p.property q q.property
    have h : Associated (e p.val) (e q.val) :=
      (ht p).trans ((congrArg Subtype.val hpq) ▸ (ht q).symm)
    have := h.map e.symm.toMonoidHom
    change Associated (e.symm (e p.val)) (e.symm (e q.val)) at this
    simpa only [RingEquiv.symm_apply_apply] using this
  have hprod : (∏ p : S, (t p).val) = ∏ p : S, p.val :=
    Fintype.prod_bijective t ⟨hinj, Finite.surjective_of_injective hinj⟩ _ _ (fun _ => rfl)
  have h := Associated.prod Finset.univ (fun p : S => e p.val) (fun p => (t p).val)
    (fun p _ => ht p)
  rw [hprod] at h
  change Associated (∏ p : S, map g.toRingHom p.val) (∏ p : S, p.val) at h
  rw [← map_prod, show (∏ p : S, p.val) = ∏ p ∈ S, p from
    Finset.prod_coe_sort S id] at h
  exact h

private theorem exists_map_eq_smul_of_associated_maps (P : MvPolynomial σ L) (hP : P ≠ 0)
    (h : ∀ g : L ≃ₐ[F] L, Associated (map g.toRingHom P) P) :
    ∃ (G : MvPolynomial σ F) (c : Lˣ), map (algebraMap F L) G = c • P := by
  obtain ⟨d, hd⟩ := exists_coeff_ne_zero hP
  let N := C (P.coeff d)⁻¹ * P
  have hN : ∀ g : L ≃ₐ[F] L, map g.toRingHom N = N := by
    intro g
    obtain ⟨a, ha, hga⟩ := exists_const_mul_of_associated (h g).symm
    have hc : g (P.coeff d) = a * P.coeff d := by
      simpa [coeff_map, coeff_C_mul] using congrArg (fun Q => Q.coeff d) hga
    dsimp [N]
    rw [map_mul, map_C, map_inv₀]
    change C (g (P.coeff d))⁻¹ * map g.toRingHom P = _
    rw [hc, hga, ← mul_assoc, ← C_mul]
    simp [ha, mul_comm]
  obtain ⟨G, hG⟩ := exists_map_eq_of_fixed N hN
  refine ⟨G, Units.mk0 _ (inv_ne_zero hd), ?_⟩
  change map (algebraMap F L) G = C (P.coeff d)⁻¹ * P at hG
  simpa only [Units.smul_def, Units.val_mk0, smul_eq_C_mul] using hG

/-- A finite invariant set of distinct associate classes has a product defined over the
base field up to a scalar. No finite-dimensionality assumption is needed. -/
theorem exists_map_eq_smul_prod_of_invariant (S : Finset (MvPolynomial σ L))
    (h0 : ∀ p ∈ S, p ≠ 0)
    (hsep : ∀ p ∈ S, ∀ q ∈ S, Associated p q → p = q)
    (hS : ∀ (g : L ≃ₐ[F] L), ∀ p ∈ S,
      ∃ q ∈ S, Associated (map g.toRingHom p) q) :
    ∃ (G : MvPolynomial σ F) (c : Lˣ),
      map (algebraMap F L) G = c • ∏ p ∈ S, p := by
  exact exists_map_eq_smul_of_associated_maps _ (Finset.prod_ne_zero_iff.mpr h0)
    fun g ↦ associated_map_prod_of_invariant S hsep g (hS g)

private theorem prod_dvd_of_nonassociated_irreducibles (S : Finset (MvPolynomial σ L))
    (hsep : ∀ p ∈ S, ∀ q ∈ S, Associated p q → p = q)
    (hirr : ∀ p ∈ S, Irreducible p) (P : MvPolynomial σ L)
    (hdvd : ∀ p ∈ S, p ∣ P) : (∏ p ∈ S, p) ∣ P := by
  classical
  induction S using Finset.induction_on generalizing P with
  | empty => simp
  | @insert a S ha ih =>
    obtain ⟨b, hb⟩ := hdvd a (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert ha, hb]
    apply mul_dvd_mul_left
    apply ih (fun p hp q hq => hsep p (Finset.mem_insert_of_mem hp) q
      (Finset.mem_insert_of_mem hq)) (fun p hp => hirr p (Finset.mem_insert_of_mem hp))
    intro p hp
    have hpP : p ∣ a * b := hb ▸ hdvd p (Finset.mem_insert_of_mem hp)
    rcases (hirr p (Finset.mem_insert_of_mem hp)).prime.dvd_or_dvd hpP with hpa | hpb
    · have hpa' := (hirr p (Finset.mem_insert_of_mem hp)).associated_of_dvd
        (hirr a (Finset.mem_insert_self _ _)) hpa
      have heq := hsep p (Finset.mem_insert_of_mem hp) a (Finset.mem_insert_self _ _) hpa'
      exact (ha (heq ▸ hp)).elim
    · exact hpb

omit [IsGalois F L] in
theorem map_base_fixed (P : MvPolynomial σ F) (g : L ≃ₐ[F] L) :
    map g.toRingHom (map (algebraMap F L) P) = map (algebraMap F L) P := by
  ext d
  simp [coeff_map]

omit [IsGalois F L] in
private theorem map_galois_mul (g a : L ≃ₐ[F] L) (p : MvPolynomial σ L) :
    map g.toRingHom (map a.toRingHom p) = map (g * a).toRingHom p := by
  ext d
  simp [coeff_map]

/-- The Galois group acts transitively on the irreducible factors of an irreducible
polynomial over the base field. The finite extension hypothesis makes the orbit finite. -/
theorem exists_galois_map_associated_of_irreducible [FiniteDimensional F L]
    (P : MvPolynomial σ F) (hP : Irreducible P) {p q : MvPolynomial σ L}
    (hp : Irreducible p) (hq : Irreducible q)
    (hpP : p ∣ map (algebraMap F L) P) (hqP : q ∣ map (algebraMap F L) P) :
    ∃ g : L ≃ₐ[F] L, Associated (map g.toRingHom p) q := by
  classical
  let := Fintype.ofFinite (L ≃ₐ[F] L)
  obtain ⟨d, hd⟩ := exists_coeff_ne_zero hp.ne_zero
  let N (g : L ≃ₐ[F] L) := C (g (p.coeff d))⁻¹ * map g.toRingHom p
  have hN (g : L ≃ₐ[F] L) : (N g).coeff d = 1 := by
    simp [N, coeff_C_mul, coeff_map, hd]
  have hNa (g : L ≃ₐ[F] L) : Associated (N g) (map g.toRingHom p) := by
    apply associated_unit_mul_left
    exact (isUnit_iff_ne_zero.mpr (inv_ne_zero ((map_ne_zero g).mpr hd))).map C
  have hNi (g : L ≃ₐ[F] L) : Irreducible (N g) :=
    (hNa g).irreducible_iff.mpr (hp.map (mapEquiv σ g.toRingEquiv).toMulEquiv)
  -- The chosen coefficient is one throughout the orbit, so associates are equal.
  let S := Finset.univ.image N
  have hSi : ∀ r ∈ S, Irreducible r := Finset.forall_mem_image.2 fun g _ ↦ hNi g
  have hS0 : ∀ r ∈ S, r ≠ 0 := fun r hr => (hSi r hr).ne_zero
  have hsep : ∀ r ∈ S, ∀ s ∈ S, Associated r s → r = s :=
    Finset.forall_mem_image.2 fun g _ ↦ Finset.forall_mem_image.2 fun a _ hrs ↦
      associated_eq_of_coeff_eq_one (hN g) (hN a) hrs
  have hinv : ∀ (g : L ≃ₐ[F] L), ∀ r ∈ S,
      ∃ s ∈ S, Associated (map g.toRingHom r) s := by
    intro g r hr
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hr
    refine ⟨N (g * a), Finset.mem_image.mpr ⟨g * a, Finset.mem_univ _, rfl⟩, ?_⟩
    have h := (hNa a).map (map g.toRingHom)
    rw [map_galois_mul] at h
    exact h.trans (hNa (g * a)).symm
  have hSd : ∀ r ∈ S, r ∣ map (algebraMap F L) P := Finset.forall_mem_image.2 fun g _ ↦
    (hNa g).dvd.trans (by simpa only [map_base_fixed] using map_dvd (map g.toRingHom) hpP)
  have hT := prod_dvd_of_nonassociated_irreducibles S hsep hSi _ hSd
  obtain ⟨G, c, hG⟩ := exists_map_eq_smul_prod_of_invariant S hS0 hsep hinv
  have hGT : Associated (map (algebraMap F L) G) (∏ r ∈ S, r) := by
    rw [hG, Units.smul_def, smul_eq_C_mul]
    exact associated_unit_mul_left _ _ (c.isUnit.map C)
  have hG0 : map (algebraMap F L) G ≠ 0 :=
    hGT.ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr hS0)
  -- The descended orbit product is fixed, hence its complementary factor is fixed too.
  obtain ⟨H, hH⟩ := hGT.dvd.trans hT
  have hHfixed : ∀ g : L ≃ₐ[F] L, map g.toRingHom H = H := by
    intro g
    apply mul_left_cancel₀ hG0
    calc
      map (algebraMap F L) G * map g.toRingHom H =
          map g.toRingHom (map (algebraMap F L) P) := by
        rw [hH, map_mul, map_base_fixed]
      _ = map (algebraMap F L) G * H := (map_base_fixed P g).trans hH
  obtain ⟨H₀, hH₀⟩ := exists_map_eq_of_fixed H hHfixed
  have hfactor : P = G * H₀ :=
    map_injective (algebraMap F L) (algebraMap F L).injective (by rw [map_mul, hH₀]; exact hH)
  have hGun : ¬ IsUnit G := by
    intro hGu
    have hNp : N 1 ∈ S := Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
    have hNpd : N 1 ∣ map (algebraMap F L) G :=
      (Finset.dvd_prod_of_mem id hNp).trans hGT.symm.dvd
    exact (hNi 1).not_isUnit (isUnit_of_dvd_unit hNpd (hGu.map (map (algebraMap F L))))
  have hHu : IsUnit H₀ := (hP.isUnit_or_isUnit hfactor).resolve_left hGun
  -- Irreducibility over the base leaves no irreducible factor outside the orbit.
  have hPG : Associated (map (algebraMap F L) P) (map (algebraMap F L) G) := by
    rw [hfactor, map_mul]
    exact associated_mul_unit_left _ _ (hHu.map (map (algebraMap F L)))
  have hqT : q ∣ ∏ r ∈ S, r := hqP.trans (hPG.trans hGT).dvd
  obtain ⟨r, hr, hqr⟩ := hq.prime.exists_mem_finset_dvd hqT
  obtain ⟨g, _, hgr⟩ := Finset.mem_image.mp hr
  exact ⟨g, (hNa g).symm.trans (hgr ▸ (hq.associated_of_dvd (hSi r hr) hqr).symm)⟩

end MvPolynomial
