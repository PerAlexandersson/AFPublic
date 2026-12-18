/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.MvPolynomial.Localization
public import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Tactic

/-! # Saturation of two equations in disjoint variables -/

public section

namespace MvPolynomial

open scoped nonZeroDivisors

variable {R S σ τ : Type*} [CommRing R] [CommRing S]

/-- A regular value makes the polynomial regular, even over a ring
with zero divisors. -/
theorem mem_nonZeroDivisors_of_eval {f : MvPolynomial σ R} (p : σ → R)
    (hp : eval p f ∈ R⁰) : f ∈ (MvPolynomial σ R)⁰ := by
  let t (a : σ → R) := aeval (R := R) (fun i => X i + C (a i))
  have hi : Function.Injective (t p) := by
    have he : (t (-p)).comp (t p) = AlgHom.id R _ := by
      ext i
      simp [t]
    exact Function.LeftInverse.injective (g := t (-p)) (fun f => DFunLike.congr_fun he f)
  have hc : constantCoeff.comp (t p).toRingHom = eval p := by
    apply ringHom_ext <;> simp [t]
  apply mem_nonZeroDivisors_of_injective hi
  apply mem_nonZeroDivisors_of_injective (f := coeToMvPowerSeries.ringHom)
    (coe_injective σ R)
  apply MvPowerSeries.mem_nonZeroDivisors_of_constantCoeff
  change constantCoeff (t p f) ∈ R⁰
  exact (DFunLike.congr_fun hc f).symm ▸ hp

/-- A unit value persists over any coefficient ring, including quotients. -/
theorem map_mem_nonZeroDivisors_of_isUnit_eval {f : MvPolynomial σ R} (p : σ → R)
    (hp : IsUnit (eval p f)) (φ : R →+* S) : map φ f ∈ (MvPolynomial σ S)⁰ := by
  apply mem_nonZeroDivisors_of_eval (φ ∘ p)
  rw [← map_eval]
  exact (hp.map φ).mem_nonZeroDivisors

private theorem map_mk_eq_zero_iff {a : R} {f : MvPolynomial σ R} :
    map (Ideal.Quotient.mk (Ideal.span {a})) f = 0 ↔ C a ∣ f := by
  rw [← RingHom.mem_ker, ker_map, Ideal.mk_ker, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton]

/-- A scalar regular in the base stays regular modulo a polynomial
which takes a unit value. -/
theorem dvd_of_dvd_C_mul_of_isUnit_eval {f g : MvPolynomial σ R} (p : σ → R)
    (hp : IsUnit (eval p f)) {a : R} (ha : a ∈ R⁰) (h : f ∣ C a * g) : f ∣ g := by
  obtain ⟨q, hq⟩ := h
  let φ := Ideal.Quotient.mk (Ideal.span {a})
  have hv := map_mem_nonZeroDivisors_of_isUnit_eval p hp φ
  have hz : map φ (C a * g) = 0 := map_mk_eq_zero_iff.mpr (dvd_mul_right _ _)
  rw [hq, map_mul, mul_left_mem_nonZeroDivisors_eq_zero_iff hv] at hz
  obtain ⟨q', hq'⟩ := map_mk_eq_zero_iff.mp hz
  refine ⟨q', ?_⟩
  have hc : C (σ := σ) a ∈ (MvPolynomial σ R)⁰ :=
    mem_nonZeroDivisors_of_eval 0 (by rw [eval_C]; exact ha)
  rw [← sub_eq_zero, ← mul_left_mem_nonZeroDivisors_eq_zero_iff hc, mul_sub, hq, hq']
  ring

private theorem mk_regular {f : MvPolynomial σ R} (p : σ → R)
    (hp : IsUnit (eval p f)) {a : R} (ha : a ∈ R⁰) :
    Ideal.Quotient.mk (Ideal.span {f}) (C a) ∈ (MvPolynomial σ R ⧸ Ideal.span {f})⁰ := by
  refine mem_nonZeroDivisors_iff_left.mpr fun x ↦ ?_
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  exact dvd_of_dvd_C_mul_of_isUnit_eval p hp ha

private theorem mem_pair_iff (φ : R →+* S) (hφ : Function.Surjective φ) {x y : R}
    (hy : ∀ z, φ z = 0 ↔ y ∣ z) (z : R) :
    z ∈ Ideal.span {x, y} ↔ φ x ∣ φ z := by
  rw [Ideal.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    rw [map_add, map_mul, map_mul, (hy y).mpr dvd_rfl, mul_zero, add_zero]
    exact dvd_mul_left _ _
  · rintro ⟨c, hc⟩
    obtain ⟨a, rfl⟩ := hφ c
    obtain ⟨b, hb⟩ := (hy (z - a * x)).mp (by rw [map_sub, map_mul, hc, mul_comm, sub_self])
    exact ⟨a, b, by rw [mul_comm b, ← hb]; ring⟩

/-- The incidence ideal of two hypersurfaces in independent blocks. -/
@[expose] noncomputable def incidenceIdeal (f : MvPolynomial σ R) (g : MvPolynomial τ R) :
    Ideal (MvPolynomial (σ ⊕ τ) R) :=
  Ideal.span {rename Sum.inl f, rename Sum.inr g}

/-- The two-equation quotient has no torsion by regular scalars. The
hypersurfaces may be different, and no grading or irreducibility is required. -/
theorem incidenceIdeal_cancel {f : MvPolynomial σ R} {g : MvPolynomial τ R}
    (p : σ → R) (q : τ → R) (hf : IsUnit (eval p f)) (hg : IsUnit (eval q g))
    {a : R} (ha : a ∈ R⁰) {z : MvPolynomial (σ ⊕ τ) R}
    (hz : C a * z ∈ incidenceIdeal f g) : z ∈ incidenceIdeal f g := by
  let e := sumAlgEquiv R σ τ
  let π := Ideal.Quotient.mk (Ideal.span {g})
  let φ := (map π).comp e.toRingHom
  have hs : Function.Surjective φ :=
    (map_surjective π (Ideal.Quotient.mk_surjective (I := Ideal.span {g}))).comp e.surjective
  have hy (u) : φ u = 0 ↔ rename Sum.inr g ∣ u := by
    change map π (e u) = 0 ↔ _
    have he : e (rename Sum.inr g) = C g :=
      DFunLike.congr_fun (sumAlgEquiv_comp_rename_inr R σ τ) g
    rw [map_mk_eq_zero_iff, ← he, map_dvd_iff e]
  have hx : φ (rename Sum.inl f) = map (π.comp C) f := by
    have he : e (rename Sum.inl f) = map C f :=
      DFunLike.congr_fun (sumAlgEquiv_comp_rename_inl R σ τ) f
    change map π (e _) = _
    rw [he, map_map]
  have hc : φ (C a) = C (π (C a)) := by simp [φ, e]
  unfold incidenceIdeal at hz ⊢
  rw [mem_pair_iff φ hs hy, map_mul, hc, hx] at hz
  rw [mem_pair_iff φ hs hy, hx]
  apply dvd_of_dvd_C_mul_of_isUnit_eval ((π.comp C) ∘ p) _ (mk_regular q hg ha) hz
  rw [← map_eval]
  exact hf.map _

/-- Coefficient change sends the two defining equations to the corresponding
equations over the new base. -/
theorem incidenceIdeal_map (φ : R →+* S) (f : MvPolynomial σ R) (g : MvPolynomial τ R) :
    (incidenceIdeal f g).map (map φ) = incidenceIdeal (map φ f) (map φ g) := by
  simp [incidenceIdeal, Ideal.map_span, map_rename]

/-- The natural map on incidence rings induced by a coefficient homomorphism. -/
noncomputable def incidenceMap (φ : R →+* S) (f : MvPolynomial σ R) (g : MvPolynomial τ R) :
    (MvPolynomial (σ ⊕ τ) R ⧸ incidenceIdeal f g) →+*
      (MvPolynomial (σ ⊕ τ) S ⧸ incidenceIdeal (map φ f) (map φ g)) :=
  Ideal.quotientMap _ (map φ) (Ideal.map_le_iff_le_comap.mp (incidenceIdeal_map φ f g).le)

section Localization

attribute [local instance] algebraMvPolynomial

variable [Algebra R S] {f : MvPolynomial σ R} {g : MvPolynomial τ R}

/-- The incidence ideal is contracted from any localization at regular scalars. -/
theorem incidenceIdeal_comap (M : Submonoid R) (hM : M ≤ R⁰) [IsLocalization M S]
    (p : σ → R) (q : τ → R) (hf : IsUnit (eval p f)) (hg : IsUnit (eval q g)) :
    (incidenceIdeal (map (algebraMap R S) f) (map (algebraMap R S) g)).comap
      (map (algebraMap R S)) = incidenceIdeal f g := by
  rw [← incidenceIdeal_map]
  refine le_antisymm (fun z hz ↦ ?_) Ideal.le_comap_map
  change algebraMap (MvPolynomial (σ ⊕ τ) R) (MvPolynomial (σ ⊕ τ) S) z ∈
    (incidenceIdeal f g).map (algebraMap _ (MvPolynomial (σ ⊕ τ) S)) at hz
  obtain ⟨_, ⟨a, ha, rfl⟩, h⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (M.map C)
      (MvPolynomial (σ ⊕ τ) S) (incidenceIdeal f g) z).mp hz
  exact incidenceIdeal_cancel p q hf hg (hM ha) h

/-- In particular, passage to the total ring of fractions creates no kernel
on the common-zero ring. This includes the generic fiber over a domain. -/
theorem incidenceMap_injective [IsLocalization R⁰ S] (p : σ → R) (q : τ → R)
    (hf : IsUnit (eval p f)) (hg : IsUnit (eval q g)) :
    Function.Injective (incidenceMap (algebraMap R S) f g) :=
  Ideal.quotientMap_injective' (incidenceIdeal_comap (S := S) R⁰ le_rfl p q hf hg).le

end Localization

end MvPolynomial
