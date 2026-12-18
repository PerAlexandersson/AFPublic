/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.OrderedOpen
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.FreeGraphPolynomial
public import AFPublic.StretchedLRFiniteness.Skeleton.PartnerRestriction
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.DiagonalMinorOpen
import AFPublic.Shared.RingTheory.MvPolynomial.PartnerBaseChange
import AFPublic.Shared.RingTheory.MvPolynomial.SingleEquation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Detecting the target extension in the ordered equation

In `factors-proposition-3`, omit the extension block of the first quotient.
A remaining relation would divide the first determinant. We work over
the function field of the other target parameters and localize the
source chart at a diagonal minor.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver.RepSpace

variable {Q : FiniteAcyclicQuiver} {a b c : Q.Vertex → ℕ}
  {K : Type} [Field K] [Algebra ℂ K]

section General

variable {d : Q.Vertex → ℕ} {J : Type}

local notation "I" => ChartVar a b ⊕ ChartVar d c ⊕ J
local notation "X₁" => ChartVar a b
local notation "X₂" => ChartVar d c
local notation "B" => FreeGraphVar J d c
local notation "F" => FractionRing (MvPolynomial B ℂ)
local notation "U" => AIdx c d
local notation "P" => MvPolynomial U F
local notation "Ω" => FractionRing P
local notation "w" => (fun j : B ↦ algebraMap (MvPolynomial B ℂ) F (X j))
local notation "y" => chartMap (freeGraphPoint ℂ J d c)

/-- All right-hand parameters except the first quotient extension. -/
@[expose] def fixedRight : B ↪ X₂ ⊕ J where
  toFun
    | .inl j => .inr j
    | .inr (.inl g) => .inl (.inl g)
    | .inr (.inr (.inl u)) => .inl (.inr (.inl u))
    | .inr (.inr (.inr v)) => .inl (.inr (.inr (.inl v)))
  inj' := by
    rintro (j | (g | (u | v))) (l | (h | (r | s))) <;> simp

/-- All ordered coordinates except the first quotient extension. -/
@[expose] def fixedEntries : X₁ ⊕ B ↪ I :=
  ⟨Sum.map id fixedRight, Sum.map_injective.mpr ⟨Function.injective_id, fixedRight.injective⟩⟩

private theorem fixed_embedding (z : I → K) (h : AlgebraicIndependent ℂ (z ∘ Sum.inr)) :
    ∃ i : F →ₐ[ℂ] K, ∀ j, i (w j) = z (.inr (fixedRight j)) := by
  let ψ := aeval (R := ℂ) ((z ∘ Sum.inr) ∘ fixedRight)
  have hi : Function.Injective ψ := h.comp fixedRight fixedRight.injective
  let i : F →ₐ[ℂ] K := IsFractionRing.liftAlgHom hi
  refine ⟨i, fun j ↦ ?_⟩
  have he : i (w j) = ψ (X j) := IsFractionRing.lift_algebraMap hi _
  rw [he, aeval_X]
  rfl

variable {S : Type} [CommRing S] [Algebra ℂ S]

private theorem unit_obstruction (z : I → K) (i : F →ₐ[ℂ] K)
    (hi : ∀ j, i (w j) = z (.inr (fixedRight j)))
    (d : MvPolynomial X₁ F) (hd : eval₂Hom i.toRingHom (z ∘ Sum.inl) d ≠ 0)
    (r : MvPolynomial (X₁ ⊕ B) ℂ) (hr : aeval (z ∘ fixedEntries) r = 0) :
    ¬ IsUnit (algebraMap (MvPolynomial X₁ F) (Localization.Away d)
      (aeval (Sum.elim X (C ∘ w)) r)) := by
  let ψ := eval₂Hom i.toRingHom (z ∘ Sum.inl)
  let φ : Localization.Away d →+* K :=
    IsLocalization.Away.lift (g := ψ) d (isUnit_iff_ne_zero.mpr hd)
  have he : ψ.comp (aeval (R := ℂ) (Sum.elim X (C ∘ w) : X₁ ⊕ B → MvPolynomial X₁ F)).toRingHom =
      (aeval (R := ℂ) (z ∘ fixedEntries)).toRingHom := by
    apply ringHom_ext
    · intro x
      simp [ψ]
    · rintro (j | j)
      · simp [ψ, fixedEntries]
      · simp [ψ, hi, fixedEntries]
  intro hu
  have hm := hu.map φ
  have ht : φ.comp (algebraMap (MvPolynomial X₁ F) (Localization.Away d)) = ψ :=
    IsLocalization.Away.lift_comp (g := ψ) d (isUnit_iff_ne_zero.mpr hd)
  rw [← RingHom.comp_apply, ht] at hm
  have hh : ψ (aeval (Sum.elim X (C ∘ w)) r) = 0 := (RingHom.congr_fun he r).trans hr
  rw [hh] at hm
  exact not_isUnit_zero hm

local notation "R₁" => MvPolynomial X₁ F

private noncomputable def insertExtension (φ : R₁ →+* S) : I → MvPolynomial U S :=
  Sum.elim (fun t : X₁ ↦ C (φ (X t)))
    (Sum.elim (fun t : X₂ ↦ MvPolynomial.map (φ.comp C) (freeGraphPolynomial ℂ J d c t))
      (fun r : J ↦ C (φ (C (w (.inl r))))))

omit [Algebra ℂ S] in
private theorem fixed_insert (j : R₁ →+* S) :
    insertExtension (a := a) (b := b) (c := c) (d := d) (J := J) j ∘ fixedEntries =
      C ∘ j ∘ (Sum.elim X (C ∘ w) : X₁ ⊕ B → R₁) := by
  funext t
  rcases t with x | (e | (g | (u | v)))
  · rfl
  · rfl
  all_goals simp [fixedEntries, fixedRight, insertExtension, freeGraphPolynomial]

private theorem fixed_value (j : R₁ →+* S) (hj : ∀ t : ℂ, j (algebraMap ℂ R₁ t) = algebraMap ℂ S t)
    (r : MvPolynomial (X₁ ⊕ B) ℂ) :
    aeval (insertExtension (a := a) (b := b) (c := c) (d := d) (J := J) j) (rename fixedEntries r) =
      C (j (aeval (Sum.elim X (C ∘ w)) r)) := by
  rw [aeval_rename, fixed_insert]
  have he : (aeval (R := ℂ) (C ∘ j ∘ (Sum.elim X (C ∘ w) : X₁ ⊕ B → R₁))).toRingHom =
      (C : S →+* MvPolynomial U S).comp
        (j.comp (aeval (R := ℂ) (Sum.elim X (C ∘ w) : X₁ ⊕ B → R₁)).toRingHom) := by
    apply ringHom_ext
    · intro t
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C, RingHom.comp_apply, hj]
      rfl
    · simp
  exact RingHom.congr_fun he r

omit [Algebra ℂ S] in
private theorem chart_comp (j : R₁ →+* S) :
    j.comp (eval₂Hom C (chartPoly a b F)) =
      eval₂Hom (j.comp C) (chartMap (j ∘ X)) := by
  rw [chartMap_map]
  apply ringHom_ext
  · simp
  · intro l
    simp only [RingHom.comp_apply, eval₂Hom_X', Function.comp_apply]
    rfl

private theorem inserted_value (j : R₁ →+* S)
    (hj : ∀ t : ℂ, j (algebraMap ℂ R₁ t) = algebraMap ℂ S t)
    (D : MvPolynomial (RepVar (a + b) ⊕ RepVar (d + c)) ℂ)
    (G : MvPolynomial I ℂ)
    (hg : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (z : I → R), aeval z G =
      aeval (Sum.elim (chartMap (z ∘ Sum.inl)) (chartMap (z ∘ Sum.inr ∘ Sum.inl))) D)
    (T : MvPolynomial (RepVar (a + b) ⊕ U) F)
    (ht : genericRight T = aeval (Sum.elim X (C ∘ y) :
      RepVar (a + b) ⊕ RepVar (d + c) → MvPolynomial (RepVar (a + b)) Ω)
        D) :
    aeval (insertExtension (a := a) (b := b) (c := c) (d := d) (J := J) j) G =
      MvPolynomial.map (j.comp (eval₂Hom C (chartPoly a b F)))
        (sumAlgEquiv F U (RepVar (a + b)) (rename Sum.swap T)) := by
  rw [hg, chart_comp]
  have hmap := map_swap_of_genericRight (j.comp C) (fun t : ℂ ↦ hj t)
    (chartMap (j ∘ X)) (chartMap (freeGraphPolynomial ℂ J d c)) D T
    (by rw [← chartMap_map, freeGraphPolynomial_eq]; exact ht)
  erw [hmap]
  change aeval (Sum.elim (chartMap ((C : S →+* MvPolynomial U S) ∘ (j ∘ X)))
    (chartMap (MvPolynomial.map (j.comp C) ∘ freeGraphPolynomial ℂ J d c)))
    D = _
  rw [chartMap_map, chartMap_map (MvPolynomial.map (j.comp C))]

private theorem unit_of_fixed_divisor (e : AIdx a b ↪ VIdx a b)
    [IsDomain S] [Algebra R₁ S] [IsLocalization.Away (chartDiagonalMinor F e) S]
    (hj : ∀ t : ℂ, algebraMap R₁ S (algebraMap ℂ R₁ t) = algebraMap ℂ S t)
    (D : MvPolynomial (RepVar (a + b) ⊕ RepVar (d + c)) ℂ)
    (G : MvPolynomial I ℂ)
    (hg : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (z : I → R), aeval z G =
      aeval (Sum.elim (chartMap (z ∘ Sum.inl)) (chartMap (z ∘ Sum.inr ∘ Sum.inl))) D)
    (T : MvPolynomial (RepVar (a + b) ⊕ U) F)
    (ht : genericRight T = aeval (Sum.elim X (C ∘ y) :
      RepVar (a + b) ⊕ RepVar (d + c) → MvPolynomial (RepVar (a + b)) Ω)
        D) (hnT : T ≠ 0)
    (hprim : ∀ r : MvPolynomial (RepVar (a + b)) F, rename Sum.inl r ∣ T → IsUnit r)
    (r : MvPolynomial (X₁ ⊕ B) ℂ) (hr : rename fixedEntries r ∣ G) :
    IsUnit (algebraMap R₁ S (aeval (Sum.elim X (C ∘ w)) r)) := by
  let j := algebraMap R₁ S
  let φ := j.comp (eval₂Hom C (chartPoly a b F))
  have h := map_dvd (aeval (insertExtension (a := a) (b := b) (c := c) (d := d) (J := J) j)) hr
  rw [fixed_value j hj, inserted_value j hj D G hg T ht] at h
  let _ := φ.toAlgebra
  let _ : Module.Flat (MvPolynomial (RepVar (a + b)) F) S :=
    chartMap_flat_at_diagonalMinor F e (L := S)
  exact isUnit_of_C_dvd_map_of_flat hnT hprim _ h

/-- A primitive equation in the second extension block forces the
remaining coordinates to be independent. This works in either order. -/
theorem independent_of_extension (z : I → K) (ha : genericExt a b ℂ = 0)
    (hl : AlgebraicIndependent ℂ (z ∘ Sum.inl)) (hr : AlgebraicIndependent ℂ (z ∘ Sum.inr))
    {f : MvPolynomial I ℂ} (hf : Irreducible f) (he : ∀ g, aeval z g = 0 ↔ f ∣ g)
    (D : MvPolynomial (RepVar (a + b) ⊕ RepVar (d + c)) ℂ)
    (G : MvPolynomial I ℂ)
    (hg : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (z : I → R), aeval z G =
      aeval (Sum.elim (chartMap (z ∘ Sum.inl)) (chartMap (z ∘ Sum.inr ∘ Sum.inl))) D)
    (T : MvPolynomial (RepVar (a + b) ⊕ U) F)
    (ht : genericRight T = aeval (Sum.elim X (C ∘ y) :
      RepVar (a + b) ⊕ RepVar (d + c) → MvPolynomial (RepVar (a + b)) Ω)
        D) (hnT : T ≠ 0)
    (hprim : ∀ r : MvPolynomial (RepVar (a + b)) F, rename Sum.inl r ∣ T → IsUnit r)
    (hv : aeval z G = 0) : AlgebraicIndependent ℂ (z ∘ fixedEntries) := by
  obtain ⟨i, hi⟩ := fixed_embedding z hr
  obtain ⟨e, hed⟩ := exists_chartDiagonalMinor_nonzero i.toRingHom (z ∘ Sum.inl) hl ha
  let d := chartDiagonalMinor F e
  have hd : d ≠ 0 := by
    intro h0
    apply hed
    change eval₂Hom i.toRingHom (z ∘ Sum.inl) d = 0
    rw [h0, map_zero]
  by_contra hn
  obtain ⟨r, hz, hdv⟩ :=
    equation_on_dependent_subtuple hf he fixedEntries fixedEntries.injective hn
  apply unit_obstruction z i hi d hed r hz
  let L := Localization.Away d
  let _ : IsDomain L := Localization.Away.isDomain hd
  exact unit_of_fixed_divisor e (S := L)
    (fun t ↦ (IsScalarTower.algebraMap_apply ℂ R₁ L t).symm)
    D G hg T ht hnT hprim r (hdv _ hv)

end General

/-- The first quotient extension cannot be omitted from the unique
equation of a general critical ordered mark. -/
theorem independent_fixed_entries (p : OrderedPt a b c K)
    (hp : Pair.IsReduced ⟨Q, a + b, b + c⟩) (hk : 1 < circ ℂ (a + b) (b + c))
    (hb : b ≠ 0) (hc : c ≠ 0)
    (ι : AIdx (a + b) (b + c) ≃ VIdx (a + b) (b + c))
    (hir : Irreducible (determinantPolynomial ι)) (h : GenericCriticalMark ι p.firstMark) :
    AlgebraicIndependent ℂ (orderedPtEquiv.symm p ∘ fixedEntries) := by
  let z := orderedPtEquiv.symm p
  obtain ⟨ha, hbc, _, f, hf, he⟩ := ordered_count_of_generic_critical hp.1.1 hk p h
  obtain ⟨hl, hr⟩ := ordered_flags_independent ι p hp.1.1 hk h
  obtain ⟨T, ht, hT, hprim⟩ :=
    exists_primitive_partner (OrderedExtra a b c) hp hb hc hbc ι hir
  exact independent_of_extension z ha hl hr hf he (determinantPolynomial ι) (orderedFirstPoly ι)
    (fun z ↦ aeval_orderedFirstPoly ι z) T ht hT.ne_zero hprim (orderedFirstPoly_vanish ι h)

end StretchedLRFiniteness.Skeleton
