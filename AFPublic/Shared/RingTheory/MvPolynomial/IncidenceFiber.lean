/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.Incidence
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AFPublic.Shared.RingTheory.MvPolynomial.IndependentReduced
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic

/-! # Detection over the geometric generic fiber of a two-equation chart -/

public section

namespace MvPolynomial

open scoped nonZeroDivisors

variable {R S σ K L : Type*} [CommRing R] [IsDomain R]
variable [CommRing S] [Algebra R S] [Field K] [Algebra R K] [IsFractionRing R K]
variable [Field L] [Algebra K L]

/-- After inverting a nonzero value, membership is detected over any extension
of the original fraction field. Both copies use the same coefficient map. -/
theorem incidenceIdeal_away_comap (f : MvPolynomial σ R) (p : σ → R)
    (a : R) (ha : a ≠ 0) (he : eval p f = a) [IsLocalization.Away a S] :
    let F := map (algebraMap K L) (map (algebraMap R K) f)
    let G := map (algebraMap R S) f
    ∃ φ : S →+* L, φ.comp (algebraMap R S) = (algebraMap K L).comp (algebraMap R K) ∧
      (incidenceIdeal F F).comap (map φ) = incidenceIdeal G G := by
  intro F G
  let M := Submonoid.powers a
  have hm : M ≤ R⁰ := Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero ha)
  have hu (x : M) : IsUnit (algebraMap R K x) :=
    IsLocalization.map_units K (⟨x, hm x.property⟩ : R⁰)
  let j : S →+* K := IsLocalization.lift hu
  let _ : Algebra S K := j.toAlgebra
  let _ : IsScalarTower R S K := IsScalarTower.of_algebraMap_eq fun r =>
    (IsLocalization.lift_eq (S := S) hu r).symm
  let _ : IsFractionRing S K :=
    IsFractionRing.isFractionRing_of_isLocalization M S K hm
  have hv : IsUnit (eval ((algebraMap R S) ∘ p) G) := by
    unfold G
    rw [← map_eval, he]
    exact IsLocalization.Away.algebraMap_isUnit _
  let ψ := algebraMap S K
  let ρ := algebraMap K L
  have hψ : ψ.comp (algebraMap R S) = algebraMap R K :=
    (IsScalarTower.algebraMap_eq R S K).symm
  refine ⟨ρ.comp ψ, by rw [RingHom.comp_assoc, hψ], ?_⟩
  have hG : map ψ G = map (algebraMap R K) f := by
    unfold G
    rw [map_map, hψ]
  have h₁ := incidenceIdeal_comap (S := K) S⁰ le_rfl _ _ hv hv
  change (incidenceIdeal (map ψ G) (map ψ G)).comap (map ψ) = _ at h₁
  ext z
  rw [← h₁, Ideal.mem_comap, Ideal.mem_comap, ← map_map]
  change map ρ (map ψ z) ∈ incidenceIdeal F F ↔ _
  have hF : F = map ρ (map ψ G) := by rw [hG]
  rw [hF]
  simp only [incidenceIdeal, ← map_rename]
  exact map_mem_pair_iff_of_field _ _ _

variable [IsAlgClosed L]

/-- Geometric irreducibility of the generic equation gives an integral
two-equation chart over every nonempty determinant open. -/
theorem incidenceIdeal_away_isPrime (f : MvPolynomial σ R) (p : σ → R)
    (a : R) (ha : a ≠ 0) (he : eval p f = a) [IsLocalization.Away a S]
    (hirr : Irreducible (map (algebraMap K L) (map (algebraMap R K) f))) :
    let G := map (algebraMap R S) f
    (incidenceIdeal G G).IsPrime := by
  let F := map (algebraMap K L) (map (algebraMap R K) f)
  let I := Ideal.span {F}
  let _ : I.IsPrime := Ideal.isPrime_span_singleton_of_prime hirr.prime
  have hp : (incidenceIdeal F F).IsPrime := by
    simpa only [incidenceIdeal, independentIdeal, I, Ideal.map_span,
      Set.image_singleton, Ideal.span_insert] using independentIdeal_isPrime I I
  obtain ⟨φ, _, hφ⟩ := incidenceIdeal_away_comap (S := S) (K := K) (L := L) f p a ha he
  intro G
  rw [← hφ]
  exact Ideal.comap_isPrime _ _

/-- Geometric squarefreeness suffices for reducedness on the same chart. -/
theorem incidenceIdeal_away_isRadical [Finite σ] (f : MvPolynomial σ R) (p : σ → R)
    (a : R) (ha : a ≠ 0) (he : eval p f = a) [IsLocalization.Away a S]
    (hsq : Squarefree (map (algebraMap K L) (map (algebraMap R K) f))) :
    let G := map (algebraMap R S) f
    (incidenceIdeal G G).IsRadical := by
  obtain ⟨φ, _, hφ⟩ := incidenceIdeal_away_comap (S := S) (K := K) (L := L) f p a ha he
  intro G
  rw [← hφ]
  exact (independent_squarefree_isRadical _ _ hsq hsq).comap _

end MvPolynomial
