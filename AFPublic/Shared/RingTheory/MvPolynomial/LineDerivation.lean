/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Smooth.Field
import TauCeti.RingTheory.Derivation.TrivSqZeroExt

/-! # Derivations from square-zero variations of polynomial coordinates -/

public section

namespace MvPolynomial

private theorem exists_derivation_lift {k : Type} [Field k] [CharZero k]
    (A : Subalgebra ℚ k) (ψ : A →ₐ[ℚ] TrivSqZeroExt k k)
    (hψ : (TrivSqZeroExt.fstHom ℚ k k).comp ψ = A.val) :
    ∃ D : Derivation ℚ k k, ∀ a : A, D (a : k) = (ψ a).snd := by
  let F := FractionRing A
  let j : F →+* k := IsFractionRing.lift (g := A.val.toRingHom) Subtype.val_injective
  let : Algebra F k := j.toAlgebra
  let : IsScalarTower A F k := IsScalarTower.of_algebraMap_eq fun a ↦
    (IsFractionRing.lift_algebraMap (K := F) (g := A.val.toRingHom) Subtype.val_injective a).symm
  let : CharZero F := j.charZero
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F k
  let : Algebra.IsAlgebraic (IntermediateField.adjoin F (Set.range ((↑) : s → k))) k :=
    hs.isAlgebraic_field
  let : Algebra.FormallySmooth F k :=
    Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1
  let : Algebra.FormallySmooth A F := Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors A)
  let : Algebra.FormallySmooth A k := Algebra.FormallySmooth.comp A F k
  let S := TrivSqZeroExt k k
  let : Algebra A S := ψ.toRingHom.toAlgebra
  let π : S →ₐ[A] k :=
    { toRingHom := (TrivSqZeroExt.fstHom ℚ k k).toRingHom
      commutes' := fun a ↦ DFunLike.congr_fun hψ a }
  have hπ : Function.Surjective π := fun a ↦ ⟨TrivSqZeroExt.inl a, rfl⟩
  have hnil : IsNilpotent (RingHom.ker π.toRingHom) :=
    ⟨2, TrivSqZeroExt.kerIdeal_sq k k⟩
  let ζ := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A k) π hπ hnil
  let φ : k →ₐ[ℚ] S :=
    { toRingHom := ζ.toRingHom
      commutes' := fun a ↦ by
        change ζ (algebraMap ℚ k a) = algebraMap ℚ S a
        rw [IsScalarTower.algebraMap_apply ℚ A k]
        exact (ζ.commutes (algebraMap ℚ A a)).trans (ψ.commutes a) }
  have hφ : (TrivSqZeroExt.fstHom ℚ k k).comp φ = IsScalarTower.toAlgHom ℚ k k := by
    refine AlgHom.ext fun a ↦ ?_
    change π (ζ a) = a
    exact Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id A k) π hπ hnil a
  let D : Derivation ℚ k k :=
    (TauCeti.derivationToTrivSqZeroExtEquivLift ℚ k k).symm ⟨φ, hφ⟩
  refine ⟨D, fun a ↦ ?_⟩
  have ha : φ (a : k) = ψ a := ζ.commutes a
  exact (TauCeti.derivationToTrivSqZeroExtEquivLift_symm_apply ⟨φ, hφ⟩ _).trans
    (congrArg TrivSqZeroExt.snd ha)

/-- A square-zero variation satisfying the coordinate equations comes from
a derivation of the ambient field. -/
theorem exists_derivation_of_sqZero {σ k : Type} [Field k] [CharZero k] (x v : σ → k)
    (h : RingHom.ker (aeval (R := ℚ) x).toRingHom ≤ RingHom.ker
      (aeval (R := ℚ) (S₁ := TrivSqZeroExt k k) (fun i ↦ ⟨x i, v i⟩)).toRingHom) :
    ∃ δ : Derivation ℤ k k, ∀ i, δ (x i) = v i := by
  let f := aeval (R := ℚ) x
  let A := f.range
  let q : MvPolynomial σ ℚ →ₐ[ℚ] A := f.rangeRestrict
  let z : σ → TrivSqZeroExt k k := fun i ↦ ⟨x i, v i⟩
  let φ := aeval (R := ℚ) z
  have hz (i : σ) : φ (X i) = z i := aeval_X (R := ℚ) z i
  have hq : Function.Surjective q := AlgHom.rangeRestrict_surjective f
  have hker : RingHom.ker q.toRingHom ≤ RingHom.ker φ.toRingHom :=
    fun p hp ↦ h (congrArg Subtype.val (show q p = 0 from hp))
  let ψ := AlgHom.liftOfSurjective q hq φ hker
  have hψ (p : MvPolynomial σ ℚ) : ψ (q p) = φ p :=
    AlgHom.liftOfSurjective_apply q hq φ hker p
  have hφ : (TrivSqZeroExt.fstHom ℚ k k).comp φ = f := by
    refine algHom_ext fun i ↦ ?_
    change (φ (X i)).fst = f (X i)
    rw [hz]
    exact (aeval_X (R := ℚ) x i).symm
  have hf : (TrivSqZeroExt.fstHom ℚ k k).comp ψ = A.val := by
    refine AlgHom.ext fun a ↦ ?_
    obtain ⟨p, rfl⟩ := hq a
    change (ψ (q p)).fst = f p
    rw [hψ]
    exact DFunLike.congr_fun hφ p
  obtain ⟨D, hD⟩ := exists_derivation_lift A ψ hf
  refine ⟨D.restrictScalars ℤ, fun i ↦ ?_⟩
  have hd := hD (q (X i))
  rw [hψ, hz] at hd
  change D (f (X i)) = v i at hd
  change D (x i) = v i
  rwa [show f (X i) = x i from aeval_X (R := ℚ) x i] at hd

/-- If the entire affine line satisfies the coordinate equations, its direction
is induced by a derivation of the ambient field. -/
theorem exists_derivation_of_line {σ k : Type} [Field k] [CharZero k] (x v : σ → k)
    (h : RingHom.ker (aeval (R := ℚ) x).toRingHom ≤ RingHom.ker
      (aeval (R := ℚ)
        (fun i ↦ Polynomial.C (x i) + Polynomial.X * Polynomial.C (v i))).toRingHom) :
    ∃ δ : Derivation ℤ k k, ∀ i, δ (x i) = v i := by
  let g := aeval (R := ℚ) (fun i ↦ Polynomial.C (x i) + Polynomial.X * Polynomial.C (v i))
  let e : TrivSqZeroExt k k := TrivSqZeroExt.inr 1
  let T := Polynomial.aeval (R := k) e
  let z : σ → TrivSqZeroExt k k := fun i ↦ ⟨x i, v i⟩
  have he : (T.restrictScalars ℚ).comp g = aeval (R := ℚ) z := by
    refine algHom_ext fun i ↦ ?_
    calc
      _ = z i := by
        simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, g, aeval_X, map_add,
          map_mul, T, Polynomial.aeval_C, Polynomial.aeval_X]
        change (TrivSqZeroExt.inl (x i) : TrivSqZeroExt k k) + e * TrivSqZeroExt.inl (v i) = z i
        apply TrivSqZeroExt.ext <;> simp [e, z]
      _ = _ := (aeval_X (R := ℚ) z i).symm
  refine exists_derivation_of_sqZero x v fun p hp ↦ ?_
  have hp' : g p = 0 := h hp
  change aeval (R := ℚ) z p = 0
  rw [← he, AlgHom.comp_apply, hp', map_zero]

end MvPolynomial
