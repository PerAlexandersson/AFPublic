/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.LiftBoundary
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.SplittingDepth
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ColumnSplitting
public import AFPublic.Shared.RingTheory.MvPolynomial.PrimeGenericPoint
import AFPublic.StretchedLRFiniteness.Skeleton.ProjectiveTangent
import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
public import AFPublic.Shared.RepresentationTheory.Quiver.SelfExtensionVelocity
import AFPublic.StretchedLRFiniteness.Skeleton.DeterminantIncidence
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
import AFPublic.StretchedLRFiniteness.Skeleton.StabilityInterface
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.King
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Detecting tangent classes with a second determinant

In the framed argument for `local-theorem-1` we retain the same second
determinant for every tangent vector at a source with integral divisor.
The splitting may require a different power for each vector.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver Quiver.RepSpace Quiver.RepSpace.Reduction

variable {p : Pair}

open Classical in
/-- A second actual determinant with relatively prime equation. Its
nonvanishing locus lies in the full Euler-semistable locus. -/
theorem exists_second_determinant (hp : p.IsReduced)
    (τ : AIdx p.source p.target ≃ VIdx p.source p.target)
    (U : CoordRep ℂ p.quiver.Vertex p.source) (hf : Irreducible (rightSchofieldMatrix τ U).det) :
    ∃ Y : CoordRep ℂ p.quiver.Vertex p.source,
      (rightSchofieldMatrix τ Y).det ≠ 0 ∧
      IsRelPrime (rightSchofieldMatrix τ U).det (rightSchofieldMatrix τ Y).det ∧
      ∀ W : CoordRep ℂ p.quiver.Vertex p.target,
        eval (arrowCoords p.target p.target ℂ W) (rightSchofieldMatrix τ Y).det ≠ 0 →
          IsSemistable (coordLeftEulerWeight p.source) W := by
  obtain ⟨x, hx⟩ := target_evaluation_gcdOne_of_span τ (complete_target_span τ)
    hp.2.2.2.2.2.2.2.1 _ hf
  obtain ⟨Y, rfl⟩ : ∃ Y : CoordRep ℂ p.quiver.Vertex p.source,
      arrowCoords p.source p.source ℂ Y = x := (arrowCoords _ _ ℂ).surjective _
  rw [specializeRight_flip_determinantPolynomial] at hx
  have he : (rightSchofieldMatrix τ Y).det = targetDeterminant τ Y :=
    rightSchofieldMatrix_det τ Y
  rw [← he] at hx
  refine ⟨Y, fun h ↦ hx (by rw [h]; exact dvd_zero _), hf.isRelPrime_iff_not_dvd.mpr hx, ?_⟩
  intro W hw
  refine isSemistable_of_eval_ne_zero ?_ W hw
  rw [he, ← eulerWeightLeft_eq_coordLeftEulerWeight, ← complete_target_span τ]
  exact Submodule.subset_span ⟨Y, rfl⟩

open Classical in
/-- Polynomial data obtained by clearing a splitting on one principal open
and comparing its class to local lifts on the semistable locus. -/
@[expose] def FramedSplitting (τ : AIdx p.source p.target ≃ VIdx p.source p.target)
    (U Y ξ : CoordRep ℂ p.quiver.Vertex p.source) : Prop :=
  let A := rightSchofieldMatrix τ U
  let d := (rightSchofieldMatrix τ Y).det
  ∃ n : ℕ, 0 < n ∧ ∃ V, IsTwistedLift τ n V ∧ LocallyDivisibleLift p.source A V (d ^ n) ∧
    ∃ W, d ^ n • sourceExtensionBlock τ ξ + V * A = A * W

open Classical in
/-- Any linear map on a space of self-extension classes that produces
framed splittings for its kernel must be injective. -/
theorem injective_of_framed_splitting (hp : p.IsReduced)
    (τ : AIdx p.source p.target ≃ VIdx p.source p.target)
    (U Y : CoordRep ℂ p.quiver.Vertex p.source)
    (hf : (rightSchofieldMatrix τ U).det ≠ 0) (hd : (rightSchofieldMatrix τ Y).det ≠ 0)
    (hc : IsRelPrime (rightSchofieldMatrix τ U).det (rightSchofieldMatrix τ Y).det)
    (E : Submodule ℂ (extSpace U U)) {H : Type*} [AddCommGroup H] [Module ℂ H]
    (κ : E →ₗ[ℂ] H)
    (hs : ∀ v, κ v = 0 → ∃ ξ, (LinearMap.range (homDifferential U U)).mkQ ξ = (v : extSpace U U) ∧
      FramedSplitting (p := p) τ U Y ξ) :
    Function.Injective κ := by
  apply (injective_iff_map_eq_zero κ).mpr
  intro v hv
  obtain ⟨ξ, hξ, n, hn, V, hV, hloc, hW⟩ := hs v hv
  have h := source_coboundary_of_semistable_lift
    (fun i j e ↦ p.quiver.increasing i j ⟨e⟩) hp.2.2.1 τ U Y ξ hn hf hd hc V hV hloc hW
  apply Subtype.ext
  rw [← hξ]
  exact (Submodule.Quotient.mk_eq_zero _).mpr h

open Classical in
/-- The projective determinant has at most `coeff - 1` independent coordinates.
A class map on the kernel of its derivative supplies the remaining dimensions
if each class in its kernel admits the indicated framed splitting. -/
theorem source_degree_le_of_framed_splitting (hp : p.IsReduced)
    (τ : AIdx p.source p.target ≃ VIdx p.source p.target)
    (U : CoordRep ℂ p.quiver.Vertex p.source) (hf : Irreducible (rightSchofieldMatrix τ U).det)
    (dp : extSpace U U →ₗ[ℂ] (Fin (p.coeff - 1) → ℂ))
    {H : Type*} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    (κ : LinearMap.ker dp →ₗ[ℂ] H)
    (hs : ∀ Y : CoordRep ℂ p.quiver.Vertex p.source,
      (rightSchofieldMatrix τ Y).det ≠ 0 →
      IsRelPrime (rightSchofieldMatrix τ U).det (rightSchofieldMatrix τ Y).det →
      (∀ W : CoordRep ℂ p.quiver.Vertex p.target,
        eval (arrowCoords p.target p.target ℂ W) (rightSchofieldMatrix τ Y).det ≠ 0 →
          IsSemistable (coordLeftEulerWeight p.source) W) →
      ∀ v, κ v = 0 → ∃ ξ, (LinearMap.range (homDifferential U U)).mkQ ξ = (v : extSpace U U) ∧
        FramedSplitting (p := p) τ U Y ξ) :
    p.sourceDegree ≤ p.coeff - 1 + Module.finrank ℂ H := by
  obtain ⟨Y, hd, hc, hO⟩ := exists_second_determinant hp τ U hf
  have hi := injective_of_framed_splitting hp τ U Y hf.ne_zero hd hc _ κ (hs Y hd hc hO)
  have he : p.sourceDegree ≤ Module.finrank ℂ (extSpace U U) :=
    euler_le_selfExt U hp.2.2.2.1.1
  apply he.trans
  rw [← dp.finrank_range_add_finrank_ker]
  refine Nat.add_le_add ?_ (LinearMap.finrank_le_finrank_of_injective hi)
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
    (LinearMap.range dp).finrank_le

open Classical in
/-- It suffices to split the first-order presentation rationally, with a
regular cokernel class at the semistable points of the determinant divisor.
Neither an equivariant choice nor a special denominator is required. -/
theorem source_degree_le_of_regular_splitting (hp : p.IsReduced)
    (τ : AIdx p.source p.target ≃ VIdx p.source p.target)
    (U : CoordRep ℂ p.quiver.Vertex p.source) (hf : Irreducible (rightSchofieldMatrix τ U).det)
    (dp : extSpace U U →ₗ[ℂ] (Fin (p.coeff - 1) → ℂ))
    {H : Type*} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    (κ : LinearMap.ker dp →ₗ[ℂ] H)
    (hs : ∀ v, κ v = 0 → ∃ ξ, (LinearMap.range (homDifferential U U)).mkQ ξ = (v : extSpace U U) ∧
      RegularSplitting p.source (rightSchofieldMatrix τ U) (sourceExtensionBlock τ ξ)) :
    p.sourceDegree ≤ p.coeff - 1 + Module.finrank ℂ H := by
  apply source_degree_le_of_framed_splitting hp τ U hf dp κ
  intro Y _ _ hO v hv
  obtain ⟨ξ, hξ, h⟩ := hs v hv
  obtain ⟨n, hn, V, hV⟩ := h.clear hf.ne_zero _ hO
  obtain ⟨Z, hz, hZ⟩ := hV.exists_twisted τ U Y ξ
  exact ⟨ξ, hξ, n, hn, Z, hz, hZ⟩

open Classical in
/-- It suffices to check a rational splitting at primes of ambient height
at most two on the semistable part of the determinant. -/
theorem source_degree_le_of_divisorial_splitting (hp : p.IsReduced)
    (τ : AIdx p.source p.target ≃ VIdx p.source p.target)
    (U : CoordRep ℂ p.quiver.Vertex p.source) (hf : Irreducible (rightSchofieldMatrix τ U).det)
    (dp : extSpace U U →ₗ[ℂ] (Fin (p.coeff - 1) → ℂ))
    {H : Type*} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    (κ : LinearMap.ker dp →ₗ[ℂ] H)
    (hs : ∀ v, κ v = 0 → ∃ ξ, (LinearMap.range (homDifferential U U)).mkQ ξ = (v : extSpace U U) ∧
      DivisorialSplitting p.source (rightSchofieldMatrix τ U) (sourceExtensionBlock τ ξ)) :
    p.sourceDegree ≤ p.coeff - 1 + Module.finrank ℂ H := by
  apply source_degree_le_of_regular_splitting hp τ U hf dp κ
  intro v hv
  obtain ⟨ξ, hξ, h⟩ := hs v hv
  exact ⟨ξ, hξ, h.regular hf.ne_zero⟩

open Classical in
/-- The remaining comparison at a fixed source. On the slice of
determinant-preserving velocities the kernel of a class map must
trivialize the adjugate column line. -/
@[expose] def HasColumnComparison (p : Pair)
    (τ : AIdx p.source p.target ≃ VIdx p.source p.target)
    (U : CoordRep ℂ p.quiver.Vertex p.source) (hf : Irreducible (rightSchofieldMatrix τ U).det)
    (n : ℕ) : Prop :=
  let A := rightSchofieldMatrix τ U
  let I : Ideal (MvPolynomial (RepVar p.target) ℂ) := Ideal.span {A.det}
  let _ : I.IsPrime := Ideal.isPrime_span_singleton_of_prime hf.prime
  ∀ (σ : extSpace U U →ₗ[ℂ] CoordRep ℂ p.quiver.Vertex p.source)
    (dp : extSpace U U →ₗ[ℂ] (Fin (p.coeff - 1) → ℂ)),
    (∀ v, (LinearMap.range (homDifferential U U)).mkQ (σ v) = v) →
    (∀ v, dp v = 0 ↔ ∃ c : ℂ, (A.adjugate * sourceExtensionBlock τ (σ v)).trace = c • A.det) →
    ∃ κ : LinearMap.ker dp →ₗ[ℂ] (Fin n → ℂ), ∀ v, κ v = 0 →
      TrivialColumn p.source (primeGenericPointHom I) A (sourceExtensionBlock τ (σ v))

private theorem exists_fraction {ι : Type} (I : Ideal (MvPolynomial ι ℂ)) [I.IsPrime]
    (x : PrimeFunctionField I) :
    ∃ a b, primeGenericPointHom I b ≠ 0 ∧
      primeGenericPointHom I b * x = primeGenericPointHom I a := by
  let R := MvPolynomial ι ℂ ⧸ I
  obtain ⟨r, s, hs, hr⟩ := IsFractionRing.div_surjective R x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) r
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) s
  have hb : algebraMap R (PrimeFunctionField I) (Ideal.Quotient.mk I b) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
  exact ⟨a, b, hb, (mul_comm _ _).trans ((div_eq_iff hb).mp hr).symm⟩

open Classical in
/-- The column comparison bounds the degree for every reduced pair. -/
theorem source_degree_le_of_column_comparison (hp : p.IsReduced)
    (τ : AIdx p.source p.target ≃ VIdx p.source p.target)
    (U : CoordRep ℂ p.quiver.Vertex p.source) (hf : Irreducible (rightSchofieldMatrix τ U).det)
    {n : ℕ} (h : HasColumnComparison p τ U hf n) : p.sourceDegree ≤ p.coeff - 1 + n := by
  obtain ⟨σ, dp, hσ, ht⟩ := exists_projective_trace hp τ U hf.ne_zero
  obtain ⟨κ, hκ⟩ := h σ dp hσ ht
  have hn : Module.finrank ℂ (Fin n → ℂ) = n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  rw [← hn]
  apply source_degree_le_of_divisorial_splitting hp τ U hf dp κ
  intro v hv
  let A := rightSchofieldMatrix τ U
  let I : Ideal (MvPolynomial (RepVar p.target) ℂ) := Ideal.span {A.det}
  let _ : I.IsPrime := Ideal.isPrime_span_singleton_of_prime hf.prime
  have hker (r) : primeGenericPointHom I r = 0 ↔ A.det ∣ r :=
    (primeGenericPoint_eq_zero_iff I r).trans Ideal.mem_span_singleton
  refine ⟨σ v, hσ v, ?_⟩
  have hs := (hκ v hv).residue hf _ hker (exists_fraction I) ((ht v).mp v.property)
  exact hs.divisorial hf.ne_zero

end StretchedLRFiniteness.Skeleton
