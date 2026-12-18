/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.DerivativeGcd
public import AFPublic.Shared.LinearAlgebra.Matrix.MinorDegreeBound
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.TargetConnectingJump
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalSchurStability
public import AFPublic.Shared.RingTheory.MvPolynomial.PrimeGenericPoint
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.NumericalNoBoundaryCertificates
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.RestrictionRank
import AFPublic.StretchedLRFiniteness.Skeleton.StabilityInterface
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Tactic

/-! # The exceptional divisor in the injective derivative calculation -/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction MvPolynomial

variable {Q : FiniteAcyclicQuiver} {a c : Q.Vertex → ℕ}

local notation "F" => ChartDiagonalField ℂ a c
local notation "Z" => AIdx c a
local notation "P" => MvPolynomial Z F

/-- A common divisor on the extension chart. No prime component of it
is a fixed divisor of the complete system on that chart. -/
structure DerivativeDivisor (a c : Q.Vertex → ℕ)
    (τ : AIdx a (a + c) ≃ VIdx a (a + c))
    (f : MvPolynomial (AIdx c a) (ChartDiagonalField ℂ a c)) : Prop where
  ne_zero : f ≠ 0
  divides : ∀ w, f ∣ (evalLeftLine (diagonalSource ℂ a c) w
    (chartExtensionRestriction ℂ a c) (determinantPolynomial τ)).coeff 1
  visible : ∀ p, Irreducible p → p ∣ f →
    ∃ s ∈ semiInvariants ℂ (a + c) (eulerWeightLeft a),
      ¬ p ∣ chartExtensionRestriction ℂ a c s

/-- Every deficit in the connecting-minor span contributes to the
common factor, including multiplicities. -/
theorem exists_large_derivative_divisor (hp : Pair.IsReduced ⟨Q, a, a + c⟩)
    (hExt : genericExt a c ℂ = 0) (τ : AIdx a (a + c) ≃ VIdx a (a + c)) :
    ∃ f : P, DerivativeDivisor a c τ f ∧
      Pair.sourceDegree ⟨Q, a, a + c⟩ ≤ f.totalDegree + (Pair.coeff ⟨Q, a, a + c⟩ - 1) := by
  classical
  let p : Pair := ⟨Q, a, a + c⟩
  let _ : Nonempty Z := nonempty_target_extension_indices hp
  obtain ⟨n, h, e, bZ, hd, he⟩ := exists_target_connecting_presentation hp hExt τ
  let A := diagonalSubrep a c
  let B := diagonalQuotient a c
  let M := targetConnectingMatrix A B h e bZ
  obtain ⟨f, hf, hdiv, hr⟩ := Matrix.exists_large_common_factor_of_linear M
    (targetConnectingMatrix_isHomogeneous A B h e bZ)
  refine ⟨f, ⟨hf, ?_, ?_⟩, ?_⟩
  · have hle : Submodule.span F (Set.range (Matrix.signedMaximalMinor M)) ≤
        (Ideal.span {f} : Ideal P).restrictScalars F := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Ideal.mem_span_singleton.mpr (hdiv i)
    rw [he] at hle
    intro w
    exact Ideal.mem_span_singleton.mp (hle (Submodule.subset_span (Set.mem_range_self w)))
  · intro g hg _
    by_contra! hcommon
    have hu := ((pair_isStableNegative_iff_shared p).mp hp.1).target_semiInvariants_ne_bot
    rw [← eulerWeightLeft_eq_coordLeftEulerWeight] at hu
    exact hg.not_isUnit (chartExtensionRestriction_common_divisor_isUnit (eulerWeightLeft a)
      (chartDiagonal_surjective_of_genericExt_eq_zero hExt) hu hp.2.2.2.2.2.2.2.1 g hcommon)
  · rw [he] at hr
    rw [hd]
    exact hr.trans (Nat.add_le_add_left (finrank_target_derivative_span_le hp rfl τ) _)

/-- At the generic point of each irreducible component the common divisor
vanishes, while some complete target section survives. -/
theorem DerivativeDivisor.visible_component
    {τ : AIdx a (a + c) ≃ VIdx a (a + c)} {f : P} (hf : DerivativeDivisor a c τ f)
    {p : P} (hp : Irreducible p) (hd : p ∣ f) :
    let I : Ideal P := Ideal.span {p}
    ∃ _ : I.IsPrime, primeGenericPointHom I f = 0 ∧
      ∃ s ∈ semiInvariants ℂ (a + c) (eulerWeightLeft a),
        primeGenericPointHom I (chartExtensionRestriction ℂ a c s) ≠ 0 := by
  let I : Ideal P := Ideal.span {p}
  let hI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  obtain ⟨s, hs, hn⟩ := hf.visible p hp hd
  refine ⟨hI, (primeGenericPoint_eq_zero_iff I f).mpr (Ideal.mem_span_singleton.mpr hd),
    s, hs, primeGenericPoint_avoids I ?_⟩
  exact fun h => hn (Ideal.mem_span_singleton.mp h)

-- The diagonal function field and the three bases occur together in the conclusion.
set_option synthInstance.maxHeartbeats 80000 in
-- Comparing specialized minors involves the Hom, Ext and arrow bases.
set_option maxHeartbeats 800000 in
/-- Each component gives a kernel after specialization to its function
field. At zeros over the diagonal field this yields an extra morphism
to the corresponding upper block extension. -/
theorem DerivativeDivisor.exists_rank_drop
    {τ : AIdx a (a + c) ≃ VIdx a (a + c)} {f : P} (hf : DerivativeDivisor a c τ f)
    (hp : Pair.IsReduced ⟨Q, a, a + c⟩) (hExt : genericExt a c ℂ = 0) :
    let A := diagonalSubrep a c
    let B := diagonalQuotient a c
    ∃ (n : ℕ) (h : Module.Basis (Fin n) F (homSpace A B))
      (e : Module.Basis (Fin (n + 1)) F (extSpace A A))
      (bZ : Module.Basis Z F
        (ArrowMaps F Q.Vertex (fun i => Fin (c i) → F) (fun i => Fin (a i) → F))),
      let M := targetConnectingMatrix A B h e bZ
      Pair.sourceDegree ⟨Q, a, a + c⟩ = n + 1 ∧
      (∀ i, f ∣ Matrix.signedMaximalMinor M i) ∧
      (∀ (L : Type) [Field L] (φ : P →+* L), φ f = 0 →
        ∃ x : Fin n → L, x ≠ 0 ∧ (M.map φ).mulVec x = 0) ∧
      (∀ z : Z → F, eval z f = 0 →
        2 ≤ Module.finrank F (homSpace A (upperBlockRep A B (∑ i, z i • bZ i)))) := by
  obtain ⟨n, h, e, bZ, hd, he⟩ := exists_target_connecting_presentation hp hExt τ
  let A := diagonalSubrep a c
  let B := diagonalQuotient a c
  let M := targetConnectingMatrix A B h e bZ
  have hle : Submodule.span F (Set.range (Matrix.signedMaximalMinor M)) ≤
      (Ideal.span {f} : Ideal P).restrictScalars F := by
    rw [he]
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    exact Ideal.mem_span_singleton.mpr (hf.divides w)
  have hdiv : ∀ i, f ∣ Matrix.signedMaximalMinor M i :=
    fun i => Ideal.mem_span_singleton.mp (hle (Submodule.subset_span (Set.mem_range_self i)))
  refine ⟨n, h, e, bZ, hd, hdiv, ?_, ?_⟩
  · intro L _ φ hφ
    exact Matrix.exists_kernel_of_dvd_signedMaximalMinor φ M hφ hdiv
  · intro z hz
    exact two_le_finrank_homSpace_upperBlockRep_of_dvd_signedMaximalMinor A B (homSpaceId A)
      (homSpaceId_ne_zero_of_dimension_ne_zero A hp.2.2.2.1.1) h e bZ z hz hdiv

end StretchedLRFiniteness.Skeleton
