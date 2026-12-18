/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeConnectingCertificate
public import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeDerivativeSpan
public import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeDimensions
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeInjective
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalTwo
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
import AFPublic.StretchedLRFiniteness.Skeleton.FactorSplitRank
import AFPublic.StretchedLRFiniteness.Skeleton.GlobalSpanningAdapters
import AFPublic.StretchedLRFiniteness.Skeleton.StabilityInterface
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.TargetExtensionLine
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Closed
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalSchurStability
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import AFPublic.Shared.RingTheory.MvPolynomial.EvaluationBases
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic

/-! # The degree bound from the first-coefficient gcd -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace MvPolynomial

variable {Q : FiniteAcyclicQuiver} {a c : Q.Vertex → ℕ}

local notation "F" => ChartDiagonalField ℂ a c
local notation "D" => MvPolynomial (ChartDiagonalVar a c) ℂ
local notation "ExtPolynomial" => MvPolynomial (AIdx c a) F

-- The coefficients are fractions over the full diagonal polynomial ring.
set_option synthInstance.maxHeartbeats 80000 in
-- The span bound uses both bases and their evaluation over the diagonal field.
set_option maxHeartbeats 800000 in
theorem finrank_target_derivative_span_le {k : ℕ}
    (hp : Pair.IsReduced ⟨Q, a, a + c⟩) (hk : Pair.coeff ⟨Q, a, a + c⟩ = k)
    (τ : AIdx a (a + c) ≃ VIdx a (a + c)) :
    Module.finrank F (Submodule.span F (Set.range fun w =>
      (evalLeftLine (diagonalSource ℂ a c) w (chartExtensionRestriction ℂ a c)
        (determinantPolynomial τ)).coeff 1)) ≤ k - 1 := by
  classical
  let p : Pair := ⟨Q, a, a + c⟩
  have hk₀ := three_le_coeff_of_reduced p hp
  let _ : NeZero k := ⟨by change p.coeff = k at hk; lia⟩
  have hDW := globalFactorDeterminantalSpanningInput_of_algebraicallyClosedSincere_input
    Spanning.algebraicallyClosedSincereSpanningInput
  obtain ⟨hl, hr, _, _⟩ := factorDeterminantalSpanningInput_of_globalSpanning hDW p hp τ
  have hb : ∃ (B : Module.Basis (Fin k) ℂ (semiInvariants ℂ a (eulerWeightRight (a + c))))
      (E : Module.Basis (Fin k) ℂ (semiInvariants ℂ (a + c) (eulerWeightLeft a))),
      determinantPolynomial τ = ∑ i, rename Sum.inl (B i).val * rename Sum.inr (E i).val := by
    rw [← hk]
    exact exists_evaluation_bases (determinantPolynomial τ)
      ((sourceEvaluationSpan_determinantPolynomial τ).trans hl)
      ((targetEvaluationSpan_determinantPolynomial τ).trans hr)
  obtain ⟨B, E, he⟩ := hb
  let v := diagonalSource ℂ a c
  let ψ := chartExtensionRestriction ℂ a c
  let L := Fintype.linearCombination F (fun i => ψ (E i))
  let z : Fin k → F := fun i => aeval v (B i).val
  have hz : z ≠ 0 := by
    intro hz
    apply B.ne_zero 0
    apply Subtype.ext
    apply diagonalSource_aeval_injective (a := a) (b := c)
    rw [Submodule.coe_zero, map_zero (aeval (R := ℂ) v)]
    exact congrFun hz 0
  have hLz : L z = 0 := diagonalSource_pairing_zero hp.2.2.2.1.1 τ
    (fun i => (B i).val) (fun i => (E i).val) he
  have hsub : Submodule.span F (Set.range fun w =>
      (evalLeftLine v w ψ (determinantPolynomial τ)).coeff 1) ≤ LinearMap.range L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    let _ := Fintype.ofFinite (RepVar a)
    refine ⟨_, (coeff_one_evalLeftLine _ (fun i => (B i).val) (fun i => (E i).val)
      he v w ψ ?_).symm⟩
    intro t
    simp [ψ, chartExtensionRestriction, chartGenericMap, chartCoefficientEquiv]
    rfl
  have hne : (⟨z, hLz⟩ : LinearMap.ker L) ≠ 0 := by
    intro h
    exact hz (congrArg Subtype.val h)
  let : Nontrivial (LinearMap.ker L) := nontrivial_of_ne _ _ hne
  have hker : 0 < Module.finrank F (LinearMap.ker L) := Module.finrank_pos_iff.mpr inferInstance
  have hrank := LinearMap.finrank_range_add_finrank_ker L
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrank
  exact (Submodule.finrank_mono hsub).trans (by lia)

-- The coefficients are fractions over the full diagonal polynomial ring.
set_option synthInstance.maxHeartbeats 80000 in
-- The comparison uses the extension and both diagonal representations.
set_option maxHeartbeats 800000 in
/-- The diagonal chart provides a matrix of linear forms whose maximal
minors span exactly the first coefficients, without a gcd assumption. -/
theorem exists_target_connecting_presentation_standard
    (hp : Pair.IsReduced ⟨Q, a, a + c⟩) (hExt : genericExt a c ℂ = 0)
    (τ : AIdx a (a + c) ≃ VIdx a (a + c)) :
    let A := diagonalSubrep a c
    let B := diagonalQuotient a c
    ∃ (n : ℕ) (h : Module.Basis (Fin n) F (homSpace A B))
      (e : Module.Basis (Fin (n + 1)) F (extSpace A A))
      (bZ : Module.Basis (AIdx c a) F
        (ArrowMaps F Q.Vertex (fun i => Fin (c i) → F) (fun i => Fin (a i) → F))),
      bZ = (Pi.basisFun F (AIdx c a)).map (arrowCoords c a F).symm ∧
      Pair.sourceDegree ⟨Q, a, a + c⟩ = n + 1 ∧
      Submodule.span F (Set.range (Matrix.signedMaximalMinor (targetConnectingMatrix A B h e bZ))) =
        Submodule.span F (Set.range fun w => (evalLeftLine (diagonalSource ℂ a c) w
          (chartExtensionRestriction ℂ a c) (determinantPolynomial τ)).coeff 1) := by
  classical
  let _ : Infinite F := Infinite.of_injective _ ((IsFractionRing.injective D F).comp
    (C_injective _ _))
  let A := diagonalSubrep a c
  let B := diagonalQuotient a c
  have hs : Function.Surjective (homDifferential A B) := by
    rw [← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff]
    have ht := diagonalQuotient_ext_zero_of_genericExt hExt
    rw [Module.finrank_zero_iff] at ht
    exact ht
  obtain ⟨hd, he⟩ := diagonal_connecting_dimensions_of_genericExt hp hExt
  let h := Module.finBasis F (homSpace A B)
  let e := Module.finBasisOfFinrankEq F (extSpace A A) he
  let P := fun w => (evalLeftLine (diagonalSource ℂ a c) w
    (chartExtensionRestriction ℂ a c) (determinantPolynomial τ)).coeff 1
  obtain ⟨bZ, heq, hbZ⟩ := range_schofield_extension_standard τ (diagonalSource ℂ a c)
    (fun i => algebraMap D F (X (.inr i))) A B rfl rfl
    (Reduction.homSpaceId_ne_zero_of_dimension_ne_zero A hp.2.2.2.1.1)
    (diagonalSubrep_schur hp) hs h e P (by
      intro w z
      refine ⟨Polynomial.map (eval z) (evalLeftLine (diagonalSource ℂ a c) w
        (chartExtensionRestriction ℂ a c) (determinantPolynomial τ)), ?_,
        eval_target_line τ w z⟩
      rw [Polynomial.coeff_map])
  refine ⟨_, h, e, bZ, heq, hd.trans he, ?_⟩
  change _ = Submodule.span F (Set.range P)
  rw [hbZ, Submodule.span_eq]

/-- The diagonal chart provides a matrix of linear forms whose maximal
minors span exactly the first coefficients, without a gcd assumption. -/
theorem exists_target_connecting_presentation
    (hp : Pair.IsReduced ⟨Q, a, a + c⟩) (hExt : genericExt a c ℂ = 0)
    (τ : AIdx a (a + c) ≃ VIdx a (a + c)) :
    let A := diagonalSubrep a c
    let B := diagonalQuotient a c
    ∃ (n : ℕ) (h : Module.Basis (Fin n) F (homSpace A B))
      (e : Module.Basis (Fin (n + 1)) F (extSpace A A))
      (bZ : Module.Basis (AIdx c a) F
        (ArrowMaps F Q.Vertex (fun i => Fin (c i) → F) (fun i => Fin (a i) → F))),
      Pair.sourceDegree ⟨Q, a, a + c⟩ = n + 1 ∧
      Submodule.span F (Set.range (Matrix.signedMaximalMinor (targetConnectingMatrix A B h e bZ))) =
        Submodule.span F (Set.range fun w => (evalLeftLine (diagonalSource ℂ a c) w
          (chartExtensionRestriction ℂ a c) (determinantPolynomial τ)).coeff 1) := by
  obtain ⟨n, h, e, bZ, _, hd, he⟩ := exists_target_connecting_presentation_standard hp hExt τ
  exact ⟨n, h, e, bZ, hd, he⟩

/-- Gcd one of the first coefficients supplies a connecting certificate at any coefficient. -/
theorem connecting_certificate_of_derivative_gcd_one {k : ℕ}
    (hp : Pair.IsReduced ⟨Q, a, a + c⟩) (hk : Pair.coeff ⟨Q, a, a + c⟩ = k)
    (hExt : genericExt a c ℂ = 0) (τ : AIdx a (a + c) ≃ VIdx a (a + c))
    (hgcd : ∀ f : ExtPolynomial, (∀ w, f ∣ (evalLeftLine (diagonalSource ℂ a c) w
      (chartExtensionRestriction ℂ a c) (determinantPolynomial τ)).coeff 1) → IsUnit f) :
    Nonempty (AffineConnectingCertificate (Pair.sourceDegree ⟨Q, a, a + c⟩) k) := by
  classical
  obtain ⟨n, h, e, bZ, hd, hspan⟩ := exists_target_connecting_presentation hp hExt τ
  let A := diagonalSubrep a c
  let B := diagonalQuotient a c
  let P := fun w => (evalLeftLine (diagonalSource ℂ a c) w
    (chartExtensionRestriction ℂ a c) (determinantPolynomial τ)).coeff 1
  let M := targetConnectingMatrix A B h e bZ
  let V := Submodule.span F (Set.range P)
  have hh : Submodule.span F (Set.range (Matrix.signedMaximalMinor M)) = V := hspan
  let _ : Module.Finite F V := hh ▸ Module.Finite.span_of_finite F (Set.finite_range _)
  refine ⟨AffineConnectingCertificate.of_restricted_span F (AIdx c a) hd
    M ?_ V hspan ?_ (finrank_target_derivative_span_le hp hk τ)⟩
  · intro i j
    exact congrFun (congrFun (eval_zero_targetConnectingMatrix A B h e bZ) i) j
  · intro f hf
    exact hgcd f fun w => hf (P w) (Submodule.subset_span (Set.mem_range_self w))

/-- The source degree is strictly below the coefficient when the first-coefficient
system on the target extension chart has gcd one. -/
theorem sourceDegree_le_of_derivative_gcd_one
    (hp : Pair.IsReduced ⟨Q, a, a + c⟩) (hExt : genericExt a c ℂ = 0)
    (τ : AIdx a (a + c) ≃ VIdx a (a + c))
    (hgcd : ∀ f : ExtPolynomial, (∀ w, f ∣ (evalLeftLine (diagonalSource ℂ a c) w
      (chartExtensionRestriction ℂ a c) (determinantPolynomial τ)).coeff 1) → IsUnit f) :
    Pair.sourceDegree ⟨Q, a, a + c⟩ ≤ Pair.coeff ⟨Q, a, a + c⟩ - 1 := by
  obtain ⟨C⟩ := connecting_certificate_of_derivative_gcd_one hp rfl hExt τ hgcd
  exact C.degree_le

theorem nonempty_target_extension_indices
    (hp : Pair.IsReduced ⟨Q, a, a + c⟩) : Nonempty (AIdx c a) := by
  classical
  by_contra hn
  let : IsEmpty (AIdx c a) := not_nonempty_iff.mp hn
  have hca : genericExt c a ℂ = 0 := by simp [genericExt]
  have hsub : ∀ B : CoordRep ℂ Q.Vertex (a + c), HasSubrepOfDim B c := by
    rw [add_comm a c]
    exact forall_hasSubrepOfDim_iff_genericExt_eq_zero.mpr hca
  have horth : eulerForm Q.Vertex (fun i => (a i : ℤ)) (fun i => ((a + c) i : ℤ)) = 0 :=
    hp.1.1.1
  have hneg : 1 < srcDeg a := hp.1.2.2.2.1
  have hc : c ≠ 0 := by
    intro hc
    rw [hc, add_zero] at horth
    unfold srcDeg at hneg
    lia
  have hproper : c ≠ a + c := by
    intro h
    apply hp.2.2.2.1.1
    funext i
    have hi : c i = a i + c i := congrFun h i
    change a i = 0
    lia
  obtain ⟨x, hx⟩ := hp.1.2.2.1.exists_point
  let B : CoordRep ℂ Q.Vertex (a + c) := (arrowCoords (a + c) (a + c) ℂ).symm x
  have hB := Reduction.isDimensionStable_of_subrep_inequalities (eulerWeightLeft a) B
    hp.2.2.2.2.1.1 hx.1 hx.2
  have hw := hB.2.2 c hc hproper (hsub B)
  rw [eulerWeightLeft_eq_coordLeftEulerWeight, Reduction.weight_coordLeftEulerWeight] at hw
  rw [Reduction.eulerForm_add_right_nat] at horth
  unfold srcDeg at hneg
  lia

/-- A source degree above the bound forces an irreducible common factor of all first
coefficients, for every choice of determinant indexing. -/
theorem exists_irreducible_common_derivative_factor
    (hp : Pair.IsReduced ⟨Q, a, a + c⟩) (hExt : genericExt a c ℂ = 0)
    (hdeg : Pair.coeff ⟨Q, a, a + c⟩ - 1 < Pair.sourceDegree ⟨Q, a, a + c⟩)
    (τ : AIdx a (a + c) ≃ VIdx a (a + c)) :
    ∃ f : ExtPolynomial, Irreducible f ∧
      ∀ w, f ∣ (evalLeftLine (diagonalSource ℂ a c) w
        (chartExtensionRestriction ℂ a c) (determinantPolynomial τ)).coeff 1 := by
  classical
  let P := fun w => (evalLeftLine (diagonalSource ℂ a c) w
    (chartExtensionRestriction ℂ a c) (determinantPolynomial τ)).coeff 1
  have hn : ¬ ∀ f : ExtPolynomial, (∀ w, f ∣ P w) → IsUnit f :=
    fun hgcd => hdeg.not_ge (sourceDegree_le_of_derivative_gcd_one hp hExt τ hgcd)
  push Not at hn
  obtain ⟨g, hg, hnu⟩ := hn
  by_cases hg0 : g = 0
  · subst g
    obtain ⟨i⟩ := nonempty_target_extension_indices hp
    refine ⟨X i, (prime_X (R := F) (i := i)).irreducible, fun w => ?_⟩
    change X i ∣ P w
    rw [zero_dvd_iff.mp (hg w)]
    exact dvd_zero _
  · obtain ⟨f, hf, hfg⟩ := WfDvdMonoid.exists_irreducible_factor hnu hg0
    exact ⟨f, hf, fun w => hfg.trans (hg w)⟩

end StretchedLRFiniteness.Skeleton
