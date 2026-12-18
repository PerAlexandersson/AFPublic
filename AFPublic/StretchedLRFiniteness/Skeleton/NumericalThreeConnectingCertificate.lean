/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.LinearAlgebra.Matrix.GcdCofactorIndependence
public import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeReduction
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! # Affine connecting certificates for the coefficient-three minimum bound -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

/-- The concrete matrix output of constant-pivot Hom/Ext elimination. The required
rank bound is on the restricted unit space; degree is the number of matrix rows. -/
structure AffineConnectingCertificate (degree coefficient : ℕ) where
  coeffField : Type
  [coeffField_field : Field coeffField]
  parameters : Type
  columns : ℕ
  degree_eq : degree = columns + 1
  matrix : Matrix (Fin (columns + 1)) (Fin columns) (MvPolynomial parameters coeffField)
  split_zero : ∀ i j, MvPolynomial.eval (fun _ => 0) (matrix i j) = 0
  minors_gcd_one : ∀ f : MvPolynomial parameters coeffField,
    (∀ row : Fin columns → Fin (columns + 1), f ∣ (matrix.submatrix row id).det) → IsUnit f
  restricted_units : Submodule coeffField (MvPolynomial parameters coeffField)
  restricted_finite : Module.Finite coeffField restricted_units
  minors_mem : ∀ i, Matrix.signedMaximalMinor matrix i ∈ restricted_units
  restriction_rank : Module.finrank coeffField restricted_units ≤ coefficient - 1

/-- Construct the certificate from equality with the actual gcd-one restricted
unit space. Mere containment of the minors in a gcd-one space does not suffice. -/
def AffineConnectingCertificate.of_restricted_span {d k n : ℕ} (F σ : Type) [Field F]
    (hd : d = n + 1) (M : Matrix (Fin (n + 1)) (Fin n) (MvPolynomial σ F))
    (hzero : ∀ i j, MvPolynomial.eval (fun _ => 0) (M i j) = 0)
    (V : Submodule F (MvPolynomial σ F)) [Module.Finite F V]
    (hspan : Submodule.span F (Set.range (Matrix.signedMaximalMinor M)) = V)
    (hgcd : ∀ f : MvPolynomial σ F, (∀ g ∈ V, f ∣ g) → IsUnit f)
    (hrank : Module.finrank F V ≤ k - 1) : AffineConnectingCertificate d k where
  coeffField := F
  parameters := σ
  columns := n
  degree_eq := hd
  matrix := M
  split_zero := hzero
  minors_gcd_one := Matrix.gcdOne_rowMinors_of_signedMaximalMinor M (by
    intro f hf
    apply hgcd f
    intro g hg
    have hsub : Submodule.span F (Set.range (Matrix.signedMaximalMinor M)) ≤
        (Ideal.span {f} : Ideal (MvPolynomial σ F)).restrictScalars F := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Ideal.mem_span_singleton.mpr (hf i)
    exact Ideal.mem_span_singleton.mp (hsub (hspan.symm ▸ hg)))
  restricted_units := V
  restricted_finite := inferInstance
  minors_mem := fun i => hspan ▸ Submodule.subset_span (Set.mem_range_self i)
  restriction_rank := hrank

/-- A nonzero complete-unit section killed by restriction supplies the rank bound
by rank-nullity. No smaller-degree inequality is an input to this constructor. -/
def AffineConnectingCertificate.of_restriction_kernel {d k n : ℕ} (F σ : Type) [Field F]
    (hd : d = n + 1) (M : Matrix (Fin (n + 1)) (Fin n) (MvPolynomial σ F))
    (hzero : ∀ i j, MvPolynomial.eval (fun _ => 0) (M i j) = 0)
    (L : (Fin k → F) →ₗ[F] MvPolynomial σ F) (z : Fin k → F) (hz : z ≠ 0) (hLz : L z = 0)
    (hspan : Submodule.span F (Set.range (Matrix.signedMaximalMinor M)) = LinearMap.range L)
    (hgcd : ∀ f : MvPolynomial σ F, (∀ g ∈ LinearMap.range L, f ∣ g) → IsUnit f) :
    AffineConnectingCertificate d k := by
  have hw : (⟨z, hLz⟩ : LinearMap.ker L) ≠ 0 := by
    intro he
    exact hz (congrArg Subtype.val he)
  let : Nontrivial (LinearMap.ker L) := nontrivial_of_ne _ _ hw
  have hp : 0 < Module.finrank F (LinearMap.ker L) := Module.finrank_pos_iff.mpr inferInstance
  have he := LinearMap.finrank_range_add_finrank_ker L
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at he
  exact AffineConnectingCertificate.of_restricted_span F σ hd M hzero (LinearMap.range L)
    hspan hgcd (by lia)

/-- Cramer's rule forces the self-Ext dimension below the complete unit dimension. -/
theorem AffineConnectingCertificate.degree_le {d k : ℕ} (C : AffineConnectingCertificate d k) :
    d ≤ k - 1 := by
  let := C.coeffField_field
  let := C.restricted_finite
  let w : Fin (C.columns + 1) → C.restricted_units := fun i =>
    ⟨Matrix.signedMaximalMinor C.matrix i, C.minors_mem i⟩
  have hi : LinearIndependent C.coeffField w := by
    apply LinearIndependent.of_comp C.restricted_units.subtype
    exact Matrix.linearIndependent_signedMaximalMinor_of_gcdOne C.matrix _
      C.split_zero C.minors_gcd_one
  have hd : C.columns + 1 ≤ Module.finrank C.coeffField C.restricted_units := by
    simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank
  rw [C.degree_eq]
  exact hd.trans C.restriction_rank

/-- A certificate in either orientation proves precisely the requested minimum
bound at coefficient three. No bound on the other degree is claimed. -/
theorem reduced_coefficient_three_minDegree_of_connecting_certificate (p : Pair)
    (hk : p.coeff = 3)
    (C : Nonempty (AffineConnectingCertificate p.sourceDegree p.coeff) ∨
      Nonempty (AffineConnectingCertificate p.targetDegree p.coeff)) :
    min p.sourceDegree p.targetDegree ≤ 2 := by
  rcases C with hC | hC
  · obtain ⟨C⟩ := hC
    have h := C.degree_le
    rw [hk] at h
    exact (min_le_left _ _).trans h
  · obtain ⟨C⟩ := hC
    have h := C.degree_le
    rw [hk] at h
    exact (min_le_right _ _).trans h

/-- The remaining reduced affine construction is exposed exactly, with the original
LR-subpair and both numerical certificates retained. This implication uses no N2* assumption. -/
theorem coefficient_three_minDegree_of_connecting_certificates
    (hsmall : SmallerLRBound 3 1)
    (hcert : ∀ q : Pair, q.IsReduced → q.coeff = 3 → HasLRSubpairRealizations q →
      TwoSidedNumericalTerminalCertificate q →
        Nonempty (AffineConnectingCertificate q.sourceDegree q.coeff) ∨
          Nonempty (AffineConnectingCertificate q.targetDegree q.coeff))
    (p : ThreeArmPair) (hp : p.toPair.IsStableNegative) (hk : p.toPair.coeff = 3) :
    min p.toPair.sourceDegree p.toPair.targetDegree ≤ 2 := by
  apply coefficient_three_minDegree_of_reduced_bound hsmall ?_ p hp hk
  intro q hq hqk hLR N
  exact reduced_coefficient_three_minDegree_of_connecting_certificate q hqk
    (hcert q hq hqk hLR N)

end StretchedLRFiniteness.Skeleton
