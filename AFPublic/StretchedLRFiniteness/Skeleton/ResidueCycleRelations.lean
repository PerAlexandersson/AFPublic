/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma3Relations
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic
import AFPublic.Shared.LinearAlgebra.Matrix.ResidueCycle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-! # Polynomial adjugate residue relations -/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace

namespace ResiduePolynomial

variable {σ τ ι k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The two principal label ideals in disjoint variable blocks. -/
def pairIdeal (f : MvPolynomial σ K) (g : MvPolynomial τ K) :
    Ideal (MvPolynomial (σ ⊕ τ) K) :=
  Ideal.span {MvPolynomial.rename Sum.inl f} ⊔ Ideal.span {MvPolynomial.rename Sum.inr g}

/-- Label conjugation transports the pair ideal, independently of scalar representatives. -/
theorem map_pairIdeal (g : K ≃ₐ[k] K)
    {f f' : MvPolynomial σ K} {h h' : MvPolynomial τ K}
    (hf : Associated (MvPolynomial.map g.toRingHom f) f')
    (hh : Associated (MvPolynomial.map g.toRingHom h) h') :
    Ideal.map (MvPolynomial.mapEquiv (σ ⊕ τ) g.toRingEquiv).toRingHom (pairIdeal f h) =
      pairIdeal f' h' := by
  unfold pairIdeal
  rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton]
  congr 1
  · apply Ideal.span_singleton_eq_span_singleton.mpr
    change Associated (MvPolynomial.map g.toRingHom (MvPolynomial.rename Sum.inl f)) _
    rw [MvPolynomial.map_rename]
    exact hf.map (MvPolynomial.rename Sum.inl).toRingHom
  · apply Ideal.span_singleton_eq_span_singleton.mpr
    change Associated (MvPolynomial.map g.toRingHom (MvPolynomial.rename Sum.inr h)) _
    rw [MvPolynomial.map_rename]
    exact hh.map (MvPolynomial.rename Sum.inr).toRingHom

/-- Every polynomial expression defined over the target function field is fixed by
its algebraic closure's Galois action, including all standard-cochain adjugate products. -/
theorem map_scalarExtension (g : K ≃ₐ[k] K) (P : MvPolynomial (σ ⊕ τ) k) :
    MvPolynomial.map g.toRingHom (MvPolynomial.map (algebraMap k K) P) =
      MvPolynomial.map (algebraMap k K) P := by
  rw [MvPolynomial.map_map]
  have hg : g.toRingHom.comp (algebraMap k K) = algebraMap k K := RingHom.ext g.commutes
  rw [hg]

/-- Nonzero polynomial residue is preserved by conjugation and association of labels. -/
theorem nonvanishing_conjugate_iff (g : K ≃ₐ[k] K)
    (P : MvPolynomial (σ ⊕ τ) k)
    {f f' : MvPolynomial σ K} {h h' : MvPolynomial τ K}
    (hf : Associated (MvPolynomial.map g.toRingHom f) f')
    (hh : Associated (MvPolynomial.map g.toRingHom h) h') :
    MvPolynomial.map (algebraMap k K) P ∉ pairIdeal f h ↔
      MvPolynomial.map (algebraMap k K) P ∉ pairIdeal f' h' := by
  let e := MvPolynomial.mapEquiv (σ ⊕ τ) g.toRingEquiv
  have he := @Ideal.apply_mem_of_equiv_iff _ _ _ _ (pairIdeal f h) e
    (MvPolynomial.map (algebraMap k K) P)
  have hfix : e (MvPolynomial.map (algebraMap k K) P) =
      MvPolynomial.map (algebraMap k K) P := map_scalarExtension g P
  rw [hfix] at he
  change MvPolynomial.map (algebraMap k K) P ∈
    Ideal.map (MvPolynomial.mapEquiv (σ ⊕ τ) g.toRingEquiv).toRingHom
      (pairIdeal f h) ↔ _ at he
  rw [map_pairIdeal g hf hh] at he
  exact not_congr he.symm

end ResiduePolynomial

namespace TestDecomposition

variable {p : Pair} (D : TestDecomposition p)

/-- The full square test differential over the rational generic target, before
passing to the geometric label field or dividing out the source gcd. -/
def residueTestMatrix (t : Fin D.count) :
    Matrix (AIdx (D.dimension t) p.target) (AIdx (D.dimension t) p.target)
      (MvPolynomial (RepVar (D.dimension t)) (TargetFunctionField p.target)) :=
  fun i j ↦ atGenericTarget (MvPolynomial.map (Int.castRingHom ℂ)
    (diffMatrixPoly (D.dimension t) p.target i ((D.test t).indexing j)))

open scoped Classical in
/-- The matrix used by the residue formula presents the actual full test determinant. -/
theorem det_residueTestMatrix (t : Fin D.count) :
    Matrix.det (D.residueTestMatrix t) =
      atGenericTarget (determinantPolynomial (D.test t).indexing) := by
  classical
  let ev : MvPolynomial (RepVar (D.dimension t) ⊕ RepVar p.target) ℂ →+*
      MvPolynomial (RepVar (D.dimension t)) (TargetFunctionField p.target) :=
    MvPolynomial.eval₂Hom (algebraMap ℂ _)
      (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C
        (algebraMap (MvPolynomial (RepVar p.target) ℂ) _ (MvPolynomial.X j))))
  let f := ev.comp (MvPolynomial.map (Int.castRingHom ℂ))
  change Matrix.det (f.mapMatrix
    ((diffMatrixPoly (D.dimension t) p.target).submatrix id (D.test t).indexing)) =
      f (Matrix.det ((diffMatrixPoly (D.dimension t) p.target).submatrix id (D.test t).indexing))
  exact (f.map_det _).symm

/-- Standard raw arrow cochains. The two remaining indices select a matrix entry of
the polynomial adjugate residue. -/
abbrev ResidueIndex (t u : Fin D.count) :=
  AIdx (D.dimension t) (D.dimension u) ×
    AIdx (D.dimension t) p.target × AIdx (D.dimension u) p.target

/-- Off-diagonal block for one standard source-extension arrow cochain. The entry
`-f_head ξ` sends the second test's vertex term to the first test's arrow term. -/
def rawExtensionMatrix (t u : Fin D.count) (ξ : AIdx (D.dimension t) (D.dimension u)) :
    Matrix (AIdx (D.dimension t) p.target) (AIdx (D.dimension u) p.target)
      (MvPolynomial (RepVar (D.dimension t) ⊕ RepVar (D.dimension u))
        (TargetFunctionField p.target)) := by
  classical
  exact fun a c ↦ -∑ j : Fin (D.dimension u a.1.2.1),
    if ξ = ⟨a.1, j, a.2.2⟩ ∧ (D.test u).indexing c = ⟨a.1.2.1, a.2.1, j⟩
      then 1 else 0

/-- Actual polynomial residue entries, defined over the fixed target function field. -/
def rawResiduePolynomial (t u : Fin D.count) (w : D.ResidueIndex t u) :
    MvPolynomial (RepVar (D.dimension t) ⊕ RepVar (D.dimension u))
      (TargetFunctionField p.target) := by
  classical
  let A := (D.residueTestMatrix t).map (MvPolynomial.rename
    (Sum.inl : RepVar (D.dimension t) → RepVar (D.dimension t) ⊕ RepVar (D.dimension u)))
  let B := (D.residueTestMatrix u).map (MvPolynomial.rename
    (Sum.inr : RepVar (D.dimension u) → RepVar (D.dimension t) ⊕ RepVar (D.dimension u)))
  exact (A.adjugate * D.rawExtensionMatrix t u w.1 * B.adjugate) w.2.1 w.2.2

/-- Nonzero adjugate product in a specified pair-label quotient. This definition is
meaningful without presupposing that this quotient is a domain. -/
def polynomialResidueRelation
    (labels : ∀ t, GeometricFactorLabels (D.test t).polynomial)
    (t u : Fin D.count) (i : Fin (labels t).count) (j : Fin (labels u).count) : Prop :=
  ∃ w : D.ResidueIndex t u,
    MvPolynomial.map (algebraMap (TargetFunctionField p.target)
      (TargetAlgebraicClosure p.target)) (D.rawResiduePolynomial t u w) ∉
        ResiduePolynomial.pairIdeal ((labels t).factor i) ((labels u).factor j)

/-- Galois invariance follows from the actual fixed-field polynomial formula. -/
theorem polynomialResidueRelation_invariant
    (labels : ∀ t, GeometricFactorLabels (D.test t).polynomial)
    (t u : Fin D.count)
    (g : TargetAlgebraicClosure p.target ≃ₐ[TargetFunctionField p.target]
      TargetAlgebraicClosure p.target) (i i' j j')
    (hi : Associated (MvPolynomial.map g.toRingHom ((labels t).factor i))
      ((labels t).factor i'))
    (hj : Associated (MvPolynomial.map g.toRingHom ((labels u).factor j))
      ((labels u).factor j')) :
    D.polynomialResidueRelation labels t u i j ↔
      D.polynomialResidueRelation labels t u i' j' := by
  apply exists_congr
  intro w
  exact ResiduePolynomial.nonvanishing_conjugate_iff g (D.rawResiduePolynomial t u w) hi hj

end TestDecomposition

def PolynomialResidueDetection {p : Pair} (D : TestDecomposition p)
    (labels : ∀ t, GeometricFactorLabels (D.test t).polynomial) : Prop :=
  ∀ t u, t ≠ u → D.extArrow t u → ∃ i j, D.polynomialResidueRelation labels t u i j

end StretchedLRFiniteness.Skeleton
