/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.PrimeGenericPoint
import Mathlib.RingTheory.OreLocalization.Ring
import Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Tactic
import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCyclePrimitiveGenericity
import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleProducts
import AFPublic.Shared.RingTheory.MvPolynomial.IndependentQuotients
public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleRelations
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-!
# Actual generic points and primitive source evaluations on pair components

Source: companion `local-extension-blocks-and-residues`, generic source restrictions and
moving pair components. Separate source genericity does not assert joint genericity.
-/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace MvPolynomial

namespace ResiduePolynomial

variable {K σ τ : Type*} [Field K]

/-- Independent components contract to exactly the first principal label ideal. -/
theorem rename_left_mem_pairIdeal_iff {f : MvPolynomial σ K} {g : MvPolynomial τ K}
    (hf : Irreducible f) (hg : Irreducible g) (P : MvPolynomial σ K) :
    rename Sum.inl P ∈ pairIdeal f g ↔ f ∣ P := by
  let : (Ideal.span {f}).IsPrime := Ideal.isPrime_span_singleton_of_prime hf.prime
  let : (Ideal.span {g}).IsPrime := Ideal.isPrime_span_singleton_of_prime hg.prime
  simpa only [independentIdeal, Ideal.map_span, Set.image_singleton,
    pairIdeal, Ideal.mem_span_singleton] using
    rename_mem_independentIdeal_left_iff (Ideal.span {f}) (Ideal.span {g}) P

/-- Independent components contract to exactly the second principal label ideal. -/
theorem rename_right_mem_pairIdeal_iff {f : MvPolynomial σ K} {g : MvPolynomial τ K}
    (hf : Irreducible f) (hg : Irreducible g) (P : MvPolynomial τ K) :
    rename Sum.inr P ∈ pairIdeal f g ↔ g ∣ P := by
  let : (Ideal.span {f}).IsPrime := Ideal.isPrime_span_singleton_of_prime hf.prime
  let : (Ideal.span {g}).IsPrime := Ideal.isPrime_span_singleton_of_prime hg.prime
  simpa only [independentIdeal, Ideal.map_span, Set.image_singleton,
    pairIdeal, Ideal.mem_span_singleton] using
    rename_mem_independentIdeal_right_iff (Ideal.span {f}) (Ideal.span {g}) P

end ResiduePolynomial

namespace TestDecomposition

variable {p : Pair} (D : TestDecomposition p)
    (labels : ∀ t, GeometricFactorLabels (D.test t).polynomial)

/-- The actual component ideal, with separate source coordinates and the same target field. -/
def pairComponentIdeal (t u : Fin D.count)
    (i : Fin (labels t).count) (j : Fin (labels u).count) :
    Ideal (MvPolynomial (RepVar (D.dimension t) ⊕ RepVar (D.dimension u))
      (TargetAlgebraicClosure p.target)) :=
  ResiduePolynomial.pairIdeal ((labels t).factor i) ((labels u).factor j)

instance pairComponentIdeal_isPrime (t u : Fin D.count)
    (i : Fin (labels t).count) (j : Fin (labels u).count) :
    (D.pairComponentIdeal labels t u i j).IsPrime :=
  ResiduePolynomial.pairIdeal_isPrime ((labels t).irreducible i) ((labels u).irreducible j)

/-- No abstract support field is needed: use the actual pair-component function field. -/
def PairComponentField (t u : Fin D.count)
    (i : Fin (labels t).count) (j : Fin (labels u).count) : Type :=
  PrimeFunctionField (D.pairComponentIdeal labels t u i j)

/-- Cache the field structure at the component type, avoiding repeated quotient inference. -/
instance pairComponentField_field (t u : Fin D.count)
    (i : Fin (labels t).count) (j : Fin (labels u).count) :
    Field (D.PairComponentField labels t u i j) :=
  inferInstanceAs (Field (PrimeFunctionField (D.pairComponentIdeal labels t u i j)))

/-- Evaluation of geometric-coefficient polynomials at that component's generic point. -/
def pairComponentHom (t u : Fin D.count)
    (i : Fin (labels t).count) (j : Fin (labels u).count) :
    MvPolynomial (RepVar (D.dimension t) ⊕ RepVar (D.dimension u))
      (TargetAlgebraicClosure p.target) →+* D.PairComponentField labels t u i j :=
  primeGenericPointHom (D.pairComponentIdeal labels t u i j)

/-- Evaluation of the frozen rational-field raw cochains at the same generic point. -/
def pairResidueHom (t u : Fin D.count)
    (i : Fin (labels t).count) (j : Fin (labels u).count) :
    MvPolynomial (RepVar (D.dimension t) ⊕ RepVar (D.dimension u))
      (TargetFunctionField p.target) →+* D.PairComponentField labels t u i j :=
  (D.pairComponentHom labels t u i j).comp
    (map (algebraMap (TargetFunctionField p.target) (TargetAlgebraicClosure p.target)))

/-- The polynomial relation is exactly nonzero actual raw residue at the component point. -/
theorem relation_iff_generic_residue (t u : Fin D.count)
    (i : Fin (labels t).count) (j : Fin (labels u).count) :
    D.polynomialResidueRelation labels t u i j ↔
      ∃ w, D.pairResidueHom labels t u i j (D.rawResiduePolynomial t u w) ≠ 0 := by
  apply exists_congr
  intro w
  exact (primeGenericPoint_eq_zero_iff (D.pairComponentIdeal labels t u i j)
    (map (algebraMap (TargetFunctionField p.target) (TargetAlgebraicClosure p.target))
      (D.rawResiduePolynomial t u w))).not.symm

end TestDecomposition

end StretchedLRFiniteness.Skeleton
