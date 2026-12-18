/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Reciprocity
import Mathlib.Tactic

/-! # Complete fixed-target spaces and the scalar Schofield kernel -/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Infinite k] [Quiver.{0} Q] [Fintype Q]
variable [∀ i j : Q, Fintype (i ⟶ j)] {a b : Q → ℕ}

/-- The row index is the target representation; its rows are functions on the source space. -/
def schofieldKernel (τ : AIdx a b ≃ VIdx a b) :
    CoordRep k Q b → CoordRep k Q a → k := fun B A ↦ schofieldDet τ A B

/-- Fixed-target DW spanning identifies the complete source space with the full row span. -/
def schofieldSourceKernelEquiv (τ : AIdx a b ≃ VIdx a b)
    (hs : semiInvariants k a (eulerWeightRight b) =
      Submodule.span k (Set.range fun B : CoordRep k Q b ↦ schofieldPolyLeft τ B)) :
    semiInvariants k a (eulerWeightRight b) ≃ₗ[k] rowSpan (schofieldKernel (k := k) τ) :=
  (LinearEquiv.ofEq _ _ hs).trans
    ((polynomialSpanEvaluationEquiv (fun B ↦ schofieldPolyLeft τ B)).trans
      (LinearEquiv.ofEq _ _ (by
        congr 2
        funext B A
        exact eval_schofieldPolyLeft τ A B)))

/-- The equivalence retains literal polynomial evaluation on every source representation. -/
theorem schofieldSourceKernelEquiv_apply (τ : AIdx a b ≃ VIdx a b)
    (hs : semiInvariants k a (eulerWeightRight b) =
      Submodule.span k (Set.range fun B : CoordRep k Q b ↦ schofieldPolyLeft τ B))
    (p : semiInvariants k a (eulerWeightRight b)) (A : CoordRep k Q a) :
    (schofieldSourceKernelEquiv τ hs p).val A =
      MvPolynomial.eval (arrowCoords a a k A) p.val := rfl

/-- The complete column span is the actual target-polynomial span evaluated on points. -/
def schofieldTargetKernelEquiv (τ : AIdx a b ≃ VIdx a b) :
    Submodule.span k (Set.range fun A : CoordRep k Q a ↦ schofieldPolyRight τ A) ≃ₗ[k]
      columnSpan (schofieldKernel (k := k) τ) :=
  (polynomialSpanEvaluationEquiv (fun A ↦ schofieldPolyRight τ A)).trans
    (LinearEquiv.ofEq _ _ (by
      congr 2
      funext A B
      exact eval_schofieldPolyRight τ A B))

/-- Target evaluation is retained literally, without a choice of new representatives. -/
theorem schofieldTargetKernelEquiv_apply (τ : AIdx a b ≃ VIdx a b)
    (p : Submodule.span k (Set.range fun A : CoordRep k Q a ↦ schofieldPolyRight τ A))
    (B : CoordRep k Q b) :
    (schofieldTargetKernelEquiv τ p).val B =
      MvPolynomial.eval (arrowCoords b b k B) p.val := rfl

/-- All target kernel columns lie in the prescribed old complete left-Euler weight space. -/
theorem schofieldTargetSpan_le (τ : AIdx a b ≃ VIdx a b) :
    Submodule.span k (Set.range fun A : CoordRep k Q a ↦ schofieldPolyRight τ A) ≤
      semiInvariants k b (coordLeftEulerWeight a) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨A, rfl⟩
  exact schofieldPolyRight_mem_semiInvariants τ A

end Quiver.RepSpace.Reduction
