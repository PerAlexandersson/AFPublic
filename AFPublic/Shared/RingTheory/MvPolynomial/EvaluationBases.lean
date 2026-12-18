/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.FactorEvaluationSpans
public import Mathlib.LinearAlgebra.Basis.Defs
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-! # Dual bases of the two polynomial evaluation spans -/

public section

noncomputable section

namespace MvPolynomial

open Quiver.RepSpace

variable {k σ τ : Type*} [Field k] [Infinite k]

/-- Every mixed polynomial over an infinite field has a separated expansion
using bases of its two evaluation spans, with no auxiliary summands. -/
theorem exists_evaluation_bases (P : MvPolynomial (σ ⊕ τ) k)
    {V : Submodule k (MvPolynomial σ k)} {W : Submodule k (MvPolynomial τ k)}
    (hs : sourceEvaluationSpan P = V) (ht : targetEvaluationSpan P = W) :
    ∃ (B : Module.Basis (Fin (Module.finrank k V)) k V)
      (D : Module.Basis (Fin (Module.finrank k V)) k W),
      P = ∑ i, rename Sum.inl (B i).val * rename Sum.inr (D i).val := by
  subst V W
  let c : (τ → k) → (σ → k) → k := fun y x => eval (Sum.elim x y) P
  have es : Submodule.span k (Set.range fun y : τ → k =>
      evaluationFunction (specializeRight y P)) = rowSpan c := by
    congr 2
    funext y x
    exact eval_specializeRight P x y
  have et : Submodule.span k (Set.range fun x : σ → k =>
      evaluationFunction (specializeRight x (rename Sum.swap P))) = columnSpan c := by
    congr 2
    funext x y
    change eval y (specializeRight x (rename Sum.swap P)) = c y x
    rw [eval_specializeRight, eval_rename]
    congr 2
    ext (_ | _) <;> rfl
  let S : sourceEvaluationSpan P ≃ₗ[k] rowSpan c :=
    (evaluationSpanEquiv (fun y => specializeRight y P)).trans (LinearEquiv.ofEq _ _ es)
  let T : targetEvaluationSpan P ≃ₗ[k] columnSpan c :=
    (evaluationSpanEquiv (fun x => specializeRight x (rename Sum.swap P))).trans
      (LinearEquiv.ofEq _ _ et)
  let _ := finite_sourceEvaluationSpan P
  let _ := finite_targetEvaluationSpan P
  let _ : Module.Finite k (rowSpan c) := Module.Finite.equiv S
  let _ : Module.Finite k (columnSpan c) := Module.Finite.equiv T
  let B := Module.finBasis k (sourceEvaluationSpan P)
  let D := ((B.map S).dualBasis).map ((spanPairingEquiv (fun x y => c y x)).symm.trans T.symm)
  refine ⟨B, D, ?_⟩
  refine MvPolynomial.funext fun z ↦ ?_
  let x := z ∘ Sum.inl
  let y := z ∘ Sum.inr
  let r : rowSpan c := ⟨c y, Submodule.subset_span (Set.mem_range_self y)⟩
  have hd (i) : eval y (D i).val = (B.map S).repr r i := by
    let F := spanPairingEquiv (fun x y => c y x)
    change (T (D i)).val y = _
    have he : T (D i) = F.symm ((B.map S).dualBasis i) := by
      simp [D, F]
    rw [he, ← Module.Basis.dualBasis_apply]
    have hp : F (F.symm ((B.map S).dualBasis i)) r =
        (F.symm ((B.map S).dualBasis i)).val y :=
      spanPairing_column (fun x y => c y x) _ y
    rw [LinearEquiv.apply_symm_apply] at hp
    exact hp.symm
  have hr := congrArg (fun t : rowSpan c => t.val x) ((B.map S).sum_repr r)
  have hz : z = Sum.elim x y := by funext i; cases i <;> rfl
  have hb (i) : (B.map S i).val x = eval x (B i).val := rfl
  rw [map_sum]
  simp only [map_mul, eval_rename]
  change eval z P = ∑ i, eval x (B i).val * eval y (D i).val
  conv => lhs; rw [hz]
  change c y x = _
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
    smul_eq_mul, hb] at hr
  simp only [hd]
  conv => rhs; arg 2; intro i; rw [mul_comm]
  exact hr.symm

end MvPolynomial
