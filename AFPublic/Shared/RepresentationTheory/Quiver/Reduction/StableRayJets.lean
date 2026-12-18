/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson, The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.DualNumber
import TauCeti.RingTheory.MvPolynomial.DualNumber
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayTrace
import AFPublic.Shared.RingTheory.MvPolynomial.JacobianAlgebraicIndependent
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic
public import Mathlib.Algebra.MvPolynomial.Rename

/-! # First jets of polynomial trace coordinates

The Taylor identity uses `MvPolynomial.aeval_inl_add_inr` from Tau Ceti
`RingTheory/MvPolynomial/DualNumber.lean` at commit `d91980bd` (Apache-2.0).
-/

@[expose] public section

noncomputable section

open Matrix

namespace DualNumber

/-- A dual number with specified value and first-order coefficient. -/
def firstOrder {k : Type*} (x v : k) : DualNumber k := (x, v)

@[simp]
theorem fst_firstOrder {k : Type*} (x v : k) :
    TrivSqZeroExt.fst (firstOrder x v) = x := rfl

@[simp]
theorem snd_firstOrder {k : Type*} (x v : k) :
    TrivSqZeroExt.snd (firstOrder x v) = v := rfl

end DualNumber

namespace MvPolynomial

open TrivSqZeroExt Matrix

variable {k σ : Type*} [Field k]

/-- Polynomial evaluation in dual numbers at a point and a tangent vector. -/
def jetEval (x v : σ → k) : MvPolynomial σ k →ₐ[k] DualNumber k :=
  aeval (S₁ := DualNumber k) (fun i ↦ (⟨x i, v i⟩ : DualNumber k))

@[simp]
theorem jetEval_X (x v : σ → k) (i : σ) :
    jetEval x v (X i) = DualNumber.firstOrder (x i) (v i) :=
  aeval_X (S₁ := DualNumber k) (fun j ↦ (⟨x j, v j⟩ : DualNumber k)) i

@[simp]
theorem jetEval_C (x v : σ → k) (c : k) :
    jetEval x v (C c) = algebraMap k (DualNumber k) c :=
  aeval_C (S₁ := DualNumber k) (fun j ↦ (⟨x j, v j⟩ : DualNumber k)) c

@[simp]
theorem fst_jetEval (x v : σ → k) (p : MvPolynomial σ k) :
    (jetEval x v p).fst = eval x p := by
  exact comp_aeval_apply (S₁ := DualNumber k)
    (f := fun i ↦ (⟨x i, v i⟩ : DualNumber k)) (fstHom k k k) p

/-- The first infinitesimal coefficient is the formal directional derivative. -/
theorem snd_jetEval [Fintype σ] (x v : σ → k) (p : MvPolynomial σ k) :
    (jetEval x v p).snd = ∑ i, v i * eval x (pderiv i p) := by
  have h : (fun i ↦ (⟨x i, v i⟩ : DualNumber k)) =
      (fun i ↦ inl (x i) + inr (v i) : σ → DualNumber k) := by
    funext i
    apply TrivSqZeroExt.ext <;>
      simp only [fst_mk, fst_add, fst_inl, fst_inr, snd_mk, snd_add,
        snd_inl, snd_inr, add_zero, zero_add]
  have he := congrArg (TrivSqZeroExt.snd : DualNumber k → k) (aeval_inl_add_inr p x v)
  simpa only [jetEval, h, snd_add, snd_inl, snd_inr, zero_add] using he

/-- The Jacobian applied to a tangent vector is the infinitesimal coefficient of
the corresponding polynomial jet. -/
theorem jacobiMatrixAt_mulVec_eq_jet [Fintype σ] {I : Type*}
    (p : I → MvPolynomial σ k) (x v : σ → k) :
    TauCeti.jacobiMatrixAt p x *ᵥ v = fun i ↦ (jetEval x v (p i)).snd := by
  classical
  funext i
  rw [snd_jetEval]
  simp only [Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

end MvPolynomial

namespace Matrix

open Module TrivSqZeroExt

variable {k n I J : Type*} [Field k] [Fintype n] [DecidableEq n]

/-- Trace commutes with the infinitesimal component of matrix dual numbers. -/
theorem trace_dual_snd (M : Matrix n n (DualNumber k)) :
    (trace M).snd = trace (dualNumberEquiv M).snd := by
  change TrivSqZeroExt.snd (∑ i, M i i) = ∑ i, TrivSqZeroExt.snd (M i i)
  rw [TrivSqZeroExt.snd_sum]

/-- A first-order family with zero pair, triple, and mixed trace derivatives
is simultaneous conjugation to first order, when its word values form a basis. -/
theorem exists_inner_of_dual_trace_jets (o : n)
    (W : Basis I k (Matrix n n k)) (w : I → Matrix n n (DualNumber k))
    (hw : ∀ i, (dualNumberEquiv (w i)).fst = W i)
    (X : J → Matrix n n (DualNumber k))
    (hpair : ∀ i j, (trace (w i * w j)).snd = 0)
    (htriple : ∀ i j l, (trace (w i * w j * w l)).snd = 0)
    (hmixed : ∀ l j, (trace (X l * w j)).snd = 0) :
    ∃ H : Matrix n n k, ∀ l, (dualNumberEquiv (X l)).snd =
      H * (dualNumberEquiv (X l)).fst - (dualNumberEquiv (X l)).fst * H := by
  let D : Matrix n n k →ₗ[k] Matrix n n k :=
    W.constr k (fun i ↦ (dualNumberEquiv (w i)).snd)
  have hD (i : I) : D (W i) = (dualNumberEquiv (w i)).snd := W.constr_basis _ _ i
  apply exists_inner_of_finite_trace_jets o W D
    (fun l ↦ (dualNumberEquiv (X l)).fst) (fun l ↦ (dualNumberEquiv (X l)).snd)
  · intro i j
    simpa only [trace_dual_snd, map_mul, DualNumber.snd_mul, hw, hD, add_comm] using hpair i j
  · intro i j l
    simpa only [trace_dual_snd, map_mul, DualNumber.snd_mul, fst_mul, hw, hD, add_comm] using
      htriple i j l
  · intro l j
    simpa only [trace_dual_snd, map_mul, DualNumber.snd_mul, hw, hD, add_comm] using hmixed l j

end Matrix

namespace MvPolynomial

variable {k σ τ : Type*} [Field k]

/-- Polynomial jets commute with renaming their variables. -/
theorem jetEval_rename (x v : σ → k) (e : τ → σ) (p : MvPolynomial τ k) :
    jetEval x v (rename e p) = jetEval (x ∘ e) (v ∘ e) p := by
  exact aeval_rename (S := DualNumber k) e (fun i ↦ (⟨x i, v i⟩ : DualNumber k)) p

end MvPolynomial

namespace MvPolynomial

variable {k σ : Type*} [Field k] [Finite σ]

/-- A zero tangent vector has zero infinitesimal component. -/
theorem jetEval_zero (x : σ → k) (p : MvPolynomial σ k) :
    jetEval x 0 p = (⟨eval x p, 0⟩ : DualNumber k) := by
  let : Fintype σ := Fintype.ofFinite σ
  apply TrivSqZeroExt.ext
  · exact fst_jetEval x 0 p
  · rw [snd_jetEval]
    simp

end MvPolynomial
