/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.StationaryLine
public import AFPublic.Shared.RepresentationTheory.Quiver.MarkedMap
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.HomParameterLinear
import AFPublic.Shared.RingTheory.Polynomial.FirstVariation
import Mathlib.Tactic

/-!
# Specializing the universal rational differential along a line

In `local-lemma-4`, use one matrix for the stationary morphism on
the line and the first-order morphism along a target direction.
-/

public section

noncomputable section

namespace Quiver.RepSpace

open MvPolynomial Matrix

variable {Q k : Type} [Quiver.{0} Q] [Field k] [CharZero k] {a b : Q → ℕ}
  {A : CoordRep k Q a} {B : CoordRep k Q b}

local notation "Pairs" => CoordRep k Q a × CoordRep k Q b
local notation "Vertices" => VertexMaps k Q (fun i ↦ Fin (a i) → k) (fun i ↦ Fin (b i) → k)

/-- First-order evaluation along the line. -/
@[expose] def pairFirst (A : CoordRep k Q a) (B : CoordRep k Q b) (p : Pairs) :
    MvPolynomial (RepVar a ⊕ RepVar b) ℚ →ₐ[ℚ] TrivSqZeroExt k k :=
  ((Polynomial.aeval (R := k) (TrivSqZeroExt.inr (1 : k) : TrivSqZeroExt k k)).restrictScalars
    ℚ).comp (pairLine A B p)

variable [Fintype Q] (τ : AIdx a b ≃ VIdx a b)

/-- The square differential matrix with rational coefficients. -/
@[expose] def rationalDiffMatrix (τ : AIdx a b ≃ VIdx a b) :
    Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar a ⊕ RepVar b) ℚ) :=
  ((diffMatrixPoly a b).submatrix id τ).map (MvPolynomial.map (Int.castRingHom ℚ))

theorem aeval_rationalDiffMatrix (A : CoordRep k Q a) (B : CoordRep k Q b) :
    (rationalDiffMatrix τ).map (aeval (R := ℚ) (coords A B)) =
      (diffMatrix A B).submatrix id τ := by
  have he : (aeval (R := ℚ) (coords A B)).toRingHom.comp
      (MvPolynomial.map (Int.castRingHom ℚ)) =
      (aeval (R := ℤ) (coords A B)).toRingHom := by
    apply ringHom_ext <;> simp
  rw [diffMatrix_eq_aeval]
  ext i j
  exact RingHom.congr_fun he (diffMatrixPoly a b i (τ j))

variable [∀ i j : Q, Fintype (i ⟶ j)]

omit [CharZero k] in
theorem square_mulVec_vertexCoords (A : CoordRep k Q a) (B : CoordRep k Q b) (f : Vertices) :
    (diffMatrix A B).submatrix id τ *ᵥ (vertexCoords a b k f ∘ τ) =
      arrowCoords a b k (homDifferential A B f) := by
  classical
  rw [Matrix.submatrix_mulVec_equiv]
  have he : (vertexCoords a b k f ∘ τ) ∘ τ.symm = vertexCoords a b k f := by
    ext v
    simp
  rw [he, diffMatrix, LinearMap.toMatrix'_mulVec]
  simp only [Function.comp_id, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

private theorem pairLine_mulVec (p : Pairs) (f : Vertices) (i : AIdx a b) :
    ((rationalDiffMatrix τ).map (pairLine A B p) *ᵥ
      (Polynomial.C ∘ (vertexCoords a b k f ∘ τ))) i =
      Polynomial.C (arrowCoords a b k (homDifferential A B f) i) + Polynomial.X *
        Polynomial.C (arrowCoords a b k (homDifferential p.1 p.2 f) i) := by
  let : Infinite k := Infinite.of_injective _ (algebraMap ℚ k).injective
  refine Polynomial.funext fun t ↦ ?_
  let e := Polynomial.evalRingHom t
  have hm : ((rationalDiffMatrix τ).map (pairLine A B p)).map e =
      (diffMatrix (A + t • p.1) (B + t • p.2)).submatrix id τ := by
    rw [← aeval_rationalDiffMatrix]
    ext r c
    exact eval_pairLine p (rationalDiffMatrix τ r c) t
  have hv : e ∘ (Polynomial.C ∘ (vertexCoords a b k f ∘ τ)) =
      vertexCoords a b k f ∘ τ := by
    ext r
    simp [e]
  have hl : homDifferential (A + t • p.1) (B + t • p.2) =
      homDifferential A B + t • homDifferential p.1 p.2 := by
    change Reduction.homDifferentialParameters ((A, B) + t • p) = _
    rw [map_add, map_smul]
    rfl
  rw [← Polynomial.coe_evalRingHom, RingHom.map_mulVec]
  erw [hm, hv, square_mulVec_vertexCoords, hl]
  simp [mul_comm t]

/-- The marked morphism remains in the kernel over the polynomial line. -/
theorem stationary_mulVec (f : homSpace A B) (p : markedPairs f.val) :
    (rationalDiffMatrix τ).map (pairLine A B p.val) *ᵥ
      (Polynomial.C ∘ (vertexCoords a b k f.val ∘ τ)) = 0 := by
  funext i
  have hf : homDifferential A B f.val = 0 := f.property
  have hp : homDifferential p.val.1 p.val.2 f.val = 0 := p.property
  rw [pairLine_mulVec, hf, hp]
  simp

/-- Multiplication of the universal matrix on a constant vector to first order. -/
private theorem pairFirst_mulVec (p : Pairs) (f : Vertices) (i : AIdx a b) :
    ((rationalDiffMatrix τ).map (pairFirst A B p) *ᵥ
      (fun r ↦ TrivSqZeroExt.inl (vertexCoords a b k f (τ r)) : AIdx a b → TrivSqZeroExt k k)) i =
      (⟨arrowCoords a b k (homDifferential A B f) i,
        arrowCoords a b k (homDifferential p.1 p.2 f) i⟩ : TrivSqZeroExt k k) := by
  let e := (Polynomial.aeval (R := k)
    (TrivSqZeroExt.inr (1 : k) : TrivSqZeroExt k k)).toRingHom
  have hv : e ∘ (Polynomial.C ∘ (vertexCoords a b k f ∘ τ)) =
      (fun r ↦ TrivSqZeroExt.inl (vertexCoords a b k f (τ r)) : AIdx a b → TrivSqZeroExt k k) := by
    funext r
    exact Polynomial.aeval_C _ _
  have he := congrArg e (pairLine_mulVec (A := A) (B := B) τ p f i)
  rw [RingHom.map_mulVec, hv] at he
  exact he.trans (Polynomial.aeval_inr_one_C_add_X_mul_C _ _)

/-- The linearized equation is exactly the kernel condition over the dual numbers. -/
theorem first_mulVec (f : homSpace A B) (p : Pairs) (g : Vertices)
    (h : markedDifferential f.val p + homDifferential A B g = 0) :
    (rationalDiffMatrix τ).map (pairFirst A B p) *ᵥ
      (fun r ↦ (⟨vertexCoords a b k f.val (τ r), vertexCoords a b k g (τ r)⟩ :
        TrivSqZeroExt k k)) = 0 := by
  let u (f : Vertices) : AIdx a b → TrivSqZeroExt k k :=
    fun r ↦ TrivSqZeroExt.inl (vertexCoords a b k f (τ r))
  let ε : TrivSqZeroExt k k := TrivSqZeroExt.inr 1
  have hu : (fun r ↦ (⟨vertexCoords a b k f.val (τ r), vertexCoords a b k g (τ r)⟩ :
      TrivSqZeroExt k k)) = u f.val + ε • u g := by
    funext r
    apply TrivSqZeroExt.ext <;> simp [u, ε]
  have hf : homDifferential A B f.val = 0 := f.property
  have hp : homDifferential p.1 p.2 f.val = -homDifferential A B g :=
    eq_neg_of_add_eq_zero_left h
  rw [hu, mulVec_add, mulVec_smul]
  funext i
  dsimp only [Pi.add_apply, Pi.smul_apply, u]
  rw [pairFirst_mulVec, pairFirst_mulVec, hf, hp]
  let z (x y : k) : TrivSqZeroExt k k := ⟨x, y⟩
  have hsum (u v : k) : z 0 (-u) + ε • z u v = 0 := by
    apply TrivSqZeroExt.ext
    · change (0 : k) + 0 * u = 0
      simp
    · change -u + (0 * v + 1 * u) = 0
      simp
  erw [map_zero, map_neg]
  exact hsum _ _

end Quiver.RepSpace
