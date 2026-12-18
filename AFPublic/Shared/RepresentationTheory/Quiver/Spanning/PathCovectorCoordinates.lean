/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.BlockGauge
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathMatrices
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ProjectiveVertex
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathInjectiveSums

/-!
# Ordered root covectors and transpose path matrices

## Main declarations

* `pathRootCoordinateEquiv`
* `pathRootCoordinateEquiv_single_comp`
* `pathAction_eq_matrixPathValue`

Worksheet A7, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the path-dual injective and determinant-comparison steps.
All previously committed Spanning modules remain frozen.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open Reduction Matrix

section Ring

variable {R S I J : Type*} [CommRing R]

/-- Root covectors in a prescribed total coordinate order. -/
def pathRootCoordinateEquiv (n : I → ℕ) (e : S ≃ Σ b, Fin (n b)) :
    (∀ b, (Fin (n b) → R) →ₗ[R] R) ≃ₗ[R] (S → R) :=
  (LinearEquiv.piCongrRight fun b ↦ (Pi.basisFun R (Fin (n b))).dualBasis.equivFun).trans
    ((LinearEquiv.piCurry R (fun b (_ : Fin (n b)) ↦ R)).symm.trans
      (LinearEquiv.funCongrLeft R R e))

/-- A root coordinate is evaluation on the corresponding standard basis vector. -/
theorem pathRootCoordinateEquiv_apply (n : I → ℕ) (e : S ≃ Σ b, Fin (n b))
    (f : ∀ b, (Fin (n b) → R) →ₗ[R] R) (s : S) :
    pathRootCoordinateEquiv n e f s = f (e s).1 (Pi.single (e s).2 1) := by
  change (Pi.basisFun R (Fin (n (e s).1))).dualBasis.equivFun (f (e s).1) (e s).2 = _
  rw [Module.Basis.dualBasis_equivFun, Pi.basisFun_apply]

/-- Pulling a covector through a rectangular matrix gives its transpose coordinate action. -/
theorem covector_comp_mulVec_coordinate {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) (f : (Fin m → R) →ₗ[R] R) (c : Fin n) :
    f (M.mulVecLin (Pi.single c 1)) = ∑ r, M r c * f (Pi.single r 1) := by
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  conv_lhs => rw [← (Pi.basisFun R (Fin m)).sum_repr (M.col c)]
  simp only [map_sum, map_smul, Pi.basisFun_repr, Pi.basisFun_apply, smul_eq_mul,
    Matrix.col_apply]

variable [Fintype S] [Fintype I] [Fintype J]

omit [Fintype I] [Fintype J] in
/-- In any coordinate orders, an embedded path operator acts on roots by its transpose. -/
theorem pathRootCoordinateEquiv_single_comp [Finite I] [Finite J] [DecidableEq I]
    (n : I → ℕ) (m : J → ℕ) (eS : S ≃ Σ b, Fin (n b))
    (eT : S ≃ Σ b, Fin (m b)) (b : I) (a : J)
    (M : Matrix (Fin (m a)) (Fin (n b)) R)
    (f : ∀ a, (Fin (m a) → R) →ₗ[R] R) :
    pathRootCoordinateEquiv n eS (Pi.single b ((f a).comp M.mulVecLin)) =
      ((sigmaBlockEmbed n m b a M).submatrix eT eS).transpose *ᵥ
        pathRootCoordinateEquiv m eT f := by
  classical
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite J
  funext s
  rw [pathRootCoordinateEquiv_apply]
  change _ = ∑ t, sigmaBlockEmbed n m b a M (eT t) (eS s) *
    pathRootCoordinateEquiv m eT f t
  let F (x : Σ a, Fin (m a)) : R := f x.1 (Pi.single x.2 1)
  have hF (t : S) : pathRootCoordinateEquiv m eT f t = F (eT t) :=
    pathRootCoordinateEquiv_apply m eT f t
  simp_rw [hF]
  rw [← eT.symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  change _ = ∑ t : Σ a, Fin (m a),
    sigmaBlockEmbed n m b a M t (eS s) * F t
  rw [Fintype.sum_sigma]
  dsimp only [F]
  obtain ⟨b', c⟩ := eS s
  by_cases hb : b' = b
  · subst b'
    rw [Pi.single_eq_same]
    change (f a) (M.mulVecLin (Pi.single c 1)) = _
    rw [covector_comp_mulVec_coordinate, Finset.sum_eq_single a]
    · simp [sigmaBlockEmbed]
    · intro a' _ ha'
      apply Finset.sum_eq_zero
      intro r _
      simp [sigmaBlockEmbed, ha']
    · simp
  · rw [Pi.single_eq_of_ne hb]
    simp [sigmaBlockEmbed, hb]

end Ring

section Field

variable {k Q : Type} [Field k] [Quiver.{0} Q] (a : Q → ℕ)

/-- Actual path transport agrees with multiplication by the evaluated rectangular path matrix. -/
theorem pathAction_eq_matrixPathValue
    (A : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (a j)) (Fin (a i)) k)
    {i j : Q} (p : Path i j) :
    pathAction (fun x y e ↦ (A x y e).mulVecLin) p = (matrixPathValue a A p).mulVecLin := by
  induction p with
  | nil => exact Matrix.mulVecLin_one.symm
  | @cons j l p e ih =>
    change (A j l e).mulVecLin.comp (pathAction (fun x y e ↦ (A x y e).mulVecLin) p) = _
    rw [matrixPathValue, Matrix.mulVecLin_mul, ih]

end Field

end Quiver.RepSpace.Spanning
