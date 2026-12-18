/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.InteriorDeterminant
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeDerivativeSpan
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Differential
import AFPublic.Shared.RepresentationTheory.Quiver.Moduli.HomMinor
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableDecomposition
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalSchurStability
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # Sizes of the two residual blocks in the target extension chart -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace MvPolynomial

variable {Q : FiniteAcyclicQuiver} (a c : Q.Vertex → ℕ)

local notation "F" => ChartDiagonalField ℂ a c
local notation "D" => MvPolynomial (ChartDiagonalVar a c) ℂ

/-- The subrepresentation on the generic diagonal. -/
@[expose] def diagonalSubrep : CoordRep F Q.Vertex a :=
  (arrowCoords a a F).symm (diagonalSource ℂ a c)

/-- The quotient on the same generic diagonal. -/
@[expose] def diagonalQuotient : CoordRep F Q.Vertex c :=
  (arrowCoords c c F).symm (fun i => algebraMap D F (X (.inr i)))

variable {a c}

/-- A stable specialization forces the generic diagonal source to be Schur,
even though the diagonal field need not be algebraically closed. -/
theorem diagonalSubrep_schur (hp : Pair.IsReduced ⟨Q, a, a + c⟩) :
    Module.finrank F (homSpace (diagonalSubrep a c) (diagonalSubrep a c)) = 1 := by
  classical
  obtain ⟨x, hx⟩ := hp.1.2.1.exists_point
  let A : CoordRep ℂ Q.Vertex a := (arrowCoords a a ℂ).symm x
  let U := diagonalSubrep a c
  have ha : a ≠ 0 := hp.2.2.2.1.1
  have hs : Module.finrank ℂ (homSpace A A) = 1 :=
    Reduction.finrank_homSpace_stable_self
      (Reduction.isDimensionStable_of_subrep_inequalities _ _ ha hx.1 hx.2)
  let v : RepVar a → D := fun i => X (.inl i)
  let φ := eval₂Hom (Int.castRingHom D) (Sum.elim v v)
  let M := (diffMatrixPoly a a).map φ
  have he {K : Type} [Field K] (g : D →+* K) (B : CoordRep K Q.Vertex a)
      (hg : ∀ i, g (v i) = arrowCoords a a K B i) : M.map g = diffMatrix B B := by
    have hh : g.comp φ = (aeval (coords B B)).toRingHom := by
      apply ringHom_ext'
      · exact Subsingleton.elim _ _
      · intro i
        cases i <;> simp [φ, hg, coords]
    rw [diffMatrix_eq_aeval]
    ext i j
    exact DFunLike.congr_fun hh (diffMatrixPoly a a i j)
  have hr := M.rank_map_eval_le_genericRank (Sum.elim x (0 : RepVar c → ℂ))
  have h₁ := he (eval (Sum.elim x (0 : RepVar c → ℂ))) A (by intro i; simp [v, A])
  have h₂ := he (algebraMap D F) U (by intro i; simp [U, diagonalSubrep]; rfl)
  rw [h₁, Matrix.genericRank, h₂] at hr
  have hA := Moduli.rank_add_finrank_homSpace A A
  have hU := Moduli.rank_add_finrank_homSpace U U
  have : Nontrivial (homSpace U U) :=
    nontrivial_of_ne _ _ (Reduction.homSpaceId_ne_zero_of_dimension_ne_zero U ha)
  have hpos : 0 < Module.finrank F (homSpace U U) := Module.finrank_pos_iff.mpr this
  change Module.finrank F (homSpace U U) = 1
  lia

/-- The quotient Hom differential is onto in the very same field. -/
theorem diagonalQuotient_ext_zero_of_genericExt
    (hExt : genericExt a c ℂ = 0) :
    Module.finrank F (extSpace (diagonalSubrep a c) (diagonalQuotient a c)) = 0 := by
  apply (matrixDifferential_surjective_iff_finrank_extSpace_eq_zero _ _).mp
  have h := chartDiagonal_surjective_of_genericExt_eq_zero hExt
  let p := (chartDiagonalPoint (a := a) (b := c) ℂ).map (algebraMap D F)
  have hA : (fun i j t => LinearMap.toMatrix' (diagonalSubrep a c i j t)) = p.A := by
    funext i j t
    exact LinearMap.toMatrix'_toLin' (p.A i j t)
  have hB : (fun i j t => LinearMap.toMatrix' (diagonalQuotient a c i j t)) = p.B := by
    funext i j t
    exact LinearMap.toMatrix'_toLin' (p.B i j t)
  rw [hA, hB]
  exact h

/-- The diagonal Ext vanishing at small coefficient. -/
theorem diagonalQuotient_ext_zero (hp : Pair.IsReduced ⟨Q, a, a + c⟩)
    (hk : Pair.coeff ⟨Q, a, a + c⟩ ≤ 3) :
    Module.finrank F (extSpace (diagonalSubrep a c) (diagonalQuotient a c)) = 0 :=
  diagonalQuotient_ext_zero_of_genericExt (genericExt_eq_zero_of_reduced_injective hp hk)

/-- The connecting matrix has size `d × (d - 1)` for the actual source degree `d`. -/
theorem diagonal_connecting_dimensions_of_genericExt
    (hp : Pair.IsReduced ⟨Q, a, a + c⟩)
    (hExt : genericExt a c ℂ = 0) :
    let A := diagonalSubrep a c
    let B := diagonalQuotient a c
    Pair.sourceDegree ⟨Q, a, a + c⟩ = Module.finrank F (extSpace A A) ∧
      Module.finrank F (extSpace A A) = Module.finrank F (homSpace A B) + 1 := by
  have h₁ := finrank_homSpace_sub_finrank_extSpace (diagonalSubrep a c) (diagonalSubrep a c)
  have h₂ := finrank_homSpace_sub_finrank_extSpace (diagonalSubrep a c) (diagonalQuotient a c)
  rw [diagonalSubrep_schur hp] at h₁
  rw [diagonalQuotient_ext_zero_of_genericExt hExt] at h₂
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h₁ h₂
  have h₃ : eulerForm Q.Vertex (fun i => (a i : ℤ)) (fun i => ((a + c) i : ℤ)) = 0 :=
    hp.1.1.1
  rw [Reduction.eulerForm_add_right_nat] at h₃
  dsimp only [Pair.sourceDegree, srcDeg]
  constructor <;> lia

/-- The dimensions specialize unconditionally at small coefficient. -/
theorem diagonal_connecting_dimensions (hp : Pair.IsReduced ⟨Q, a, a + c⟩)
    (hk : Pair.coeff ⟨Q, a, a + c⟩ ≤ 3) :
    let A := diagonalSubrep a c
    let B := diagonalQuotient a c
    Pair.sourceDegree ⟨Q, a, a + c⟩ = Module.finrank F (extSpace A A) ∧
      Module.finrank F (extSpace A A) = Module.finrank F (homSpace A B) + 1 :=
  diagonal_connecting_dimensions_of_genericExt hp (genericExt_eq_zero_of_reduced_injective hp hk)

end StretchedLRFiniteness.Skeleton
