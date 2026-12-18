/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RingTheory.MvPolynomial.JacobianAlgebraicIndependent
import TauCeti.RingTheory.MvPolynomial.Dominant

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.PermutationCover
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.DominantJacobian
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Logic.Equiv.Fintype
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Differential
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Chart
public import AFPublic.Shared.RepresentationTheory.Quiver.GenericHomExt
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Generically
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic
import Mathlib.Tactic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Schofield's subrepresentation theorem -/

@[expose] public section

namespace Quiver.RepSpace

universe u v w

variable {Q : Type v} [Quiver.{w} Q] (α β : Q → ℕ) (k : Type u) [Field k]

/-- A general representation of dimension `α + β` contains a subrepresentation of dimension `α`.
This is the relation `α ↪ α + β` of Derksen–Weyman, §2. -/
def GeneralSubrep : Prop :=
  MvPolynomial.Generically k fun y : RepVar (fun i ↦ α i + β i) → k ↦
    HasSubrepOfDim ((arrowCoords _ _ k).symm y) α

/-- The subrepresentation property holds on a nonempty Zariski-open subset. -/
theorem generalSubrep_iff_exists_isOpen_nonempty [Infinite k] :
    GeneralSubrep α β k ↔ ∃ U : Set (RepVar (fun i ↦ α i + β i) → k),
      @IsOpen _ (AlgebraicGeometry.affineZariskiTopology k _) U ∧ U.Nonempty ∧
      ∀ y ∈ U, HasSubrepOfDim ((arrowCoords _ _ k).symm y) α :=
  MvPolynomial.generically_iff_exists_isOpen_nonempty

/-- Coordinate-free reading of the polynomial certificate for a general subrepresentation. -/
theorem generalSubrep_iff_exists_poly :
    GeneralSubrep α β k ↔
      ∃ f : MvPolynomial (RepVar (fun i ↦ α i + β i)) k, f ≠ 0 ∧
        ∀ M : CoordRep k Q (fun i ↦ α i + β i),
          MvPolynomial.eval (arrowCoords _ _ k M) f ≠ 0 → HasSubrepOfDim M α := by
  constructor
  · rintro ⟨f, hf, h⟩
    refine ⟨f, hf, fun M hM ↦ ?_⟩
    have he := (arrowCoords (fun i ↦ α i + β i) (fun i ↦ α i + β i) k).symm_apply_apply M
    exact he ▸ h (arrowCoords _ _ k M) hM
  · rintro ⟨f, hf, h⟩
    refine ⟨f, hf, fun y hy ↦ h ((arrowCoords _ _ k).symm y) ?_⟩
    simpa only [LinearEquiv.apply_symm_apply] using hy

variable [Fintype Q] [∀ i j : Q, Finite (i ⟶ j)]

/-- The generic extension dimension is zero exactly when Ext vanishes generally. -/
theorem genericExt_eq_zero_iff_generically_extDimension_eq_zero [Infinite k] :
    genericExt α β k = 0 ↔
      MvPolynomial.Generically k fun x : RepVar α ⊕ RepVar β → k ↦ extDimension x = 0 := by
  constructor
  · intro h
    simpa only [h] using generically_extDimension_eq α β k
  · exact (generically_extDimension_eq α β k).eq_of_eq

/-- Vanishing generic Ext gives a general subrepresentation (Schofield (iii) ⇒ (ii)). -/
theorem generalSubrep_of_genericExt_eq_zero [IsAlgClosed k] [CharZero k]
    (h : genericExt α β k = 0) : GeneralSubrep α β k := by
  let : ∀ i j : Q, Fintype (i ⟶ j) := fun i j ↦ Fintype.ofFinite (i ⟶ j)
  obtain ⟨A, B, _, hE⟩ := exists_pair_finrank_homSpace_extSpace_eq α β k
  have hJ := jacobiMatrixAt_chartPoly_surjective_of_finrank_extSpace_eq_zero A B
    (hE.trans h)
  have hP :=
    MvPolynomial.algebraicIndependent_of_mulVec_surjective_jacobiMatrixAt_of_charZero hJ
  obtain ⟨f, hf, hfr⟩ := hP.exists_ne_zero_setOf_eval_ne_zero_subset_range
  refine ⟨f, hf, fun y hy ↦ ?_⟩
  obtain ⟨x, hx⟩ := hfr hy
  have he : chartMap x = y := by
    simpa only [eval_chartPoly] using hx
  rw [← he]
  exact hasSubrepOfDim_chartMap x

end Quiver.RepSpace

namespace AlgebraicGeometry

/-- In characteristic zero, algebraic independence gives a surjective Jacobian at a point. -/
theorem exists_mulVec_surjective_jacobiMatrixAt_of_algebraicIndependent
    {k σ τ : Type*} [Field k] [CharZero k] [Fintype σ] [Finite τ]
    {P : τ → MvPolynomial σ k} (hP : AlgebraicIndependent k P) :
    ∃ v : σ → k, (TauCeti.jacobiMatrixAt P v).mulVec.Surjective := by
  classical
  let _ : Fintype τ := Fintype.ofFinite τ
  obtain ⟨c, hc⟩ := exists_det_submatrix_jacobiMatrix_ne_zero_of_algebraicIndependent P hP
  let D : Matrix τ τ (MvPolynomial σ k) :=
    Matrix.of fun i j ↦ MvPolynomial.pderiv (c j) (P i)
  have hex : ∃ v : σ → k, MvPolynomial.eval v D.det ≠ 0 := by
    by_contra h
    push Not at h
    exact hc (MvPolynomial.funext fun v ↦ by simpa only [map_zero] using h v)
  obtain ⟨v, hv⟩ := hex
  refine ⟨v, (mulVec_surjective_iff_exists_det_submatrix_ne_zero _).mpr ⟨c, ?_⟩⟩
  have he : (TauCeti.jacobiMatrixAt P v).submatrix id c =
      (MvPolynomial.eval v).mapMatrix D := by
    ext i j
    exact TauCeti.jacobiMatrixAt_apply P v i (c j)
  rw [he, ← RingHom.map_det]
  exact hv

end AlgebraicGeometry

namespace Quiver.RepSpace

universe u v w

variable {Q : Type v} [Quiver.{w} Q] (α β : Q → ℕ) (k : Type u) [Field k]
variable [∀ i j : Q, Finite (i ⟶ j)]

/-- A general subrepresentation forces algebraic independence of the graph-chart coordinates.
The finite permutation cover turns a relation into a polynomial vanishing everywhere. -/
theorem algebraicIndependent_chartPoly_of_generalSubrep [Finite Q] [Infinite k]
    (h : GeneralSubrep α β k) : AlgebraicIndependent k (chartPoly α β k) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : ∀ i j : Q, Fintype (i ⟶ j) := fun i j ↦ Fintype.ofFinite (i ⟶ j)
  obtain ⟨f, hf, hsub⟩ := h
  refine algebraicIndependent_iff.mpr fun q hq ↦ ?_
  have hvan (x : ChartVar α β → k) : MvPolynomial.eval (chartMap x) q = 0 := by
    have he := DFunLike.congr_fun
      (MvPolynomial.comp_aeval (chartPoly α β k) (MvPolynomial.aeval x)) q
    simpa only [AlgHom.comp_apply, hq, map_zero, MvPolynomial.aeval_eq_eval,
      eval_chartPoly] using he.symm
  let T := ∀ i, Equiv.Perm (Fin (α i + β i))
  have hprod : f * ∏ π : T, MvPolynomial.rename (permVar π) q = 0 := by
    apply MvPolynomial.funext
    intro y
    rw [map_mul, map_prod, map_zero]
    by_cases hy : MvPolynomial.eval y f = 0
    · rw [hy, zero_mul]
    · obtain ⟨π, x, hx⟩ := exists_perm_comp_mem_range_chartMap y (hsub y hy)
      have hzero : MvPolynomial.eval y (MvPolynomial.rename (permVar π) q) = 0 := by
        rw [MvPolynomial.eval_rename, ← hx]
        exact hvan x
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero_iff.mpr
        ⟨π, Finset.mem_univ π, hzero⟩)
  have hzero : ∏ π : T, MvPolynomial.rename (permVar π) q = 0 :=
    (mul_eq_zero.mp hprod).resolve_left hf
  obtain ⟨π, _, hπ⟩ := Finset.prod_eq_zero_iff.mp hzero
  exact (MvPolynomial.rename_eq_zero_iff_of_injective q (permVar π).injective).mp hπ

variable [Fintype Q]

/-- A general subrepresentation implies vanishing generic Ext (Schofield (ii) ⇒ (iii)). -/
theorem genericExt_eq_zero_of_generalSubrep [CharZero k]
    (h : GeneralSubrep α β k) : genericExt α β k = 0 := by
  let _ : ∀ i j : Q, Fintype (i ⟶ j) := fun i j ↦ Fintype.ofFinite (i ⟶ j)
  obtain ⟨v, hv⟩ :=
    AlgebraicGeometry.exists_mulVec_surjective_jacobiMatrixAt_of_algebraicIndependent
      (algebraicIndependent_chartPoly_of_generalSubrep α β k h)
  have hE := finrank_extSpace_eq_zero_of_jacobiMatrixAt_chartPoly_surjective v hv
  exact Nat.eq_zero_of_le_zero ((genericExt_le (repA v) (repB v)).trans_eq hE)

/-- **Schofield's theorem**, Theorem 3.3 (ii) ⇔ (iii), equivalently Derksen–Weyman 2.7. -/
theorem generalSubrep_iff_genericExt_eq_zero [IsAlgClosed k] [CharZero k] :
    GeneralSubrep α β k ↔ genericExt α β k = 0 := by
  exact ⟨genericExt_eq_zero_of_generalSubrep α β k,
    generalSubrep_of_genericExt_eq_zero α β k⟩

end Quiver.RepSpace
