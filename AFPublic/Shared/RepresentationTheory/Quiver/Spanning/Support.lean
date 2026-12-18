/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ZeroSupportProjection
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-! # Removing zero vertices in determinantal spanning -/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open Reduction

universe u v w

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
variable {a b : Q → ℕ}

/-- The arrow term survives deletion: an arrow incident to the deleted vertex has
an empty source or target matrix index. -/
def deleteArrowIndexEquiv (v : Q) (ha : a v = 0) (hb : b v = 0) :
    AIdx (fun i : DeletedVertex v ↦ a i.val) (fun i ↦ b i.val) ≃ AIdx a b := by
  classical
  refine Equiv.ofBijective
    (fun x ↦ ⟨⟨x.1.1.val, x.1.2.1.val, x.1.2.2⟩, x.2.1, x.2.2⟩) ⟨?_, ?_⟩
  · rintro ⟨⟨i, j, e⟩, r, s⟩ ⟨⟨i', j', e'⟩, r', s'⟩ h
    cases i; cases j; cases i'; cases j'
    cases h
    rfl
  · rintro ⟨⟨i, j, e⟩, r, s⟩
    have hi : i ≠ v := by
      rintro rfl
      simpa [ha] using s.isLt
    have hj : j ≠ v := by
      rintro rfl
      simpa [hb] using r.isLt
    exact ⟨⟨⟨⟨i, hi⟩, ⟨j, hj⟩, e⟩, r, s⟩, rfl⟩

@[simp] theorem deleteArrowIndexEquiv_apply (v : Q) (ha : a v = 0) (hb : b v = 0)
    (x : AIdx (fun i : DeletedVertex v ↦ a i.val) (fun i ↦ b i.val)) :
    deleteArrowIndexEquiv v ha hb x =
      ⟨⟨x.1.1.val, x.1.2.1.val, x.1.2.2⟩, x.2.1, x.2.2⟩ := rfl

/-- The vertex term also survives deletion. -/
def deleteVertexIndexEquiv (v : Q) (ha : a v = 0) :
    VIdx (fun i : DeletedVertex v ↦ a i.val) (fun i ↦ b i.val) ≃ VIdx a b := by
  classical
  refine Equiv.ofBijective (fun x ↦ ⟨x.1.val, x.2.1, x.2.2⟩) ⟨?_, ?_⟩
  · rintro ⟨⟨i, hi⟩, r, s⟩ ⟨⟨j, hj⟩, r', s'⟩ h
    cases h
    rfl
  · rintro ⟨i, r, s⟩
    have hi : i ≠ v := by
      rintro rfl
      simpa [ha] using s.isLt
    exact ⟨⟨⟨i, hi⟩, r, s⟩, rfl⟩

omit [Quiver Q] in
@[simp] theorem deleteVertexIndexEquiv_apply (v : Q) (ha : a v = 0)
    (x : VIdx (fun i : DeletedVertex v ↦ a i.val) (fun i ↦ b i.val)) :
    deleteVertexIndexEquiv v ha x = ⟨x.1.val, x.2.1, x.2.2⟩ := rfl

/-- Restrict arrow maps to the full subquiver. -/
def restrictCoordRep (v : Q) (A : CoordRep k Q a) :
    CoordRep k (DeletedVertex v) (fun i ↦ a i.val) :=
  fun i j e ↦ A i.val j.val e

section Finite

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
variable (v : Q) (ha : a v = 0) (hb : b v = 0)

omit [∀ i j : Q, Fintype (i ⟶ j)] in
open Classical in
/-- Restriction identifies the matrices of the actual Hom differentials, including
all empty blocks on arrows incident to the deleted vertex. -/
theorem diffMatrix_deleteVertex (A : CoordRep k Q a) (B : CoordRep k Q b) :
    (diffMatrix A B).submatrix (deleteArrowIndexEquiv v ha hb)
      (deleteVertexIndexEquiv v ha) =
        diffMatrix (restrictCoordRep v A) (restrictCoordRep v B) := by
  let : DecidableEq (DeletedVertex v) := Classical.decEq _
  ext r c
  let δ : VIdx a b → k := Pi.single (deleteVertexIndexEquiv v ha c) 1
  have hs' (z : VIdx (fun i : DeletedVertex v ↦ a i.val) (fun i ↦ b i.val)) :
      δ ⟨z.1.val, z.2.1, z.2.2⟩ =
        (Pi.single c (1 : k) : VIdx (fun i : DeletedVertex v ↦ a i.val)
          (fun i ↦ b i.val) → k) z := by
    change δ (deleteVertexIndexEquiv v ha z) = _
    simp only [δ, Pi.single_apply, (deleteVertexIndexEquiv v ha).injective.eq_iff]
  simp only [diffMatrix, coordinateDifferential_eq, Matrix.submatrix_apply,
    LinearMap.toMatrix'_apply, matrixDifferential, LinearMap.coe_mk, AddHom.coe_mk,
    deleteArrowIndexEquiv_apply, restrictCoordRep]
  change (∑ t, LinearMap.toMatrix' (B r.1.1.val r.1.2.1.val r.1.2.2) r.2.1 t *
      δ ⟨r.1.1.val, t, r.2.2⟩) -
    (∑ t, δ ⟨r.1.2.1.val, r.2.1, t⟩ *
      LinearMap.toMatrix' (A r.1.1.val r.1.2.1.val r.1.2.2) t r.2.2) = _
  apply congrArg₂ (· - ·)
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hs' ⟨r.1.1, t, r.2.2⟩]
    simp only [LinearMap.toMatrix'_apply, Pi.single_apply]
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hs' ⟨r.1.2.1, r.2.1, t⟩]
    simp only [LinearMap.toMatrix'_apply, Pi.single_apply]

/-- A square identification on the deleted quiver induces a square identification
on the original quiver. -/
def extendSchofieldIndex
    (τ : AIdx (fun i : DeletedVertex v ↦ a i.val) (fun i ↦ b i.val) ≃
      VIdx (fun i : DeletedVertex v ↦ a i.val) (fun i ↦ b i.val)) :
    AIdx a b ≃ VIdx a b :=
  ((deleteArrowIndexEquiv v ha hb).symm.trans τ).trans (deleteVertexIndexEquiv v ha)

open Classical in
/-- Compatible row and column indices give equality of determinants, with no
representation-dependent scalar. -/
theorem schofieldDet_deleteVertex
    (τ : AIdx (fun i : DeletedVertex v ↦ a i.val) (fun i ↦ b i.val) ≃
      VIdx (fun i : DeletedVertex v ↦ a i.val) (fun i ↦ b i.val))
    (A : CoordRep k Q a) (B : CoordRep k Q b) :
    schofieldDet (extendSchofieldIndex v ha hb τ) A B =
      schofieldDet τ (restrictCoordRep v A) (restrictCoordRep v B) := by
  let : DecidableEq (DeletedVertex v) := Classical.decEq _
  have he : ((diffMatrix A B).submatrix id (extendSchofieldIndex v ha hb τ)).submatrix
      (deleteArrowIndexEquiv v ha hb) (deleteArrowIndexEquiv v ha hb) =
        (diffMatrix (restrictCoordRep v A) (restrictCoordRep v B)).submatrix id τ := by
    ext i j
    have hh := congrFun (congrFun (diffMatrix_deleteVertex v ha hb A B) i) (τ j)
    simpa only [extendSchofieldIndex, Matrix.submatrix_apply, Equiv.trans_apply,
      Equiv.symm_apply_apply, id_eq] using hh
  change ((diffMatrix A B).submatrix id (extendSchofieldIndex v ha hb τ)).det =
    ((diffMatrix (restrictCoordRep v A) (restrictCoordRep v B)).submatrix id τ).det
  have hdet := Matrix.det_submatrix_equiv_self (deleteArrowIndexEquiv v ha hb)
    ((diffMatrix A B).submatrix id (extendSchofieldIndex v ha hb τ))
  have hdet' := congrArg Matrix.det he
  exact hdet.symm.trans hdet'

open Classical in
/-- Zero-support deletion transports the Schofield polynomial itself, rather than
only its zero locus or the dimension of its span. -/
theorem schofieldPolyLeft_deleteVertex [Infinite k]
    (τ : AIdx (fun i : DeletedVertex v ↦ a i.val) (fun i ↦ b i.val) ≃
      VIdx (fun i : DeletedVertex v ↦ a i.val) (fun i ↦ b i.val))
    (B : CoordRep k Q b) :
    schofieldPolyLeft (extendSchofieldIndex v ha hb τ) B =
      MvPolynomial.rename (deleteRepVarEquiv a v ha)
        (schofieldPolyLeft τ (restrictCoordRep v B)) := by
  refine MvPolynomial.funext fun x ↦ ?_
  let A : CoordRep k Q a := (arrowCoords a a k).symm x
  have hx : arrowCoords a a k A = x := LinearEquiv.apply_symm_apply _ x
  rw [← hx, eval_schofieldPolyLeft, MvPolynomial.eval_rename,
    schofieldDet_deleteVertex v ha hb]
  exact (eval_schofieldPolyLeft τ (restrictCoordRep v A) (restrictCoordRep v B)).symm

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
include hb in
/-- Restriction is onto when the deleted coordinate space is zero. -/
theorem restrictCoordRep_surjective :
    Function.Surjective (restrictCoordRep (k := k) (a := b) v) := by
  classical
  let : Subsingleton (Fin (b v) → k) := coordinate_subsingleton_of_eq_zero b v hb
  exact (deleteVertexEquiv (k := k) (V := fun i ↦ Fin (b i) → k) v).surjective

open Classical in
/-- Renaming identifies the two complete character spaces as ambient submodules. -/
theorem semiInvariants_deleteVertex_map [Infinite k] (θ : Q → ℤ) :
    (semiInvariants k (fun i : DeletedVertex v ↦ a i.val) (fun i ↦ θ i.val)).map
      (MvPolynomial.renameEquiv k (deleteRepVarEquiv a v ha)).toLinearEquiv.toLinearMap =
        semiInvariants k a θ := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (deletePolynomial_mem_iff v ha θ q).mpr hq
  · intro hp
    let e := (MvPolynomial.renameEquiv k (deleteRepVarEquiv a v ha)).toLinearEquiv
    refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    apply (deletePolynomial_mem_iff v ha θ (e.symm p)).mp
    change e (e.symm p) ∈ _
    simpa only [e.apply_symm_apply] using hp

open Classical in
/-- The complete determinant span is transported by coordinate renaming. -/
theorem schofieldSpan_deleteVertex_map [Infinite k]
    (τ : AIdx (fun i : DeletedVertex v ↦ a i.val) (fun i ↦ b i.val) ≃
      VIdx (fun i : DeletedVertex v ↦ a i.val) (fun i ↦ b i.val)) :
    (Submodule.span k (Set.range fun B : CoordRep k (DeletedVertex v) (fun i ↦ b i.val) ↦
      schofieldPolyLeft τ B)).map
        (MvPolynomial.renameEquiv k (deleteRepVarEquiv a v ha)).toLinearEquiv.toLinearMap =
      Submodule.span k (Set.range fun B : CoordRep k Q b ↦
        schofieldPolyLeft (extendSchofieldIndex v ha hb τ) B) := by
  rw [Submodule.map_span, ← Set.range_comp']
  congr 1
  ext p
  constructor
  · rintro ⟨B, rfl⟩
    obtain ⟨B', rfl⟩ := restrictCoordRep_surjective (k := k) v hb B
    exact ⟨B', schofieldPolyLeft_deleteVertex v ha hb τ B'⟩
  · rintro ⟨B, rfl⟩
    exact ⟨restrictCoordRep v B, (schofieldPolyLeft_deleteVertex v ha hb τ B).symm⟩

end Finite

section Extension

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

open Classical in
/-- Extend a dimension vector from a vertex deletion by zero. -/
def extendDimension (v : Q) (d : DeletedVertex v → ℕ) (i : Q) : ℕ :=
  if hi : i ≠ v then d ⟨i, hi⟩ else 0

omit [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
@[simp] theorem extendDimension_self (v : Q) (d : DeletedVertex v → ℕ) :
    extendDimension v d v = 0 := by simp [extendDimension]

omit [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
@[simp] theorem extendDimension_val (v : Q) (d : DeletedVertex v → ℕ)
    (i : DeletedVertex v) : extendDimension v d i.val = d i := by
  simp [extendDimension, i.property]

open Classical in
/-- One step of the support reduction. Its sole spanning premise concerns the smaller quiver. -/
theorem determinantalSpanning_of_deleteVertex [Infinite k] (v : Q) (ha : a v = 0)
    (hD : DeterminantalSpanning k (fun i : DeletedVertex v ↦ a i.val)) :
    DeterminantalSpanning k a := by
  intro θ hθ
  have hn : semiInvariants k (fun i : DeletedVertex v ↦ a i.val) (fun i ↦ θ i.val) ≠ ⊥ := by
    intro hbot
    have he := semiInvariants_deleteVertex_map (k := k) v ha θ
    rw [hbot, Submodule.map_bot] at he
    exact hθ he.symm
  obtain ⟨d, τ, hw, hs⟩ := hD _ hn
  let b := extendDimension v d
  have hb : b v = 0 := extendDimension_self v d
  have hd : (fun i : DeletedVertex v ↦ b i.val) = d := funext (extendDimension_val v d)
  have hD' : ∃ σ : AIdx (fun i : DeletedVertex v ↦ a i.val) (fun i ↦ b i.val) ≃
      VIdx (fun i : DeletedVertex v ↦ a i.val) (fun i ↦ b i.val),
      (∀ i : DeletedVertex v, a i.val ≠ 0 → θ i.val = eulerWeightRight (fun i ↦ b i.val) i) ∧
      semiInvariants k (fun i : DeletedVertex v ↦ a i.val) (fun i ↦ θ i.val) =
        Submodule.span k (Set.range fun B : CoordRep k (DeletedVertex v) (fun i ↦ b i.val) ↦
          schofieldPolyLeft σ B) := by
    rw [hd]
    exact ⟨τ, hw, hs⟩
  obtain ⟨σ, hw', hs'⟩ := hD'
  refine ⟨b, extendSchofieldIndex v ha hb σ, ?_, ?_⟩
  · intro i hi
    have hiv : i ≠ v := by intro h; subst i; exact hi ha
    exact (hw' ⟨i, hiv⟩ hi).trans (eulerWeightRight_deleteVertex v hb ⟨i, hiv⟩)
  · rw [← semiInvariants_deleteVertex_map (k := k) v ha θ, hs',
      schofieldSpan_deleteVertex_map v ha hb σ]

/-- The precise remaining sincere input in the support reduction. It is not asserted.
The hypothesis is the sincere case of DW Theorem 2.3 / SVdB Section 3, with the AF
choice of right Euler weight. All vertex and arrow universes are retained. -/
def SincereDeterminantalSpanningInput (k : Type u) [Field k] : Prop :=
  ∀ (Q : Type v) [Quiver.{w} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
    (a : Q → ℕ) (height : Q → ℕ), IsAcyclicBy height →
      (∀ i, a i ≠ 0) → DeterminantalSpanning k a

/-- Strong induction on the number of vertices removes every zero coordinate.
The result remains conditional on sincere spanning; no spanning premise is used at
any deleted zero vertex, and no characteristic or algebraic-closure assumption is added. -/
theorem determinantalSpanning_of_sincere_input [Infinite k]
    (hS : SincereDeterminantalSpanningInput.{u, v, w} k)
    (a : Q → ℕ) {height : Q → ℕ} (hQ : IsAcyclicBy height) :
    DeterminantalSpanning k a := by
  classical
  suffices H : ∀ n, ∀ (R : Type v) [Quiver.{w} R] [Fintype R]
      [∀ i j : R, Fintype (i ⟶ j)] (d : R → ℕ) (h : R → ℕ),
      Fintype.card R = n → IsAcyclicBy h → DeterminantalSpanning k d from
    H _ Q a height rfl hQ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R _ _ _ d h hn hR
    by_cases hs : ∀ i, d i ≠ 0
    · exact hS R d h hR hs
    · push Not at hs
      obtain ⟨v, hv⟩ := hs
      apply determinantalSpanning_of_deleteVertex v hv
      have hc : Fintype.card (DeletedVertex v) < n := by
        have he := deleteVertex_card v
        lia
      exact ih _ hc (DeletedVertex v) (fun i ↦ d i.val) (fun i ↦ h i.val) rfl
        (fun i j he ↦ hR i.val j.val he)

end Extension

end Quiver.RepSpace.Spanning
