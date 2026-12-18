/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Reciprocity
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Hypersurface
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Tactic
import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma1Supported
public import AFPublic.StretchedLRFiniteness.Skeleton.SplitSpecialization
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-!
# Split target evaluation and diagonal determinants

Source: companion `factors-proposition-1` and `core-completion-of-the-argument`.
Only the cross circle coefficients and split group evaluation separation are added to
`TestDecomposition`. Test perpendicularity, cross rank one, diagonal nonconstancy and
the principal open are proved. No complete test-space spanning assumption is added.
-/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace LittlewoodRichardson

section FiniteDirectSums

variable {k Q : Type} [Field k] [Quiver Q] [Fintype Q]
  [∀ i j : Q, Fintype (i ⟶ j)]

/-- The block identifications for a finite sum of balanced target dimensions. -/
def directSumTargetIndexing (α : Q → ℕ) :
    ∀ {n : ℕ} (β : Fin n → Q → ℕ),
      (∀ g, AIdx α (β g) ≃ VIdx α (β g)) →
        AIdx α (fun v ↦ ∑ g, β g v) ≃ VIdx α (fun v ↦ ∑ g, β g v)
  | 0, _, _ => by
    simpa only [Fin.sum_univ_zero] using
      Equiv.equivOfIsEmpty (AIdx α (fun _ ↦ 0)) (VIdx α (fun _ ↦ 0))
  | n + 1, β, τ => by
    have h : (fun v ↦ β 0 v + ∑ g : Fin n, β g.succ v) =
        (fun v ↦ ∑ g : Fin (n + 1), β g v) := by
      funext v
      exact (Fin.sum_univ_succ (fun g ↦ β g v)).symm
    exact h ▸ ((arrowSumRightEquiv α (β 0) (fun v ↦ ∑ g : Fin n, β g.succ v)).trans
      ((Equiv.sumCongr (τ 0)
        (directSumTargetIndexing α (fun g ↦ β g.succ) (fun g ↦ τ g.succ))).trans
          (vertexSumRightEquiv α (β 0) (fun v ↦ ∑ g : Fin n, β g.succ v)).symm))

private theorem schofieldDet_cast_target {α β β' : Q → ℕ} (h : β = β')
    (τ : AIdx α β' ≃ VIdx α β') (A : CoordRep k Q α) (B : CoordRep k Q β) :
    schofieldDet τ A (h ▸ B) = schofieldDet (h.symm ▸ τ) A B := by
  subst β'
  rfl

/-- Finite target direct sums multiply determinants up to one sign independent of all
representations. Each block indexing is explicit; no positivity theorem is hidden here. -/
theorem schofieldDet_prod_right_fin (α : Q → ℕ) {n : ℕ} (β : Fin n → Q → ℕ)
    (τ : AIdx α (fun v ↦ ∑ g, β g v) ≃ VIdx α (fun v ↦ ∑ g, β g v))
    (τg : ∀ g, AIdx α (β g) ≃ VIdx α (β g)) :
    ∃ ε : ℤˣ, ∀ (A : CoordRep k Q α) (B : ∀ g, CoordRep k Q (β g)),
      schofieldDet τ A (coordinateDirectSum β B) =
        ε • ∏ g, schofieldDet (τg g) A (B g) := by
  classical
  induction n with
  | zero =>
    have : IsEmpty (AIdx α (fun v ↦ ∑ g : Fin 0, β g v)) := by
      simpa only [Fin.sum_univ_zero] using
        (inferInstance : IsEmpty (AIdx α (fun _ ↦ 0)))
    exact ⟨1, fun A B ↦ by simp [schofieldDet]⟩
  | succ n ih =>
    let δ : Q → ℕ := fun v ↦ ∑ g : Fin n, β g.succ v
    let τtail := directSumTargetIndexing α (fun g ↦ β g.succ) (fun g ↦ τg g.succ)
    have h : (fun v ↦ β 0 v + δ v) = (fun v ↦ ∑ g : Fin (n + 1), β g v) := by
      funext v
      exact (Fin.sum_univ_succ (fun g ↦ β g v)).symm
    let τ' : AIdx α (fun v ↦ β 0 v + δ v) ≃ VIdx α (fun v ↦ β 0 v + δ v) := h.symm ▸ τ
    obtain ⟨ε₁, h₁⟩ := schofieldDet_prod_right (k := k) τ' (τg 0) τtail
    obtain ⟨ε₂, h₂⟩ := ih (fun g ↦ β g.succ) τtail (fun g ↦ τg g.succ)
    refine ⟨ε₁ * ε₂, fun A B ↦ ?_⟩
    have he : schofieldDet τ A (coordinateDirectSum β B) =
        schofieldDet τ' A (coordProd (B 0)
          (coordinateDirectSum (fun g ↦ β g.succ) (fun g ↦ B g.succ))) := by
      simpa only [coordinateDirectSum, τ'] using
        (schofieldDet_cast_target h τ A (coordProd (B 0)
          (coordinateDirectSum (fun g ↦ β g.succ) (fun g ↦ B g.succ))))
    rw [he, h₁, h₂, Fin.prod_univ_succ]
    simp [Units.smul_def, zsmul_eq_mul, mul_assoc, mul_left_comm]

/-- The block identifications for a finite sum of balanced source dimensions. -/
def directSumSourceIndexing (β : Q → ℕ) :
    ∀ {n : ℕ} (α : Fin n → Q → ℕ),
      (∀ g, AIdx (α g) β ≃ VIdx (α g) β) →
        AIdx (fun v ↦ ∑ g, α g v) β ≃ VIdx (fun v ↦ ∑ g, α g v) β
  | 0, _, _ => by
    simpa only [Fin.sum_univ_zero] using
      Equiv.equivOfIsEmpty (AIdx (fun _ ↦ 0) β) (VIdx (fun _ ↦ 0) β)
  | n + 1, α, τ => by
    have h : (fun v ↦ α 0 v + ∑ g : Fin n, α g.succ v) =
        (fun v ↦ ∑ g : Fin (n + 1), α g v) := by
      funext v
      exact (Fin.sum_univ_succ (fun g ↦ α g v)).symm
    exact h ▸ ((arrowSumLeftEquiv (α 0) (fun v ↦ ∑ g : Fin n, α g.succ v) β).trans
      ((Equiv.sumCongr (τ 0)
        (directSumSourceIndexing β (fun g ↦ α g.succ) (fun g ↦ τ g.succ))).trans
          (vertexSumLeftEquiv (α 0) (fun v ↦ ∑ g : Fin n, α g.succ v) β).symm))

private theorem schofieldDet_cast_source {α α' β : Q → ℕ} (h : α = α')
    (τ : AIdx α' β ≃ VIdx α' β) (A : CoordRep k Q α) (B : CoordRep k Q β) :
    schofieldDet τ (h ▸ A) B = schofieldDet (h.symm ▸ τ) A B := by
  subst α'
  rfl

/-- Finite source direct sums multiply determinants with a representation-independent
indexing sign, just as finite target sums do. -/
theorem schofieldDet_prod_left_fin (β : Q → ℕ) {n : ℕ} (α : Fin n → Q → ℕ)
    (τ : AIdx (fun v ↦ ∑ g, α g v) β ≃ VIdx (fun v ↦ ∑ g, α g v) β)
    (τg : ∀ g, AIdx (α g) β ≃ VIdx (α g) β) :
    ∃ ε : ℤˣ, ∀ (A : ∀ g, CoordRep k Q (α g)) (B : CoordRep k Q β),
      schofieldDet τ (coordinateDirectSum α A) B =
        ε • ∏ g, schofieldDet (τg g) (A g) B := by
  classical
  induction n with
  | zero =>
    have : IsEmpty (AIdx (fun v ↦ ∑ g : Fin 0, α g v) β) := by
      simpa only [Fin.sum_univ_zero] using
        (inferInstance : IsEmpty (AIdx (fun _ ↦ 0) β))
    exact ⟨1, fun A B ↦ by simp [schofieldDet]⟩
  | succ n ih =>
    let δ : Q → ℕ := fun v ↦ ∑ g : Fin n, α g.succ v
    let τtail := directSumSourceIndexing β (fun g ↦ α g.succ) (fun g ↦ τg g.succ)
    have h : (fun v ↦ α 0 v + δ v) = (fun v ↦ ∑ g : Fin (n + 1), α g v) := by
      funext v
      exact (Fin.sum_univ_succ (fun g ↦ α g v)).symm
    let τ' : AIdx (fun v ↦ α 0 v + δ v) β ≃ VIdx (fun v ↦ α 0 v + δ v) β := h.symm ▸ τ
    obtain ⟨ε₁, h₁⟩ := schofieldDet_prod_left (k := k) τ' (τg 0) τtail
    obtain ⟨ε₂, h₂⟩ := ih (fun g ↦ α g.succ) τtail (fun g ↦ τg g.succ)
    refine ⟨ε₁ * ε₂, fun A B ↦ ?_⟩
    have he : schofieldDet τ (coordinateDirectSum α A) B =
        schofieldDet τ' (coordProd (A 0)
          (coordinateDirectSum (fun g ↦ α g.succ) (fun g ↦ A g.succ))) B := by
      simpa only [coordinateDirectSum, τ'] using
        (schofieldDet_cast_source h τ (coordProd (A 0)
          (coordinateDirectSum (fun g ↦ α g.succ) (fun g ↦ A g.succ))) B)
    rw [he, h₁, h₂, Fin.prod_univ_succ]
    simp [Units.smul_def, zsmul_eq_mul, mul_assoc, mul_left_comm]

end FiniteDirectSums

section SplitPerpendicularity

variable {Q : Type} [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

omit [∀ i j : Q, Fintype (i ⟶ j)] in
private theorem homSpace_eq_bot_of_diffMatrix_injective {α β : Q → ℕ}
    (A : CoordRep ℂ Q α) (B : CoordRep ℂ Q β)
    (h : Function.Injective (diffMatrix A B).mulVecLin) : homSpace A B = ⊥ := by
  classical
  change Function.Injective (Matrix.toLin' (diffMatrix A B)) at h
  rw [diffMatrix, Matrix.toLin'_toMatrix'] at h
  rw [homSpace, LinearMap.ker_eq_bot]
  intro f g he
  apply (vertexCoords α β ℂ).injective
  apply h
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using
    congrArg (arrowCoords α β ℂ) he

omit [∀ i j : Q, Fintype (i ⟶ j)] in
private theorem diffMatrix_injective_of_homSpace_eq_bot {α β : Q → ℕ}
    (A : CoordRep ℂ Q α) (B : CoordRep ℂ Q β) (h : homSpace A B = ⊥) :
    Function.Injective (diffMatrix A B).mulVecLin := by
  classical
  have hh : Function.Injective (homDifferential A B) := LinearMap.ker_eq_bot.mp h
  change Function.Injective (Matrix.toLin' (diffMatrix A B))
  rw [diffMatrix, Matrix.toLin'_toMatrix']
  exact (arrowCoords α β ℂ).injective.comp (hh.comp (vertexCoords α β ℂ).symm.injective)

private theorem injective_diagonal_blocks {a b c d : Type*} [Fintype b] [Fintype d]
    (M : Matrix a b ℂ) (N : Matrix c d ℂ)
    (h : Function.Injective (Matrix.fromBlocks M 0 0 N).mulVecLin) :
    Function.Injective M.mulVecLin ∧ Function.Injective N.mulVecLin := by
  classical
  constructor
  · intro x y he
    have hh : Matrix.toLin' (Matrix.fromBlocks M 0 0 N) (Sum.elim x 0) =
        Matrix.toLin' (Matrix.fromBlocks M 0 0 N) (Sum.elim y 0) := by
      ext (i | i)
      · simpa [Matrix.toLin'_apply, Matrix.fromBlocks_mulVec] using congrFun he i
      · simp [Matrix.toLin'_apply, Matrix.fromBlocks_mulVec]
    have hh' := h hh
    exact funext fun i ↦ congrFun hh' (Sum.inl i)
  · intro x y he
    have hh : Matrix.toLin' (Matrix.fromBlocks M 0 0 N) (Sum.elim 0 x) =
        Matrix.toLin' (Matrix.fromBlocks M 0 0 N) (Sum.elim 0 y) := by
      ext (i | i)
      · simp [Matrix.toLin'_apply, Matrix.fromBlocks_mulVec]
      · simpa [Matrix.toLin'_apply, Matrix.fromBlocks_mulVec] using congrFun he i
    have hh' := h hh
    exact funext fun i ↦ congrFun hh' (Sum.inr i)

/-- Perpendicularity to a target direct sum implies perpendicularity to each block.
The total differential is injective; its rectangular diagonal blocks are injective.
Their dimension inequalities and the total balance force each block to be square. -/
theorem perpendicular_coordProd_of_det_ne_zero {α β₁ β₂ : Q → ℕ}
    (τ : AIdx α (fun v ↦ β₁ v + β₂ v) ≃ VIdx α (fun v ↦ β₁ v + β₂ v))
    (A : CoordRep ℂ Q α) (B₁ : CoordRep ℂ Q β₁) (B₂ : CoordRep ℂ Q β₂)
    (h : schofieldDet τ A (coordProd B₁ B₂) ≠ 0) :
    (IsPositivePair α β₁ ∧ homSpace A B₁ = ⊥) ∧
      (IsPositivePair α β₂ ∧ homSpace A B₂ = ⊥) := by
  classical
  have hi := diffMatrix_injective_of_homSpace_eq_bot A (coordProd B₁ B₂)
    ((schofieldDet_ne_zero_iff τ A _).mp h)
  let er := arrowSumRightEquiv α β₁ β₂
  let ec := vertexSumRightEquiv α β₁ β₂
  have hb : Function.Injective (Matrix.toLin'
      (Matrix.fromBlocks (diffMatrix A B₁) 0 0 (diffMatrix A B₂))) := by
    rw [← diffMatrix_coordProd_right A B₁ B₂, Matrix.toLin'_submatrix]
    intro x y he
    change (LinearEquiv.funCongrLeft ℂ ℂ er.symm)
        (Matrix.toLin' (diffMatrix A (coordProd B₁ B₂))
          ((LinearEquiv.funCongrLeft ℂ ℂ ec) x)) =
      (LinearEquiv.funCongrLeft ℂ ℂ er.symm)
        (Matrix.toLin' (diffMatrix A (coordProd B₁ B₂))
          ((LinearEquiv.funCongrLeft ℂ ℂ ec) y)) at he
    exact (LinearEquiv.funCongrLeft ℂ ℂ ec).injective
      (hi ((LinearEquiv.funCongrLeft ℂ ℂ er.symm).injective he))
  obtain ⟨h₁, h₂⟩ := injective_diagonal_blocks _ _ hb
  have hc₁ := LinearMap.finrank_le_finrank_of_injective (f := Matrix.toLin' (diffMatrix A B₁)) h₁
  have hc₂ := LinearMap.finrank_le_finrank_of_injective (f := Matrix.toLin' (diffMatrix A B₂)) h₂
  simp only [Module.finrank_fintype_fun_eq_card] at hc₁ hc₂
  have ha := Fintype.card_congr er
  have hv := Fintype.card_congr ec
  have ht := Fintype.card_congr τ
  simp only [Fintype.card_sum] at ha hv
  have hc₁' : Fintype.card (VIdx α β₁) = Fintype.card (AIdx α β₁) := by lia
  have hc₂' : Fintype.card (VIdx α β₂) = Fintype.card (AIdx α β₂) := by lia
  have hh₁ := homSpace_eq_bot_of_diffMatrix_injective A B₁ h₁
  have hh₂ := homSpace_eq_bot_of_diffMatrix_injective A B₂ h₂
  refine ⟨⟨⟨?_, ?_⟩, hh₁⟩, ⟨⟨?_, ?_⟩, hh₂⟩⟩
  · rw [← card_VIdx_sub_card_AIdx, hc₁', sub_self]
  · exact Nat.eq_zero_of_le_zero ((genericHom_le A B₁).trans_eq (by simp [hh₁]))
  · rw [← card_VIdx_sub_card_AIdx, hc₂', sub_self]
  · exact Nat.eq_zero_of_le_zero ((genericHom_le A B₂).trans_eq (by simp [hh₂]))

/-- Every block of a perpendicular finite split target is a positive pair, even when
no balanced indexing for that block was supplied in advance. -/
theorem positive_blocks_of_split_det_ne_zero (α : Q → ℕ) {n : ℕ}
    (β : Fin n → Q → ℕ)
    (τ : AIdx α (fun v ↦ ∑ g, β g v) ≃ VIdx α (fun v ↦ ∑ g, β g v))
    (A : CoordRep ℂ Q α) (B : ∀ g, CoordRep ℂ Q (β g))
    (hdet : schofieldDet τ A (coordinateDirectSum β B) ≠ 0) :
    ∀ g, IsPositivePair α (β g) := by
  classical
  induction n with
  | zero => intro g; exact Fin.elim0 g
  | succ n ih =>
    let δ : Q → ℕ := fun v ↦ ∑ g : Fin n, β g.succ v
    have h : (fun v ↦ β 0 v + δ v) = (fun v ↦ ∑ g : Fin (n + 1), β g v) := by
      funext v
      exact (Fin.sum_univ_succ (fun g ↦ β g v)).symm
    let τ' : AIdx α (fun v ↦ β 0 v + δ v) ≃ VIdx α (fun v ↦ β 0 v + δ v) := h.symm ▸ τ
    have hd : schofieldDet τ' A (coordProd (B 0)
        (coordinateDirectSum (fun g ↦ β g.succ) (fun g ↦ B g.succ))) ≠ 0 := by
      intro hz
      exact hdet ((schofieldDet_cast_target h τ A _).trans hz)
    obtain ⟨⟨hp₁, _⟩, ⟨hp₂, hh₂⟩⟩ := perpendicular_coordProd_of_det_ne_zero τ' A _ _ hd
    have hc : Fintype.card (AIdx α δ) = Fintype.card (VIdx α δ) := by
      have he := hp₂.1
      rw [← card_VIdx_sub_card_AIdx] at he
      exact_mod_cast (sub_eq_zero.mp he).symm
    let τtail := Fintype.equivOfCardEq hc
    have htail := (schofieldDet_ne_zero_iff τtail A _).mpr hh₂
    intro g
    refine Fin.cases hp₁ (fun g ↦ ?_) g
    exact ih (fun g ↦ β g.succ) τtail (fun g ↦ B g.succ) htail g

end SplitPerpendicularity

section CrossFactors

variable {Q : Type} [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {α β : Q → ℕ}

end CrossFactors

section EvaluationSpans

variable {X Y Z : Type} (c : X → Y → ℂ) (j : Z → X)

/-- Restricting the column functions to a separating family of rows preserves the
entire row span. This is the finite-dimensional linear algebra behind split gcds. -/
theorem rowSpan_eq_of_column_separation
    [FiniteDimensional ℂ (rowSpan c)] [FiniteDimensional ℂ (columnSpan c)]
    (hsep : ∀ s : columnSpan c, (∀ z, s.val (j z) = 0) → s = 0) :
    Submodule.span ℂ (Set.range fun z ↦ c (j z)) = rowSpan c := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨z, rfl⟩
    exact Submodule.subset_span (Set.mem_range_self (j z))
  · intro r hr
    by_contra hn
    obtain ⟨f, hfr, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    let f' := f.comp (rowSpan c).subtype
    let e := spanPairingEquiv (fun y x ↦ c x y)
    let s : columnSpan c := e.symm f'
    have he : spanPairing (fun y x ↦ c x y) s = f' := e.apply_symm_apply f'
    have hz : s = 0 := by
      apply hsep
      intro z
      have hh := LinearMap.congr_fun he
        ⟨c (j z), Submodule.subset_span (Set.mem_range_self (j z))⟩
      rw [spanPairing_column] at hh
      rw [hh]
      have hm : f (c (j z)) ∈
          (Submodule.span ℂ (Set.range fun z ↦ c (j z))).map f :=
        Submodule.mem_map.mpr ⟨_, Submodule.subset_span (Set.mem_range_self z), rfl⟩
      rw [hf] at hm
      exact hm
    have he0 := LinearMap.congr_fun he ⟨r, hr⟩
    rw [hz, map_zero, LinearMap.zero_apply] at he0
    exact hfr he0.symm

end EvaluationSpans

section FiniteSpans

variable {Q : Type} [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {α β : Q → ℕ}

/-- The source determinant evaluation span is finite-dimensional, without spanning
of a complete weight space: the determinant itself has a uniform degree bound. -/
theorem finiteDimensional_source_determinant_span (τ : AIdx α β ≃ VIdx α β) :
    FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun B : CoordRep ℂ Q β ↦ schofieldPolyLeft τ B)) := by
  have hle : Submodule.span ℂ
      (Set.range fun B : CoordRep ℂ Q β ↦ schofieldPolyLeft τ B) ≤
      MvPolynomial.restrictTotalDegree (RepVar α) ℂ (Fintype.card (VIdx α β)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨B, rfl⟩
    exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
      (totalDegree_schofieldPolyLeft_le τ B)
  exact Module.Finite.of_injective (Submodule.inclusion hle)
    (Submodule.inclusion_injective hle)

/-- Both polynomial spans of a Schofield kernel are finite-dimensional. In the target
direction this follows from the injection into the dual source span. -/
theorem finiteDimensional_target_determinant_span (τ : AIdx α β ≃ VIdx α β) :
    FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun A : CoordRep ℂ Q α ↦ targetDeterminant τ A)) := by
  let c : CoordRep ℂ Q β → CoordRep ℂ Q α → ℂ := fun B A ↦ schofieldDet τ A B
  have es : Submodule.span ℂ (Set.range fun B : CoordRep ℂ Q β ↦
      Reduction.polynomialEvaluation α (schofieldPolyLeft τ B)) = rowSpan c := by
    congr 2
    funext B A
    exact eval_schofieldPolyLeft τ A B
  have et : Submodule.span ℂ (Set.range fun A : CoordRep ℂ Q α ↦
      Reduction.polynomialEvaluation β (targetDeterminant τ A)) = columnSpan c := by
    congr 2
    funext A B
    exact Reduction.eval_schofieldPolyRight τ A B
  let eS := (Reduction.polynomialSpanEvaluationEquiv
    (fun B : CoordRep ℂ Q β ↦ schofieldPolyLeft τ B)).trans (LinearEquiv.ofEq _ _ es)
  let eT := (Reduction.polynomialSpanEvaluationEquiv
    (fun A : CoordRep ℂ Q α ↦ targetDeterminant τ A)).trans (LinearEquiv.ofEq _ _ et)
  have := finiteDimensional_source_determinant_span τ
  have : FiniteDimensional ℂ (rowSpan c) := Module.Finite.equiv eS
  have : FiniteDimensional ℂ (columnSpan c) :=
    Module.Finite.of_injective (spanPairing (fun A B ↦ c B A))
      (spanPairing_injective (fun A B ↦ c B A))
  exact Module.Finite.equiv eT.symm

/-- Row and column polynomial spans of the Schofield kernel have the same dimension,
without requiring either span to be a complete character space. -/
theorem finrank_source_span_eq_target_span (τ : AIdx α β ≃ VIdx α β) :
    Module.finrank ℂ (Submodule.span ℂ
      (Set.range fun B : CoordRep ℂ Q β ↦ schofieldPolyLeft τ B)) =
    Module.finrank ℂ (Submodule.span ℂ
      (Set.range fun A : CoordRep ℂ Q α ↦ targetDeterminant τ A)) := by
  let c : CoordRep ℂ Q β → CoordRep ℂ Q α → ℂ := fun B A ↦ schofieldDet τ A B
  have es : Submodule.span ℂ (Set.range fun B : CoordRep ℂ Q β ↦
      Reduction.polynomialEvaluation α (schofieldPolyLeft τ B)) = rowSpan c := by
    congr 2
    funext B A
    exact eval_schofieldPolyLeft τ A B
  have et : Submodule.span ℂ (Set.range fun A : CoordRep ℂ Q α ↦
      Reduction.polynomialEvaluation β (targetDeterminant τ A)) = columnSpan c := by
    congr 2
    funext A B
    exact Reduction.eval_schofieldPolyRight τ A B
  let eS := (Reduction.polynomialSpanEvaluationEquiv
    (fun B : CoordRep ℂ Q β ↦ schofieldPolyLeft τ B)).trans (LinearEquiv.ofEq _ _ es)
  let eT := (Reduction.polynomialSpanEvaluationEquiv
    (fun A : CoordRep ℂ Q α ↦ targetDeterminant τ A)).trans (LinearEquiv.ofEq _ _ et)
  have := finiteDimensional_source_determinant_span τ
  have := finiteDimensional_target_determinant_span τ
  have : FiniteDimensional ℂ (rowSpan c) := Module.Finite.equiv eS
  have : FiniteDimensional ℂ (columnSpan c) := Module.Finite.equiv eT
  exact eS.finrank_eq.trans
    ((finrank_span_range_eq_finrank_span_range_flip c).trans eT.finrank_eq.symm)

/-- A one-dimensional complete source space bounds the target evaluation span as
well. This uses reciprocity of the kernel's spans, rather than a spanning assumption. -/
theorem finrank_target_span_le_one_of_circ_eq_one (τ : AIdx α β ≃ VIdx α β)
    (hc : circ ℂ α β = 1) :
    Module.finrank ℂ (Submodule.span ℂ
      (Set.range fun A : CoordRep ℂ Q α ↦ targetDeterminant τ A)) ≤ 1 := by
  have : FiniteDimensional ℂ (semiInvariants ℂ α (eulerWeightRight β)) :=
    Module.finite_of_finrank_pos (by change 0 < circ ℂ α β; rw [hc]; decide)
  have hle : Submodule.span ℂ (Set.range fun B : CoordRep ℂ Q β ↦ schofieldPolyLeft τ B) ≤
      semiInvariants ℂ α (eulerWeightRight β) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨B, rfl⟩
    exact schofieldPolyLeft_mem_semiInvariants τ B
  rw [← finrank_source_span_eq_target_span]
  exact (Submodule.finrank_mono hle).trans_eq hc

/-- Finite source multiplicativity as a polynomial identity in the target variables.
The sign is uniform in all source summands. -/
theorem targetDeterminant_prod_left_fin {n : ℕ} (a : Fin n → Q → ℕ) (b : Q → ℕ)
    (τ : AIdx (fun v ↦ ∑ i, a i v) b ≃ VIdx (fun v ↦ ∑ i, a i v) b)
    (τi : ∀ i, AIdx (a i) b ≃ VIdx (a i) b) :
    ∃ ε : ℤˣ, ∀ A : ∀ i, CoordRep ℂ Q (a i),
      targetDeterminant τ (coordinateDirectSum a A) =
        ε • ∏ i, targetDeterminant (τi i) (A i) := by
  obtain ⟨ε, hε⟩ := schofieldDet_prod_left_fin (k := ℂ) b a τ τi
  refine ⟨ε, fun A ↦ ?_⟩
  apply MvPolynomial.funext
  intro x
  let B : CoordRep ℂ Q b := (arrowCoords b b ℂ).symm x
  have hx : arrowCoords b b ℂ B = x := LinearEquiv.apply_symm_apply _ _
  rw [← hx]
  change MvPolynomial.eval _ (Reduction.schofieldPolyRight τ (coordinateDirectSum a A)) =
    MvPolynomial.eval _ (ε • ∏ i, Reduction.schofieldPolyRight (τi i) (A i))
  simpa only [Units.smul_def, map_zsmul, map_prod,
    Reduction.eval_schofieldPolyRight] using hε A B

/-- Each slot in a finite source refinement has target pairing rank at most that of
its sum. Fixing nonzero complementary sections gives the required injective map. -/
theorem finrank_target_slot_le_sum {n : ℕ} (a : Fin n → Q → ℕ) (b : Q → ℕ)
    (τ : AIdx (fun v ↦ ∑ i, a i v) b ≃ VIdx (fun v ↦ ∑ i, a i v) b)
    (τi : ∀ i, AIdx (a i) b ≃ VIdx (a i) b)
    (A : ∀ i, CoordRep ℂ Q (a i))
    (hA : ∀ i, targetDeterminant (τi i) (A i) ≠ 0) (t : Fin n) :
    Module.finrank ℂ (Submodule.span ℂ
      (Set.range fun X : CoordRep ℂ Q (a t) ↦ targetDeterminant (τi t) X)) ≤
    Module.finrank ℂ (Submodule.span ℂ
      (Set.range fun X : CoordRep ℂ Q (fun v ↦ ∑ i, a i v) ↦ targetDeterminant τ X)) := by
  classical
  let V := Submodule.span ℂ
    (Set.range fun X : CoordRep ℂ Q (a t) ↦ targetDeterminant (τi t) X)
  let W := Submodule.span ℂ
    (Set.range fun X : CoordRep ℂ Q (fun v ↦ ∑ i, a i v) ↦ targetDeterminant τ X)
  let q := ∏ i ∈ Finset.univ.erase t, targetDeterminant (τi i) (A i)
  have hq : q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hA i)
  obtain ⟨ε, hε⟩ := targetDeterminant_prod_left_fin a b τ τi
  have hp (C : ∀ i, CoordRep ℂ Q (a i)) : (∏ i, targetDeterminant (τi i) (C i)) ∈ W := by
    have hm : targetDeterminant τ (coordinateDirectSum a C) ∈ W :=
      Submodule.subset_span (Set.mem_range_self _)
    rw [hε] at hm
    have hm' : ε⁻¹ • (ε • ∏ i, targetDeterminant (τi i) (C i)) ∈ W :=
      W.toAddSubgroup.zsmul_mem hm (↑ε⁻¹ : ℤ)
    simpa only [inv_smul_smul] using hm'
  have hmul : ∀ s ∈ V, s * q ∈ W := by
    intro s hs
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨X, rfl⟩ := hs
      let C := Function.update A t X
      have he : (∏ i, targetDeterminant (τi i) (C i)) = targetDeterminant (τi t) X * q := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
        simp only [C, Function.update_self]
        congr 1
        apply Finset.prod_congr rfl
        intro i hi
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      rw [← he]
      exact hp C
    | zero => simpa only [zero_mul] using W.zero_mem
    | add s r _ _ hs hr => simpa only [add_mul] using W.add_mem hs hr
    | smul c s _ hs => simpa only [smul_mul_assoc] using W.smul_mem c hs
  let f : V →ₗ[ℂ] W :=
    { toFun s := ⟨s.val * q, hmul _ s.property⟩
      map_add' s r := Subtype.ext (add_mul _ _ _)
      map_smul' c s := Subtype.ext (smul_mul_assoc _ _ _) }
  have hf : Function.Injective f := by
    intro s r h
    apply Subtype.ext
    exact mul_right_cancel₀ hq (congrArg Subtype.val h)
  have := finiteDimensional_target_determinant_span τ
  exact LinearMap.finrank_le_finrank_of_injective hf

/-- A balanced positive pair has a nonzero target determinant evaluation. -/
theorem exists_nonzero_targetDeterminant (τ : AIdx α β ≃ VIdx α β)
    (hp : IsPositivePair α β) :
    ∃ A : CoordRep ℂ Q α, targetDeterminant τ A ≠ 0 := by
  obtain ⟨A, B, hA, _⟩ := exists_pair_finrank_homSpace_extSpace_eq α β ℂ
  have hd := (schofieldDet_ne_zero_iff τ A B).mpr
    (Submodule.finrank_eq_zero.mp (hA.trans hp.2))
  refine ⟨A, fun hz ↦ hd ?_⟩
  exact (Reduction.eval_schofieldPolyRight τ A B).symm.trans
    ((congrArg (MvPolynomial.eval (arrowCoords β β ℂ B)) hz).trans (map_zero _))

/-- A positive pair supplies an actual balanced row-to-column indexing. -/
def positivePairIndexing (hp : IsPositivePair α β) : AIdx α β ≃ VIdx α β := by
  apply Fintype.equivOfCardEq
  have h := hp.1
  rw [← card_VIdx_sub_card_AIdx] at h
  exact_mod_cast (sub_eq_zero.mp h).symm

/-- The zero source is perpendicular to every target, including an empty target. -/
theorem isPositivePair_zero_source (β : Q → ℕ) : IsPositivePair (fun _ ↦ 0) β := by
  let τ := Equiv.equivOfIsEmpty (AIdx (fun _ ↦ 0) β) (VIdx (fun _ ↦ 0) β)
  have hd : schofieldDet τ (0 : CoordRep ℂ Q (fun _ ↦ 0))
      (0 : CoordRep ℂ Q β) ≠ 0 := by
    classical
    simp [schofieldDet]
  have hh := (schofieldDet_ne_zero_iff τ _ _).mp hd
  exact ⟨by simp [eulerForm], Nat.eq_zero_of_le_zero
    ((genericHom_le (0 : CoordRep ℂ Q (fun _ ↦ 0)) (0 : CoordRep ℂ Q β)).trans_eq
      (by simp [hh]))⟩

/-- A slot of a finite positive source refinement of a circle-one pair has evaluation
rank at most one. This is the numerical form of cross-factor cancellation. -/
theorem finrank_source_slot_le_one {n : ℕ} (a : Fin n → Q → ℕ) (b : Q → ℕ)
    (τi : ∀ i, AIdx (a i) b ≃ VIdx (a i) b)
    (hp : ∀ i, IsPositivePair (a i) b)
    (hc : circ ℂ (fun v ↦ ∑ i, a i v) b = 1) (t : Fin n) :
    Module.finrank ℂ (Submodule.span ℂ
      (Set.range fun B : CoordRep ℂ Q b ↦ schofieldPolyLeft (τi t) B)) ≤ 1 := by
  choose A hA using fun i ↦ exists_nonzero_targetDeterminant (τi i) (hp i)
  let τ := directSumSourceIndexing b a τi
  rw [finrank_source_span_eq_target_span]
  exact (finrank_target_slot_le_sum a b τ τi A hA t).trans
    (finrank_target_span_le_one_of_circ_eq_one τ hc)

/-- Nonzero polynomials in a finite-dimensional line are associated as polynomials. -/
theorem associated_of_mem_finrank_le_one {σ : Type*}
    (V : Submodule ℂ (MvPolynomial σ ℂ)) [FiniteDimensional ℂ V]
    (hdim : Module.finrank ℂ V ≤ 1) {f g : MvPolynomial σ ℂ}
    (hf : f ∈ V) (hg : g ∈ V) (hf0 : f ≠ 0) (hg0 : g ≠ 0) : Associated f g := by
  let x : V := ⟨f, hf⟩
  let y : V := ⟨g, hg⟩
  have hx : x ≠ 0 := fun h ↦ hf0 (congrArg Subtype.val h)
  have hp : 0 < Module.finrank ℂ V :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨x, hx⟩
  have hdim' : Module.finrank ℂ V = 1 :=
    Nat.le_antisymm hdim (Nat.succ_le_iff.mpr hp)
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hdim' hx y
  have he : c • f = g := congrArg Subtype.val hc
  have hc0 : c ≠ 0 := by
    intro h
    exact hg0 (by simpa only [h, zero_smul] using he.symm)
  rw [MvPolynomial.smul_eq_C_mul] at he
  exact he ▸ (associated_unit_mul_left _ _
    ((isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)).symm

end FiniteSpans

namespace TestDecomposition

variable {p : Pair} (D : TestDecomposition p)

/-- The actual target representation formed from the group summands. -/
def splitTarget {k : Type} [Field k]
    (B : ∀ g, CoordRep k p.quiver.Vertex (D.groupTarget g)) :
    CoordRep k p.quiver.Vertex p.target :=
  (funext D.target_sum) ▸ coordinateDirectSum D.groupTarget B

/-- The target sections generated by determinant evaluations of one test. -/
def testTargetSpace (t : Fin D.count) : Submodule ℂ (MvPolynomial (RepVar p.target) ℂ) :=
  Submodule.span ℂ (Set.range fun A : CoordRep ℂ p.quiver.Vertex (D.dimension t) ↦
    targetDeterminant (D.test t).indexing A)

/-- Fixed nonzero evaluations in the other slots of a group allow a test section to
be included in the group space by multiplication. -/
theorem exists_test_complement (t : Fin D.count) :
    ∃ q : MvPolynomial (RepVar p.target) ℂ, q ≠ 0 ∧
      ∀ s ∈ D.testTargetSpace t,
        s * q ∈ semiInvariants ℂ p.target (eulerWeightLeft (D.groupSource (D.group t))) := by
  classical
  obtain ⟨A, hA⟩ := D.exists_nonzero_target_evaluations
  let q := ∏ i ∈ Finset.univ.erase t,
    if D.group i = D.group t then targetDeterminant (D.test i).indexing (A i) else 1
  have hq : q ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    dsimp
    split_ifs
    · exact hA i
    · exact one_ne_zero
  refine ⟨q, hq, ?_⟩
  intro s hs
  induction hs using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨X, rfl⟩ := hs
    let C := Function.update A t X
    have he : (∏ i, if D.group i = D.group t then
        targetDeterminant (D.test i).indexing (C i) else 1) =
        targetDeterminant (D.test t).indexing X * q := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
      simp only [C, Function.update_self, ↓reduceIte]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [← he, ← D.spans_group]
    exact Submodule.subset_span (Set.mem_range_self C)
  | zero => simpa only [zero_mul] using (semiInvariants ℂ p.target
      (eulerWeightLeft (D.groupSource (D.group t)))).zero_mem
  | add s r _ _ hs hr =>
    simpa only [add_mul] using (semiInvariants ℂ p.target
      (eulerWeightLeft (D.groupSource (D.group t)))).add_mem hs hr
  | smul c s _ hs =>
    simpa only [smul_mul_assoc] using (semiInvariants ℂ p.target
      (eulerWeightLeft (D.groupSource (D.group t)))).smul_mem c hs

/-- Split evaluations separate every test slot. Multiplication by a fixed nonzero
complement reduces the assertion to split separation in its group, and cancellation
in the polynomial domain recovers the original section. -/
theorem test_split_evaluation_separates (t : Fin D.count)
    (s : MvPolynomial (RepVar p.target) ℂ) (hs : s ∈ D.testTargetSpace t)
    (hvan : ∀ B : ∀ g, CoordRep ℂ p.quiver.Vertex (D.groupTarget g),
      MvPolynomial.eval (arrowCoords p.target p.target ℂ (D.splitTarget B)) s = 0) :
    s = 0 := by
  obtain ⟨q, hq, hmem⟩ := D.exists_test_complement t
  have hz : s * q = 0 := D.group_split_evaluation_separates (D.group t) _ (hmem s hs)
    (fun B ↦ by
      change MvPolynomial.eval (arrowCoords p.target p.target ℂ (D.splitTarget B)) (s * q) = 0
      rw [map_mul, hvan B, zero_mul])
  exact (mul_eq_zero.mp hz).resolve_right hq

/-- Test/group perpendicularity follows from split separation. A nonzero target test
section remains nonzero somewhere on the split family; its differential is invertible
there, so every target block is separately Euler-balanced and perpendicular. -/
theorem test_group_positive (t : Fin D.count) (g : Fin D.groupCount) :
    IsPositivePair (D.dimension t) (D.groupTarget g) := by
  obtain ⟨A, hA⟩ := D.exists_nonzero_target_evaluations
  have hex : ∃ B : ∀ g, CoordRep ℂ p.quiver.Vertex (D.groupTarget g),
      MvPolynomial.eval (arrowCoords p.target p.target ℂ (D.splitTarget B))
        (targetDeterminant (D.test t).indexing (A t)) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hA t (D.test_split_evaluation_separates t _
      (Submodule.subset_span (Set.mem_range_self (A t))) hn)
  obtain ⟨B, hB⟩ := hex
  have hd : schofieldDet (D.test t).indexing (A t) (D.splitTarget B) ≠ 0 := by
    intro hz
    exact hB ((Reduction.eval_schofieldPolyRight (D.test t).indexing (A t) _).trans hz)
  let h := funext D.target_sum
  let τ : AIdx (D.dimension t) (fun v ↦ ∑ g, D.groupTarget g v) ≃
      VIdx (D.dimension t) (fun v ↦ ∑ g, D.groupTarget g v) := h.symm ▸ (D.test t).indexing
  have he : schofieldDet (D.test t).indexing (A t) (D.splitTarget B) =
      schofieldDet τ (A t) (coordinateDirectSum D.groupTarget B) :=
    schofieldDet_cast_target h (D.test t).indexing (A t) _
  rw [he] at hd
  exact positive_blocks_of_split_det_ne_zero (D.dimension t) D.groupTarget τ (A t) B hd g

/-- The cross evaluation rank descends from a group to every one of its refined
source slots. The other test dimensions in the group give the finite refinement; zero
dimensions in the remaining slots merely contribute determinant one. -/
theorem finrank_cross_source_span_le_one (t : Fin D.count) (h : Fin D.groupCount)
    (hne : D.group t ≠ h)
    (τ : AIdx (D.dimension t) (D.groupTarget h) ≃ VIdx (D.dimension t) (D.groupTarget h)) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range
      fun B : CoordRep ℂ p.quiver.Vertex (D.groupTarget h) ↦ schofieldPolyLeft τ B)) ≤ 1 := by
  classical
  let c : Fin D.count → p.quiver.Vertex → ℕ := fun i ↦
    if i = t then fun _ ↦ 0 else
      if D.group i = D.group t then D.dimension i else fun _ ↦ 0
  let a : Fin (D.count + 1) → p.quiver.Vertex → ℕ := Fin.cons (D.dimension t) c
  have hpc : ∀ i, IsPositivePair (c i) (D.groupTarget h) := by
    intro i
    dsimp only [c]
    split_ifs
    · exact isPositivePair_zero_source _
    · exact D.test_group_positive i h
    · exact isPositivePair_zero_source _
  let τi : ∀ i, AIdx (a i) (D.groupTarget h) ≃ VIdx (a i) (D.groupTarget h) :=
    Fin.cases τ (fun i ↦ positivePairIndexing (hpc i))
  have hp : ∀ i, IsPositivePair (a i) (D.groupTarget h) :=
    Fin.cases (D.test_group_positive t h) hpc
  have hsum : (fun v ↦ ∑ i, a i v) = D.groupSource (D.group t) := by
    funext v
    rw [Fin.sum_univ_succ]
    change D.dimension t v + ∑ i, c i v = _
    rw [← D.source_refines (D.group t) v]
    have he (i : Fin D.count) : (if D.group i = D.group t then D.dimension i v else 0) =
        (if i = t then D.dimension t v else 0) + c i v := by
      by_cases hi : i = t
      · subst i; simp [c]
      · simp [c, hi, ite_apply]
    simp_rw [he]
    rw [Finset.sum_add_distrib]
    simp
  have hc : circ ℂ (fun v ↦ ∑ i, a i v) (D.groupTarget h) = 1 := by
    rw [hsum]
    exact D.cross_circ_one _ _ hne
  exact finrank_source_slot_le_one a (D.groupTarget h) τi hp hc 0

/-- The source span is unchanged when target evaluations are restricted to actual
split targets. The proof uses the perfect pairing of the finite row and column spans. -/
theorem split_source_span (t : Fin D.count) :
    Submodule.span ℂ (Set.range
      fun B : ∀ g, CoordRep ℂ p.quiver.Vertex (D.groupTarget g) ↦
        schofieldPolyLeft (D.test t).indexing (D.splitTarget B)) =
    Submodule.span ℂ (Set.range fun B : CoordRep ℂ p.quiver.Vertex p.target ↦
      schofieldPolyLeft (D.test t).indexing B) := by
  let τ := (D.test t).indexing
  let c : CoordRep ℂ p.quiver.Vertex p.target →
      CoordRep ℂ p.quiver.Vertex (D.dimension t) → ℂ := fun B A ↦ schofieldDet τ A B
  have es : Submodule.span ℂ (Set.range fun B : CoordRep ℂ p.quiver.Vertex p.target ↦
      Reduction.polynomialEvaluation (D.dimension t) (schofieldPolyLeft τ B)) =
      rowSpan c := by
    congr 2
    funext B A
    exact eval_schofieldPolyLeft τ A B
  have et : Submodule.span ℂ (Set.range
      fun A : CoordRep ℂ p.quiver.Vertex (D.dimension t) ↦
        Reduction.polynomialEvaluation p.target (targetDeterminant τ A)) =
      columnSpan c := by
    congr 2
    funext A B
    exact Reduction.eval_schofieldPolyRight τ A B
  let eS := (Reduction.polynomialSpanEvaluationEquiv
    (fun B : CoordRep ℂ p.quiver.Vertex p.target ↦ schofieldPolyLeft τ B)).trans
      (LinearEquiv.ofEq _ _ es)
  let eT := (Reduction.polynomialSpanEvaluationEquiv
    (fun A : CoordRep ℂ p.quiver.Vertex (D.dimension t) ↦ targetDeterminant τ A)).trans
      (LinearEquiv.ofEq _ _ et)
  have := finiteDimensional_source_determinant_span τ
  have := finiteDimensional_target_determinant_span τ
  have : FiniteDimensional ℂ (rowSpan c) := Module.Finite.equiv eS
  have : FiniteDimensional ℂ (columnSpan c) := Module.Finite.equiv eT
  have hsep : ∀ s : columnSpan c,
      (∀ B : ∀ g, CoordRep ℂ p.quiver.Vertex (D.groupTarget g),
        s.val (D.splitTarget B) = 0) → s = 0 := by
    intro s hs
    let q := eT.symm s
    have he : Reduction.polynomialEvaluation p.target q.val = s.val :=
      congrArg Subtype.val (eT.apply_symm_apply s)
    have hq : q.val = 0 := D.test_split_evaluation_separates t _ q.property (fun B ↦ by
      change Reduction.polynomialEvaluation p.target q.val (D.splitTarget B) = 0
      rw [he]
      exact hs B)
    have hq' : q = 0 := Subtype.ext hq
    have hh := congrArg eT hq'
    simpa only [q, LinearEquiv.apply_symm_apply, map_zero] using hh
  have hh := rowSpan_eq_of_column_separation c D.splitTarget hsep
  apply Submodule.map_injective_of_injective
    (Reduction.polynomialEvaluation_injective (k := ℂ) (D.dimension t))
  simp only [Submodule.map_span, ← Set.range_comp']
  have eSplit : (fun B : ∀ g, CoordRep ℂ p.quiver.Vertex (D.groupTarget g) ↦
      Reduction.polynomialEvaluation (D.dimension t)
        (schofieldPolyLeft τ (D.splitTarget B))) = (fun B A ↦ c (D.splitTarget B) A) := by
    funext B A
    exact eval_schofieldPolyLeft τ A (D.splitTarget B)
  change Submodule.span ℂ (Set.range
      fun B : ∀ g, CoordRep ℂ p.quiver.Vertex (D.groupTarget g) ↦
        Reduction.polynomialEvaluation (D.dimension t)
          (schofieldPolyLeft τ (D.splitTarget B))) = _
  rw [eSplit, es]
  exact hh

/-- A polynomial divides every test evaluation precisely when it divides every split
evaluation. Restriction loses no source divisors, because it loses no source span. -/
theorem dvd_evaluations_iff_split (t : Fin D.count)
    (f : MvPolynomial (RepVar (D.dimension t)) ℂ) :
    (∀ B : CoordRep ℂ p.quiver.Vertex p.target,
      f ∣ schofieldPolyLeft (D.test t).indexing B) ↔
    (∀ B : ∀ g, CoordRep ℂ p.quiver.Vertex (D.groupTarget g),
      f ∣ schofieldPolyLeft (D.test t).indexing (D.splitTarget B)) := by
  constructor
  · intro h B
    exact h (D.splitTarget B)
  · intro h B
    have hm : schofieldPolyLeft (D.test t).indexing B ∈
        Submodule.span ℂ (Set.range
          fun B : ∀ g, CoordRep ℂ p.quiver.Vertex (D.groupTarget g) ↦
            schofieldPolyLeft (D.test t).indexing (D.splitTarget B)) := by
      rw [D.split_source_span]
      exact Submodule.subset_span (Set.mem_range_self B)
    generalize schofieldPolyLeft (D.test t).indexing B = s at hm ⊢
    induction hm using Submodule.span_induction with
    | mem s hs => obtain ⟨B, rfl⟩ := hs; exact h B
    | zero => exact dvd_zero f
    | add s r _ _ hs hr => exact dvd_add hs hr
    | smul c s _ hs =>
      rw [MvPolynomial.smul_eq_C_mul]
      exact dvd_mul_of_dvd_right hs _

/-- The stored genuine test gcd is also the genuine gcd of the split family.
This is the gcd assertion in the completion paragraph, with its restricted quantifiers
written explicitly rather than changing `IsDeterminantGcd`. -/
theorem isDeterminantGcd_split (t : Fin D.count) :
    (D.test t).gcd ≠ 0 ∧
      (∀ B : ∀ g, CoordRep ℂ p.quiver.Vertex (D.groupTarget g),
        (D.test t).gcd ∣ schofieldPolyLeft (D.test t).indexing (D.splitTarget B)) ∧
      ∀ f : MvPolynomial (RepVar (D.dimension t)) ℂ,
        (∀ B : ∀ g, CoordRep ℂ p.quiver.Vertex (D.groupTarget g),
          f ∣ schofieldPolyLeft (D.test t).indexing (D.splitTarget B)) →
        f ∣ (D.test t).gcd := by
  exact ⟨(D.test t).isGcd.1,
    (D.dvd_evaluations_iff_split t _).mp (D.test t).isGcd.2.1,
    fun f hf ↦ (D.test t).isGcd.2.2 f ((D.dvd_evaluations_iff_split t f).mpr hf)⟩

end TestDecomposition

section FiniteTargetPolynomials

variable {k Q : Type} [Field k] [Infinite k] [Quiver Q] [Fintype Q]
  [∀ i j : Q, Fintype (i ⟶ j)]

/-- Finite target direct sums multiply source polynomials with a uniform sign. -/
theorem schofieldPolyLeft_prod_right_fin (α : Q → ℕ) {n : ℕ} (β : Fin n → Q → ℕ)
    (τ : AIdx α (fun v ↦ ∑ g, β g v) ≃ VIdx α (fun v ↦ ∑ g, β g v))
    (τg : ∀ g, AIdx α (β g) ≃ VIdx α (β g)) :
    ∃ ε : ℤˣ, ∀ B : ∀ g, CoordRep k Q (β g),
      schofieldPolyLeft τ (coordinateDirectSum β B) =
        ε • ∏ g, schofieldPolyLeft (τg g) (B g) := by
  obtain ⟨ε, hε⟩ := schofieldDet_prod_right_fin (k := k) α β τ τg
  refine ⟨ε, fun B ↦ ?_⟩
  apply MvPolynomial.funext
  intro x
  let A : CoordRep k Q α := (arrowCoords α α k).symm x
  have hx : arrowCoords α α k A = x := LinearEquiv.apply_symm_apply _ _
  rw [← hx]
  simpa only [Units.smul_def, map_zsmul, map_prod, eval_schofieldPolyLeft] using hε A B

omit [Infinite k] in
/-- Integer unit signs are polynomial units over every field. -/
theorem associated_zunit_smul {σ : Type*} (ε : ℤˣ) (f : MvPolynomial σ k) :
    Associated (ε • f) f := by
  simpa only [Units.smul_def, zsmul_eq_mul] using
    associated_unit_mul_left f ((ε : ℤ) : MvPolynomial σ k)
      (ε.isUnit.map (Int.castRingHom (MvPolynomial σ k)))

end FiniteTargetPolynomials

namespace TestDecomposition

variable {p : Pair} (D : TestDecomposition p)

/-- Split-target multiplication in the actual full-target indexing. -/
theorem schofieldPolyLeft_splitTarget {K : Type} [Field K] [Infinite K]
    (t : Fin D.count)
    (τh : ∀ h, AIdx (D.dimension t) (D.groupTarget h) ≃
      VIdx (D.dimension t) (D.groupTarget h)) :
    ∃ ε : ℤˣ, ∀ B : ∀ h, CoordRep K p.quiver.Vertex (D.groupTarget h),
      schofieldPolyLeft (D.test t).indexing (D.splitTarget B) =
        ε • ∏ h, schofieldPolyLeft (τh h) (B h) := by
  let h := funext D.target_sum
  let τ : AIdx (D.dimension t) (fun v ↦ ∑ h, D.groupTarget h v) ≃
      VIdx (D.dimension t) (fun v ↦ ∑ h, D.groupTarget h v) := h.symm ▸ (D.test t).indexing
  obtain ⟨ε, hε⟩ := schofieldPolyLeft_prod_right_fin (k := K) (D.dimension t) D.groupTarget τ τh
  refine ⟨ε, fun B ↦ ?_⟩
  have he : schofieldPolyLeft (D.test t).indexing (D.splitTarget B) =
      schofieldPolyLeft τ (coordinateDirectSum D.groupTarget B) := by
    apply MvPolynomial.funext
    intro x
    let A : CoordRep K p.quiver.Vertex (D.dimension t) :=
      (arrowCoords (D.dimension t) (D.dimension t) K).symm x
    have hx : arrowCoords (D.dimension t) (D.dimension t) K A = x :=
      LinearEquiv.apply_symm_apply _ _
    rw [← hx, eval_schofieldPolyLeft, eval_schofieldPolyLeft]
    exact schofieldDet_cast_target h (D.test t).indexing A _
  exact he.trans (hε B)

end TestDecomposition

section FieldTargets

variable {K σ τ : Type} [Field K] [Algebra ℂ K]

/-- Target specialization with coefficients in an arbitrary complex extension field. -/
def atFieldTarget (P : MvPolynomial (σ ⊕ τ) ℂ) (y : τ → K) : MvPolynomial σ K :=
  MvPolynomial.map (MvPolynomial.eval₂Hom (algebraMap ℂ K) y) (parameterPolynomial P)

/-- The coefficient and joint-variable descriptions of target specialization agree. -/
theorem atFieldTarget_eq_eval₂Hom (P : MvPolynomial (σ ⊕ τ) ℂ) (y : τ → K) :
    atFieldTarget P y = MvPolynomial.eval₂Hom (algebraMap ℂ (MvPolynomial σ K))
      (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C (y j))) P := by
  let e : MvPolynomial (σ ⊕ τ) ℂ →+* MvPolynomial σ (MvPolynomial τ ℂ) :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
      (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C (MvPolynomial.X j)))
  have he : (MvPolynomial.map (MvPolynomial.eval₂Hom (algebraMap ℂ K) y)).comp e =
      MvPolynomial.eval₂Hom (algebraMap ℂ (MvPolynomial σ K))
        (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C (y j))) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [e]
    · rintro (i | j) <;> simp [e]
  exact DFunLike.congr_fun he P

/-- Source-only factors specialize by coefficient extension. -/
theorem atFieldTarget_rename_inl (f : MvPolynomial σ ℂ) (y : τ → K) :
    atFieldTarget (MvPolynomial.rename Sum.inl f) y = MvPolynomial.map (algebraMap ℂ K) f := by
  rw [atFieldTarget_eq_eval₂Hom, MvPolynomial.eval₂Hom_rename,
    MvPolynomial.map_eq_eval₂Hom_C_comp]
  rfl

/-- Target-only factors specialize to scalar constants. -/
theorem atFieldTarget_rename_inr (f : MvPolynomial τ ℂ) (y : τ → K) :
    atFieldTarget (σ := σ) (MvPolynomial.rename Sum.inr f) y =
      MvPolynomial.C (MvPolynomial.eval₂Hom (algebraMap ℂ K) y f) := by
  rw [atFieldTarget_eq_eval₂Hom, MvPolynomial.eval₂Hom_rename]
  have he : MvPolynomial.eval₂Hom (algebraMap ℂ (MvPolynomial σ K))
      (fun j ↦ MvPolynomial.C (y j)) =
      MvPolynomial.C.comp (MvPolynomial.eval₂Hom (algebraMap ℂ K) y) := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp
  exact DFunLike.congr_fun he f

/-- Specializing a product is the product of its specializations. -/
theorem atFieldTarget_mul (P R : MvPolynomial (σ ⊕ τ) ℂ) (y : τ → K) :
    atFieldTarget (P * R) y = atFieldTarget P y * atFieldTarget R y := by
  simp only [atFieldTarget_eq_eval₂Hom, map_mul]

end FieldTargets

section FieldDeterminants

variable {Q K : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  [Field K] [Algebra ℂ K] {α β : Q → ℕ}

/-- Universal determinant specialization is the usual Schofield source polynomial. -/
theorem atFieldTarget_determinant (τ : AIdx α β ≃ VIdx α β) (B : CoordRep K Q β) :
    atFieldTarget (determinantPolynomial τ) (arrowCoords β β K B) = schofieldPolyLeft τ B := by
  rw [atFieldTarget_eq_eval₂Hom]
  unfold determinantPolynomial schofieldPolyLeft
  rw [MvPolynomial.eval₂Hom_map_hom]
  have hc : (algebraMap ℂ (MvPolynomial (RepVar α) K)).comp (Int.castRingHom ℂ) =
      Int.castRingHom (MvPolynomial (RepVar α) K) := by ext; simp
  rw [hc]

/-- Source gcd removal commutes with every target specialization. -/
theorem ReducedDeterminant.field_factorization (P : ReducedDeterminant α β)
    (B : CoordRep K Q β) :
    schofieldPolyLeft P.indexing B = MvPolynomial.map (algebraMap ℂ K) P.gcd *
      atFieldTarget P.polynomial (arrowCoords β β K B) := by
  rw [← atFieldTarget_determinant, P.factorization, atFieldTarget_mul,
    atFieldTarget_rename_inl]

end FieldDeterminants

section GcdExistence

variable {σ τ : Type}

private theorem atComplexTarget_rename_inl (f : MvPolynomial σ ℂ) (y : τ → ℂ) :
    atComplexTarget (MvPolynomial.rename Sum.inl f) y = f := by
  unfold atComplexTarget
  rw [MvPolynomial.eval₂Hom_rename]
  exact MvPolynomial.eval₂_eta f

/-- A common divisor of all complex target fibres divides the joint polynomial.
The multiplicities are retained: after removing one prime, cancellation reduces the
claim to the remaining factors. Nullstellensatz is used only for the first prime. -/
theorem rename_inl_dvd_of_dvd_all_complex_fibres (f : MvPolynomial σ ℂ)
    (P : MvPolynomial (σ ⊕ τ) ℂ)
    (h : ∀ y : τ → ℂ, f ∣ atComplexTarget P y) :
    MvPolynomial.rename Sum.inl f ∣ P := by
  classical
  induction f using WfDvdMonoid.induction_on_irreducible generalizing P with
  | zero =>
    have hp : P = 0 := by
      apply MvPolynomial.funext
      intro z
      have hz := congrArg (MvPolynomial.eval (fun i ↦ z (Sum.inl i)))
        (zero_dvd_iff.mp (h (fun j ↦ z (Sum.inr j))))
      rw [eval_atComplexTarget, map_zero] at hz
      simpa only [← Function.comp_def, Sum.elim_comp_inl_inr, map_zero] using hz
    simp [hp]
  | unit f hf => exact (hf.map (MvPolynomial.rename Sum.inl)).dvd
  | mul f r _ hr ih =>
    have hrP : MvPolynomial.rename Sum.inl r ∣ P := by
      apply MvPolynomial.dvd_of_forall_eval_eq_zero (MvPolynomial.irreducible_rename_inl hr)
      intro z hz
      have hzr : MvPolynomial.eval (fun i ↦ z (Sum.inl i)) r = 0 := by
        simpa only [MvPolynomial.eval_rename, Function.comp_def] using hz
      have hd : r ∣ atComplexTarget P (fun j ↦ z (Sum.inr j)) :=
        (dvd_mul_right r f).trans (h _)
      obtain ⟨q, hq⟩ := hd
      have he := eval_atComplexTarget P (fun j ↦ z (Sum.inr j)) (fun i ↦ z (Sum.inl i))
      rw [hq, map_mul, hzr, zero_mul] at he
      simpa only [← Function.comp_def, Sum.elim_comp_inl_inr] using he.symm
    obtain ⟨Q, hQ⟩ := hrP
    have hfQ : ∀ y : τ → ℂ, f ∣ atComplexTarget Q y := by
      intro y
      have hh := h y
      have he : atComplexTarget P y = r * atComplexTarget Q y := by
        rw [hQ]
        exact (map_mul _ _ _).trans
          (congrArg (fun s ↦ s * atComplexTarget Q y) (atComplexTarget_rename_inl r y))
      rw [he] at hh
      exact (mul_dvd_mul_iff_left hr.ne_zero).mp hh
    have hi := ih Q hfQ
    rw [map_mul, hQ]
    exact mul_dvd_mul_left _ hi

end GcdExistence

section ReducedDeterminantExistence

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {α β : Q → ℕ}

/-- Finite-dimensional determinant evaluation spans have a genuine source gcd. -/
theorem exists_determinant_gcd (τ : AIdx α β ≃ VIdx α β) (hp : IsPositivePair α β) :
    ∃ g, IsDeterminantGcd τ g := by
  classical
  let : NormalizedGCDMonoid (MvPolynomial (RepVar α) ℂ) := Classical.choice inferInstance
  let V := Submodule.span ℂ (Set.range fun B : CoordRep ℂ Q β ↦ schofieldPolyLeft τ B)
  have := finiteDimensional_source_determinant_span τ
  let b := Module.finBasis ℂ V
  let g := Finset.univ.gcd (fun i ↦ (b i).val)
  have hb : Submodule.span ℂ (Set.range fun i ↦ (b i).val) = V := by
    have he := congrArg (Submodule.map V.subtype) b.span_eq
    simpa only [Submodule.map_span, ← Set.range_comp', Function.comp_def,
      Submodule.map_top, Submodule.range_subtype, Submodule.subtype_apply] using he
  have hg : ∀ s ∈ V, g ∣ s := by
    intro s hs
    rw [← hb] at hs
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨i, rfl⟩ := hs
      exact Finset.gcd_dvd (Finset.mem_univ i)
    | zero => exact dvd_zero g
    | add s r _ _ hs hr => exact dvd_add hs hr
    | smul c s _ hs =>
      rw [MvPolynomial.smul_eq_C_mul]
      exact dvd_mul_of_dvd_right hs _
  have heval : ∀ B : CoordRep ℂ Q β, g ∣ schofieldPolyLeft τ B :=
    fun B ↦ hg _ (Submodule.subset_span (Set.mem_range_self B))
  have hmax : ∀ f : MvPolynomial (RepVar α) ℂ,
      (∀ B : CoordRep ℂ Q β, f ∣ schofieldPolyLeft τ B) → f ∣ g := by
    intro f hf
    have hV : ∀ s ∈ V, f ∣ s := by
      intro s hs
      induction hs using Submodule.span_induction with
      | mem s hs => obtain ⟨B, rfl⟩ := hs; exact hf B
      | zero => exact dvd_zero f
      | add s r _ _ hs hr => exact dvd_add hs hr
      | smul c s _ hs =>
        rw [MvPolynomial.smul_eq_C_mul]
        exact dvd_mul_of_dvd_right hs _
    exact Finset.dvd_gcd (fun i _ ↦ hV _ (b i).property)
  obtain ⟨A, B, hA, _⟩ := exists_pair_finrank_homSpace_extSpace_eq α β ℂ
  have hd := (schofieldDet_ne_zero_iff τ A B).mpr
    (Submodule.finrank_eq_zero.mp (hA.trans hp.2))
  have hB : schofieldPolyLeft τ B ≠ 0 := by
    intro hz
    exact hd ((eval_schofieldPolyLeft τ A B).symm.trans
      ((congrArg (MvPolynomial.eval (arrowCoords α α ℂ A)) hz).trans (map_zero _)))
  exact ⟨g, ne_zero_of_dvd_ne_zero hB (heval B), heval, hmax⟩

/-- Greatest common divisors of determinant evaluation families commute with a fixed
source multiplier. The finite basis reduces the infinite family to a finite gcd. -/
theorem dvd_mul_gcd_of_dvd_mul_evaluations (τ : AIdx α β ≃ VIdx α β)
    {g : MvPolynomial (RepVar α) ℂ} (hg : IsDeterminantGcd τ g)
    (q f : MvPolynomial (RepVar α) ℂ)
    (hf : ∀ B : CoordRep ℂ Q β, f ∣ q * schofieldPolyLeft τ B) : f ∣ q * g := by
  classical
  let : NormalizedGCDMonoid (MvPolynomial (RepVar α) ℂ) := Classical.choice inferInstance
  let V := Submodule.span ℂ (Set.range fun B : CoordRep ℂ Q β ↦ schofieldPolyLeft τ B)
  have := finiteDimensional_source_determinant_span τ
  let b := Module.finBasis ℂ V
  let gV := Finset.univ.gcd (fun i ↦ (b i).val)
  have hb : Submodule.span ℂ (Set.range fun i ↦ (b i).val) = V := by
    have he := congrArg (Submodule.map V.subtype) b.span_eq
    simpa only [Submodule.map_span, ← Set.range_comp', Function.comp_def,
      Submodule.map_top, Submodule.range_subtype, Submodule.subtype_apply] using he
  have hdiv : ∀ (d u : MvPolynomial (RepVar α) ℂ),
      (∀ B : CoordRep ℂ Q β, d ∣ u * schofieldPolyLeft τ B) →
      ∀ s ∈ V, d ∣ u * s := by
    intro d u hd s hs
    induction hs using Submodule.span_induction with
    | mem s hs => obtain ⟨B, rfl⟩ := hs; exact hd B
    | zero => simp
    | add s r _ _ hs hr => simpa only [mul_add] using dvd_add hs hr
    | smul c s _ hs =>
      rw [MvPolynomial.smul_eq_C_mul, mul_left_comm]
      exact dvd_mul_of_dvd_right hs _
  have hgV : ∀ s ∈ V, gV ∣ s := by
    intro s hs
    rw [← hb] at hs
    induction hs using Submodule.span_induction with
    | mem s hs => obtain ⟨i, rfl⟩ := hs; exact Finset.gcd_dvd (Finset.mem_univ i)
    | zero => exact dvd_zero gV
    | add s r _ _ hs hr => exact dvd_add hs hr
    | smul c s _ hs =>
      rw [MvPolynomial.smul_eq_C_mul]
      exact dvd_mul_of_dvd_right hs _
  have hgVg : gV ∣ g := hg.2.2 gV
    (fun B ↦ hgV _ (Submodule.subset_span (Set.mem_range_self B)))
  have hggV : g ∣ gV := Finset.dvd_gcd fun i _ ↦ by
    simpa only [one_mul] using hdiv g 1 (by simpa only [one_mul] using hg.2.1) _ (b i).property
  have hgf : Associated gV g := associated_of_dvd_dvd hgVg hggV
  have hfg : f ∣ Finset.univ.gcd (fun i ↦ q * (b i).val) :=
    Finset.dvd_gcd (fun i _ ↦ hdiv f q hf _ (b i).property)
  exact hfg.trans ((Finset.gcd_mul_left' (s := Finset.univ) (f := fun i ↦ (b i).val) q).trans
    (hgf.mul_left q)).dvd

private theorem atComplexTarget_determinant (τ : AIdx α β ≃ VIdx α β)
    (B : CoordRep ℂ Q β) :
    atComplexTarget (determinantPolynomial τ) (arrowCoords β β ℂ B) = schofieldPolyLeft τ B := by
  unfold atComplexTarget determinantPolynomial schofieldPolyLeft
  rw [MvPolynomial.eval₂Hom_map_hom]
  have hc : MvPolynomial.C.comp (Int.castRingHom ℂ) =
      Int.castRingHom (MvPolynomial (RepVar α) ℂ) := by ext; simp
  rw [hc]

/-- Every positive pair has a reduced determinant in the skeleton's literal sense:
a genuine greatest common divisor together with a joint polynomial quotient. -/
theorem exists_reducedDeterminant (hp : IsPositivePair α β) :
    Nonempty (ReducedDeterminant α β) := by
  let τ := positivePairIndexing hp
  obtain ⟨g, hg⟩ := exists_determinant_gcd τ hp
  have hdiv : MvPolynomial.rename Sum.inl g ∣ determinantPolynomial τ := by
    apply rename_inl_dvd_of_dvd_all_complex_fibres
    intro y
    let B : CoordRep ℂ Q β := (arrowCoords β β ℂ).symm y
    have he := atComplexTarget_determinant τ B
    have hy : arrowCoords β β ℂ B = y := LinearEquiv.apply_symm_apply _ _
    rw [hy] at he
    rw [he]
    exact hg.2.1 B
  obtain ⟨P, hP⟩ := hdiv
  exact ⟨⟨τ, g, hg, P, hP⟩⟩

end ReducedDeterminantExistence

section SeparatedDeterminants

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {α β : Q → ℕ}

/-- A rank-one Schofield kernel is a separated source/target product. The target
factor is normalized at a genuine complex representation, so it has value one there. -/
structure SeparatedDeterminant (τ : AIdx α β ≃ VIdx α β) where
  source : MvPolynomial (RepVar α) ℂ
  target : MvPolynomial (RepVar β) ℂ
  source_ne_zero : source ≠ 0
  target_ne_zero : target ≠ 0
  normalized : ∃ B : CoordRep ℂ Q β, MvPolynomial.eval (arrowCoords β β ℂ B) target = 1
  factorization : determinantPolynomial τ =
    MvPolynomial.rename Sum.inl source * MvPolynomial.rename Sum.inr target

/-- Rank at most one, together with a positive pair, supplies the literal separated
polynomial factorization. The zero fibres are included in the identity. -/
theorem exists_separatedDeterminant_of_finrank_source_span_le_one
    (τ : AIdx α β ≃ VIdx α β) (hp : IsPositivePair α β)
    (hdim : Module.finrank ℂ (Submodule.span ℂ
      (Set.range fun B : CoordRep ℂ Q β ↦ schofieldPolyLeft τ B)) ≤ 1) :
    Nonempty (SeparatedDeterminant τ) := by
  have := finiteDimensional_source_determinant_span τ
  let V := Submodule.span ℂ (Set.range fun B : CoordRep ℂ Q β ↦ schofieldPolyLeft τ B)
  obtain ⟨A, B₀, hA, _⟩ := exists_pair_finrank_homSpace_extSpace_eq α β ℂ
  have hd := (schofieldDet_ne_zero_iff τ A B₀).mpr
    (Submodule.finrank_eq_zero.mp (hA.trans hp.2))
  let q := schofieldPolyLeft τ B₀
  have hq : q ≠ 0 := by
    intro hz
    exact hd ((eval_schofieldPolyLeft τ A B₀).symm.trans
      ((congrArg (MvPolynomial.eval (arrowCoords α α ℂ A)) hz).trans (map_zero _)))
  have hqA : MvPolynomial.eval (arrowCoords α α ℂ A) q ≠ 0 := by
    simpa only [q, eval_schofieldPolyLeft] using hd
  let x : V := ⟨q, Submodule.subset_span (Set.mem_range_self B₀)⟩
  have hx : x ≠ 0 := fun h ↦ hq (congrArg Subtype.val h)
  have hpos : 0 < Module.finrank ℂ V := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨x, hx⟩
  have hdim' : Module.finrank ℂ V = 1 :=
    Nat.le_antisymm hdim (Nat.succ_le_iff.mpr hpos)
  let s := (MvPolynomial.eval (arrowCoords α α ℂ A) q)⁻¹ • targetDeterminant τ A
  have hs₀ : MvPolynomial.eval (arrowCoords β β ℂ B₀) s = 1 := by
    change MvPolynomial.eval _ (_ • targetDeterminant τ A) = 1
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
    have he := Reduction.eval_schofieldPolyRight τ A B₀
    change MvPolynomial.eval _ (targetDeterminant τ A) = _ at he
    rw [he, ← eval_schofieldPolyLeft τ A B₀]
    exact inv_mul_cancel₀ hqA
  have hfibre (B : CoordRep ℂ Q β) :
      schofieldPolyLeft τ B = q * MvPolynomial.C (MvPolynomial.eval (arrowCoords β β ℂ B) s) := by
    let y : V := ⟨_, Submodule.subset_span (Set.mem_range_self B)⟩
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hdim' hx y
    have he : c • q = schofieldPolyLeft τ B := congrArg Subtype.val hc
    have hsB : MvPolynomial.eval (arrowCoords β β ℂ B) s = c := by
      change MvPolynomial.eval _ (_ • targetDeterminant τ A) = c
      rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
      have heT := Reduction.eval_schofieldPolyRight τ A B
      change MvPolynomial.eval _ (targetDeterminant τ A) = _ at heT
      rw [heT, ← eval_schofieldPolyLeft τ A B, ← he,
        MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
      calc
        _ = c * ((MvPolynomial.eval (arrowCoords α α ℂ A) q)⁻¹ *
            MvPolynomial.eval (arrowCoords α α ℂ A) q) := by ring
        _ = c := by rw [inv_mul_cancel₀ hqA, mul_one]
    rw [hsB]
    simpa only [MvPolynomial.smul_eq_C_mul, mul_comm] using he.symm
  refine ⟨⟨q, s, hq, ?_, ⟨B₀, hs₀⟩, ?_⟩⟩
  · intro hs
    have he := hs₀
    rw [hs, map_zero] at he
    exact zero_ne_one he
  · apply MvPolynomial.funext
    intro z
    let xa : RepVar α → ℂ := fun i ↦ z (Sum.inl i)
    let yb : RepVar β → ℂ := fun j ↦ z (Sum.inr j)
    let B : CoordRep ℂ Q β := (arrowCoords β β ℂ).symm yb
    have hB : arrowCoords β β ℂ B = yb := LinearEquiv.apply_symm_apply _ _
    have he := atComplexTarget_determinant τ B
    rw [hB] at he
    have hj := eval_atComplexTarget (determinantPolynomial τ) yb xa
    rw [he, hfibre B, map_mul, MvPolynomial.eval_C, hB] at hj
    have hz : Sum.elim xa yb = z := by
      funext i
      cases i <;> rfl
    rw [hz] at hj
    simpa only [map_mul, MvPolynomial.eval_rename, Function.comp_def, xa, yb] using hj.symm

/-- A separated universal determinant retains its factorization over every complex
extension field. -/
theorem SeparatedDeterminant.field_factorization {K : Type} [Field K] [Algebra ℂ K]
    {τ : AIdx α β ≃ VIdx α β} (S : SeparatedDeterminant τ) (B : CoordRep K Q β) :
    schofieldPolyLeft τ B = MvPolynomial.map (algebraMap ℂ K) S.source *
      MvPolynomial.C (MvPolynomial.eval₂Hom (algebraMap ℂ K) (arrowCoords β β K B) S.target) := by
  rw [← atFieldTarget_determinant, S.factorization, atFieldTarget_mul,
    atFieldTarget_rename_inl, atFieldTarget_rename_inr]

end SeparatedDeterminants

namespace TestDecomposition

variable {p : Pair} (D : TestDecomposition p)

/-- Diagonal gcd cancellation before choosing general fixed blocks. The scalar is
separated into one polynomial for each target block. This structure is constructed
below; it is not an additional field of `TestDecomposition`. Nonconstancy is derived.
-/
structure DiagonalReduction (t : Fin D.count) where
  diagonal : ReducedDeterminant (D.dimension t) (D.groupTarget (D.group t))
  scalar : ∀ h, MvPolynomial (RepVar (D.groupTarget h)) ℂ
  scalar_ne_zero : ∀ h, scalar h ≠ 0
  factorization : ∀ (K : Type) [Field K] [Algebra ℂ K]
      (B : ∀ h, CoordRep K p.quiver.Vertex (D.groupTarget h)),
    Associated
      (MvPolynomial.map (MvPolynomial.eval₂Hom (algebraMap ℂ K)
        (arrowCoords p.target p.target K (D.splitTarget B)))
        (parameterPolynomial (D.test t).polynomial))
      (MvPolynomial.C (∏ h, MvPolynomial.eval₂Hom (algebraMap ℂ K)
        (arrowCoords (D.groupTarget h) (D.groupTarget h) K (B h)) (scalar h)) *
      MvPolynomial.map (MvPolynomial.eval₂Hom (algebraMap ℂ K)
        (arrowCoords (D.groupTarget (D.group t)) (D.groupTarget (D.group t)) K (B (D.group t))))
        (parameterPolynomial diagonal.polynomial))

end TestDecomposition

section ConstantFibres

variable {σ τ : Type}

private theorem eq_C_of_associated_C {f : MvPolynomial σ ℂ} {c : ℂ}
    (h : Associated f (MvPolynomial.C c)) : ∃ a : ℂ, f = MvPolynomial.C a := by
  obtain ⟨u, hu⟩ := h.symm
  obtain ⟨a, _, ha⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  exact ⟨c * a, by rw [← hu, ha, map_mul]⟩

private theorem parameterPolynomial_eq_C_of_generic_degree_zero
    (P : MvPolynomial (σ ⊕ τ) ℂ) (h : (atGenericTarget P).totalDegree = 0) :
    parameterPolynomial P = MvPolynomial.C ((parameterPolynomial P).coeff 0) := by
  have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h
  rw [← map_parameterPolynomial P] at he
  apply MvPolynomial.map_injective _ (IsFractionRing.injective
    (MvPolynomial τ ℂ) (FractionRing (MvPolynomial τ ℂ)))
  simpa only [MvPolynomial.map_C, MvPolynomial.coeff_map] using he

private theorem parameterPolynomial_eq_C_of_all_fibres_constant
    (P : MvPolynomial (σ ⊕ τ) ℂ)
    (h : ∀ y : τ → ℂ, ∃ c : ℂ, atFieldTarget P y = MvPolynomial.C c) :
    parameterPolynomial P = MvPolynomial.C ((parameterPolynomial P).coeff 0) := by
  classical
  apply MvPolynomial.ext
  intro d
  by_cases hd : d = 0
  · subst d; simp
  · simp only [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hd)]
    apply MvPolynomial.funext
    intro y
    obtain ⟨c, hc⟩ := h y
    have he := congrArg (fun f : MvPolynomial σ ℂ ↦ f.coeff d) hc
    have he' : MvPolynomial.eval y ((parameterPolynomial P).coeff d) = 0 := by
      simpa only [atFieldTarget, MvPolynomial.coeff_map, MvPolynomial.coeff_C,
        ite_eq_right (Ne.symm hd), Algebra.algebraMap_self, MvPolynomial.eval] using he
    simpa only [map_zero] using he'

end ConstantFibres

namespace TestDecomposition

variable {p : Pair} {D : TestDecomposition p}

/-- Diagonal nonconstancy is a consequence of the diagonal identification and split
spanning. If the diagonal were constant in the source, split source evaluations would
all lie on the removed gcd line. The unchanged source span would force the original
reduced determinant to be constant as well, contradicting generic irreducibility. -/
theorem DiagonalReduction.nonconstant {t : Fin D.count} (S : D.DiagonalReduction t) :
    0 < (atGenericTarget S.diagonal.polynomial).totalDegree := by
  classical
  by_contra hn
  have hdeg : (atGenericTarget S.diagonal.polynomial).totalDegree = 0 := by lia
  have hparam := parameterPolynomial_eq_C_of_generic_degree_zero S.diagonal.polynomial hdeg
  have hs : ∀ B : ∀ h, CoordRep ℂ p.quiver.Vertex (D.groupTarget h),
      ∃ c : ℂ, atFieldTarget (D.test t).polynomial
        (arrowCoords p.target p.target ℂ (D.splitTarget B)) = MvPolynomial.C c := by
    intro B
    have he := S.factorization ℂ B
    rw [hparam, MvPolynomial.map_C, ← map_mul] at he
    exact eq_C_of_associated_C he
  have hsplit : ∀ B : ∀ h, CoordRep ℂ p.quiver.Vertex (D.groupTarget h),
      schofieldPolyLeft (D.test t).indexing (D.splitTarget B) ∈
        Submodule.span ℂ {(D.test t).gcd} := by
    intro B
    obtain ⟨c, hc⟩ := hs B
    have he := (D.test t).field_factorization (D.splitTarget B)
    rw [hc, Algebra.algebraMap_self, MvPolynomial.map_id] at he
    apply Submodule.mem_span_singleton.mpr
    exact ⟨c, by simpa only [MvPolynomial.smul_eq_C_mul, mul_comm] using he.symm⟩
  have hle : Submodule.span ℂ (Set.range
      fun B : CoordRep ℂ p.quiver.Vertex p.target ↦ schofieldPolyLeft (D.test t).indexing B) ≤
      Submodule.span ℂ {(D.test t).gcd} := by
    rw [← D.split_source_span t]
    exact Submodule.span_le.mpr (by rintro _ ⟨B, rfl⟩; exact hsplit B)
  have hfull : ∀ y : RepVar p.target → ℂ,
      ∃ c : ℂ, atFieldTarget (D.test t).polynomial y = MvPolynomial.C c := by
    intro y
    let B : CoordRep ℂ p.quiver.Vertex p.target := (arrowCoords p.target p.target ℂ).symm y
    have hB : arrowCoords p.target p.target ℂ B = y := LinearEquiv.apply_symm_apply _ _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (hle (Submodule.subset_span (Set.mem_range_self B)))
    refine ⟨c, ?_⟩
    apply mul_left_cancel₀ (D.test t).isGcd.1
    have he := (D.test t).field_factorization B
    rw [Algebra.algebraMap_self, MvPolynomial.map_id, hB] at he
    calc
      _ = schofieldPolyLeft (D.test t).indexing B := he.symm
      _ = c • (D.test t).gcd := hc.symm
      _ = _ := by rw [MvPolynomial.smul_eq_C_mul, mul_comm]
  have hparam' := parameterPolynomial_eq_C_of_all_fibres_constant (D.test t).polynomial hfull
  have hg : atGenericTarget (D.test t).polynomial =
      MvPolynomial.C (algebraMap (MvPolynomial (RepVar p.target) ℂ) (TargetFunctionField p.target)
        ((parameterPolynomial (D.test t).polynomial).coeff 0)) := by
    apply (map_parameterPolynomial _).symm.trans
    simpa only [MvPolynomial.map_C] using congrArg
      (MvPolynomial.map (algebraMap (MvPolynomial (RepVar p.target) ℂ)
        (TargetFunctionField p.target))) hparam'
  have hi := D.generic_irreducible t
  have hc0 : algebraMap (MvPolynomial (RepVar p.target) ℂ) (TargetFunctionField p.target)
      ((parameterPolynomial (D.test t).polynomial).coeff 0) ≠ 0 := by
    intro hz
    exact hi.ne_zero (by rw [hg, hz, map_zero])
  apply hi.not_isUnit
  rw [hg]
  exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C

end TestDecomposition

namespace TestDecomposition

variable {p : Pair} (D : TestDecomposition p)

/-- Diagonal source gcd cancellation for an actual test refinement. Cross source
factors have rank one; normalization makes their target factors one on fixed blocks.
The gcd of the split family is therefore the cross product times the diagonal gcd.
Cancellation remains valid over every complex extension field. -/
theorem exists_diagonalReduction (t : Fin D.count) : Nonempty (D.DiagonalReduction t) := by
  classical
  let g := D.group t
  obtain ⟨P⟩ := exists_reducedDeterminant (D.test_group_positive t g)
  let τh := Function.update (fun h ↦ positivePairIndexing (D.test_group_positive t h)) g P.indexing
  have hsep (h : {h : Fin D.groupCount // h ≠ g}) : Nonempty (SeparatedDeterminant (τh h.val)) :=
    exists_separatedDeterminant_of_finrank_source_span_le_one (τh h.val)
      (D.test_group_positive t h.val)
      (D.finrank_cross_source_span_le_one t h.val (Ne.symm h.property) (τh h.val))
  let X (h : {h : Fin D.groupCount // h ≠ g}) := Classical.choice (hsep h)
  let qh (h : Fin D.groupCount) := if hh : h = g then 1 else (X ⟨h, hh⟩).source
  let sh (h : Fin D.groupCount) : MvPolynomial (RepVar (D.groupTarget h)) ℂ :=
    if hh : h = g then 1 else (X ⟨h, hh⟩).target
  let B₀ (h : Fin D.groupCount) : CoordRep ℂ p.quiver.Vertex (D.groupTarget h) :=
    if hh : h = g then 0 else Classical.choose (X ⟨h, hh⟩).normalized
  let q := ∏ h, qh h
  have hsh : ∀ h, sh h ≠ 0 := by
    intro h
    dsimp only [sh]
    split_ifs with hh
    · exact one_ne_zero
    · exact (X ⟨h, hh⟩).target_ne_zero
  have hn₀ (h : Fin D.groupCount) :
      MvPolynomial.eval (arrowCoords (D.groupTarget h) (D.groupTarget h) ℂ (B₀ h)) (sh h) = 1 := by
    by_cases hh : h = g
    · simp [sh, hh]
    · simpa only [B₀, sh, dite_eq_right hh] using Classical.choose_spec (X ⟨h, hh⟩).normalized
  have hcross (K : Type) [Field K] [Algebra ℂ K] (h : Fin D.groupCount) (hh : h ≠ g)
      (B : CoordRep K p.quiver.Vertex (D.groupTarget h)) :
      schofieldPolyLeft (τh h) B = MvPolynomial.map (algebraMap ℂ K) (qh h) *
        MvPolynomial.C (MvPolynomial.eval₂Hom (algebraMap ℂ K)
          (arrowCoords (D.groupTarget h) (D.groupTarget h) K B) (sh h)) := by
    simpa only [qh, sh, dite_eq_right hh] using (X ⟨h, hh⟩).field_factorization B
  have hprod (K : Type) [Field K] [Algebra ℂ K]
      (B : ∀ h, CoordRep K p.quiver.Vertex (D.groupTarget h)) :
      Associated (schofieldPolyLeft (D.test t).indexing (D.splitTarget B))
        (MvPolynomial.map (algebraMap ℂ K) q *
          (MvPolynomial.C (∏ h, MvPolynomial.eval₂Hom (algebraMap ℂ K)
            (arrowCoords (D.groupTarget h) (D.groupTarget h) K (B h)) (sh h)) *
          schofieldPolyLeft P.indexing (B g))) := by
    let : Infinite K := Infinite.of_injective (algebraMap ℂ K) (algebraMap ℂ K).injective
    obtain ⟨ε, hε⟩ := D.schofieldPolyLeft_splitTarget (K := K) t τh
    have hall (h : Fin D.groupCount) :
        schofieldPolyLeft (τh h) (B h) =
          MvPolynomial.map (algebraMap ℂ K) (qh h) *
            (MvPolynomial.C (MvPolynomial.eval₂Hom (algebraMap ℂ K)
              (arrowCoords (D.groupTarget h) (D.groupTarget h) K (B h)) (sh h)) *
            if h = g then schofieldPolyLeft P.indexing (B g) else 1) := by
      by_cases hh : h = g
      · subst h
        simp [τh, qh, sh]
      · simpa only [ite_eq_right hh, mul_one] using hcross K h hh (B h)
    have he : (∏ h, schofieldPolyLeft (τh h) (B h)) =
        MvPolynomial.map (algebraMap ℂ K) q *
          (MvPolynomial.C (∏ h, MvPolynomial.eval₂Hom (algebraMap ℂ K)
            (arrowCoords (D.groupTarget h) (D.groupTarget h) K (B h)) (sh h)) *
          schofieldPolyLeft P.indexing (B g)) := by
      have hres : (∏ h : Fin D.groupCount,
          if h = g then schofieldPolyLeft P.indexing (B g) else 1) =
          schofieldPolyLeft P.indexing (B g) := by simp
      rw [Finset.prod_congr rfl (fun h _ ↦ hall h)]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hres, ← map_prod, ← map_prod]
    rw [hε B, he]
    exact associated_zunit_smul ε _
  have hprodℂ (B : ∀ h, CoordRep ℂ p.quiver.Vertex (D.groupTarget h)) :
      Associated (schofieldPolyLeft (D.test t).indexing (D.splitTarget B))
        (q * (MvPolynomial.C (∏ h, MvPolynomial.eval
          (arrowCoords (D.groupTarget h) (D.groupTarget h) ℂ (B h)) (sh h)) *
          schofieldPolyLeft P.indexing (B g))) := by
    simpa only [Algebra.algebraMap_self, MvPolynomial.map_id, MvPolynomial.eval] using
      hprod ℂ B
  have hQg : q * P.gcd ∣ (D.test t).gcd := by
    apply (D.isDeterminantGcd_split t).2.2
    intro B
    exact (mul_dvd_mul_left q (dvd_mul_of_dvd_right (P.isGcd.2.1 (B g)) _)).trans
      (hprodℂ B).symm.dvd
  have hgQ : (D.test t).gcd ∣ q * P.gcd := by
    apply dvd_mul_gcd_of_dvd_mul_evaluations P.indexing P.isGcd q
    intro B
    let W := Function.update B₀ g B
    have hn (h : Fin D.groupCount) :
        MvPolynomial.eval (arrowCoords (D.groupTarget h) (D.groupTarget h) ℂ (W h)) (sh h) = 1 := by
      by_cases hh : h = g
      · subst h; simp [sh]
      · simpa only [W, Function.update_of_ne hh] using hn₀ h
    have he := hprodℂ W
    simp only [hn, Finset.prod_const_one, MvPolynomial.C_1, one_mul,
      W, Function.update_self] at he
    exact ((D.isDeterminantGcd_split t).2.1 W).trans he.dvd
  have hG : Associated (D.test t).gcd (q * P.gcd) := associated_of_dvd_dvd hgQ hQg
  refine ⟨{
    diagonal := P
    scalar := sh
    scalar_ne_zero := hsh
    factorization := ?_ }⟩
  intro K _ _ B
  have he := hprod K B
  rw [(D.test t).field_factorization, P.field_factorization] at he
  have he' : MvPolynomial.map (algebraMap ℂ K) q *
      (MvPolynomial.C (∏ h, MvPolynomial.eval₂Hom (algebraMap ℂ K)
        (arrowCoords (D.groupTarget h) (D.groupTarget h) K (B h)) (sh h)) *
        (MvPolynomial.map (algebraMap ℂ K) P.gcd * atFieldTarget P.polynomial
          (arrowCoords (D.groupTarget g) (D.groupTarget g) K (B g)))) =
      MvPolynomial.map (algebraMap ℂ K) (q * P.gcd) *
        (MvPolynomial.C (∏ h, MvPolynomial.eval₂Hom (algebraMap ℂ K)
          (arrowCoords (D.groupTarget h) (D.groupTarget h) K (B h)) (sh h)) *
          atFieldTarget P.polynomial
            (arrowCoords (D.groupTarget g) (D.groupTarget g) K (B g))) := by
    rw [map_mul]
    ring
  rw [he'] at he
  exact he.of_mul_left (hG.map (MvPolynomial.map (algebraMap ℂ K)))
    ((map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap ℂ K).injective)).mpr
      (D.test t).isGcd.1)

end TestDecomposition

section ScalarSpecialization

variable {K σ τ : Type} [Field K] [Algebra ℂ K]

private theorem eval₂Hom_lift (f : MvPolynomial τ ℂ) (x : τ → ℂ) :
    MvPolynomial.eval₂Hom (algebraMap ℂ K) (fun j ↦ algebraMap ℂ K (x j)) f =
      algebraMap ℂ K (MvPolynomial.eval x f) := by
  have he : MvPolynomial.eval₂Hom (algebraMap ℂ K) (fun j ↦ algebraMap ℂ K (x j)) =
      (algebraMap ℂ K).comp (MvPolynomial.eval x) := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp
  exact DFunLike.congr_fun he f

private theorem map_parameterPolynomial_lift (f : MvPolynomial (σ ⊕ τ) ℂ) (x : τ → ℂ) :
    MvPolynomial.map (MvPolynomial.eval₂Hom (algebraMap ℂ K)
        (fun j ↦ algebraMap ℂ K (x j))) (parameterPolynomial f) =
      MvPolynomial.map (algebraMap ℂ K) (atComplexTarget f x) := by
  let e : MvPolynomial (σ ⊕ τ) ℂ →+* MvPolynomial σ (MvPolynomial τ ℂ) :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
      (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C (MvPolynomial.X j)))
  have he : (MvPolynomial.map (MvPolynomial.eval₂Hom (algebraMap ℂ K)
        (fun j ↦ algebraMap ℂ K (x j)))).comp e =
      (MvPolynomial.map (algebraMap ℂ K)).comp
        (MvPolynomial.eval₂Hom MvPolynomial.C
          (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C (x j)))) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [e]
    · rintro (i | j) <;> simp [e]
  exact DFunLike.congr_fun he f

end ScalarSpecialization

namespace TestRelation

variable {p : Pair} (T : TestRelation p)

/-- Given the separated polynomial diagonal identities, constructing the generic row
block, the complex column block and the nonempty principal open is algebraic. No
simple-root or squarefreeness information is assumed here. -/
theorem exists_splitDiagonalFamily_of_diagonalReduction
    (R : T.decomposition.DiagonalReduction T.row)
    (C : T.decomposition.DiagonalReduction T.column) : Nonempty T.SplitDiagonalFamily := by
  classical
  let D := T.decomposition
  let r := D.group T.row
  let c := D.group T.column
  let K := TargetFunctionField (D.groupTarget r)
  have hrc : r ≠ c := T.different_groups
  have hfix (h : Fin D.groupCount) : ∃ x : RepVar (D.groupTarget h) → ℂ,
      MvPolynomial.eval x (R.scalar h) ≠ 0 ∧ MvPolynomial.eval x (C.scalar h) ≠ 0 := by
    have hh : MvPolynomial.Generically ℂ (fun x ↦
        MvPolynomial.eval x (R.scalar h) ≠ 0 ∧ MvPolynomial.eval x (C.scalar h) ≠ 0) :=
      ⟨R.scalar h * C.scalar h, mul_ne_zero (R.scalar_ne_zero h) (C.scalar_ne_zero h),
        fun x hx ↦ by simpa only [map_mul, mul_ne_zero_iff] using hx⟩
    exact hh.exists_point
  choose x hx using hfix
  let fixed (h : Fin D.groupCount) : CoordRep K p.quiver.Vertex (D.groupTarget h) :=
    (arrowCoords (D.groupTarget h) (D.groupTarget h) K).symm
      (fun j ↦ algebraMap ℂ K (x h j))
  let column (y : RepVar (D.groupTarget c) → ℂ) :
      CoordRep K p.quiver.Vertex (D.groupTarget c) :=
    (arrowCoords (D.groupTarget c) (D.groupTarget c) K).symm
      (fun j ↦ algebraMap ℂ K (y j))
  let block (y : RepVar (D.groupTarget c) → ℂ) :=
    Function.update (Function.update fixed r (ReducedDeterminant.genericTarget
      (β := D.groupTarget r))) c (column y)
  let q := R.scalar c * C.scalar c
  have hq : q ≠ 0 := mul_ne_zero (R.scalar_ne_zero c) (C.scalar_ne_zero c)
  have hgen : MvPolynomial.eval₂Hom (algebraMap ℂ K)
      (arrowCoords (D.groupTarget r) (D.groupTarget r) K
        (ReducedDeterminant.genericTarget (β := D.groupTarget r))) =
        algebraMap (MvPolynomial (RepVar (D.groupTarget r)) ℂ) K := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [MvPolynomial.eval₂Hom_C]
      exact IsScalarTower.algebraMap_apply ℂ (MvPolynomial (RepVar (D.groupTarget r)) ℂ) K a
    · intro j
      dsimp only [K]
      simp only [MvPolynomial.eval₂Hom_X', ReducedDeterminant.genericTarget,
        LinearEquiv.apply_symm_apply]
  have hr (y : RepVar (D.groupTarget c) → ℂ) :
      block y r = ReducedDeterminant.genericTarget (β := D.groupTarget r) := by
    simp only [block, Function.update_of_ne hrc, Function.update_self]
  have hc (y : RepVar (D.groupTarget c) → ℂ) : block y c = column y := by
    simp only [block, Function.update_self]
  have hn (y : RepVar (D.groupTarget c) → ℂ) (hy : MvPolynomial.eval y q ≠ 0)
      (h : Fin D.groupCount) :
      MvPolynomial.eval₂Hom (algebraMap ℂ K)
        (arrowCoords (D.groupTarget h) (D.groupTarget h) K (block y h)) (R.scalar h) ≠ 0 ∧
      MvPolynomial.eval₂Hom (algebraMap ℂ K)
        (arrowCoords (D.groupTarget h) (D.groupTarget h) K (block y h)) (C.scalar h) ≠ 0 := by
    by_cases hcol : h = c
    · subst h
      rw [hc]
      simp only [column, LinearEquiv.apply_symm_apply, eval₂Hom_lift]
      have hy' : MvPolynomial.eval y (R.scalar c) ≠ 0 ∧
          MvPolynomial.eval y (C.scalar c) ≠ 0 := by
        simpa only [q, map_mul, mul_ne_zero_iff] using hy
      exact ⟨(map_ne_zero_iff _ (algebraMap ℂ K).injective).mpr hy'.1,
        (map_ne_zero_iff _ (algebraMap ℂ K).injective).mpr hy'.2⟩
    by_cases hrow : h = r
    · subst h
      rw [hr, hgen]
      exact ⟨(map_ne_zero_iff _ (IsFractionRing.injective _ K)).mpr (R.scalar_ne_zero r),
        (map_ne_zero_iff _ (IsFractionRing.injective _ K)).mpr (C.scalar_ne_zero r)⟩
    · have he : block y h = fixed h := by
        simp only [block, Function.update_of_ne hcol, Function.update_of_ne hrow]
      rw [he]
      simp only [fixed, LinearEquiv.apply_symm_apply, eval₂Hom_lift]
      exact ⟨(map_ne_zero_iff _ (algebraMap ℂ K).injective).mpr (hx h).1,
        (map_ne_zero_iff _ (algebraMap ℂ K).injective).mpr (hx h).2⟩
  have hrow (y : RepVar (D.groupTarget c) → ℂ) :
      MvPolynomial.map (MvPolynomial.eval₂Hom (algebraMap ℂ K)
        (arrowCoords (D.groupTarget r) (D.groupTarget r) K (block y r)))
          (parameterPolynomial R.diagonal.polynomial) = atGenericTarget R.diagonal.polynomial := by
    rw [hr, hgen, map_parameterPolynomial]
  have hcolumn (y : RepVar (D.groupTarget c) → ℂ) :
      MvPolynomial.map (MvPolynomial.eval₂Hom (algebraMap ℂ K)
        (arrowCoords (D.groupTarget c) (D.groupTarget c) K (block y c)))
          (parameterPolynomial C.diagonal.polynomial) =
        MvPolynomial.map (algebraMap ℂ K) (atComplexTarget C.diagonal.polynomial y) := by
    rw [hc]
    simp only [column, LinearEquiv.apply_symm_apply]
    exact map_parameterPolynomial_lift _ _
  refine ⟨{
    rowDiagonal := R.diagonal
    columnDiagonal := C.diagonal
    column_nonconstant := C.nonconstant
    openPolynomial := q
    open_nonzero := hq
    point := fun y ↦ arrowCoords p.target p.target K (D.splitTarget (block y))
    row_nonzero := ?_
    row_diagonal := ?_
    column_diagonal := ?_ }⟩
  · intro y hy
    have he := R.factorization K (block y)
    rw [hrow] at he
    apply he.ne_zero_iff.mpr
    exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr
      (Finset.prod_ne_zero_iff.mpr fun h _ ↦ (hn y hy h).1))
      R.diagonal.generic_polynomial_ne_zero
  · intro y hy
    have he := R.factorization K (block y)
    rw [hrow] at he
    exact he.trans (associated_unit_mul_left _ _ ((isUnit_iff_ne_zero.mpr
      (Finset.prod_ne_zero_iff.mpr fun h _ ↦ (hn y hy h).1)).map MvPolynomial.C))
  · intro y hy
    have he := C.factorization K (block y)
    rw [hcolumn] at he
    exact he.trans (associated_unit_mul_left _ _ ((isUnit_iff_ne_zero.mpr
      (Finset.prod_ne_zero_iff.mpr fun h _ ↦ (hn y hy h).2)).map MvPolynomial.C))

end TestRelation

/-- The completion's split-family input is discharged by actual diagonal gcd cancellation
and the explicit generic-row point construction. -/
theorem splitDiagonalFamilyInput : SplitDiagonalFamilyInput := by
  intro p _ _ T
  obtain ⟨R⟩ := T.decomposition.exists_diagonalReduction T.row
  obtain ⟨C⟩ := T.decomposition.exists_diagonalReduction T.column
  exact T.exists_splitDiagonalFamily_of_diagonalReduction R C

/-- Conditional Stage-II finiteness with the split specialization proved. The remaining
hypotheses are the six existing core inputs; unrestricted P6 has not been narrowed. -/
theorem finite_lrStretch_of_core_inputs_without_split_input
    (hRec : ReciprocalReduction) (hTr : DegreeTransfer) (hRed : ReducedPairExists)
    (hIrr : IrreducibleBranch) (h₁ : CoreLemma1) (h₃ : CoreLemma3) {k : ℕ} (hk : 1 ≤ k) :
    {f : ℕ+ → ℕ | ∃ lam μ ν : YoungDiagram,
      (f = fun n : ℕ+ ↦ lrStretch lam μ ν n) ∧ f 1 = k}.Finite := by
  exact finite_lrStretch_of_core_inputs_and_splitDiagonalFamily hRec hTr hRed hIrr h₁ h₃
    splitDiagonalFamilyInput hk

end StretchedLRFiniteness.Skeleton
