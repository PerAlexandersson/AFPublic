/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.MarkedChart
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GeneralRank
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.PermutationCover
import AFPublic.Shared.LinearAlgebra.Matrix.RankMinors
public import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-! # The finite permutation cover of the marked-morphism locus -/

@[expose] public section

namespace Quiver.RepSpace

open Matrix AlgebraicGeometry

universe u v w

variable {k : Type u} [Field k]

/-- A nonzero marked minor of a rank-`g` matrix gives its graph factorization. -/
theorem matrix_eq_marked_factorization {e g c : ℕ}
    (H : Matrix (Fin g ⊕ Fin c) (Fin e ⊕ Fin g) k)
    (hrank : H.rank = g) (hdet : H.toBlocks₁₂.det ≠ 0) :
    H = Matrix.fromRows 1 (H.toBlocks₂₂ * H.toBlocks₁₂⁻¹) * H.toBlocks₁₂ *
      Matrix.fromCols (H.toBlocks₁₂⁻¹ * H.toBlocks₁₁) 1 := by
  let L := H.submatrix id Sum.inr
  have hLrank : L.rank = g := by
    apply le_antisymm
    · simpa only [Fintype.card_fin] using L.rank_le_card_width
    · have hM : (L.submatrix Sum.inl id).rank = g := by
        rw [show L.submatrix Sum.inl id = H.toBlocks₁₂ from rfl]
        simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
      exact hM.symm.le.trans (Matrix.rank_submatrix_le L Sum.inl id)
  have hle : LinearMap.range L.mulVecLin ≤ LinearMap.range H.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    refine ⟨Sum.elim 0 x, ?_⟩
    ext r
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, L]
  have heq : LinearMap.range L.mulVecLin = LinearMap.range H.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hle (hLrank.trans hrank.symm)
  have hfactor : H = L * (H.toBlocks₁₂⁻¹ * Matrix.fromCols H.toBlocks₁₁ H.toBlocks₁₂) := by
    refine Matrix.ext fun r s ↦ ?_
    have hc : H.col s ∈ LinearMap.range H.mulVecLin := by
      rw [Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨s, rfl⟩
    rw [← heq] at hc
    obtain ⟨y, hy⟩ := hc
    have htop : H.toBlocks₁₂ *ᵥ y = (Matrix.fromCols H.toBlocks₁₁ H.toBlocks₁₂).col s := by
      funext a
      have he : (Matrix.fromCols H.toBlocks₁₁ H.toBlocks₁₂).col s a = H (Sum.inl a) s := by
        cases s <;> rfl
      rw [he]
      simpa only [L, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Matrix.submatrix_apply, id_eq, Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.col_apply]
        using congrFun hy (Sum.inl a)
    have hy' : y = H.toBlocks₁₂⁻¹ *ᵥ
        (Matrix.fromCols H.toBlocks₁₁ H.toBlocks₁₂).col s := by
      rw [← htop, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
    have he := congrFun hy r
    rw [hy'] at he
    change H r s = (L *ᵥ (H.toBlocks₁₂⁻¹ *ᵥ
      (Matrix.fromCols H.toBlocks₁₁ H.toBlocks₁₂).col s)) r
    exact he.symm
  have hL : L = Matrix.fromRows H.toBlocks₁₂ H.toBlocks₂₂ := by
    ext (r | r) s <;> rfl
  have hright : Matrix.fromRows 1 (H.toBlocks₂₂ * H.toBlocks₁₂⁻¹) * H.toBlocks₁₂ = L := by
    rw [hL, Matrix.fromRows_mul, Matrix.one_mul,
      Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr hdet)]
  calc
    H = L * (H.toBlocks₁₂⁻¹ * Matrix.fromCols H.toBlocks₁₁ H.toBlocks₁₂) := hfactor
    _ = L * Matrix.fromCols (H.toBlocks₁₂⁻¹ * H.toBlocks₁₁) 1 := by
      rw [Matrix.mul_fromCols, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)]
    _ = _ := by rw [hright]

variable {Q : Type v} [Quiver.{w} Q] {e γ c : Q → ℕ}

/-- The factorization defining standard position has exactly the prescribed vertex ranks. -/
theorem IsStdMarked.vertexRank
    {A : CoordRep k Q (e + γ)} {B : CoordRep k Q (γ + c)}
    {f : homSpace A B} (hf : IsStdMarked f.val) : vertexRank f = γ := by
  obtain ⟨S, R, M, hM, hF⟩ := hf
  funext i
  let H := (LinearMap.toMatrix' (f.val i)).submatrix finSumFinEquiv finSumFinEquiv
  have hH : H.rank = Quiver.RepSpace.vertexRank f i := by
    dsimp only [H]
    rw [Matrix.rank_submatrix, Matrix.rank, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
    rfl
  have hcore : H.submatrix Sum.inl Sum.inr = M i := by
    rw [show H = _ from hF i, Matrix.fromRows_mul, Matrix.one_mul,
      Matrix.fromRows_mul_fromCols]
    simp only [Matrix.mul_one]
    ext r s
    rfl
  have hlo := Matrix.rank_submatrix_le H Sum.inl Sum.inr
  rw [hcore, Matrix.rank_of_det_ne_zero (hM i), Fintype.card_fin] at hlo
  have hup : H.rank ≤ γ i := by
    rw [show H = _ from hF i]
    calc
      _ ≤ (Matrix.fromRows 1 (R i) * M i).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (M i).rank := Matrix.rank_mul_le_right _ _
      _ = γ i := by simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero (hM i)
  exact hH.symm.trans (le_antisymm hup hlo)

/-- Standard position is equivalently the rank condition and invertibility of the marked minor. -/
theorem isStdMarked_iff_vertexRank_and_det
    {A : CoordRep k Q (e + γ)} {B : CoordRep k Q (γ + c)} (f : homSpace A B) :
    IsStdMarked f.val ↔ vertexRank f = γ ∧ ∀ i, (stdMarkedM f.val i).det ≠ 0 := by
  constructor
  · intro hf
    exact ⟨hf.vertexRank, hf.canonical.1⟩
  · rintro ⟨hr, hd⟩
    refine ⟨stdMarkedS f.val, stdMarkedR f.val, stdMarkedM f.val, hd, fun i ↦ ?_⟩
    apply matrix_eq_marked_factorization
    · rw [Matrix.rank_submatrix, Matrix.rank, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
      exact congrFun hr i
    · exact hd i

/-- Transport a morphism by independent source and target coordinate permutations. -/
noncomputable def permHom
    (π : ∀ i, Equiv.Perm (Fin ((e + γ) i)))
    (ρ : ∀ i, Equiv.Perm (Fin ((γ + c) i)))
    {A : CoordRep k Q (e + γ)} {B : CoordRep k Q (γ + c)} (f : homSpace A B) :
    homSpace (permRep (k := k) (γ := e + γ) π A) (permRep (k := k) (γ := γ + c) ρ B) := by
  let g : VertexMaps k Q (fun i ↦ Fin ((e + γ) i) → k)
      (fun i ↦ Fin ((γ + c) i) → k) :=
    fun i ↦ (LinearEquiv.funCongrLeft k k (ρ i)).toLinearMap.comp
      ((f.val i).comp (LinearEquiv.funCongrLeft k k (π i)).symm.toLinearMap)
  refine ⟨g, ?_⟩
  rw [mem_homSpace]
  intro i j a
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, g, LinearEquiv.coe_coe, permRep_apply,
    LinearEquiv.symm_apply_apply]
  exact congrArg (LinearEquiv.funCongrLeft k k (ρ j))
    (LinearMap.congr_fun ((mem_homSpace A B f.val).mp f.property i j a)
      ((LinearEquiv.funCongrLeft k k (π i)).symm x))

/-- The matrix of a transported morphism is permuted entrywise. -/
theorem toMatrix_permHom
    (π : ∀ i, Equiv.Perm (Fin ((e + γ) i)))
    (ρ : ∀ i, Equiv.Perm (Fin ((γ + c) i)))
    {A : CoordRep k Q (e + γ)} {B : CoordRep k Q (γ + c)} (f : homSpace A B) (i : Q) :
    LinearMap.toMatrix' ((permHom π ρ f).val i) =
      (LinearMap.toMatrix' (f.val i)).submatrix (ρ i) (π i) := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_toMatrix', Matrix.toLin'_submatrix, Matrix.toLin'_toMatrix']
  simp only [permHom]
  rfl

/-- A rank vector can be put in standard marked position using only coordinate permutations. -/
theorem exists_perm_isStdMarked
    {A : CoordRep k Q (e + γ)} {B : CoordRep k Q (γ + c)}
    (f : homSpace A B) (hf : vertexRank f = γ) :
    ∃ (π : ∀ i, Equiv.Perm (Fin ((e + γ) i)))
      (ρ : ∀ i, Equiv.Perm (Fin ((γ + c) i))),
      ∃ f' : homSpace (permRep (k := k) (γ := e + γ) π A)
        (permRep (k := k) (γ := γ + c) ρ B), IsStdMarked f'.val := by
  classical
  have hminor (i : Q) : ∃ (π : Equiv.Perm (Fin ((e + γ) i)))
      (ρ : Equiv.Perm (Fin ((γ + c) i))),
      (((LinearMap.toMatrix' (f.val i)).submatrix ρ π).submatrix
        finSumFinEquiv finSumFinEquiv).toBlocks₁₂.det ≠ 0 := by
    have hr : (LinearMap.toMatrix' (f.val i)).rank = γ i := by
      rw [Matrix.rank, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
      exact congrFun hf i
    obtain ⟨r, s, hdet⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hr.ge
    obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
      (fun a : Fin (γ i) ↦ (finSumFinEquiv (.inr a) : Fin ((e + γ) i))) s
      (finSumFinEquiv.injective.comp Sum.inr_injective) s.injective
    obtain ⟨ρ, hρ⟩ := Equiv.Perm.exists_extending_pair
      (fun a : Fin (γ i) ↦ (finSumFinEquiv (.inl a) : Fin ((γ + c) i))) r
      (finSumFinEquiv.injective.comp Sum.inl_injective) r.injective
    refine ⟨π, ρ, ?_⟩
    convert hdet using 1
    congr 1
    ext a b
    exact congrArg₂ (LinearMap.toMatrix' (f.val i)) (hρ a) (hπ b)
  choose π ρ hminor using hminor
  let f' := permHom π ρ f
  let H (i : Q) := (LinearMap.toMatrix' (f'.val i)).submatrix
    finSumFinEquiv finSumFinEquiv
  have hdet (i : Q) : (H i).toBlocks₁₂.det ≠ 0 := by
    simpa only [H, f', toMatrix_permHom] using hminor i
  have hrank (i : Q) : (H i).rank = γ i := by
    simp only [H, f', toMatrix_permHom, Matrix.rank_submatrix]
    rw [Matrix.rank, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
    exact congrFun hf i
  refine ⟨π, ρ, f', fun i ↦ (H i).toBlocks₁₂⁻¹ * (H i).toBlocks₁₁,
    fun i ↦ (H i).toBlocks₂₂ * (H i).toBlocks₁₂⁻¹,
    fun i ↦ (H i).toBlocks₁₂, hdet, fun i ↦ ?_⟩
  exact matrix_eq_marked_factorization (H i) (hrank i) (hdet i)

/-- Independent coordinate permutations on the two representation spaces. -/
def permPairVar
    (π : ∀ i, Equiv.Perm (Fin ((e + γ) i)))
    (ρ : ∀ i, Equiv.Perm (Fin ((γ + c) i))) :
    RepVar (e + γ) ⊕ RepVar (γ + c) ≃ RepVar (e + γ) ⊕ RepVar (γ + c) :=
  Equiv.sumCongr (permVar π) (permVar ρ)

/-- A pair admitting a rank-`γ` morphism is a coordinate translate of a marked-chart value. -/
theorem exists_perm_comp_mem_image_markedMap [Fintype Q]
    (y : RepVar (e + γ) ⊕ RepVar (γ + c) → k)
    (h : ∃ f : homSpace ((pairCoordsEquiv (e + γ) (γ + c) k).symm y).1
      ((pairCoordsEquiv (e + γ) (γ + c) k).symm y).2, vertexRank f = γ) :
    ∃ (π : ∀ i, Equiv.Perm (Fin ((e + γ) i)))
      (ρ : ∀ i, Equiv.Perm (Fin ((γ + c) i))),
      y ∘ permPairVar π ρ ∈ markedMap ''
        {x | MvPolynomial.eval x (markedDet e γ c k) ≠ 0} := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨π, ρ, f', hf'⟩ := exists_perm_isStdMarked f hf
  refine ⟨π, ρ, ?_⟩
  have he : coords
      (permRep π ((pairCoordsEquiv (e + γ) (γ + c) k).symm y).1)
      (permRep ρ ((pairCoordsEquiv (e + γ) (γ + c) k).symm y).2) =
      y ∘ permPairVar π ρ := by
    have hy := coords_pairCoordsEquiv_symm (d := e + γ) (e := γ + c) y
    ext (t | t)
    · simpa only [coords, permRep, LinearEquiv.apply_symm_apply,
        permPairVar, Equiv.sumCongr_apply, Function.comp_apply, Sum.elim_inl, Sum.map_inl] using
        congrFun hy (.inl (permVar π t))
    · simpa only [coords, permRep, LinearEquiv.apply_symm_apply,
        permPairVar, Equiv.sumCongr_apply, Function.comp_apply, Sum.elim_inr, Sum.map_inr] using
        congrFun hy (.inr (permVar ρ t))
  rw [← he]
  exact (mem_image_markedMap_iff _ _).mpr ⟨f', hf'⟩

/-- Generic existence of rank-`γ` morphisms forces density of the marked-chart image. -/
theorem dense_image_markedMap_of_generically_exists_rank [Fintype Q] [Infinite k]
    (h : MvPolynomial.Generically k fun y : RepVar (e + γ) ⊕ RepVar (γ + c) → k ↦
      ∃ f : homSpace ((pairCoordsEquiv (e + γ) (γ + c) k).symm y).1
        ((pairCoordsEquiv (e + γ) (γ + c) k).symm y).2, vertexRank f = γ) :
    @Dense _ (affineZariskiTopology k (RepVar (e + γ) ⊕ RepVar (γ + c)))
      (markedMap '' {x | MvPolynomial.eval x (markedDet e γ c k) ≠ 0}) := by
  classical
  apply dense_affineZariski_of_vanishingIdeal_eq_bot
  apply bot_unique
  intro q hq
  change q = 0
  obtain ⟨g, hg, hgen⟩ := h
  let T := (∀ i, Equiv.Perm (Fin ((e + γ) i))) ×
    (∀ i, Equiv.Perm (Fin ((γ + c) i)))
  have hprod : g * ∏ π : T, MvPolynomial.rename (permPairVar π.1 π.2) q = 0 := by
    refine MvPolynomial.funext fun y ↦ ?_
    rw [map_mul, map_prod, map_zero]
    by_cases hy : MvPolynomial.eval y g = 0
    · rw [hy, zero_mul]
    · obtain ⟨π, ρ, hx⟩ := exists_perm_comp_mem_image_markedMap y (hgen y hy)
      have hz : MvPolynomial.eval y (MvPolynomial.rename (permPairVar π ρ) q) = 0 := by
        rw [MvPolynomial.eval_rename]
        exact (MvPolynomial.mem_vanishingIdeal_iff.mp hq) _ hx
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero_iff.mpr
        ⟨(π, ρ), Finset.mem_univ _, hz⟩)
  have hz : ∏ π : T, MvPolynomial.rename (permPairVar π.1 π.2) q = 0 :=
    (mul_eq_zero.mp hprod).resolve_left hg
  obtain ⟨π, _, hπ⟩ := Finset.prod_eq_zero_iff.mp hz
  exact (MvPolynomial.rename_eq_zero_iff_of_injective q
    (permPairVar π.1 π.2).injective).mp hπ

end Quiver.RepSpace
