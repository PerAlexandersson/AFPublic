/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Chart
import AFPublic.Shared.LinearAlgebra.Matrix.RankMinors
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-! # Coordinate permutations cover the subrepresentation locus by graph charts -/

@[expose] public section

namespace Quiver.RepSpace

open Matrix

universe u v w

variable {k : Type u} [Field k]

/-- A subspace of dimension `a` is a graph after permuting coordinates. -/
theorem exists_perm_map_eq_graph {a b : ℕ} (S : Submodule k (Fin (a + b) → k))
    (hS : Module.finrank k S = a) :
    ∃ (σ : Equiv.Perm (Fin (a + b))) (C : Matrix (Fin b) (Fin a) k),
      S.map (LinearEquiv.funCongrLeft k k σ).toLinearMap = graphSubmodule C := by
  classical
  let B := Module.finBasisOfFinrankEq k S hS
  let M : Matrix (Fin a) (Fin (a + b)) k := fun r s ↦ (B r : Fin (a + b) → k) s
  have hM : LinearIndependent k M.row :=
    B.linearIndependent.map' S.subtype (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  obtain ⟨e, he⟩ :=
    Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp hM
  let f : S →ₗ[k] (Fin a → k) := (LinearMap.funLeft k k e).comp S.subtype
  have hf : Function.Injective f := by
    apply LinearMap.injective_of_linearIndependent B.span_eq
    exact Matrix.linearIndependent_rows_of_det_ne_zero he
  let E : S ≃ₗ[k] (Fin a → k) := f.linearEquivOfInjective hf (by simpa using hS)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun r : Fin a ↦ (finSumFinEquiv (.inl r) : Fin (a + b))) e
    (finSumFinEquiv.injective.comp Sum.inl_injective) e.injective
  let L : (Fin (a + b) → k) ≃ₗ[k] (Fin (a + b) → k) :=
    LinearEquiv.funCongrLeft k k σ
  let T : (Fin a → k) →ₗ[k] (Fin (a + b) → k) :=
    L.toLinearMap.comp (S.subtype.comp E.symm.toLinearMap)
  let D : (Fin a → k) →ₗ[k] (Fin b → k) :=
    (LinearMap.funLeft k k (fun r ↦ finSumFinEquiv (.inr r))).comp T
  let C := LinearMap.toMatrix' D
  have hT (x : Fin a → k) (r : Fin a) : T x (finSumFinEquiv (.inl r)) = x r := by
    change (E.symm x : Fin (a + b) → k) (σ (finSumFinEquiv (.inl r))) = x r
    rw [hσ]
    exact congrFun (E.apply_symm_apply x) r
  have hgraph : graphLinear C = T := by
    refine LinearMap.ext fun x ↦ ?_
    funext r
    obtain ⟨r, rfl⟩ := finSumFinEquiv.surjective r
    cases r with
    | inl r => exact (graphLinear_apply_inl C x r).trans (hT x r).symm
    | inr r =>
      rw [graphLinear_apply_inr]
      exact congrFun (DFunLike.congr_fun (Matrix.toLin'_toMatrix' D) x) r
  refine ⟨σ, C, ?_⟩
  rw [graphSubmodule, hgraph]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨E ⟨y, hy⟩, ?_⟩
    change L (E.symm (E ⟨y, hy⟩) : Fin (a + b) → k) = L y
    rw [E.symm_apply_apply]
  · rintro ⟨y, rfl⟩
    exact ⟨E.symm y, (E.symm y).property, rfl⟩

variable {Q : Type v} [Quiver.{w} Q] {γ α β : Q → ℕ}

/-- Permute the target-row and source-column coordinates of every arrow. -/
def permVar (π : ∀ i, Equiv.Perm (Fin (γ i))) : RepVar γ ≃ RepVar γ where
  toFun t := ⟨t.1, π t.1.2.1 t.2.1, π t.1.1 t.2.2⟩
  invFun t := ⟨t.1, (π t.1.2.1).symm t.2.1, (π t.1.1).symm t.2.2⟩
  left_inv t := by simp
  right_inv t := by simp

noncomputable def permRep (π : ∀ i, Equiv.Perm (Fin (γ i)))
    (M : CoordRep k Q γ) : CoordRep k Q γ :=
  (arrowCoords γ γ k).symm (arrowCoords γ γ k M ∘ permVar π)

theorem permRep_apply (π : ∀ i, Equiv.Perm (Fin (γ i)))
    (M : CoordRep k Q γ) (i j : Q) (a : i ⟶ j) (x : Fin (γ i) → k) :
    permRep π M i j a x =
      (LinearEquiv.funCongrLeft k k (π j))
        (M i j a ((LinearEquiv.funCongrLeft k k (π i)).symm x)) := by
  change Matrix.toLin' ((LinearMap.toMatrix' (M i j a)).submatrix (π j) (π i)) x = _
  rw [Matrix.toLin'_submatrix, Matrix.toLin'_toMatrix']
  rfl

noncomputable def permSubrep (π : ∀ i, Equiv.Perm (Fin (γ i)))
    {M : CoordRep k Q γ} (K : Subrep M) : Subrep (permRep (k := k) (γ := γ) π M) where
  carrier i := (K.carrier i).map (LinearEquiv.funCongrLeft k k (π i)).toLinearMap
  map_le i j a := by
    rintro z ⟨x, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨M i j a y, K.map_le i j a ⟨y, hy, rfl⟩, ?_⟩
    rw [permRep_apply]
    change (LinearEquiv.funCongrLeft k k (π j)) (M i j a y) =
      (LinearEquiv.funCongrLeft k k (π j))
        (M i j a ((LinearEquiv.funCongrLeft k k (π i)).symm
          ((LinearEquiv.funCongrLeft k k (π i)) y)))
    rw [LinearEquiv.symm_apply_apply]

theorem hasSubrepOfDim_permRep (π : ∀ i, Equiv.Perm (Fin (γ i)))
    (M : CoordRep k Q γ) (h : HasSubrepOfDim M α) :
    HasSubrepOfDim (permRep (k := k) (γ := γ) π M) α := by
  rcases h with ⟨K, hK⟩
  refine ⟨permSubrep π K, fun i ↦ ?_⟩
  exact (LinearEquiv.finrank_map_eq (LinearEquiv.funCongrLeft k k (π i))
    (K.carrier i)).trans (hK i)

/-- Coordinate permutations preserve the dimension vector of subrepresentations. -/
theorem hasSubrepOfDim_comp_permVar (π : ∀ i, Equiv.Perm (Fin (γ i)))
    (y : RepVar γ → k) :
    HasSubrepOfDim ((arrowCoords γ γ k).symm (y ∘ permVar π)) α ↔
      HasSubrepOfDim ((arrowCoords γ γ k).symm y) α := by
  constructor
  · intro h
    have h' := hasSubrepOfDim_permRep (fun i ↦ (π i).symm)
      ((arrowCoords γ γ k).symm (y ∘ permVar π)) h
    have he : permRep (fun i ↦ (π i).symm)
        ((arrowCoords γ γ k).symm (y ∘ permVar π)) = (arrowCoords γ γ k).symm y := by
      apply (arrowCoords γ γ k).injective
      simp only [permRep, LinearEquiv.apply_symm_apply]
      funext t
      simp [Function.comp_def, permVar]
    rwa [he] at h'
  · intro h
    simpa only [permRep, LinearEquiv.apply_symm_apply] using
      hasSubrepOfDim_permRep π ((arrowCoords γ γ k).symm y) h

/-- A representation with a subrepresentation is a coordinate translate of a chart value. -/
theorem exists_perm_comp_mem_range_chartMap (y : RepVar (fun i ↦ α i + β i) → k)
    (hy : HasSubrepOfDim ((arrowCoords _ _ k).symm y) α) :
    ∃ π : ∀ i, Equiv.Perm (Fin (α i + β i)),
      y ∘ permVar π ∈ Set.range (chartMap (α := α) (β := β) (R := k)) := by
  classical
  rcases hy with ⟨K, hK⟩
  choose π C hC using fun i ↦ exists_perm_map_eq_graph (K.carrier i) (hK i)
  refine ⟨π, ?_⟩
  have h := mem_range_chartMap_of_graph
    (permRep π ((arrowCoords _ _ k).symm y)) (permSubrep π K) C hC
  simpa only [permRep, LinearEquiv.apply_symm_apply] using h

end Quiver.RepSpace
