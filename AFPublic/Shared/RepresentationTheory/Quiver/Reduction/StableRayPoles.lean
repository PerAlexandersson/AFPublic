/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRaySchofield
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayAdjugate
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayCut
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayVariation
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-! # Detecting invariant subspaces at singular sources -/

public section

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Infinite k] [Quiver.{0} Q] [Fintype Q]
  [∀ i j : Q, Fintype (i ⟶ j)] [DecidableEq Q] [∀ i j : Q, DecidableEq (i ⟶ j)]
  {a b : Q → ℕ}

omit [Infinite k] [∀ i j : Q, DecidableEq (i ⟶ j)] in
private theorem column_preserves_subspace (τ : AIdx a b ≃ VIdx a b)
    (A : CoordRep k Q a) (B : CoordRep k Q b) (ha : schofieldDet τ A B ≠ 0)
    (K : Submodule k (∀ i : Q, Fin (b i) → k))
    (harrow : ∀ i j (e : i ⟶ j) x, x ∈ K → Pi.single j (B i j e (x i)) ∈ K)
    (F : ∀ c : VertexCopy a, Fin (b c.1) → k)
    (hf : ∀ c, Pi.single c.1 (F c) ∈ K) (d : ArrowCopy a) :
    Pi.single (arrowCopyVertex d) (schofieldColumnEquiv τ A B ha F d) ∈ K := by
  rcases d with ⟨⟨i, j, e⟩, u⟩
  let U := K.comap (LinearMap.single k (fun i => Fin (b i) → k) j)
  change schofieldColumnEquiv τ A B ha F ⟨⟨i, j, e⟩, u⟩ ∈ U
  rw [schofieldColumnEquiv_apply]
  apply U.sub_mem
  · simpa only [U, Submodule.mem_comap, LinearMap.single_apply, Pi.single_eq_same] using
      harrow i j e _ (hf ⟨i, u⟩)
  · exact U.sum_mem fun t _ => U.smul_mem _ (hf ⟨j, t⟩)

/-- The highest arrow head argument only needs constancy of inverse
entries across source cuts at regular points. -/
theorem inverse_blocks_of_cut (τ : AIdx a b ≃ VIdx a b)
    (B : CoordRep k Q b) (height : Q → ℕ)
    (hincr : ∀ i j : Q, (i ⟶ j) → height i < height j)
    (hs : ∀ i, 0 < a i)
    (K : Submodule k (∀ i : Q, Fin (b i) → k))
    (harrow : ∀ i j (e : i ⟶ j) x, x ∈ K → Pi.single j (B i j e (x i)) ∈ K)
    (c : VertexCopy a) (L : (Fin (b c.1) → k) →ₗ[k] k)
    (hcut : ∀ (d : ArrowCopy a) (y : Fin (b (arrowCopyVertex d)) → k),
      Pi.single (arrowCopyVertex d) y ∈ K → ∀ n : ℕ, height d.1.1 < n →
      ∀ (A A' : CoordRep k Q a) (h : schofieldDet τ A B ≠ 0) (h' : schofieldDet τ A' B ≠ 0),
      (∀ i j (e : i ⟶ j), ¬ (height i < n ∧ n ≤ height j) → A i j e = A' i j e) →
      L ((schofieldColumnEquiv τ A B h).symm (Pi.single d y) c) =
        L ((schofieldColumnEquiv τ A' B h').symm (Pi.single d y) c))
    (A : CoordRep k Q a) (ha : schofieldDet τ A B ≠ 0) (d : ArrowCopy a)
    (y : Fin (b (arrowCopyVertex d)) → k) (hy : Pi.single (arrowCopyVertex d) y ∈ K) :
    L ((schofieldColumnEquiv τ A B ha).symm (Pi.single d y) c) = 0 := by
  classical
  let bad (w : ArrowCopy a) := ∃ (U : CoordRep k Q a) (h : schofieldDet τ U B ≠ 0)
    (x : Fin (b (arrowCopyVertex w)) → k), Pi.single (arrowCopyVertex w) x ∈ K ∧
      L ((schofieldColumnEquiv τ U B h).symm (Pi.single w x) c) ≠ 0
  let S := Finset.univ.filter bad
  by_contra hn
  have hd : d ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, ha, y, hy, hn⟩
  obtain ⟨w, hw, hmax⟩ := S.exists_max_image (fun w => height (arrowCopyVertex w)) ⟨d, hd⟩
  obtain ⟨U, hU, x, hx, hne⟩ := (Finset.mem_filter.mp hw).2
  let v : VertexCopy a := ⟨arrowCopyVertex w, ⟨0, hs _⟩⟩
  let F : ∀ i : VertexCopy a, Fin (b i.1) → k := Pi.single v x
  have hf (i : VertexCopy a) : Pi.single i.1 (F i) ∈ K := by
    by_cases h : i = v
    · subst i
      simpa only [F, Pi.single_eq_same] using hx
    simp [F, Pi.single_eq_of_ne h]
  obtain ⟨V, hV, t, ht, he, hv⟩ :=
    exists_schofield_column_variation τ U B hU height hincr w v.2 x
  let f (W : CoordRep k Q a) (h : schofieldDet τ W B ≠ 0) :=
    L.comp ((LinearMap.proj c).comp (schofieldColumnEquiv τ W B h).symm.toLinearMap)
  have heq (j : ArrowCopy a) (z : Fin (b (arrowCopyVertex j)) → k)
      (hz : Pi.single (arrowCopyVertex j) z ∈ K) :
      f U hU (Pi.single j z) = f V hV (Pi.single j z) := by
    by_cases h : height j.1.1 < height (arrowCopyVertex w)
    · exact hcut j z hz _ h U V hU hV he
    have hh := hincr _ _ j.1.2.2
    have hgood : ¬ bad j := by
      intro hj
      have hm := hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
      change height j.1.2.1 ≤ height (arrowCopyVertex w) at hm
      lia
    exact (Classical.byContradiction fun h => hgood ⟨U, hU, z, hz, h⟩ :
      f U hU (Pi.single j z) = 0).trans
      (Classical.byContradiction fun h => hgood ⟨V, hV, z, hz, h⟩ : f V hV (Pi.single j z) = 0).symm
  have hsV : f U hU (schofieldColumnEquiv τ V B hV F) =
      f V hV (schofieldColumnEquiv τ V B hV F) := by
    rw [← Finset.univ_sum_single (schofieldColumnEquiv τ V B hV F), map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ =>
      heq j _ (column_preserves_subspace τ V B hV K harrow F hf j)
  have hzero : f U hU (t • Pi.single w x) = 0 := by
    rw [← hv, map_sub, sub_eq_zero]
    change f U hU (schofieldColumnEquiv τ U B hU F) = f U hU (schofieldColumnEquiv τ V B hV F)
    rw [hsV]
    simp [f]
  rw [map_smul, smul_eq_mul] at hzero
  exact hne ((mul_eq_zero.mp hzero).resolve_left ht)

/-- A single adjugate block acting on the sum of all target vertex spaces. -/
@[expose] noncomputable def adjugateBlock (τ : AIdx a b ≃ VIdx a b) (A : CoordRep k Q a)
    (B : CoordRep k Q b) (c : VertexCopy a) (d : ArrowCopy a) :
    Module.End k (∀ i : Q, Fin (b i) → k) :=
  (LinearMap.single k _ c.1).comp ((LinearMap.proj c).comp ((copyAdjugate τ A B).comp
    ((LinearMap.single k _ d).comp (LinearMap.proj (arrowCopyVertex d)))))

/-- At a stable target with squarefree source determinant, the adjugate
blocks on the determinant hypersurface, arrows and projectors have no
proper nonzero common invariant subspace. -/
theorem eq_bot_or_eq_top_of_singular_adjugates [IsAlgClosed k]
    (τ : AIdx a b ≃ VIdx a b) (A : CoordRep k Q a) (B : CoordRep k Q b)
    (ha : schofieldDet τ A B ≠ 0) (hB : IsDimensionStable (leftEulerWeight a) B)
    (height : Q → ℕ) (hincr : ∀ i j : Q, (i ⟶ j) → height i < height j)
    (hs : ∀ i, 0 < a i) (hsq : Squarefree (schofieldPolyLeft τ B))
    (K : Submodule k (∀ i : Q, Fin (b i) → k))
    (hproj : ∀ i x, x ∈ K → Pi.single i (x i) ∈ K)
    (harrow : ∀ i j (e : i ⟶ j) x, x ∈ K → Pi.single j (B i j e (x i)) ∈ K)
    (hpole : ∀ U : CoordRep k Q a, schofieldDet τ U B = 0 →
      ∀ c d x, x ∈ K → adjugateBlock τ U B c d x ∈ K) :
    K = ⊥ ∨ K = ⊤ := by
  apply eq_bot_or_eq_top_of_stable_inverse_blocks A B hB
    (schofieldColumnEquiv τ A B ha) (schofieldColumnEquiv_apply τ A B ha) K hproj harrow
  intro c d y hy
  by_contra hn
  obtain ⟨ℓ, hne, hl⟩ := Submodule.exists_le_ker_of_notMem hn
  let L := ℓ.comp (LinearMap.single k (fun i => Fin (b i) → k) c.1)
  apply hne
  refine inverse_blocks_of_cut τ B height hincr hs K harrow c L ?_ A ha d y hy
  · intro j z hz
    obtain ⟨p, hp⟩ := exists_polynomial_of_vanishing_adjugate τ B hsq c j z L (by
      intro U hu
      simpa only [L, LinearMap.mem_ker, adjugateBlock, LinearMap.comp_apply,
        LinearMap.proj_apply, LinearMap.single_apply, Pi.single_eq_same] using
        hl (hpole U hu c j (Pi.single (arrowCopyVertex j) z) hz))
    exact inverse_constant_across_cut τ B c j z L p hp height hincr

end Quiver.RepSpace.Reduction
