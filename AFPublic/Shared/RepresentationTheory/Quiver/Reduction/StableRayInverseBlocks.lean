/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableDecomposition
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SliceInput

/-! # Inverse blocks and invariant subspaces -/

@[expose] public section

noncomputable section

open Module

namespace LinearMap

variable {k C D : Type*} [Field k] [Finite D] [DecidableEq D]
variable {V : C → Type*} {W : D → Type*}
variable [∀ c, AddCommGroup (V c)] [∀ c, Module k (V c)]
variable [∀ d, AddCommGroup (W d)] [∀ d, Module k (W d)]

/-- A map whose every input-output block preserves the prescribed subspaces
preserves their product. -/
theorem maps_pi_of_blocks (T : (∀ d, W d) →ₗ[k] (∀ c, V c))
    (U : ∀ c, Submodule k (V c)) (Z : ∀ d, Submodule k (W d))
    (h : ∀ c d y, y ∈ Z d → T (Pi.single d y) c ∈ U c)
    (x : ∀ d, W d) (hx : ∀ d, x d ∈ Z d) : ∀ c, T x c ∈ U c := by
  classical
  let : Fintype D := Fintype.ofFinite D
  intro c
  rw [← Finset.univ_sum_single x, map_sum, Finset.sum_apply]
  exact (U c).sum_mem fun d _ ↦ h c d (x d) (hx d)

end LinearMap

namespace LinearEquiv

variable {k C D : Type*} [Field k]
variable {V : C → Type*} {W : D → Type*}
variable [∀ c, AddCommGroup (V c)] [∀ c, Module k (V c)]
variable [∀ d, AddCommGroup (W d)] [∀ d, Module k (W d)]

/-- Restrict an equivalence to product subspaces preserved in both directions. -/
def restrictPi (S : (∀ c, V c) ≃ₗ[k] (∀ d, W d))
    (U : ∀ c, Submodule k (V c)) (Z : ∀ d, Submodule k (W d))
    (hS : ∀ x, (∀ c, x c ∈ U c) → ∀ d, S x d ∈ Z d)
    (hT : ∀ y, (∀ d, y d ∈ Z d) → ∀ c, S.symm y c ∈ U c) :
    (∀ c, U c) ≃ₗ[k] (∀ d, Z d) where
  toFun x d := ⟨S (fun c ↦ (x c).val) d, hS _ (fun c ↦ (x c).property) d⟩
  invFun y c := ⟨S.symm (fun d ↦ (y d).val) c, hT _ (fun d ↦ (y d).property) c⟩
  left_inv x := by ext c; simp
  right_inv y := by ext d; simp
  map_add' x y := by
    ext d
    change S ((fun c ↦ (x c).val) + (fun c ↦ (y c).val)) d = _
    rw [map_add]
    rfl
  map_smul' c x := by
    ext d
    change S (c • (fun d ↦ (x d).val)) d = _
    rw [map_smul]
    rfl

end LinearEquiv

namespace Quiver.RepSpace.Reduction

variable {k : Type*} {Q : Type} [Field k] [Fintype Q] [Quiver Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]

/-- A copy of the target vertex space for each source basis vector. -/
abbrev VertexCopy (a : Q → ℕ) := Σ i : Q, Fin (a i)

/-- A copy of the arrow's target space for each basis vector at its source. -/
abbrev ArrowCopy (a : Q → ℕ) := Σ e : (Σ i : Q, Σ j : Q, (i ⟶ j)), Fin (a e.1)

/-- The vertex attached to an arrow copy is the target of that arrow. -/
abbrev arrowCopyVertex {a : Q → ℕ} (c : ArrowCopy a) : Q := c.1.2.1

variable [DecidableEq Q] [∀ i j : Q, DecidableEq (i ⟶ j)]

/-- Stability excludes every proper nonzero subspace invariant under vertex
projectors, arrows, and every copy-indexed inverse block of a Schofield map.
The inverse is an equivalence between the two distinct copy spaces. -/
theorem eq_bot_or_eq_top_of_stable_inverse_blocks {a b : Q → ℕ}
    (A : CoordRep k Q a) (B : CoordRep k Q b)
    (hB : IsDimensionStable (leftEulerWeight a) B)
    (S : (∀ c : VertexCopy a, Fin (b c.1) → k) ≃ₗ[k]
      (∀ c : ArrowCopy a, Fin (b (arrowCopyVertex c)) → k))
    (hS : ∀ F (i j : Q) (e : i ⟶ j) (u : Fin (a i)),
      S F ⟨⟨i, j, e⟩, u⟩ = B i j e (F ⟨i, u⟩) -
        ∑ t : Fin (a j), (A i j e (Pi.single u 1) t) • F ⟨j, t⟩)
    (K : Submodule k (∀ i : Q, Fin (b i) → k))
    (hproj : ∀ i x, x ∈ K → Pi.single i (x i) ∈ K)
    (harrow : ∀ i j (e : i ⟶ j) x, x ∈ K → Pi.single j (B i j e (x i)) ∈ K)
    (hblock : ∀ (c : VertexCopy a) (d : ArrowCopy a) (y : Fin (b (arrowCopyVertex d)) → k),
      Pi.single (arrowCopyVertex d) y ∈ K → Pi.single c.1 (S.symm (Pi.single d y) c) ∈ K) :
    K = ⊥ ∨ K = ⊤ := by
  classical
  let U : ∀ i, Submodule k (Fin (b i) → k) := fun i ↦
    K.comap (LinearMap.single k (fun i ↦ Fin (b i) → k) i)
  have hU (i : Q) (x : Fin (b i) → k) : x ∈ U i ↔ Pi.single i x ∈ K := Iff.rfl
  have hmap (i j : Q) (e : i ⟶ j) (x : Fin (b i) → k) (hx : x ∈ U i) :
      B i j e x ∈ U j := by
    exact (hU j _).mpr (by simpa using harrow i j e (Pi.single i x) ((hU i x).mp hx))
  let L : Subrep B := {
    carrier := U
    map_le := by
      intro i j e x hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact hmap i j e y hy }
  have hforward (F : ∀ c : VertexCopy a, Fin (b c.1) → k)
      (hF : ∀ c, F c ∈ U c.1) : ∀ d : ArrowCopy a, S F d ∈ U (arrowCopyVertex d) := by
    rintro ⟨⟨i, j, e⟩, u⟩
    rw [hS]
    exact (U j).sub_mem (hmap i j e _ (hF ⟨i, u⟩))
      ((U j).sum_mem fun t _ ↦ (U j).smul_mem _ (hF ⟨j, t⟩))
  have hbackward (F : ∀ d : ArrowCopy a, Fin (b (arrowCopyVertex d)) → k)
      (hF : ∀ d, F d ∈ U (arrowCopyVertex d)) :
      ∀ c : VertexCopy a, S.symm F c ∈ U c.1 := by
    exact LinearMap.maps_pi_of_blocks S.symm.toLinearMap (fun c ↦ U c.1)
      (fun d ↦ U (arrowCopyVertex d)) (fun c d y hy ↦ hblock c d y ((hU _ _).mp hy)) F hF
  let T := S.restrictPi (fun c ↦ U c.1) (fun d ↦ U (arrowCopyVertex d))
    hforward hbackward
  have hdim : (∑ i, a i * Module.finrank k (U i)) =
      ∑ i, ∑ j, Fintype.card (i ⟶ j) * (a i * Module.finrank k (U j)) := by
    have h := T.finrank_eq
    simp only [Module.finrank_pi_fintype, VertexCopy, ArrowCopy, arrowCopyVertex,
      Fintype.sum_sigma] at h
    change (∑ i : Q, ∑ _ : Fin (a i), Module.finrank k (U i)) =
      ∑ i : Q, ∑ j : Q, ∑ _ : i ⟶ j, ∑ _ : Fin (a i), Module.finrank k (U j) at h
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_id] using h
  have hw : weight (leftEulerWeight a) (fun i ↦ Module.finrank k (U i)) = 0 := by
    rw [weight_leftEulerWeight]
    simp only [eulerForm, ← Nat.cast_mul, ← Nat.cast_sum]
    exact sub_eq_zero.mpr (by exact_mod_cast hdim)
  rcases hB.subrep_dimension_eq L hw with hz | ht
  · left
    apply bot_unique
    intro x hx
    change x = 0
    funext i
    have hui : U i = ⊥ := Submodule.finrank_eq_zero.mp (congrFun hz i)
    have hxi : x i ∈ U i := (hU i _).mpr (hproj i x hx)
    simpa [hui] using hxi
  · right
    apply top_unique
    intro x _
    rw [← Finset.univ_sum_single x]
    refine K.sum_mem fun i _ ↦ ?_
    have hui : U i = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa using congrFun ht i)
    exact (hU i _).mp (by simp [hui])

end Quiver.RepSpace.Reduction
