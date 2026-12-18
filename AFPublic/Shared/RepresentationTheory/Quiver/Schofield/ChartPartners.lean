/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Chart
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GenericSmoothness

/-!
# Distinct graph charts with the same ambient representation

The graph inclusion from one chart followed by the quotient from the other
gives a nonzero morphism between the diagonal representations.
-/

public section

namespace Quiver.RepSpace

private theorem chartPtOfBlocks_chartBlock {k Q : Type} [Field k] [Quiver.{0} Q]
    {a b : Q → ℕ} (p : ChartPt a b k) :
    chartPtOfBlocks p.C (chartBlock p) = p := by
  apply ChartPt.ext
  · rfl
  · funext i j q
    simp [chartPtOfBlocks, chartBlock]
  · funext i j q
    simp [chartPtOfBlocks, chartBlock]
  · rfl

/-- Distinct chart points giving the same ambient representation pair to zero
under the Schofield determinant of the subrepresentation from the first chart
and the quotient from the second. -/
theorem cross_schofieldDet_eq_zero {k Q : Type} [Field k] [Quiver.{0} Q]
    [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] {a b : Q → ℕ}
    (τ : AIdx a b ≃ VIdx a b) (x y : ChartVar a b → k)
    (h : chartMap x = chartMap y) (hne : x ≠ y) :
    schofieldDet τ ((arrowCoords a a k).symm (fun i ↦ x (.inr (.inl i))))
      ((arrowCoords b b k).symm (fun i ↦ y (.inr (.inr (.inl i))))) = 0 := by
  classical
  let A := repA (α := a) (β := b) x
  let B := repB (α := a) (β := b) y
  let g (i : Q) := graphLinear ((chartPtEquiv x).C i)
  let p (i : Q) := graphQuotientLinear ((chartPtEquiv y).C i)
  let f : VertexMaps k Q (fun i ↦ Fin (a i) → k) (fun i ↦ Fin (b i) → k) :=
    fun i ↦ (p i).comp (g i)
  have hf : f ∈ homSpace A B := by
    apply (mem_homSpace _ _ _).mpr
    intro i j q
    refine LinearMap.ext fun z ↦ ?_
    have hg : ((arrowCoords _ _ k).symm (chartMap x)) i j q (g i z) =
        g j (A i j q z) :=
      LinearMap.congr_fun (chartMap_comp_graphLinear x i j q) z
    have hp : p j (((arrowCoords _ _ k).symm (chartMap y)) i j q (g i z)) =
        B i j q (p i (g i z)) :=
      LinearMap.congr_fun (chartMap_comp_graphQuotientLinear y i j q) (g i z)
    rw [← h] at hp
    exact hp.symm.trans (congrArg (p j) hg)
  by_contra hd
  change schofieldDet τ A B ≠ 0 at hd
  have hf₀ : f = 0 := ((schofieldDet_ne_zero_iff τ _ _).mp hd).le hf
  have hC : (chartPtEquiv x).C = (chartPtEquiv y).C := by
    funext i
    refine Matrix.ext fun r s ↦ ?_
    have hz : g i (Pi.single s 1) ∈ graphSubmodule ((chartPtEquiv y).C i) := by
      rw [← ker_graphQuotientLinear, LinearMap.mem_ker]
      change f i (Pi.single s 1) = 0
      simp only [hf₀, Pi.zero_apply, LinearMap.zero_apply]
    have he := (mem_graphSubmodule_iff _ _).mp hz r
    simpa only [g, graphLinear_apply_inl, graphLinear_apply_inr, Matrix.mulVec_single_one,
      Matrix.col, Matrix.transpose_apply] using he
  have hM : chartBlock (chartPtEquiv x) = chartBlock (chartPtEquiv y) :=
    flattenBlocks_injective h
  apply hne
  apply chartPtEquiv.injective
  rw [← chartPtOfBlocks_chartBlock (chartPtEquiv x),
    ← chartPtOfBlocks_chartBlock (chartPtEquiv y), hC, hM]

end Quiver.RepSpace
