/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.OrderedChart

/-! # Fixed coordinates in the recovered ordered chart -/

public section

namespace Quiver.RepSpace

open Matrix

variable {Q K : Type} [Quiver.{0} Q] [Field K] {a b c : Q → ℕ}

private theorem chartPt_symm_map {s t : Q → ℕ} (g : K →+* K) (x : ChartPt s t K) :
    chartPtEquiv.symm (x.map g) = g ∘ chartPtEquiv.symm x := by
  funext i
  rcases i with i | (i | (i | i)) <;> rfl

private theorem toFrame_fixed (g : K →+* K) {m n r s : ℕ}
    (S : Matrix (Fin n) (Fin m) K) (T : Matrix (Fin s) (Fin r) K)
    (U : Matrix (Fin (r + s)) (Fin (m + n)) K)
    (hS : S.map g = S) (hT : T.map g = T) (hU : U.map g = U) :
    (OrderedPt.toFrame S T U).map g = OrderedPt.toFrame S T U := by
  simp only [OrderedPt.toFrame, OrderedPt.shear, Matrix.map_mul, Matrix.fromBlocks_map,
    Matrix.map_one _ (map_zero g) (map_one g), Matrix.map_zero _ (map_zero g),
    Matrix.map_neg _ (map_neg g), ← Matrix.submatrix_map, hS, hT, hU]

/-- Every endomorphism fixing the two marks also fixes the source and target
coordinates recovered from their graph difference. -/
theorem recover_fixed (x z : ChartPt (a + b) (b + c) K)
    (S : ∀ i, Matrix (Fin (b i)) (Fin (a i)) K)
    (T : ∀ i, Matrix (Fin (c i)) (Fin (b i)) K)
    (M : ∀ i, Matrix (Fin (b i)) (Fin (b i)) K)
    (hM : ∀ i, (M i).det ≠ 0)
    (hD : ∀ i, (z.C i - x.C i).submatrix finSumFinEquiv finSumFinEquiv =
      fromRows 1 (T i) * M i * fromCols (-S i) 1)
    (g : K →+* K)
    (hx : ∀ i, g (chartPtEquiv.symm x i) = chartPtEquiv.symm x i)
    (hz : ∀ i, g (chartPtEquiv.symm z i) = chartPtEquiv.symm z i) :
    let p := OrderedPt.recover x z S T M
    (∀ i, g (chartPtEquiv.symm p.src i) = chartPtEquiv.symm p.src i) ∧
      (∀ i, g (chartPtEquiv.symm p.tgt i) = chartPtEquiv.symm p.tgt i) := by
  intro p
  have hx' : x.map g = x :=
    chartPtEquiv.symm.injective ((chartPt_symm_map g x).trans (funext hx))
  have hz' : z.map g = z :=
    chartPtEquiv.symm.injective ((chartPt_symm_map g z).trans (funext hz))
  have hST (i : Q) : (S i).map g = S i ∧ (T i).map g = T i := by
    let H := (z.C i - x.C i).submatrix finSumFinEquiv finSumFinEquiv
    have hBx : (x.C i).map g = x.C i := congrArg (fun u ↦ u.C i) hx'
    have hBz : (z.C i).map g = z.C i := congrArg (fun u ↦ u.C i) hz'
    have hH : H.map g = H := by
      simp only [H, ← Matrix.submatrix_map, Matrix.map_sub _ (map_sub g), hBx, hBz]
    let B := fromBlocks (M i * -S i) (M i) (T i * M i * -S i) (T i * M i)
    have hB : H = B := by
      dsimp only [H, B]
      rw [hD i, fromRows_mul, fromRows_mul_fromCols]
      simp only [Matrix.one_mul, Matrix.mul_one]
    have hBe : B.map g = B := by rwa [← hB]
    have hb := fromBlocks_inj.mp (show
        fromBlocks ((M i).map g * -(S i).map g) ((M i).map g)
          ((T i).map g * (M i).map g * -(S i).map g) ((T i).map g * (M i).map g) = B by
      simpa only [B, Matrix.fromBlocks_map, Matrix.map_mul, Matrix.map_neg _ (map_neg g)]
        using hBe)
    obtain ⟨hb₁₁, hb₁₂, _, hb₂₂⟩ := hb
    change (M i).map g = M i at hb₁₂
    change (M i).map g * -(S i).map g = M i * -S i at hb₁₁
    change (T i).map g * (M i).map g = T i * M i at hb₂₂
    rw [hb₁₂] at hb₁₁ hb₂₂
    have hu := isUnit_iff_ne_zero.mpr (hM i)
    have hs : -(S i).map g = -S i := by
      simpa only [nonsing_inv_mul_cancel_left (M i) _ hu] using
        congrArg (fun U ↦ (M i)⁻¹ * U) hb₁₁
    refine ⟨neg_inj.mp hs, ?_⟩
    simpa only [mul_nonsing_inv_cancel_right (M i) _ hu] using
      congrArg (fun U ↦ U * (M i)⁻¹) hb₂₂
  have hS (i j : Q) (e : i ⟶ j) :
      (OrderedPt.toFrame (S i) (S j) (x.A i j e)).map g =
        OrderedPt.toFrame (S i) (S j) (x.A i j e) :=
    toFrame_fixed g _ _ _ (hST i).1 (hST j).1 (congrArg (fun u ↦ u.A i j e) hx')
  have hT (i j : Q) (e : i ⟶ j) :
      (OrderedPt.toFrame (T i) (T j) (x.B i j e)).map g =
        OrderedPt.toFrame (T i) (T j) (x.B i j e) :=
    toFrame_fixed g _ _ _ (hST i).2 (hST j).2 (congrArg (fun u ↦ u.B i j e) hx')
  have hsrc : p.src.map g = p.src := by
    apply ChartPt.ext
    · exact funext fun i ↦ (hST i).1
    · funext i j e
      exact congrArg Matrix.toBlocks₁₁ (hS i j e)
    · funext i j e
      exact congrArg Matrix.toBlocks₂₂ (hS i j e)
    · funext i j e
      exact congrArg Matrix.toBlocks₁₂ (hS i j e)
  have htgt : p.tgt.map g = p.tgt := by
    apply ChartPt.ext
    · exact funext fun i ↦ (hST i).2
    · funext i j e
      exact congrArg Matrix.toBlocks₁₁ (hT i j e)
    · funext i j e
      exact congrArg Matrix.toBlocks₂₂ (hT i j e)
    · funext i j e
      exact congrArg Matrix.toBlocks₁₂ (hT i j e)
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · exact congrFun ((chartPt_symm_map g p.src).symm.trans (congrArg chartPtEquiv.symm hsrc)) i
  · exact congrFun ((chartPt_symm_map g p.tgt).symm.trans (congrArg chartPtEquiv.symm htgt)) i

end Quiver.RepSpace
