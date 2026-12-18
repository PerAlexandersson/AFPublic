/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.OrderedParameters
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Differential
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.OrderedBlocks
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GraphDifference
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Recovering the arrow blocks from two graph solutions

For `ordered-proposition-1` we use the graphs of the kernel and image
of the difference of the two marks. In those frames the difference
has just one nonzero block.
-/

public section

noncomputable section

namespace Quiver.RepSpace.OrderedPt

open Matrix

variable {k : Type} [Field k]

section Frame

variable {a b c d e f : ℕ}

@[expose] def shear (S : Matrix (Fin b) (Fin a) k) :
    Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) k :=
  fromBlocks 1 0 S 1

theorem shear_cancel (S : Matrix (Fin b) (Fin a) k) :
    shear S * shear (-S) = 1 := by
  simp [shear, fromBlocks_multiply, fromBlocks_one]

@[expose] def toFrame (S : Matrix (Fin b) (Fin a) k) (T : Matrix (Fin d) (Fin c) k)
    (U : Matrix (Fin (c + d)) (Fin (a + b)) k) :
    Matrix (Fin c ⊕ Fin d) (Fin a ⊕ Fin b) k :=
  shear (-T) * U.submatrix finSumFinEquiv finSumFinEquiv * shear S

@[expose] def ofFrame (S : Matrix (Fin b) (Fin a) k) (T : Matrix (Fin d) (Fin c) k)
    (U : Matrix (Fin c ⊕ Fin d) (Fin a ⊕ Fin b) k) :
    Matrix (Fin (c + d)) (Fin (a + b)) k :=
  (shear T * U * shear (-S)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem ofFrame_toFrame (S : Matrix (Fin b) (Fin a) k) (T : Matrix (Fin d) (Fin c) k)
    (U : Matrix (Fin (c + d)) (Fin (a + b)) k) :
    ofFrame S T (toFrame S T U) = U := by
  unfold ofFrame toFrame
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, shear_cancel, Matrix.one_mul, Matrix.mul_assoc,
    shear_cancel, Matrix.mul_one, submatrix_submatrix, Equiv.self_comp_symm,
    Equiv.self_comp_symm, submatrix_id_id]

theorem toFrame_mul (S : Matrix (Fin b) (Fin a) k) (T : Matrix (Fin d) (Fin c) k)
    (W : Matrix (Fin f) (Fin e) k) (U : Matrix (Fin (e + f)) (Fin (c + d)) k)
    (V : Matrix (Fin (c + d)) (Fin (a + b)) k) :
    toFrame S W (U * V) = toFrame T W U * toFrame S T V := by
  unfold toFrame
  rw [← Matrix.mul_assoc _ _ (shear S), ← Matrix.mul_assoc _ (shear (-T)),
    Matrix.mul_assoc _ (shear T), shear_cancel, Matrix.mul_one,
    Matrix.mul_assoc (shear (-W)) (U.submatrix _ _), submatrix_mul_equiv]

theorem toFrame_add (S : Matrix (Fin b) (Fin a) k) (T : Matrix (Fin d) (Fin c) k)
    (U V : Matrix (Fin (c + d)) (Fin (a + b)) k) :
    toFrame S T (U + V) = toFrame S T U + toFrame S T V := by
  simp only [toFrame, submatrix_add, Pi.add_apply, Matrix.mul_add, Matrix.add_mul]

theorem toFrame_sub (S : Matrix (Fin b) (Fin a) k) (T : Matrix (Fin d) (Fin c) k)
    (U V : Matrix (Fin (c + d)) (Fin (a + b)) k) :
    toFrame S T (U - V) = toFrame S T U - toFrame S T V := by
  simp only [toFrame, submatrix_sub, Pi.sub_apply, Matrix.mul_sub, Matrix.sub_mul]

theorem toFrame_difference (S : Matrix (Fin b) (Fin a) k) (T : Matrix (Fin c) (Fin b) k)
    (M : Matrix (Fin b) (Fin b) k) (U : Matrix (Fin (b + c)) (Fin (a + b)) k)
    (h : U.submatrix finSumFinEquiv finSumFinEquiv = fromRows 1 T * M * fromCols (-S) 1) :
    toFrame S T U = fromBlocks 0 M 0 0 := by
  simp [toFrame, h, shear, fromRows_mul, fromBlocks_multiply,
    Matrix.mul_assoc]

end Frame

variable {Q : Type} [Quiver.{0} Q] {a b c : Q → ℕ}

variable (p : OrderedPt a b c k)

/-- The upper block of the ambient representation in the frame of the
first mark. The only undetermined subblock is the map from the last
piece to the first. -/
@[expose] def upper (i j : Q) (h : i ⟶ j) :=
  ofFrame (p.tgt.C i) (p.src.C j)
    (fromBlocks ((p.X i j h - p.src.X i j h) * (p.M i)⁻¹) (p.Z i j h)
      ((p.M j)⁻¹ * p.tgt.A i j h - p.src.B i j h * (p.M i)⁻¹)
      ((p.M j)⁻¹ * (p.tgt.X i j h - p.Y i j h)))

/-- The subrepresentation of the second mark retains the same kernel. -/
@[expose] def otherSrc : ChartPt a b k :=
  ⟨p.src.C, p.src.A, fun i j h ↦ (p.M j)⁻¹ * p.tgt.A i j h * p.M i, p.X⟩

/-- The quotient of the second mark retains the same cokernel. -/
@[expose] def otherTgt : ChartPt b c k :=
  ⟨p.tgt.C, fun i j h ↦ p.M j * p.src.B i j h * (p.M i)⁻¹, p.tgt.B, p.Y⟩

@[expose] def firstMark : ChartPt (a + b) (b + c) k :=
  ⟨0, fun i j h ↦ (chartBlock p.src i j h).submatrix finSumFinEquiv.symm finSumFinEquiv.symm,
    fun i j h ↦ (chartBlock p.tgt i j h).submatrix finSumFinEquiv.symm finSumFinEquiv.symm,
    p.upper⟩

@[expose] def secondMark : ChartPt (a + b) (b + c) k :=
  ⟨fun i ↦ ofFrame (p.src.C i) (p.tgt.C i) (fromBlocks 0 (p.M i) 0 0),
    fun i j h ↦ (chartBlock p.otherSrc i j h).submatrix finSumFinEquiv.symm finSumFinEquiv.symm,
    fun i j h ↦ (chartBlock p.otherTgt i j h).submatrix finSumFinEquiv.symm finSumFinEquiv.symm,
    p.upper⟩

private theorem chartBlock_frame {r s : Q → ℕ} (u : ChartPt r s k)
    (i j : Q) (h : i ⟶ j) :
    (chartBlock u i j h).submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
      ofFrame (u.C i) (u.C j) (fromBlocks (u.A i j h) (u.X i j h) 0 (u.B i j h)) := by
  rw [chartBlock_eq_mul]
  rfl

variable (x z : ChartPt (a + b) (b + c) k)
  (S : ∀ i, Matrix (Fin (b i)) (Fin (a i)) k)
  (T : ∀ i, Matrix (Fin (c i)) (Fin (b i)) k)
  (M : ∀ i, Matrix (Fin (b i)) (Fin (b i)) k)

/-- Extract ordered coordinates from the two solutions in the kernel
and image frames of their difference. -/
@[expose] def recover : OrderedPt a b c k :=
  let U := fun i j h ↦ toFrame (S i) (S j) (x.A i j h)
  let W := fun i j h ↦ toFrame (T i) (T j) (x.B i j h)
  ⟨⟨S, fun i j h ↦ (U i j h).toBlocks₁₁, fun i j h ↦ (U i j h).toBlocks₂₂,
      fun i j h ↦ (U i j h).toBlocks₁₂⟩,
    ⟨T, fun i j h ↦ (W i j h).toBlocks₁₁, fun i j h ↦ (W i j h).toBlocks₂₂,
      fun i j h ↦ (W i j h).toBlocks₁₂⟩,
    M, fun i j h ↦ (toFrame (S i) (S j) (z.A i j h)).toBlocks₁₂,
    fun i j h ↦ (toFrame (T i) (T j) (z.B i j h)).toBlocks₁₂,
    fun i j h ↦ (toFrame (T i) (S j) (x.X i j h)).toBlocks₁₂⟩

private theorem frame_upper {m n r s : ℕ}
    (U : Matrix (Fin m ⊕ Fin n) (Fin r ⊕ Fin s) k) (h : U.toBlocks₂₁ = 0) :
    fromBlocks U.toBlocks₁₁ U.toBlocks₁₂ 0 U.toBlocks₂₂ = U := by
  rw [← h, fromBlocks_toBlocks]

/-- At each arrow, the incidence equation recovers the first and second
marks from the ordered parameters. -/
theorem recover_arrow (hM : ∀ i, (M i).det ≠ 0)
    (hD : ∀ i, toFrame (S i) (T i) (z.C i - x.C i) = fromBlocks 0 (M i) 0 0)
    (i j : Q) (h : i ⟶ j) (he : chartBlock x i j h = chartBlock z i j h) :
    let q := recover x z S T M
    q.firstMark.A i j h = x.A i j h ∧ q.firstMark.B i j h = x.B i j h ∧
      q.upper i j h = x.X i j h ∧ q.secondMark.A i j h = z.A i j h ∧
      q.secondMark.B i j h = z.B i j h := by
  intro q
  obtain ⟨_, ha, hb, hd⟩ := (chartBlock_eq_iff_graphDifference x z i j h).mp he
  let U := toFrame (S i) (S j) (x.A i j h)
  let W := toFrame (T i) (T j) (x.B i j h)
  let Y := toFrame (T i) (S j) (x.X i j h)
  have heA := congrArg (toFrame (S i) (S j)) ha
  have heB := congrArg (toFrame (T i) (T j)) hb
  have heD := congrArg (toFrame (S i) (T j)) hd
  rw [toFrame_add, toFrame_mul _ (T i), hD] at heA
  rw [toFrame_sub, toFrame_mul _ (S j), hD] at heB
  rw [toFrame_mul _ (S j), toFrame_mul _ (T i), hD, hD] at heD
  have hs := ordered_blocks (M i) (M j) (hM i) (hM j) U W Y
  dsimp only [U, W, Y] at hs
  rw [← heA, ← heB] at hs
  obtain ⟨hu, hw, hy, hv, hl⟩ := hs heD
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [firstMark]
    rw [chartBlock_frame]
    exact (congrArg (ofFrame (S i) (S j)) (frame_upper _ hu)).trans (ofFrame_toFrame _ _ _)
  · dsimp only [firstMark]
    rw [chartBlock_frame]
    exact (congrArg (ofFrame (T i) (T j)) (frame_upper _ hw)).trans (ofFrame_toFrame _ _ _)
  · exact (congrArg (ofFrame (T i) (S j)) hy.symm).trans (ofFrame_toFrame _ _ _)
  · dsimp only [secondMark]
    rw [chartBlock_frame]
    exact (congrArg (ofFrame (S i) (S j)) hv.symm).trans (ofFrame_toFrame _ _ _)
  · dsimp only [secondMark]
    rw [chartBlock_frame]
    exact (congrArg (ofFrame (T i) (T j)) hl.symm).trans (ofFrame_toFrame _ _ _)

/-- Two solutions with a difference in standard rank position are covered
by the ordered chart, independently of the position of the first graph. -/
theorem recover_framed (hM : ∀ i, (M i).det ≠ 0)
    (hD : ∀ i, (z.C i - x.C i).submatrix finSumFinEquiv finSumFinEquiv =
      fromRows 1 (T i) * M i * fromCols (-S i) 1)
    (he : chartMap (chartPtEquiv.symm x) = chartMap (chartPtEquiv.symm z)) :
    let q := recover x z S T M
    framedCoords q.firstMark = framedCoords x ∧ framedCoords q.secondMark = framedCoords z := by
  intro q
  have hb : chartBlock x = chartBlock z := flattenBlocks_injective he
  have hD' := fun i ↦ toFrame_difference (S i) (T i) (M i) _ (hD i)
  have hs (i j : Q) (h : i ⟶ j) := recover_arrow x z S T M hM hD' i j h (by rw [hb])
  constructor
  · funext t
    rcases t with t | (t | t) <;> rcases t with ⟨⟨i, j, h⟩, r, s⟩
    · exact congrFun (congrFun (hs i j h).1 r) s
    · exact congrFun (congrFun (hs i j h).2.1 r) s
    · exact congrFun (congrFun (hs i j h).2.2.1 r) s
  · funext t
    rcases t with t | (t | t) <;> rcases t with ⟨⟨i, j, h⟩, r, s⟩
    · exact congrFun (congrFun (hs i j h).2.2.2.1 r) s
    · exact congrFun (congrFun (hs i j h).2.2.2.2 r) s
    · have hX := ((chartBlock_eq_iff_graphDifference x z i j h).mp (by rw [hb])).1
      exact congrFun (congrFun ((hs i j h).2.2.1.trans hX) r) s

end Quiver.RepSpace.OrderedPt
