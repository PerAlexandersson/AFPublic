/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Chart
public import AFPublic.Shared.RepresentationTheory.Quiver.GenericHomExt
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Differential
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GeneralRank

/-! # Comparing two graph coordinates of the same representation -/

public section

namespace Quiver.RepSpace

open Matrix

variable {Q : Type} [Quiver.{0} Q] {a b : Q → ℕ} {R : Type} [CommRing R]

private def graphShear {n m : ℕ} (C : Matrix (Fin m) (Fin n) R) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) R :=
  fromBlocks 1 0 C 1

private theorem graphShear_mul {n m : ℕ} (C D : Matrix (Fin m) (Fin n) R) :
    graphShear C * graphShear D = graphShear (C + D) := by
  simp [graphShear, fromBlocks_multiply]

private theorem conj_chartBlock_graphDifference (p q : ChartPt a b R) (i j : Q) (h : i ⟶ j) :
    let D := fun v ↦ q.C v - p.C v
    graphShear (-q.C j) * chartBlock p i j h * graphShear (q.C i) =
      fromBlocks (p.A i j h + p.X i j h * D i) (p.X i j h)
        (p.B i j h * D i - D j * (p.A i j h + p.X i j h * D i))
        (p.B i j h - D j * p.X i j h) := by
  intro D
  calc
    _ = (graphShear (-q.C j) * graphShear (p.C j)) *
          fromBlocks (p.A i j h) (p.X i j h) 0 (p.B i j h) *
            (graphShear (-p.C i) * graphShear (q.C i)) := by
      rw [chartBlock_eq_mul]
      simp only [graphShear, Matrix.mul_assoc]
    _ = _ := by
      have hj : -q.C j + p.C j = -D j := by
        change -q.C j + p.C j = -(q.C j - p.C j)
        rw [neg_sub, sub_eq_add_neg, add_comm]
      have hi : -p.C i + q.C i = D i := by
        change -p.C i + q.C i = q.C i - p.C i
        rw [sub_eq_add_neg, add_comm]
      rw [graphShear_mul, graphShear_mul, hj, hi, Matrix.mul_assoc]
      simp [graphShear, fromBlocks_multiply, Matrix.neg_mul, sub_eq_add_neg, add_comm]

/-- Changing the graph while preserving the ambient block fixes the upper arrow, adjusts
both diagonal arrows, and imposes one equation on the difference of the graph maps. -/
theorem chartBlock_eq_iff_graphDifference (p q : ChartPt a b R) (i j : Q) (h : i ⟶ j) :
    let D := fun v ↦ q.C v - p.C v
    chartBlock p i j h = chartBlock q i j h ↔
      p.X i j h = q.X i j h ∧ q.A i j h = p.A i j h + p.X i j h * D i ∧
        q.B i j h = p.B i j h - D j * p.X i j h ∧ D j * q.A i j h = p.B i j h * D i := by
  let conj (M : Matrix (Fin (a j) ⊕ Fin (b j)) (Fin (a i) ⊕ Fin (b i)) R) :=
    graphShear (-q.C j) * M * graphShear (q.C i)
  have hinj : Function.Injective conj := by
    have hcancel (M : Matrix (Fin (a j) ⊕ Fin (b j)) (Fin (a i) ⊕ Fin (b i)) R) :
        graphShear (q.C j) * conj M * graphShear (-q.C i) = M := by
      calc
        _ = (graphShear (q.C j) * graphShear (-q.C j)) * M *
            (graphShear (q.C i) * graphShear (-q.C i)) := by
          simp only [conj, Matrix.mul_assoc]
        _ = M := by
          rw [graphShear_mul, graphShear_mul]
          simp [graphShear]
    intro M N he
    rw [← hcancel M, ← hcancel N, he]
  intro D
  rw [← hinj.eq_iff (a := chartBlock p i j h) (b := chartBlock q i j h)]
  unfold conj
  rw [conj_chartBlock_graphDifference p q, conj_chartBlock_graphDifference q q]
  simp only [sub_self, Matrix.mul_zero, Matrix.zero_mul, sub_zero, add_zero, fromBlocks_inj]
  constructor
  · rintro ⟨hA, hX, hD, hB⟩
    refine ⟨hX, hA.symm, hB.symm, ?_⟩
    rw [← hA]
    exact (sub_eq_zero.mp hD).symm
  · rintro ⟨hX, hA, hB, hD⟩
    refine ⟨hA.symm, hX, sub_eq_zero.mpr ?_, hB.symm⟩
    rwa [← hA, eq_comm]

/-- The ambient representation and the graph together determine all chart parameters. -/
theorem chartPt_eq_of_chartMap_of_C (x y : ChartVar a b → R) (h : chartMap x = chartMap y)
    (hc : (chartPtEquiv x).C = (chartPtEquiv y).C) : x = y := by
  let p := chartPtEquiv x
  let q := chartPtEquiv y
  have he : chartBlock p = chartBlock q := flattenBlocks_injective h
  have hC : q.C = p.C := hc.symm
  have hblocks (i j : Q) (g : i ⟶ j) :
      p.A i j g = q.A i j g ∧ p.B i j g = q.B i j g ∧ p.X i j g = q.X i j g := by
    obtain ⟨hX, hA, hB, _⟩ := (chartBlock_eq_iff_graphDifference p q i j g).mp
      (congrFun (congrFun (congrFun he i) j) g)
    refine ⟨?_, ?_, hX⟩
    · simpa only [hC, sub_self, Matrix.mul_zero, add_zero] using hA.symm
    · simpa only [hC, sub_self, Matrix.zero_mul, sub_zero] using hB.symm
  apply chartPtEquiv.injective
  change p = q
  exact ChartPt.ext hc (funext fun i ↦ funext fun j ↦ funext fun g ↦ (hblocks i j g).1)
    (funext fun i ↦ funext fun j ↦ funext fun g ↦ (hblocks i j g).2.1)
    (funext fun i ↦ funext fun j ↦ funext fun g ↦ (hblocks i j g).2.2)

/-- The difference of two distinct graphs over the same ambient representation is a
nonzero element of the Hom kernel for the first source and the second quotient. -/
theorem graph_difference_kernel {k : Type} [Field k] [Fintype Q] (x y : ChartVar a b → k)
    (h : chartMap x = chartMap y) (hne : x ≠ y) :
    let z := Sum.elim (fun i ↦ x (.inr (.inl i))) (fun i ↦ y (.inr (.inr (.inl i))))
    let d : VIdx a b → k := fun i ↦
      ((chartPtEquiv y).C i.1 - (chartPtEquiv x).C i.1) i.2.1 i.2.2
    d ≠ 0 ∧ (AlgebraicGeometry.evalMatrix (homDifferentialPoly a b k) z).mulVec d = 0 := by
  intro z d
  let p := chartPtEquiv x
  let q := chartPtEquiv y
  have he : chartBlock q = chartBlock p := flattenBlocks_injective h.symm
  refine ⟨?_, (kernelPoint_iff z d).2 ?_⟩
  · intro hd
    apply hne
    apply chartPt_eq_of_chartMap_of_C x y h
    funext i
    refine Matrix.ext fun r s ↦ ?_
    exact (sub_eq_zero.mp (congrFun hd ⟨i, r, s⟩)).symm
  · apply (mem_homSpace _ _ _).2
    intro i j e
    change (Matrix.toLin' (q.B i j e)).comp (Matrix.toLin' (q.C i - p.C i)) =
      (Matrix.toLin' (q.C j - p.C j)).comp (Matrix.toLin' (p.A i j e))
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul]
    have hD := ((chartBlock_eq_iff_graphDifference q p i j e).mp
      (congrFun (congrFun (congrFun he i) j) e)).2.2.2
    change (p.C j - q.C j) * p.A i j e = q.B i j e * (p.C i - q.C i) at hD
    have hneg (v : Q) : p.C v - q.C v = -(q.C v - p.C v) := (neg_sub _ _).symm
    rw [hneg i, hneg j, Matrix.mul_neg, Matrix.neg_mul, neg_inj] at hD
    exact congrArg Matrix.toLin' hD.symm

end Quiver.RepSpace
