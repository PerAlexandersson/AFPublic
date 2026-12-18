/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.BasedExtension
import Mathlib.Tactic

/-!
# An invertible complement to two based tests

In `local-extension-blocks-and-residues`, remove all other tests at
once by taking the sum of perpendicular sources.
-/

public section

namespace StretchedLRFiniteness.Skeleton.TestDecomposition

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction MvPolynomial

private theorem perpendicular_sum {k : Type} [Field k] {p : Pair} (D : TestDecomposition p)
    (B : CoordRep k p.quiver.Vertex p.target) (s : Finset (Fin D.count))
    (hs : ∀ l ∈ s, ∃ U : CoordRep k p.quiver.Vertex (D.dimension l),
      schofieldDet (D.test l).indexing U B ≠ 0) :
    let a := ∑ l ∈ s, D.dimension l
    ∃ (τ : AIdx a p.target ≃ VIdx a p.target) (U : CoordRep k p.quiver.Vertex a),
      schofieldDet τ U B ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have : IsEmpty (AIdx 0 p.target) := ⟨fun a ↦ Fin.elim0 a.2.2⟩
    have : IsEmpty (VIdx 0 p.target) := ⟨fun a ↦ Fin.elim0 a.2.2⟩
    refine ⟨Equiv.equivOfIsEmpty _ _, 0, ?_⟩
    rw [schofieldDet, Matrix.det_isEmpty]
    exact one_ne_zero
  | @insert l s hl ih =>
    obtain ⟨U, hU⟩ := hs l (Finset.mem_insert_self _ _)
    obtain ⟨τ, V, hV⟩ := ih (fun m hm ↦ hs m (Finset.mem_insert_of_mem hm))
    let a := ∑ m ∈ s, D.dimension m
    let e := (arrowSumLeftEquiv (D.dimension l) a p.target).trans
      ((Equiv.sumCongr (D.test l).indexing τ).trans
        (vertexSumLeftEquiv (D.dimension l) a p.target).symm)
    rw [Finset.sum_insert hl]
    refine ⟨e, coordProd U V, ?_⟩
    obtain ⟨ε, hε⟩ := schofieldDet_prod_left (k := k) e (D.test l).indexing τ
    rw [hε]
    intro hz
    apply mul_ne_zero hU hV
    simpa only [inv_smul_smul, smul_zero] using congrArg (ε⁻¹ • ·) hz

variable {p : Pair} (D : TestDecomposition p)
  {k : Type} [Field k] [Algebra ℂ k] [IsAlgClosed k]
variable {i j : Fin D.count} {B : CoordRep k p.quiver.Vertex p.target}
  (hij : i ≠ j)
  (hi : ∀ f ∈ D.testSections k i, eval (arrowCoords p.target p.target k B) f = 0)
  (hj : ∀ g ∈ D.testSections k j, eval (arrowCoords p.target p.target k B) g = 0)

include hij hi hj

variable {L : Type} [Field L] [CharZero L] [Algebra ℂ L] [Algebra L k]
  [IsScalarTower ℂ L k] {A : CoordRep k p.quiver.Vertex p.source}
  {ι : Type} [Fintype ι] {d : ι → RepVar p.target}
  (ha : AlgebraicIndependent L (arrowCoords p.source p.source k A))
  (hb : Set.range (arrowCoords p.target p.target k B) ⊆ Set.range (algebraMap L k))
  (hd : AlgebraicIndependent ℂ (arrowCoords p.target p.target k B ∘ d))
  (hc : Fintype.card (RepVar p.target) ≤ Fintype.card ι + 2)
  (h : SubquotientNonneg A B)

include ha hb hd hc h

/-- The remaining test dimensions add up to a dimension with an invertible
differential at the given target. -/
theorem exists_invertible_complement :
    ∃ (a : p.quiver.Vertex → ℕ) (τ : AIdx a p.target ≃ VIdx a p.target)
      (U : CoordRep k p.quiver.Vertex a),
      D.dimension i + D.dimension j + a = p.source ∧ schofieldDet τ U B ≠ 0 := by
  let s := Finset.univ.erase i
  have hj' : j ∈ s := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  have hs (l : Fin D.count) (hl : l ∈ s.erase j) :
      ∃ U : CoordRep k p.quiver.Vertex (D.dimension l),
        schofieldDet (D.test l).indexing U B ≠ 0 := by
    obtain ⟨hlj, hl'⟩ := Finset.mem_erase.mp hl
    have hli := (Finset.mem_erase.mp hl').1
    obtain ⟨_, ⟨V, rfl⟩, hv⟩ :=
      D.exists_nonvanishing_test_of_common_base hij hi hj ha hb hd hc h l hli hlj
    change eval _ (map _ (schofieldPolyRight (D.test l).indexing V)) ≠ 0 at hv
    rw [map_schofieldPolyRight] at hv
    exact ⟨_, (eval_schofieldPolyRight _ _ B).symm.trans_ne hv⟩
  obtain ⟨τ, U, hu⟩ := perpendicular_sum D B (s.erase j) hs
  refine ⟨_, τ, U, ?_, hu⟩
  rw [add_assoc, Finset.add_sum_erase s D.dimension hj']
  change D.dimension i + ∑ l ∈ Finset.univ.erase i, D.dimension l = p.source
  rw [Finset.add_sum_erase Finset.univ D.dimension (Finset.mem_univ _)]
  funext v
  rw [Finset.sum_apply]
  exact D.dimension_sum v

end StretchedLRFiniteness.Skeleton.TestDecomposition
