/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SplitDifferentialCoordinates

/-!
# Bases adapted to a kernel and cokernel

Splittings of the quotient maps give bases in which the map is an identity block and the
remaining coordinates are the prescribed kernel and cokernel bases.
-/

public section

namespace LinearMap

open Module

/-- Choose source and target bases making `D` an identity on the image block. The source
kernel vectors and the target quotient coordinates come from the supplied bases. -/
theorem exists_adapted_bases {k V W : Type} [Field k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] {n : ℕ}
    (D : V →ₗ[k] W) (h : Basis (Fin n) k (ker D)) (c : Basis (Fin n) k (W ⧸ range D)) :
    ∃ (b : Basis (Fin (finrank k (range D)) ⊕ Fin n) k V)
      (e : Basis (Fin (finrank k (range D)) ⊕ Fin n) k W),
      toMatrix b e D = Matrix.fromBlocks 1 0 0 0 ∧
      (∀ j, b (Sum.inr j) = (h j).val) ∧
      (∀ i w, e.repr w (Sum.inr i) = c.repr ((range D).mkQ w) i) := by
  let R := range D
  let q := R.mkQ
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (range_eq_top.mpr R.mkQ_surjective)
  have hsection : Function.LeftInverse q s := fun w => LinearMap.congr_fun hs w
  let S := (LinearEquiv.prodComm k R (ker D)).trans D.differentialSourceCoordinates
  let T := (LinearEquiv.prodComm k R (W ⧸ R)).trans
    (D.differentialTargetCoordinates q s hsection (Submodule.ker_mkQ R))
  let a := finBasis k R
  let b := (a.prod h).map S
  let e := (a.prod c).map T
  have hD (x : R × ker D) : T.symm (D (S x)) = (x.1, 0) := by
    apply T.injective
    rw [LinearEquiv.apply_symm_apply]
    exact D.differential_coordinates q s hsection (Submodule.ker_mkQ R) x.2 x.1
  have hS (x : ker D) : S (0, x) = x.val := by
    change x.val + D.differentialRangeSection 0 = x.val
    rw [map_zero, add_zero]
  have hT (w : W) : (T.symm w).2 = q w := rfl
  refine ⟨b, e, ?_, ?_, ?_⟩
  · ext i j
    rw [LinearMap.toMatrix_apply]
    change (a.prod c).repr (T.symm (D (S ((a.prod h) j)))) i = _
    rw [hD]
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
  · intro j
    change S ((a.prod h) (Sum.inr j)) = (h j).val
    simpa only [Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]
      using hS (h j)
  · intro i w
    change (a.prod c).repr (T.symm w) (Sum.inr i) = c.repr (q w) i
    rw [Basis.prod_repr_inr, hT]

end LinearMap
