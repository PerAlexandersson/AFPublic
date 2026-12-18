/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
import AFPublic.Shared.LinearAlgebra.Matrix.RankMinors
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic

/-!
# Coordinate projections injective on a subspace

Let `V` be a subspace of `ι → K` with `ι` finite. We choose a set `J` of `finrank K V`
coordinates such that restricting to the coordinates in `J` is injective on `V`. The same set
of coordinates is injective on every set whose direction space is contained in `V`, in
particular on any set `S` with `V = vectorSpan K S`.

This is the coordinate projection in the proof of the counting bound `prop:count`
(`docs/FlaggedSkewKostka/PROOF.md`, Proposition 3.2).

## Main declarations

* `LatticeCount.coordProj J`: restriction of a vector to the coordinates in `J`.
* `LatticeCount.exists_coordProj_injective`: a subspace has `finrank` many coordinates whose
  restriction is injective on it.
* `LatticeCount.exists_injOn_coordProj`: the same for a set, with the dimension of its
  `vectorSpan`.

## Implementation notes

We choose a basis of `V` and apply the nonzero-minor theorem to its coordinate matrix.
The columns of an invertible maximal minor give the required coordinates.
-/

@[expose] public section

open Module

namespace LatticeCount

variable {K ι : Type*} [Field K]

/-- Restriction of a vector `x : ι → K` to the coordinates in a finite set `J`. -/
def coordProj (J : Finset ι) : (ι → K) →ₗ[K] (J → K) :=
  LinearMap.funLeft K K (Subtype.val : J → ι)

/-- The coordinate projection evaluates the vector at the chosen coordinates. -/
@[simp]
theorem coordProj_apply (J : Finset ι) (x : ι → K) (j : J) : coordProj J x j = x j := rfl

end LatticeCount

end

public section

open Module

namespace LatticeCount

variable {K ι : Type*} [Field K]

variable [Finite ι]

/-- A subspace `V` of `ι → K` has a set `J` of `finrank K V` coordinates such that the
coordinate projection to `J` is injective on `V`. -/
theorem exists_coordProj_injective (V : Submodule K (ι → K)) :
    ∃ J : Finset ι, J.card = finrank K V ∧
      Function.Injective ((coordProj J).domRestrict V) := by
  classical
  have := Fintype.ofFinite ι
  let b := Module.finBasis K V
  let A : Matrix (Fin (finrank K V)) ι K := fun i j => (b i).val j
  have hA : LinearIndependent K A.row :=
    b.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  obtain ⟨e, he⟩ :=
    Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp hA
  let J := Finset.univ.map e
  let f := (coordProj J).domRestrict V
  have hli : LinearIndependent K (fun i => f (b i)) := by
    apply LinearIndependent.of_comp
      (LinearMap.funLeft K K (fun i => (⟨e i, Finset.mem_map.mpr
        ⟨i, Finset.mem_univ _, rfl⟩⟩ : J)))
    exact Matrix.linearIndependent_rows_of_det_ne_zero he
  refine ⟨J, by simp [J], ?_⟩
  simpa only [b.constr_self] using b.injective_constr_of_linearIndependent (R₂ := K) hli

/-- A set `S ⊆ ι → K` with `d`-dimensional direction space `vectorSpan K S` has a set `J` of
`d` coordinates such that the coordinate projection to `J` is injective on `S`. -/
theorem exists_injOn_coordProj (S : Set (ι → K)) :
    ∃ J : Finset ι, J.card = finrank K (vectorSpan K S) ∧ Set.InjOn (coordProj J) S := by
  obtain ⟨J, hJ, hinj⟩ := exists_coordProj_injective (vectorSpan K S)
  refine ⟨J, hJ, fun x hx y hy hxy => ?_⟩
  have hmem : x - y ∈ vectorSpan K S := vsub_mem_vectorSpan K hx hy
  have h0 : (coordProj J).domRestrict (vectorSpan K S) ⟨x - y, hmem⟩ = 0 := by
    simp [LinearMap.domRestrict_apply, map_sub, hxy]
  have := hinj (h0.trans (map_zero _).symm)
  exact sub_eq_zero.mp (congrArg Subtype.val this)

end LatticeCount
