/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.ResidualDifferential
public import AFPublic.Shared.RepresentationTheory.Quiver.SchofieldDeterminant
public import Mathlib.RingTheory.Derivation.Basic
import all AFPublic.Shared.RepresentationTheory.Quiver.CoordinateVelocity

/-! # Vertex velocities obtained by differentiating coordinates -/

public section

namespace Quiver.RepSpace

variable {k Q : Type} [Field k] {a b : Q → ℕ}

/-- Differentiating the coordinates of a vertex map sends its kernel into its range. -/
theorem vertexObstruction_eq_zero_of_coordinate_derivation
    {f g : VertexMaps k Q (fun i ↦ Fin (a i) → k) (fun i ↦ Fin (b i) → k)}
    (δ : Derivation ℤ k k)
    (h : ∀ i, δ (vertexCoords a b k f i) = vertexCoords a b k g i) :
    vertexObstruction f g = 0 := by
  let d (i : Q) := coordinateConnection δ (a i)
  let e (i : Q) := coordinateConnection δ (b i)
  have hg : g = fun i ↦ (d i).diff (e i) (f i) := by
    apply (vertexCoords a b k).injective
    funext t
    rcases t with ⟨i, r, s⟩
    have hz : d i (Pi.single s 1) = 0 := by
      funext u
      by_cases hsu : s = u <;> simp [d, coordinateConnection_apply, hsu, eq_comm]
    have ht := h ⟨i, r, s⟩
    change δ (LinearMap.toMatrix' (f i) r s) = LinearMap.toMatrix' (g i) r s at ht
    change LinearMap.toMatrix' (g i) r s = LinearMap.toMatrix' ((d i).diff (e i) (f i)) r s
    rw [← ht]
    simp only [LinearMap.toMatrix'_apply, Connection.diff_apply, Pi.sub_apply, e,
      coordinateConnection_apply, hz, map_zero, Pi.zero_apply, sub_zero]
  apply (vertexObstruction_eq_zero_iff f g).mpr
  intro i x hx
  refine ⟨-d i x, ?_⟩
  rw [hg]
  simp [LinearMap.mem_ker.mp hx]

end Quiver.RepSpace
