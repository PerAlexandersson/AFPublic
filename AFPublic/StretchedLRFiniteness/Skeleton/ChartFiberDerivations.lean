/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ChartFiberCoordinates
public import Mathlib.LinearAlgebra.Dimension.Finrank
import AFPublic.Shared.RingTheory.Derivation.CommonConstants
import AFPublic.Shared.LinearAlgebra.Matrix.CorankOneRows
import AFPublic.Shared.RingTheory.Derivation.IndependentValues
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Derivation rank on the target fiber

Take the simultaneous constants after adjoining graph and frame
coordinates. Derivations fixing the target certify independence of all
but one source coordinate once their values span a space of codimension
at most one.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace MvPolynomial

private theorem span_on_complement {L ι δ : Type} [Field L]
    (v : δ → ι → L) (j : ι)
    (hs : ∀ u : ({i : ι // i ≠ j} → L), ∃ w ∈ Submodule.span L (Set.range v),
      ∀ i : {i : ι // i ≠ j}, w i.val = u i) :
    ∀ u : ({i : ι // i ≠ j} → L),
      u ∈ Submodule.span L (Set.range fun t (i : {i : ι // i ≠ j}) => v t i.val) := by
  intro u
  obtain ⟨w, hw, he⟩ := hs u
  let f := LinearMap.funLeft L L (Subtype.val (p := fun i : ι => i ≠ j))
  rw [← show f w = u from funext he]
  have hm := Submodule.apply_mem_span_image_of_mem_span f hw
  rw [← Set.range_comp] at hm
  exact hm

variable {Q : FiniteAcyclicQuiver} {a c : Q.Vertex → ℕ}

local notation "R" => ChartDiagonalField ℂ a c
local notation "P" => MvPolynomial (AIdx c a) R
local notation "Ω" => FractionRing P
local notation "ρ" => algebraMap P Ω

/-- Derivations fixing the target and spanning all but one source direction
suffice. Their restrictions to the extension chart must fix the extension
variables and have degree at most one on diagonal coefficients. -/
theorem ChartFiberCoordinates.of_derivations
    {L δ : Type} [Field L] [Algebra ℂ L] [Nonempty (RepVar a)]
    (φ : Ω →+* L) (D : δ → Derivation ℂ Ω Ω) (E : δ → Derivation ℂ L L)
    (hD : ∀ t z, E t (φ z) = φ (D t z))
    (hd : ∀ j (r : R), ∃ q : P, q.totalDegree ≤ 1 ∧ D j (ρ (C r)) = ρ q)
    (hZ : ∀ j (i : AIdx c a), D j (ρ (X i)) = 0)
    (y : RepVar (a + c) → L) (hy : AlgebraicIndependent ℂ y)
    (hfix : ∀ t i, E t (y i) = 0)
    (x : RepVar a → L)
    (hr : Nat.card (RepVar a) ≤ Module.finrank L
      (Submodule.span L (Set.range fun t i => E t (x i))) + 1)
    (ht : ∀ g ∈ semiInvariants ℂ (a + c) (eulerWeightLeft a),
      φ (ρ (chartExtensionRestriction ℂ a c g)) = aeval y g)
    (u : L) (hs : ∀ f ∈ semiInvariants ℂ a (eulerWeightRight (a + c)),
      aeval x f = u * φ (ρ (C (aeval (diagonalSource ℂ a c) f)))) :
    ChartFiberCoordinates a c := by
  classical
  let F := Derivation.commonConstants E
  obtain ⟨v, hv, he⟩ := Derivation.algebraicIndependent_commonConstants_lift E y hy hfix
  let _ := Fintype.ofFinite (RepVar a)
  rw [Nat.card_eq_fintype_card] at hr
  obtain ⟨j, hj⟩ := Submodule.exists_surjective_complement _ hr
  refine ⟨δ, D, hd, hZ, F, L, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, φ, v, x, j, u, ?_, hv, ?_, ?_, hs⟩
  · intro z
    constructor
    · intro hz
      have hm : φ z ∈ F := (Derivation.mem_commonConstants E _).mpr fun t => by
        rw [hD, hz, map_zero]
      exact ⟨⟨φ z, hm⟩, rfl⟩
    · rintro ⟨r, hr⟩ t
      apply φ.injective
      rw [← hD, hr, map_zero]
      exact (Derivation.mem_commonConstants E _).mp r.property t
  · apply Derivation.algebraicIndependent_of_span_values E
    · intro t r
      exact (Derivation.mem_commonConstants E _).mp r.property t
    · exact span_on_complement (fun t i => E t (x i)) j hj
  · intro g hg
    rw [ht g hg, map_aeval, ← IsScalarTower.algebraMap_eq ℂ F L, funext he]
    rfl

end StretchedLRFiniteness.Skeleton
