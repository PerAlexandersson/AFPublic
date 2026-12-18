/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.LinearAlgebra.CechCubeTensor
import AFPublic.Shared.LinearAlgebra.ProductPairing
public import AFPublic.Shared.LinearAlgebra.CechChartLift
import Mathlib.Tactic

/-! # Independent scalar classes obstruct simultaneous local correction -/

public section

namespace CechCube

variable {n : ℕ} {I k F R : Type*} [Field k] [Field F] [Algebra k F]
  [CommRing R] [Algebra k R]

/-- On the product of `n` copies, the sum of `n` independent scalar
classes cannot be corrected everywhere by a choice among `n` fixed
rational vectors. Chart membership is tested in the local rings. -/
theorem no_local_cover [CharZero k] [Finite I] [Nonempty I]
    (e : Fin n → F →ₐ[k] R) (he : Function.Injective (tensorMap e))
    (A : I → Subalgebra k F) (h : I → Fin n → F)
    (hi : ∀ c : Fin n → k, (∃ t : F, ∀ a, (∑ j, c j • h a j) - t ∈ A a) → c = 0)
    (t : Fin n → Fin n → R) :
    ¬ ∀ y : Fin n → I, ∀ m : Ideal (productChart e (A ∘ y)), m.IsMaximal →
      ∃ a : Fin n, ∀ j, ∃ d : productChart e (A ∘ y), d ∉ m ∧
        (d : R) * (t a j - ∑ i, e i (h (y i) j)) ∈ productChart e (A ∘ y) := by
  classical
  intro hl
  have hw (y : Fin n → I) : ∃ w : Fin n → R, (∑ a, w a) = 1 ∧
      ∀ j, (∑ a, w a * t a j) - ∑ i, e i (h (y i) j) ∈ productChart e (A ∘ y) := by
    let B := productChart e (A ∘ y)
    let _ : Algebra B R := B.subtype.toAlgebra
    obtain ⟨w, hw, hr⟩ := exists_affine_lift (R := B) (fun j ↦ ∑ i, e i (h (y i) j)) t (by
      intro m hm
      obtain ⟨a, ha⟩ := hl y m hm
      refine ⟨a, fun j ↦ ?_⟩
      obtain ⟨d, hd, he⟩ := ha j
      exact ⟨d, hd, ⟨_, he⟩, rfl⟩)
    refine ⟨fun a ↦ algebraMap B R (w a), by rw [← map_sum, hw, map_one], fun j ↦ ?_⟩
    obtain ⟨b, hb⟩ := hr j
    rw [hb]
    exact b.property
  choose w hw hr using hw
  exact no_affine_product e he A h hi t w hw hr

end CechCube
