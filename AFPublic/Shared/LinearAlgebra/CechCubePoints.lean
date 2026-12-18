/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.LinearAlgebra.CechCubeTensor
public import AFPublic.Shared.RingTheory.LocalEvaluation
import AFPublic.Shared.LinearAlgebra.CechCubeFiniteType

/-! # Closed points and the factors of a product chart -/

public section

namespace CechCube

/-- At each maximal ideal the local evaluation on the whole product induces
a compatible tuple of evaluations on the factors. -/
theorem product_point {K F R : Type} [Field K] [IsAlgClosed K] [Field F] [Field R]
    [Algebra K F] [Algebra K R] {n : ℕ} (e : Fin n → F →ₐ[K] R)
    (A : Fin n → Subalgebra K F) [∀ i, Algebra.FiniteType K (A i)]
    (m : Ideal (productChart e A)) (hm : m.IsMaximal) :
    ∃ (B : Subalgebra K R) (ρ : B →ₐ[K] K) (y : ∀ i, A i →ₐ[K] K),
      (∀ r : B, ∃ b : productChart e A, b ∉ m ∧ (b : R) * (r : R) ∈ productChart e A) ∧
      (∀ r, ρ r ≠ 0 → IsUnit r) ∧
      ∀ i (a : A i), ∃ b : B, (b : R) = e i a ∧ ρ b = y i a := by
  let C := Algebra.adjoin K (pureProducts e A : Set R)
  have : Algebra.FiniteType K C := product_finiteType e A
  obtain ⟨B, ρ, hC, hB, hρ, _⟩ := local_evaluation C m hm
  let f (i : Fin n) : A i →ₐ[K] B :=
    ((e i).comp (A i).val).codRestrict B fun a ↦ hC (mem_productChart e i a.property)
  exact ⟨B, ρ, fun i ↦ ρ.comp (f i), hB, hρ, fun i a ↦ ⟨f i a, rfl, rfl⟩⟩

end CechCube
