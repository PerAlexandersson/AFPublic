/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.AbsoluteConstants
public import AFPublic.Shared.RingTheory.Derivation.ConstantDisjoint
public import AFPublic.Shared.RingTheory.Derivation.FixedGeneration

/-! # A model of the function field over the common constants -/

public section

namespace Derivation

/-- If the coordinates of a function field are fixed under a family of coefficient
derivations, they generate a finitely generated model over the common constants.
Linear disjointness ensures that extending constants introduces no new relations. -/
theorem exists_constant_model {C F I σ : Type} [Field C] [CharZero C] [IsAlgClosed C]
    [Field F] [Algebra C F] [Finite σ] (δ : I → Derivation ℤ F F)
    (φ : MvPolynomial σ C →+* F) (hC : ∀ c, φ (MvPolynomial.C c) = algebraMap C F c)
    (hφ : ∀ x : F, ∃ a b, φ b ≠ 0 ∧ φ b * x = φ a)
    (hδ : ∀ i, (∀ j, δ i (φ (MvPolynomial.X j)) = 0) ∧
      ∃ d : Derivation ℤ C C, ∀ a, δ i (algebraMap C F a) = algebraMap C F (d a)) :
    ∃ B : IntermediateField ℚ C, IsAlgClosed B ∧
      (∀ x : C, x ∈ B ↔ ∀ i, δ i (algebraMap C F x) = 0) ∧
      let S := Set.range fun j ↦ φ (MvPolynomial.X j)
      let A := IntermediateField.adjoin B S
      A.FG ∧ A.LinearDisjoint C ∧ (∀ i, ∀ x ∈ A, δ i x = 0) ∧
        IntermediateField.adjoin C S = ⊤ := by
  choose d hd using fun i ↦ (hδ i).2
  obtain ⟨B, hclosed, hB⟩ := exists_absolute_constants d
  have hb (x : C) : x ∈ B ↔ ∀ i, δ i (algebraMap C F x) = 0 := by
    simp only [hB, hd, map_eq_zero]
  have hbase (i : I) (x : B) : δ i (algebraMap B F x) = 0 := by
    rw [IsScalarTower.algebraMap_apply B C F]
    exact (hb x).mp x.property i
  obtain ⟨ha, htop⟩ := fixed_generation δ hbase φ hC hφ fun i ↦ (hδ i).1
  refine ⟨B, hclosed, hb, IntermediateField.fg_adjoin_of_finite (Set.finite_range _),
    linearDisjoint_of_constants d δ hd ?_ _ ha, ha, htop⟩
  exact fun x hx ↦ ⟨⟨x, (hB x).mpr hx⟩, rfl⟩

end Derivation
