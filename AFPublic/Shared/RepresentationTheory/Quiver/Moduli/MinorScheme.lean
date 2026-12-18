/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.MvPolynomial.DeterminantalIdeal
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.Tactic

/-!
# Determinantal closed subschemes in principal affine opens

## Main declarations

* `minorIdeal`: specialization of Mathlib's generic determinantal ideal.
* `minorIdeal_le_ker_iff`: its universal property over arbitrary commutative rings.
* `minorIdeal_map`: coefficient change preserves the full determinantal ideal.
* `principalMinorScheme`: the closed subscheme of `Spec R[1/s]` cut out by minors.
* `principalMinorι`: its closed immersion into the principal open.

Source: fine-model roadmap, Step 3. This module constructs the scheme structure, not merely
its closed points. Identifying this scheme with a normalized quiver orbit is a further theorem.
Zero minors generate the unit ideal, while minors larger than the row set generate zero.
-/

public section

noncomputable section

namespace Quiver.RepSpace.Moduli

open AlgebraicGeometry CategoryTheory

universe u

variable {R S m n : Type u} [CommRing R] [CommRing S]

/-- The ideal of minors of a matrix, obtained by specializing the existing generic ideal. -/
@[expose] def minorIdeal (A : Matrix m n R) (d : ℕ) : Ideal R :=
  Ideal.map (MvPolynomial.aeval (fun ij : m × n ↦ A ij.1 ij.2)).toRingHom
    (MvPolynomial.determinantalIdeal R m n (Fin d))

/-- A ring ideal contains the determinantal ideal exactly when it contains every minor. -/
theorem minorIdeal_le_iff (A : Matrix m n R) (d : ℕ) (I : Ideal R) :
    minorIdeal A d ≤ I ↔
      ∀ (row : Fin d → m) (col : Fin d → n), Matrix.det (A.submatrix row col) ∈ I := by
  rw [minorIdeal, Ideal.map_le_iff_le_comap, MvPolynomial.determinantalIdeal_le_iff]
  simp only [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Matrix.aeval_mvPolynomialMinor]

/-- Each specialized minor belongs to the ideal, with repetitions permitted. -/
theorem det_submatrix_mem_minorIdeal (A : Matrix m n R) (d : ℕ)
    (row : Fin d → m) (col : Fin d → n) :
    Matrix.det (A.submatrix row col) ∈ minorIdeal A d :=
  (minorIdeal_le_iff A d (minorIdeal A d)).mp le_rfl row col

/-- The universal property retains nilpotents: every minor must vanish in the value ring. -/
theorem minorIdeal_le_ker_iff (A : Matrix m n R) (d : ℕ) (f : R →+* S) :
    minorIdeal A d ≤ RingHom.ker f ↔
      ∀ (row : Fin d → m) (col : Fin d → n),
        Matrix.det ((A.map f).submatrix row col) = 0 := by
  rw [minorIdeal_le_iff]
  simp only [RingHom.mem_ker, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.submatrix_map]

/-- Formation of the full determinantal ideal commutes with arbitrary coefficient change. -/
theorem minorIdeal_map (A : Matrix m n R) (d : ℕ) (f : R →+* S) :
    minorIdeal (A.map f) d = Ideal.map f (minorIdeal A d) := by
  apply le_antisymm
  · apply (minorIdeal_le_iff _ _ _).mpr
    intro row col
    have h := Ideal.mem_map_of_mem f (det_submatrix_mem_minorIdeal A d row col)
    simpa only [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.submatrix_map] using h
  · rw [Ideal.map_le_iff_le_comap, minorIdeal_le_iff]
    intro row col
    change f (Matrix.det (A.submatrix row col)) ∈ minorIdeal (A.map f) d
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map]
    exact det_submatrix_mem_minorIdeal _ _ _ _

/-- The empty minor is one, even when both matrix index sets are empty. -/
@[simp] theorem minorIdeal_zero (A : Matrix m n R) : minorIdeal A 0 = ⊤ := by
  apply Ideal.eq_top_of_isUnit_mem _ ?_ isUnit_one
  simpa only [Matrix.det_isEmpty] using det_submatrix_mem_minorIdeal A 0
    (Fin.elim0 : Fin 0 → m) (Fin.elim0 : Fin 0 → n)

/-- Too few rows forces every minor to have repeated rows and hence vanish. -/
theorem minorIdeal_eq_bot_of_card_lt [Fintype m] (A : Matrix m n R) (d : ℕ)
    (hd : Fintype.card m < d) : minorIdeal A d = ⊥ := by
  apply le_antisymm ?_ bot_le
  apply (minorIdeal_le_iff _ _ _).mpr
  intro row col
  have hn : ¬ Function.Injective row := by
    intro h
    have hc := Fintype.card_le_of_injective row h
    simp only [Fintype.card_fin] at hc
    lia
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hn
  change Matrix.det (A.submatrix row col) = 0
  apply Matrix.det_zero_of_row_eq hne
  funext l
  change A (row i) (col l) = A (row j) (col l)
  rw [hij]

variable (R) in
/-- The principal affine open represented by the actual localization. -/
abbrev principalScheme (s : R) : Scheme := Spec (.of (Localization.Away s))

/-- The canonical open immersion from a principal localization. -/
@[expose] def principalι (s : R) : principalScheme R s ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away s)))

instance (s : R) : IsOpenImmersion (principalι s) := by
  unfold principalι
  infer_instance

/-- The determinantal closed subscheme inside the principal open, with its full ideal. -/
abbrev principalMinorScheme (s : R) (A : Matrix m n R) (d : ℕ) : Scheme :=
  Spec (.of (Localization.Away s ⧸ minorIdeal (A.map (algebraMap R _)) d))

/-- The defining closed immersion into the principal open. -/
@[expose] def principalMinorι (s : R) (A : Matrix m n R) (d : ℕ) :
    principalMinorScheme s A d ⟶ principalScheme R s :=
  Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.mk (minorIdeal (A.map (algebraMap R (Localization.Away s))) d)))

instance (s : R) (A : Matrix m n R) (d : ℕ) :
    IsClosedImmersion (principalMinorι s A d) := by
  exact IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- The inclusion into the ambient affine scheme factors through the principal open. -/
@[expose] def principalMinorToSpec (s : R) (A : Matrix m n R) (d : ℕ) :
    principalMinorScheme s A d ⟶ Spec (.of R) :=
  principalMinorι s A d ≫ principalι s

/-- Factoring a localization-valued point through the closed scheme imposes exactly the minors. -/
theorem principalMinor_lift_iff (s : R) (A : Matrix m n R) (d : ℕ)
    (f : Localization.Away s →+* S) :
    minorIdeal (A.map (algebraMap R (Localization.Away s))) d ≤ RingHom.ker f ↔
      ∀ (row : Fin d → m) (col : Fin d → n),
        Matrix.det ((A.map (f.comp (algebraMap R _))).submatrix row col) = 0 := by
  simpa only [Matrix.map_map, RingHom.coe_comp] using
    minorIdeal_le_ker_iff (A.map (algebraMap R (Localization.Away s))) d f

end Quiver.RepSpace.Moduli
