/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.Tactic

/-! # Injective pullback of differentials between characteristic-zero function fields -/

public section

namespace KaehlerDifferential

open scoped TensorProduct

/-- Formal smoothness of the upper extension kills the preceding cotangent homology. -/
theorem mapBaseChange_injective_of_formallySmooth
    (R A B : Type*) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Algebra.FormallySmooth A B] : Function.Injective (mapBaseChange R A B) := by
  apply LinearMap.ker_eq_bot.mp
  have hz : Algebra.H1Cotangent.δ R A B = 0 := Subsingleton.elim _ _
  have he := LinearMap.exact_iff.mp (Algebra.H1Cotangent.exact_δ_mapBaseChange R A B)
  rwa [hz, LinearMap.range_zero] at he

/-- The pullback of differentials stays injective after extending scalars along
any field extension in characteristic zero, even of infinite transcendence degree. -/
theorem mapBaseChange_injective_of_charZero_field
    (k K L : Type*) [Field k] [Field K] [Field L] [CharZero K]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L] :
    Function.Injective (mapBaseChange k K L) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K L
  let : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range ((↑) : s → L))) L :=
    hs.isAlgebraic_field
  let : Algebra.FormallySmooth K L :=
    Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1
  exact mapBaseChange_injective_of_formallySmooth k K L

/-- The finite type specialization for function fields. -/
theorem mapBaseChange_injective_of_charZero
    (k K L : Type*) [Field k] [Field K] [Field L] [CharZero K]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [Algebra.EssFiniteType K L] : Function.Injective (mapBaseChange k K L) := by
  exact mapBaseChange_injective_of_charZero_field k K L

/-- Injectivity before scalar extension follows from faithful flatness of a field extension. -/
theorem map_injective_of_charZero
    (k K L : Type*) [Field k] [Field K] [Field L] [CharZero K]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [Algebra.EssFiniteType K L] : Function.Injective (map k k K L) := by
  intro x y hxy
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := K) (B := L) Ω[K⁄k]
  apply mapBaseChange_injective_of_charZero k K L
  change mapBaseChange k K L (1 ⊗ₜ[K] x) = mapBaseChange k K L (1 ⊗ₜ[K] y)
  simpa only [mapBaseChange_tmul, one_smul] using hxy

end KaehlerDifferential
