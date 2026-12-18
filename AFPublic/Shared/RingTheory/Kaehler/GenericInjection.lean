/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Smooth.Basic

import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Field
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.Smooth

/-! # Injection of differentials at the generic point -/

public section

namespace KaehlerDifferential

/-- The Kähler differentials of a formally smooth domain embed into those of its fraction field. -/
theorem generic_injective (K A F : Type) [Field K] [CommRing A] [IsDomain A] [Field F]
    [Algebra K A] [Algebra K F] [Algebra A F] [IsScalarTower K A F] [IsFractionRing A F]
    [Algebra.FormallySmooth K A] : Function.Injective (map K K A F) := by
  let : IsLocalizedModule (nonZeroDivisors A) (map K K A F) :=
    isLocalizedModule_map K A F (nonZeroDivisors A)
  exact (IsLocalizedModule.injective_iff_isRegular (nonZeroDivisors A) (map K K A F)).mpr
    fun a ↦ Module.Flat.isSMulRegular_of_nonZeroDivisors a.property

/-- An essentially finite type regular local algebra over a characteristic-zero field
has torsion-free differentials, which can be tested at the generic point. -/
theorem generic_injective_of_isRegularLocalRing (K A F : Type) [Field K] [CharZero K]
    [CommRing A] [IsRegularLocalRing A] [Field F] [Algebra K A] [Algebra K F] [Algebra A F]
    [IsScalarTower K A F] [IsFractionRing A F] [Algebra.EssFiniteType K A] :
    Function.Injective (map K K A F) := by
  let : Algebra.EssFiniteType K (IsLocalRing.ResidueField A) :=
    Algebra.EssFiniteType.of_surjective (IsScalarTower.toAlgHom K A (IsLocalRing.ResidueField A))
      IsLocalRing.residue_surjective
  let : Algebra.FormallySmooth K A := TauCeti.formallySmooth_of_isRegularLocalRing
  exact generic_injective K A F

end KaehlerDifferential
