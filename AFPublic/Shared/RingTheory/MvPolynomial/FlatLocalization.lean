/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.Tactic

/-! # Further localization of a flat polynomial chart -/

public section

namespace RingHom.Flat

/-- Flatness on a principal open persists on every further localization. -/
theorem of_localizationAway {A S L : Type*} [CommRing A] [CommRing S] [CommRing L]
    (f : A →+* S) (r : S) (N : Submonoid S) [Algebra S L] [IsLocalization N L]
    (hr : r ∈ N)
    (hf : ((algebraMap S (Localization.Away r)).comp f).Flat) :
    ((algebraMap S L).comp f).Flat := by
  let M := Submonoid.powers r
  have hMN : M ≤ N := Submonoid.powers_le.mpr hr
  let _ := IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.Away r) L M N hMN
  let _ := IsLocalization.localization_isScalarTower_of_submonoid_le
    (Localization.Away r) L M N hMN
  let _ := IsLocalization.isLocalization_of_submonoid_le
    (S := Localization.Away r) (T := L) M N hMN
  have hg : (algebraMap (Localization.Away r) L).Flat :=
    RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat L (N.map (algebraMap S (Localization.Away r))))
  have he : (algebraMap (Localization.Away r) L).comp
      (algebraMap S (Localization.Away r)) = algebraMap S L :=
    IsScalarTower.algebraMap_eq S (Localization.Away r) L |>.symm
  simpa only [← RingHom.comp_assoc, he] using hf.comp hg

end RingHom.Flat
