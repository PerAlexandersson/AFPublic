/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.SetTheory.Cardinal.Basic

import Mathlib.FieldTheory.IsAlgClosed.Classification

/-! # Equivalence of algebraically closed fields over a countable base -/

public section

namespace IsAlgClosed

/-- Equicardinal uncountable algebraically closed fields are isomorphic over any countable
ring embedded in both. -/
theorem exists_equiv_of_countable_base {R K L : Type} [CommRing R] [Nontrivial R] [Countable R]
    [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L] [Algebra R K] [Algebra R L]
    [FaithfulSMul R K] [FaithfulSMul R L] (hK : Cardinal.aleph0 < Cardinal.mk K)
    (hKL : Cardinal.mk K = Cardinal.mk L) :
    ∃ e : K ≃+* L, ∀ r : R, e (algebraMap R K r) = algebraMap R L r := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R L
  have hL : Cardinal.aleph0 < Cardinal.mk L := hKL ▸ hK
  have hR : Cardinal.mk R ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have hs' := cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    (Subtype.val : s → K) hs hR hK
  have ht' := cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    (Subtype.val : t → L) ht hR hL
  have hst : Cardinal.mk s = Cardinal.mk t := hs'.symm.trans (hKL.trans ht')
  obtain ⟨e⟩ : Nonempty (s ≃ t) := Cardinal.lift_mk_eq'.mp (by simpa using hst)
  let S := Algebra.adjoin R (Set.range (Subtype.val : s → K))
  let T := Algebra.adjoin R (Set.range (Subtype.val : t → L))
  let f : S ≃ₐ[R] T :=
    (hs.1.aevalEquiv.symm.trans (MvPolynomial.renameEquiv R e)).trans ht.1.aevalEquiv
  let : IsAlgClosure S K := isAlgClosure_of_transcendence_basis _ hs
  let : IsAlgClosure T L := isAlgClosure_of_transcendence_basis _ ht
  refine ⟨IsAlgClosure.equivOfEquiv K L f.toRingEquiv, ?_⟩
  intro r
  change IsAlgClosure.equivOfEquiv K L f.toRingEquiv (algebraMap S K (algebraMap R S r)) =
    algebraMap T L (algebraMap R T r)
  rw [IsAlgClosure.equivOfEquiv_algebraMap]
  exact congrArg (algebraMap T L) (f.commutes r)

end IsAlgClosed
