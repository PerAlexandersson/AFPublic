/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.SubrepLattice
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! # Actual subobjects of a subrepresentation and of its quotient -/

public section

noncomputable section

namespace Quiver.RepSpace.Subrep

variable {k Q : Type*} [Field k] [Quiver Q]
  {V : Q → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  {A : RepSpace k Q V} (K : Subrep A)

/-- Regard a subobject of the restriction as an actual subobject of the ambient representation. -/
@[expose]
def ofRestrict (L : Subrep K.restrict) : Subrep A where
  carrier i := (L.carrier i).map (K.carrier i).subtype
  map_le i j a := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨K.restrict i j a x, L.map_le i j a ⟨x, hx, rfl⟩, rfl⟩

theorem dimensionVector_ofRestrict (L : Subrep K.restrict) :
    (K.ofRestrict L).dimensionVector = L.dimensionVector := by
  funext i
  exact (Submodule.equivMapOfInjective (K.carrier i).subtype
    (K.carrier i).injective_subtype (L.carrier i)).finrank_eq.symm

/-- Pull back an actual quotient subrepresentation along the quotient map. -/
@[expose]
def quotientPreimage (L : Subrep K.quotient) : Subrep A where
  carrier i := (L.carrier i).comap (K.carrier i).mkQ
  map_le i j a := by
    rintro _ ⟨x, hx, rfl⟩
    change (K.carrier j).mkQ (A i j a x) ∈ L.carrier j
    rw [← quotient_apply]
    exact L.map_le i j a ⟨(K.carrier i).mkQ x, hx, rfl⟩

theorem le_quotientPreimage (L : Subrep K.quotient) : K ≤ K.quotientPreimage L :=
  fun i ↦ (K.carrier i).le_comap_mkQ _

variable [∀ i, FiniteDimensional k (V i)]

private theorem finrank_comap_mkQ {M : Type*} [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] (S : Submodule k M) (T : Submodule k (M ⧸ S)) :
    Module.finrank k (T.comap S.mkQ) = Module.finrank k S + Module.finrank k T := by
  have h := LinearMap.finrank_range_add_finrank_ker (S.mkQ.domRestrict (T.comap S.mkQ))
  rw [LinearMap.range_domRestrict, Submodule.map_comap_eq_self (by simp),
    LinearMap.ker_domRestrict, Submodule.ker_mkQ,
    (Submodule.comapSubtypeEquivOfLe (S.le_comap_mkQ T)).finrank_eq] at h
  simpa only [add_comm] using h.symm

/-- The quotient correspondence retains the actual exact sequence at every vertex. -/
theorem dimensionVector_quotientPreimage (L : Subrep K.quotient) (i : Q) :
    (K.quotientPreimage L).dimensionVector i = K.dimensionVector i + L.dimensionVector i :=
  finrank_comap_mkQ _ _

variable [Fintype Q]

omit [∀ i, FiniteDimensional k (V i)] in
theorem totalDimension_ofRestrict (L : Subrep K.restrict) :
    (K.ofRestrict L).totalDimension = L.totalDimension := by
  simp only [totalDimension, dimensionVector_ofRestrict]

theorem totalDimension_quotientPreimage (L : Subrep K.quotient) :
    (K.quotientPreimage L).totalDimension = K.totalDimension + L.totalDimension := by
  simp only [totalDimension, dimensionVector_quotientPreimage, Finset.sum_add_distrib]

end Quiver.RepSpace.Subrep
