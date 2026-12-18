/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Presentation
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.GeneratorHomFaithful
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularFiniteModuleEquivalence
public import TauCeti.RingTheory.Semisimple.BasicAlgebra
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Basic
public import TauCeti.RingTheory.Idempotents.Corner.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Basic

/-!
# The actual basic corner and bound-quiver presentation of the perpendicular end algebra

## Main declarations

* `PerpendicularBasicPresentation`: an actual full idempotent, basic corner, finite quiver,
  surjective path-algebra map and its actual admissible relation ideal.
* `exists_perpendicularBasicPresentation`: construction from the pinned Tau Ceti theorems.

Source: companion revision 6b849680, `models-proposition-1`, perpendicular-category paragraph;
DW Theorems 2.28 and 2.39. We use TauCeti `RingTheory/Morita/BasicAlgebra.lean` and
`RepresentationTheory/Quiver/AdmissibleIdeal/Presentation.lean`, commit d91980bd (Apache-2.0).
Relations are retained. Admissibility does not imply they vanish, and no acyclicity or
one-vertex drop is asserted before the hereditary and lattice arguments are constructed.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

open TauCeti

variable {k Q : Type} [Field k] [Finite Q] [Quiver.{0} Q]
variable [∀ i j : Q, Finite (i ⟶ j)]
variable {e : Q → ℕ} (E : CoordRep k Q e) (T : ∀ v, UniversalProjectiveExtension E v)

/-- A concrete basic-corner presentation, including its genuine relation ideal. -/
structure PerpendicularBasicPresentation where
  idempotent : (representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ
  idem : IsIdempotentElem idempotent
  full : TwoSidedIdeal.span {idempotent} = ⊤
  basic : IsBasic idem.Corner
  Vertex : Type
  quiver : Quiver.{0} Vertex
  finite_vertices : Finite Vertex
  finite_arrows : ∀ i j : Vertex, Finite (i ⟶ j)
  presentation : pathAlgebra k Vertex →ₐ[k] idem.Corner
  surjective : Function.Surjective presentation
  admissible : IsAdmissibleIdeal (RingHom.ker presentation.toRingHom)

attribute [instance] PerpendicularBasicPresentation.quiver
  PerpendicularBasicPresentation.finite_vertices PerpendicularBasicPresentation.finite_arrows

omit [∀ i j : Q, Finite (i ⟶ j)] in
/-- The actual corner and presentation exist over an algebraically closed field. -/
theorem exists_perpendicularBasicPresentation [IsAlgClosed k] :
    Nonempty (PerpendicularBasicPresentation E T) := by
  let Γ := (representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ
  let _ : IsSemiperfectRing Γ := IsSemiperfectRing.of_finite k Γ
  obtain ⟨r, hr, hfull, hbasic⟩ :=
    IsSemiperfectRing.exists_isIdempotentElem_full_isBasic_corner Γ
  obtain ⟨Q', hQ', hfin, harr, F, hF, hI⟩ :=
    hbasic.exists_surjective_pathAlgebra_isAdmissibleIdeal_ker (k := k)
  exact ⟨⟨r, hr, hfull, hbasic, Q', hQ', hfin, harr, F, hF, hI⟩⟩

end Quiver.RepSpace.Reduction
