/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.UniversalSourceCompositionFlag
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularSourceRealization
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.JordanHolder
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.UniversalSourceExtension
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableDecomposition

/-!
# Source-control assembly from actual universal extensions and subobject lifts

## Main declarations

* `UniversalSourceExtension.withDimension`: retain the actual extension in equal coordinates.
* `UniversalSourceExtension.sourceFlag_of_subrep_lift`: construct the complete source-flag record.
* `projectedSourceControl_of_universalExtension`: openness supplies the generic consumer.

Source: companion revision 6b849680, `models-proposition-1`, source-composition-flag paragraph.
The inputs are the actual stable factors, dimension equality and pointwise subobject lift;
no stable composition flag or factor-control provider is assumed.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]
variable {a e : Q → ℕ} {E : CoordRep k Q e} {U : CoordRep k Q a}

namespace UniversalSourceExtension

variable (T : UniversalSourceExtension E U)

/-- Rebase along a dimension equality, with the dimension field definitionally prescribed. -/
def withDimension (d : Q → ℕ) (h : T.dimension = d) : UniversalSourceExtension E U where
  dimension := d
  total := h ▸ T.total
  subobject := by subst d; exact T.subobject
  base := by subst d; exact T.base
  base_eq := by subst d; exact T.base_eq
  multiplicity := T.multiplicity
  multiplicity_eq := T.multiplicity_eq
  quotientBasis := by subst d; exact T.quotientBasis
  quotient_eq := by subst d; exact T.quotient_eq
  dimension_eq := h.symm.trans T.dimension_eq
  connecting_bijective := by subst d; exact T.connecting_bijective

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
private theorem hasSubrepOfDim_cast {d d' s : Q → ℕ} (h : d = d')
    {A : CoordRep k Q d} (hA : HasSubrepOfDim A s) : HasSubrepOfDim (h ▸ A) s := by
  subst d'
  exact hA

/-- Assemble every source-flag field from the actual two-factor extension and actual lift. -/
theorem sourceFlag_of_subrep_lift (L : PerpendicularLatticeData k e)
    {a' : L.reduced.Vertex → ℕ} (A' : CoordRep k L.reduced.Vertex a')
    (θ' : L.reduced.Vertex → ℤ) (θ : Q → ℤ)
    (hU : IsDimensionStable θ U) (hE : IsDimensionStable θ E)
    (hdim : T.dimension = L.dimMap a')
    (hweight : ∀ d, weight θ' d = weight θ (L.dimMap d))
    (hlift : ∀ d, HasSubrepOfDim A' d → HasSubrepOfDim T.total (L.dimMap d)) :
    Nonempty (UniversalExtensionSourceFlag L A' θ' a T.multiplicity) := by
  let V := T.withDimension (L.dimMap a') hdim
  let hV := V.isSemistable θ hU.subrep_weight_nonpos hE.subrep_weight_nonpos
  refine ⟨{
    ambient := V.total
    oldWeight := θ
    semistable := hV
    weight_zero := V.total_weight_zero θ hU.2.1 hE.2.1
    flag := V.compositionFlag θ hV hU hE
    weight_map := hweight
    lift := ?_ }⟩
  intro d hd
  exact hasSubrepOfDim_cast hdim (hlift d hd)

end UniversalSourceExtension

/-- One actual universal extension with its proved composition flag supplies generic source
control; the only transport premise is the actual pointwise subobject lift. -/
theorem projectedSourceControl_of_universalExtension [IsAlgClosed k]
    (L : PerpendicularLatticeData k e) (a' b' : L.reduced.Vertex → ℕ)
    (T : UniversalSourceExtension E U) (θ : Q → ℤ)
    (hU : IsDimensionStable θ U) (hE : IsDimensionStable θ E)
    (hdim : T.dimension = L.dimMap a')
    (ha' : a' ≠ 0) (hw : weight (eulerWeightRight b') a' = 0)
    (hee : eulerForm Q (fun v ↦ (e v : ℤ)) (fun v ↦ (e v : ℤ)) = 1)
    (hweight : ∀ d, weight (eulerWeightRight b') d = weight θ (L.dimMap d))
    (A' : CoordRep k L.reduced.Vertex a')
    (hlift : ∀ d, HasSubrepOfDim A' d → HasSubrepOfDim T.total (L.dimMap d)) :
    ProjectedSourceControl L a' b' := by
  apply projectedSourceControl_of_exists_sourceFlag L a' b' a T.multiplicity ha' hw hee
  exact ⟨A', T.sourceFlag_of_subrep_lift L A' (eulerWeightRight b') θ hU hE
    hdim hweight hlift⟩

end Quiver.RepSpace.Reduction
