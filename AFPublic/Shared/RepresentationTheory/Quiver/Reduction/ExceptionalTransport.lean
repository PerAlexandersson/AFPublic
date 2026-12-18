/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalOpen
public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.StretchDefs
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalExtension
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerBookkeeping

/-!
# Stability, coefficients and LR transport at an exceptional step

## Main declarations

* `projectedSourceWeight`, `projectedTargetWeight`: the transported Euler characters.
* `target_stable_of_subrepresentation_lift`: pointwise stability from exact subobject lifting.
* `PerpendicularProjectionCirc`, `PerpendicularProjectionUnitSpaceEquiv`: distinct coefficient
  inputs, not consequences asserted from the Hom/Ext comparisons.
* `hasLRSubpairRealizations_perpendicular`: the separate DW/Cauchy realization bridge.

Source: companion `models-proposition-1` and `moduli-lemma-7`; round-12 blueprint §§3--5.
The LR interface agrees with the two rays of the paper's `LRRealization`, using `circ` in
place of its defining finrank. No paper module is imported into Shared.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

open LittlewoodRichardson

variable {k : Type*} [Field k]
variable {Q : Type} [Fintype Q] [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The source character pulls back by the Euler isometry. -/
theorem projectedSourceWeight {e : Q → ℕ} (L : PerpendicularLatticeData k e)
    (b' d : L.reduced.Vertex → ℕ) :
    weight (eulerWeightRight b') d =
      weight (eulerWeightRight (L.dimMap b')) (L.dimMap d) := by
  rw [weight_eulerWeightRight, weight_eulerWeightRight, L.euler_map]

/-- Adding the exceptional dimension does not change the target character on the cone. -/
theorem projectedTargetWeight {e a : Q → ℕ} (L : PerpendicularLatticeData k e)
    (a' d : L.reduced.Vertex → ℕ) (m : ℕ) (ha' : L.dimMap a' = a + m • e) :
    weight (coordLeftEulerWeight a') d =
      weight (coordLeftEulerWeight a) (L.dimMap d) := by
  rw [weight_coordLeftEulerWeight, weight_coordLeftEulerWeight, L.euler_map, ha']
  have hcast : (fun v ↦ ((a + m • e) v : ℤ)) =
      (fun v ↦ (a v : ℤ)) + (fun v ↦ (m : ℤ) * (e v : ℤ)) := by
    simp [funext_iff]
  rw [hcast, eulerForm_add_left, eulerForm_mul_left, L.euler_exceptional_map,
    mul_zero, add_zero]

/-- Exactness of the perpendicular inclusion supplies this subobject-dimension lifting
property. It is not supplied by the numerical lattice package alone. -/
def SubrepresentationDimensionLift {e b : Q → ℕ} (L : PerpendicularLatticeData k e)
    (B : CoordRep k Q b) {b' : L.reduced.Vertex → ℕ}
    (B' : CoordRep k L.reduced.Vertex b') : Prop :=
  ∀ d, HasSubrepOfDim B' d → HasSubrepOfDim B (L.dimMap d)

/-- Pointwise target stability is independent of the existence of an open family of lifts. -/
theorem target_stable_of_subrepresentation_lift {e a b : Q → ℕ}
    (L : PerpendicularLatticeData k e) (a' b' : L.reduced.Vertex → ℕ)
    (m : ℕ) (ha' : L.dimMap a' = a + m • e) (hb' : L.dimMap b' = b)
    (B : CoordRep k Q b) (B' : CoordRep k L.reduced.Vertex b')
    (hB : IsDimensionStable (coordLeftEulerWeight a) B)
    (hlift : SubrepresentationDimensionLift L B B') :
    IsDimensionStable (coordLeftEulerWeight a') B' := by
  refine ⟨?_, ?_, ?_⟩
  · exact fun h ↦ hB.1 (by rw [← hb', h, map_zero])
  · rw [projectedTargetWeight L a' b' m ha', hb']
    exact hB.2.1
  · intro d hd0 hdb hd
    rw [projectedTargetWeight L a' d m ha']
    apply hB.2.2 _ _ _ (hlift d hd)
    · exact fun h ↦ hd0 (L.dimMap_injective (by simpa using h))
    · exact fun h ↦ hdb (L.dimMap_injective (h.trans hb'.symm))

/-- The weakest geometric coefficient input for the distinguished source extension.
Unlike `L.circ_map`, the old source `a` may be outside the perpendicular lattice. -/
def PerpendicularProjectionCirc {e : Q → ℕ} (L : PerpendicularLatticeData k e)
    (a b : Q → ℕ) (a' b' : L.reduced.Vertex → ℕ) : Prop :=
  circ k a' b' = circ k a b

/-- The stronger complete-unit-space form of the geometric coefficient input. -/
def PerpendicularProjectionUnitSpaceEquiv {e : Q → ℕ} (L : PerpendicularLatticeData k e)
    (a b : Q → ℕ) (a' b' : L.reduced.Vertex → ℕ) : Prop :=
  Nonempty (semiInvariants k a (eulerWeightRight b) ≃ₗ[k]
    semiInvariants k a' (eulerWeightRight b'))

/-- Both ordinary LR rays, as in the paper's `LRRealization`. -/
def CircleLRRealization (a b : Q → ℕ) (lam mu nu : YoungDiagram) : Prop :=
  (∀ N : ℕ, 1 ≤ N → lrStretch lam mu nu N = circ k a (N • b)) ∧
  (∀ M : ℕ, 1 ≤ M →
    lrStretch lam.transpose mu.transpose nu.transpose M = circ k (M • a) b)

/-- The arbitrary-positive-pair Cauchy input; this includes both LR directions. -/
def AllPositivePairsHaveLRRealizations (k : Type*) [Field k] (Q : Type) [Fintype Q]
    [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)] : Prop :=
  ∀ a b : Q → ℕ,
    eulerForm Q (fun v ↦ (a v : ℤ)) (fun v ↦ (b v : ℤ)) = 0 →
    genericHom a b k = 0 →
    ∃ lam mu nu : YoungDiagram, CircleLRRealization (k := k) a b lam mu nu

/-- DW transports LR realizations once the old quiver has the arbitrary-positive-pair
Cauchy theorem. The distinguished pair's coefficient input plays no role here. -/
theorem hasLRSubpairRealizations_perpendicular {e : Q → ℕ}
    (L : PerpendicularLatticeData k e) (hLR : AllPositivePairsHaveLRRealizations k Q) :
    AllPositivePairsHaveLRRealizations k L.reduced.Vertex := by
  intro a' b' hEuler hHom
  have hpos := (L.positivePair_map_iff a' b').mp ⟨hEuler, hHom⟩
  obtain ⟨lam, mu, nu, hN, hM⟩ := hLR (L.dimMap a') (L.dimMap b') hpos.1 hpos.2
  refine ⟨lam, mu, nu, ?_, ?_⟩
  · intro N hNpos
    rw [hN N hNpos]
    simpa only [one_smul] using (L.circ_map_scaled a' b' 1 N hEuler hHom).symm
  · intro M hMpos
    rw [hM M hMpos]
    simpa only [one_smul] using (L.circ_map_scaled a' b' M 1 hEuler hHom).symm

end Quiver.RepSpace.Reduction
