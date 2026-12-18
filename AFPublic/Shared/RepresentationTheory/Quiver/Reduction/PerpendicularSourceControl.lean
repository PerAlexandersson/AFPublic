/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularAffineExistence
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.UniversalSourceFlagAssembly
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableDecomposition
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularSourceRealization
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.UniversalSourceCompositionFlag
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalReduction

/-!
# Actual source control for the constructed perpendicular lattice

## Main declarations

* `PerpendicularBasicPresentation.exists_projectedSourceControl`: construct the actual
  universal extension, transport its subobjects, build its stable flag and apply openness.

Source: companion revision 6b849680, `models-proposition-1`, source-composition-flag paragraph.
Neither a source flag nor a factor-control provider is an input.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

attribute [local instance] Fintype.ofFinite

variable {k Q : Type} [Field k] [IsAlgClosed k] [CharZero k] [Finite Q] [Quiver.{0} Q]
variable [∀ i j : Q, Finite (i ⟶ j)]
variable {e : Q → ℕ} {E : CoordRep k Q e} {T : ∀ v, UniversalProjectiveExtension E v}

namespace PerpendicularBasicPresentation

variable (P : PerpendicularBasicPresentation E T)
variable (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
  Subsingleton (extSpace E (T v).total)) {height : Q → ℕ} (hQ : IsAcyclicBy height)
variable (he : e ≠ 0) (hEnd : Module.finrank k (homSpace E E) = 1)
variable (hExt : Subsingleton (extSpace E E))

/-- Source control for the actual new realization, with its exact Euler-extension dimension. -/
theorem exists_projectedSourceControl {a b : Q → ℕ} (U : CoordRep k Q a)
    (hU : IsDimensionStable (eulerWeightRight b) U)
    (hE : IsDimensionStable (eulerWeightRight b) E) (hHom : Subsingleton (homSpace E U))
    (b' : P.Vertex → ℕ) (hb' : P.simpleDimensionMap hT hQ b' = b) :
    ∃ a' : P.Vertex → ℕ,
      P.simpleDimensionMap hT hQ a' = a + Module.finrank k (extSpace E U) • e ∧
        ProjectedSourceControl (P.latticeData hT hQ he hEnd hExt) a' b' := by
  let L := P.latticeData hT hQ he hEnd hExt
  obtain ⟨V, a', A', ha', hlift⟩ :=
    P.exists_universalSource_transport hT hQ U hEnd hHom hExt
  have hdim : V.dimension = L.dimMap a' := by
    rw [V.dimension_eq, V.multiplicity_eq]
    exact ha'.symm
  have hweight (d : P.Vertex → ℕ) :
      weight (eulerWeightRight b') d = weight (eulerWeightRight b) (L.dimMap d) := by
    have h := projectedSourceWeight L b' d
    change weight (eulerWeightRight b') d =
      weight (eulerWeightRight (P.simpleDimensionMap hT hQ b')) (L.dimMap d) at h
    rwa [hb'] at h
  have ha0 : a' ≠ 0 := by
    intro hz
    apply hU.1
    funext v
    have hv := congrFun ha' v
    rw [hz, map_zero] at hv
    change 0 = a v + Module.finrank k (extSpace E U) * e v at hv
    change a v = 0
    lia
  have hw : weight (eulerWeightRight b') a' = 0 := by
    rw [hweight, ← hdim]
    exact V.total_weight_zero (eulerWeightRight b) hU.2.1 hE.2.1
  have hee : eulerForm Q (fun v ↦ (e v : ℤ)) (fun v ↦ (e v : ℤ)) = 1 := by
    let _ := hExt
    have h := finrank_homSpace_sub_finrank_extSpace E E
    simpa only [hEnd, Module.finrank_zero_of_subsingleton, Nat.cast_zero, Nat.cast_one,
      sub_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using h.symm
  exact ⟨a', ha', projectedSourceControl_of_universalExtension L a' b' V
    (eulerWeightRight b) hU hE hdim ha0 hw hee hweight A' hlift⟩

omit [IsAlgClosed k] [CharZero k] [∀ i j : Q, Finite (i ⟶ j)] in
private theorem stable_hom_subsingleton_of_ne {c d : Q → ℕ} (A : CoordRep k Q c)
    (B : CoordRep k Q d) (θ : Q → ℤ) (hA : IsDimensionStable θ A)
    (hB : IsDimensionStable θ B) (hne : c ≠ d) : Subsingleton (homSpace A B) := by
  have hz (f : homSpace A B) : f = 0 := by
    by_contra hf
    have hb := bijective_of_ne_zero_of_isDimensionStable hA hB f hf
    apply hne
    funext v
    have hd := (LinearEquiv.ofBijective (f.val v) (hb v)).finrank_eq
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hd
  exact ⟨fun f g ↦ (hz f).trans (hz g).symm⟩

/-- Choose the stable old source from the given stable pair; distinct stable dimensions
give the required Hom vanishing. No source representation or source-control provider is needed. -/
theorem exists_projectedSourceControl_of_stablePair {a b : Q → ℕ}
    (hOld : StableNegativePair k a b) (hE : IsDimensionStable (eulerWeightRight b) E)
    (b' : P.Vertex → ℕ) (hb' : P.simpleDimensionMap hT hQ b' = b) :
    ∃ U : CoordRep k Q a, IsDimensionStable (eulerWeightRight b) U ∧
      Subsingleton (homSpace E U) ∧ Subsingleton (homSpace U E) ∧ ∃ a' : P.Vertex → ℕ,
        P.simpleDimensionMap hT hQ a' = a + Module.finrank k (extSpace E U) • e ∧
          ProjectedSourceControl (P.latticeData hT hQ he hEnd hExt) a' b' := by
  obtain ⟨x, hx⟩ := hOld.2.2.1.exists_point
  let U : CoordRep k Q a := (arrowCoords a a k).symm x
  have hU : IsDimensionStable (eulerWeightRight b) U := hx
  have hne : e ≠ a := by
    intro hea
    have hd := hOld.2.2.2.2.1
    have hee : eulerForm Q (fun v ↦ (e v : ℤ)) (fun v ↦ (e v : ℤ)) = 1 := by
      let _ := hExt
      have h := finrank_homSpace_sub_finrank_extSpace E E
      simpa only [hEnd, Module.finrank_zero_of_subsingleton, Nat.cast_zero, Nat.cast_one,
        sub_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using h.symm
    rw [← hea, eulerDegree, hee] at hd
    lia
  have hHom := stable_hom_subsingleton_of_ne E U (eulerWeightRight b) hE hU hne
  have hHom' := stable_hom_subsingleton_of_ne U E (eulerWeightRight b) hU hE (Ne.symm hne)
  exact ⟨U, hU, hHom, hHom', P.exists_projectedSourceControl hT hQ he hEnd hExt
    U hU hE hHom b' hb'⟩

end PerpendicularBasicPresentation

end Quiver.RepSpace.Reduction
