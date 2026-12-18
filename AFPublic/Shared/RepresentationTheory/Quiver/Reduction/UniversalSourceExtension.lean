/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.UniversalProjectiveConstruction
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.UniversalExtension
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GeneralSub
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.DirectSum

/-!
# Actual universal extensions of arbitrary sources

## Main declarations

* `UniversalSourceExtension`: the actual middle representation, inclusion, quotient and
  universal connecting isomorphism, with its exact dimension and multiplicity.
* `universalSourceExtension_nonempty`: construct it from representatives of an actual Ext basis.
* `UniversalSourceExtension.perpendicular`: exceptionality puts the middle object in E-perp.

Source: companion revision 6b849680, `models-proposition-1`, universal-source-extension paragraph.
This generalizes the proved vertex-projective construction to every actual source U.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]

/-- A concrete universal source extension, retaining both structural identifications. -/
structure UniversalSourceExtension {a e : Q → ℕ} (E : CoordRep k Q e) (U : CoordRep k Q a) where
  dimension : Q → ℕ
  total : CoordRep k Q dimension
  subobject : Subrep total
  base : ∀ i, subobject.carrier i ≃ₗ[k] (Fin (a i) → k)
  base_eq : transport base subobject.restrict = U
  multiplicity : ℕ
  multiplicity_eq : multiplicity = Module.finrank k (extSpace E U)
  quotientBasis : ∀ i, ((Fin (dimension i) → k) ⧸ subobject.carrier i) ≃ₗ[k]
    (Fin multiplicity → (Fin (e i) → k))
  quotient_eq : transport quotientBasis subobject.quotient = piRep (fun _ : Fin multiplicity ↦ E)
  dimension_eq : dimension = a + multiplicity • e
  connecting_bijective : Function.Bijective (covariantConnecting E subobject)

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- No projectivity, acyclicity or geometric provider is needed for this actual extension. -/
theorem universalSourceExtension_nonempty {a e : Q → ℕ} (E : CoordRep k Q e)
    (U : CoordRep k Q a) (hEnd : Module.finrank k (homSpace E E) = 1)
    (hHom : Subsingleton (homSpace E U)) [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] :
    Nonempty (UniversalSourceExtension E U) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : ∀ i j : Q, Fintype (i ⟶ j) := fun _ _ ↦ Fintype.ofFinite _
  let m := Module.finrank k (extSpace E U)
  let B : Module.Basis (Fin m) k (extSpace E U) := Module.finBasis k (extSpace E U)
  let π := (LinearMap.range (homDifferential E U)).mkQ
  choose ξ hξ using fun l : Fin m ↦ (LinearMap.range (homDifferential E U)).mkQ_surjective (B l)
  have hind : LinearIndependent k (fun l ↦ π (ξ l)) := by
    simpa only [π, hξ] using B.linearIndependent
  let q := a + m • e
  let s (i : Q) : ((Fin (a i) → k) × (Fin m → (Fin (e i) → k))) ≃ₗ[k]
      (Fin (q i) → k) := LinearEquiv.ofFinrankEq _ _ (by simp [q, Module.finrank_pi_fintype])
  let X := transport s (cochainExtension U E ξ)
  let K := SplitCochainExtension.subobject U E ξ s
  let base := SplitCochainExtension.base U E ξ s
  let quotientBasis := SplitCochainExtension.quotientBasis U E ξ s
  have hbase : transport base K.restrict = U := SplitCochainExtension.base_eq U E ξ s
  have hquot : transport quotientBasis K.quotient = piRep (fun _ : Fin m ↦ E) :=
    SplitCochainExtension.quotient_eq U E ξ s
  have hHX : Subsingleton (homSpace E X) := by
    let _ := cochainExtension_hom_subsingleton U E hEnd hHom ξ hind
    have h := homSpaceTransport (fun i ↦ LinearEquiv.refl k (Fin (e i) → k)) s
      E (cochainExtension U E ξ)
    change homSpace E (cochainExtension U E ξ) ≃ₗ[k] homSpace E X at h
    exact h.surjective.subsingleton
  have hinj : Function.Injective (covariantConnecting E K) := by
    let _ := hHX
    obtain ⟨_, _, h23, _, _, _⟩ := covariant_six_term_exact E K
    exact (LinearMap.injective_iff_eq_zero_of_exact h23).mpr (Subsingleton.elim _ _)
  have hdimH : Module.finrank k (homSpace E K.quotient) = m := by
    have h := homSpaceTransport (fun i ↦ LinearEquiv.refl k (Fin (e i) → k))
      quotientBasis E K.quotient
    change homSpace E K.quotient ≃ₗ[k] homSpace E (transport quotientBasis K.quotient) at h
    rw [h.finrank_eq, hquot, finrank_homSpace_pi]
    simp [hEnd]
  have hdimE : Module.finrank k (extSpace E K.restrict) = m := by
    have h := finrank_extSpace_transport (fun i ↦ LinearEquiv.refl k (Fin (e i) → k))
      base E K.restrict
    change Module.finrank k (extSpace E K.restrict) =
      Module.finrank k (extSpace E (transport base K.restrict)) at h
    rwa [hbase] at h
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hdimH.trans hdimE.symm) (f := covariantConnecting E K)).mp hinj
  exact ⟨{ dimension := q, total := X, subobject := K, base := base, base_eq := hbase
           multiplicity := m, multiplicity_eq := rfl, quotientBasis := quotientBasis
           quotient_eq := hquot, dimension_eq := rfl
           connecting_bijective := ⟨hinj, hsurj⟩ }⟩

namespace UniversalSourceExtension

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- The actual universal extension belongs to the perpendicular category when E is exceptional. -/
theorem perpendicular {a e : Q → ℕ} {E : CoordRep k Q e} {U : CoordRep k Q a}
    (T : UniversalSourceExtension E U) (hHom : Subsingleton (homSpace E U))
    (hExt : Subsingleton (extSpace E E)) [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] :
    Subsingleton (homSpace E T.total) ∧ Subsingleton (extSpace E T.total) := by
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : ∀ i j : Q, Fintype (i ⟶ j) := fun _ _ ↦ Fintype.ofFinite _
  let _ := hHom
  let _ := hExt
  have hK : Subsingleton (homSpace E T.subobject.restrict) := by
    have h := homSpaceTransport (fun i ↦ LinearEquiv.refl k (Fin (e i) → k))
      T.base E T.subobject.restrict
    change homSpace E T.subobject.restrict ≃ₗ[k]
      homSpace E (transport T.base T.subobject.restrict) at h
    rw [T.base_eq] at h
    exact h.injective.subsingleton
  have hQ : Subsingleton (extSpace E T.subobject.quotient) := by
    have h := finrank_extSpace_transport (fun i ↦ LinearEquiv.refl k (Fin (e i) → k))
      T.quotientBasis E T.subobject.quotient
    change Module.finrank k (extSpace E T.subobject.quotient) =
      Module.finrank k (extSpace E (transport T.quotientBasis T.subobject.quotient)) at h
    rw [T.quotient_eq, finrank_extSpace_pi] at h
    apply (Module.finrank_zero_iff (R := k)).mp
    simpa only [Module.finrank_zero_of_subsingleton, Finset.sum_const_zero] using h
  let _ := hK
  let _ := hQ
  exact universalExtension_perp_of_connecting_bijective T.subobject E T.connecting_bijective

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- On every actual perpendicular target, restriction preserves the entire source Hom space. -/
def homEquiv {a e b : Q → ℕ} {E : CoordRep k Q e} {U : CoordRep k Q a}
    (T : UniversalSourceExtension E U) (B : CoordRep k Q b)
    (hH : Subsingleton (homSpace E B)) (hE : Subsingleton (extSpace E B))
    [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] :
    homSpace T.total B ≃ₗ[k] homSpace U B := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : ∀ i j : Q, Fintype (i ⟶ j) := fun _ _ ↦ Fintype.ofFinite _
  let _ := hH
  let _ := hE
  let _ : Subsingleton (homSpace T.subobject.quotient B) := by
    let _ : Subsingleton (homSpace (piRep (fun _ : Fin T.multiplicity ↦ E)) B) :=
      (homSpacePiSourceEquiv (fun _ : Fin T.multiplicity ↦ E) B).injective.subsingleton
    have h := homSpaceTransport T.quotientBasis
      (fun i ↦ LinearEquiv.refl k (Fin (b i) → k)) T.subobject.quotient B
    change homSpace T.subobject.quotient B ≃ₗ[k]
      homSpace (transport T.quotientBasis T.subobject.quotient) B at h
    rw [T.quotient_eq] at h
    exact h.injective.subsingleton
  let _ : Subsingleton (extSpace T.subobject.quotient B) := by
    have h := finrank_extSpace_transport T.quotientBasis
      (fun i ↦ LinearEquiv.refl k (Fin (b i) → k)) T.subobject.quotient B
    change Module.finrank k (extSpace T.subobject.quotient B) =
      Module.finrank k (extSpace (transport T.quotientBasis T.subobject.quotient) B) at h
    rw [T.quotient_eq, finrank_extSpace_pi_source] at h
    apply (Module.finrank_zero_iff (R := k)).mp
    simpa only [Module.finrank_zero_of_subsingleton, Finset.sum_const_zero] using h
  have hB : transport (fun i ↦ LinearEquiv.refl k (Fin (b i) → k)) B = B := by
    funext i j c
    exact LinearMap.ext fun _ ↦ rfl
  exact (homRestrictEquivOfPerp T.subobject B).trans
    ((homSpaceTransport T.base (fun i ↦ LinearEquiv.refl k (Fin (b i) → k))
      T.subobject.restrict B).trans (LinearEquiv.ofEq _ _ (by rw [T.base_eq, hB])))

end UniversalSourceExtension

end Quiver.RepSpace.Reduction
