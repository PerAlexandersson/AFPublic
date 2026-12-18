/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.RepresentationEndAlgebra
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularProjectives
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereInjectiveDetection
public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces
import AFPublic.Shared.RepresentationTheory.Quiver.HomologicalCores

/-!
# Surjectivity from sincere Hom tests and hereditary Euler identities

## Main declarations

* `postcomposeHom`
* `image_ext_subsingleton_of_injective`
* `injectiveMap_surjective_of_sincere_hom_surjective`

Worksheet A7, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the path-dual injective and determinant-comparison steps.
All previously committed Spanning modules remain frozen.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open Reduction

variable {k Q : Type} [Field k] [Quiver.{0} Q]
variable {U W : Q → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]

/-- The actual k-linear postcomposition map on Hom spaces. -/
def postcomposeHom {V : Q → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (A : RepSpace k Q V) {I : RepSpace k Q U} {J : RepSpace k Q W}
    (γ : homSpace I J) : homSpace A I →ₗ[k] homSpace A J where
  toFun := homComp γ
  map_add' f g := by apply Subtype.ext; funext i; exact LinearMap.comp_add _ _ _
  map_smul' c f := by apply Subtype.ext; funext i; exact LinearMap.comp_smul _ _ _

/-- The finite-dimensional test formulation of an injective target. -/
def IsInjectiveTarget (I : RepSpace k Q U) : Prop :=
  ∀ (a : Q → ℕ) (A : CoordRep k Q a), Subsingleton (extSpace A I)

variable [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
  [∀ i, FiniteDimensional k (U i)] [∀ i, FiniteDimensional k (W i)]

/-- A quotient of an injective by the kernel of a morphism identifies with its actual image,
so the hereditary quotient theorem makes that image injective. -/
theorem image_ext_subsingleton_of_injective {a : Q → ℕ} (A : CoordRep k Q a)
    {I : RepSpace k Q U} {J : RepSpace k Q W} (γ : homSpace I J)
    (hI : Subsingleton (extSpace A I)) :
    Subsingleton (extSpace A (Subrep.range γ).restrict) := by
  let K := Subrep.ker γ
  let L := Subrep.range γ
  let e := Subrep.quotKerEquivRange γ
  have ht : transport e K.quotient = L.restrict := by
    apply Quiver.RepSpace.ext
    intro i j c
    refine LinearMap.ext fun x ↦ ?_
    change (e j) (K.quotient i j c ((e i).symm x)) = L.restrict i j c x
    rw [← Subrep.quotKerEquivRange_comm γ]
    exact congrArg (L.restrict i j c) ((e i).apply_symm_apply x)
  let := hI
  let := (extSpace_quotient_surjective A K).subsingleton
  have he := finrank_extSpace_transport (fun i ↦ LinearEquiv.refl k (Fin (a i) → k))
    e A K.quotient
  change Module.finrank k (extSpace A K.quotient) =
    Module.finrank k (extSpace A (transport e K.quotient)) at he
  rw [ht, Module.finrank_zero_of_subsingleton] at he
  exact (Module.finrank_zero_iff (R := k)).mp he.symm

/-- Surjectivity on Hom from a sincere representation forces a map of injectives to be
vertexwise surjective. The proof uses the hereditary Euler identities. -/
theorem injectiveMap_surjective_of_sincere_hom_surjective {a : Q → ℕ} {height : Q → ℕ}
    (hQ : IsAcyclicBy height) (ha : ∀ i, 0 < a i) (A : CoordRep k Q a)
    {I : RepSpace k Q U} {J : RepSpace k Q W} (γ : homSpace I J)
    (hI : IsInjectiveTarget I) (hJ : IsInjectiveTarget J)
    (hγ : Function.Surjective (postcomposeHom A γ)) : ∀ i, Function.Surjective (γ.val i) := by
  classical
  let L := Subrep.range γ
  have hL : Subsingleton (extSpace A L.restrict) :=
    image_ext_subsingleton_of_injective A γ (hI a A)
  let := hL
  have hs : Function.Surjective (homQuotient A L) := by
    have hex : Function.Exact (homQuotient A L) (covariantConnecting A L) :=
      (L.covariantSequence A).exact_kerRight_connecting
    apply (LinearMap.surjective_iff_eq_zero_of_exact hex).mpr
    exact LinearMap.ext fun x ↦ Subsingleton.elim _ _
  have hzero (f : homSpace A J) : homQuotient A L f = 0 := by
    obtain ⟨f', hf'⟩ := hγ f
    rw [← hf']
    apply Subtype.ext
    funext i
    refine LinearMap.ext fun z ↦ ?_
    change (L.carrier i).mkQ (γ.val i (f'.val i z)) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨f'.val i z, rfl⟩
  have hHom : Subsingleton (homSpace A L.quotient) := by
    constructor
    intro f g
    obtain ⟨f', rfl⟩ := hs f
    obtain ⟨g', rfl⟩ := hs g
    exact (hzero f').trans (hzero g').symm
  have hExt : Subsingleton (extSpace A L.quotient) := by
    let := hJ a A
    exact (extSpace_quotient_surjective A L).subsingleton
  have hSimple (i : Q) :
      Subsingleton (extSpace (0 : CoordRep k Q (Pi.single i (1 : ℕ))) L.quotient) := by
    let := hJ (Pi.single i 1) (0 : CoordRep k Q (Pi.single i 1))
    exact (extSpace_quotient_surjective _ L).subsingleton
  have hd := injective_eq_zero_of_hom_zero_of_sincere hQ ha A L.quotient hHom hExt hSimple
  intro i
  have hz : Module.finrank k (W i ⧸ L.carrier i) = 0 := congrFun hd i
  apply LinearMap.range_eq_top.mp
  apply Submodule.Quotient.subsingleton_iff.mp
  change Subsingleton (W i ⧸ L.carrier i)
  exact (Module.finrank_zero_iff (R := k)).mp hz

end Quiver.RepSpace.Spanning
