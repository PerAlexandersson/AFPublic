/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.UniversalSourceExtension
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ZeroWeightStableCovers
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.RepresentationEndAlgebra
import Mathlib.Tactic

/-!
# Actual quotient prefixes of a universal source extension

## Main declarations

* `UniversalSourceExtension.quotientMap`: the actual surjection onto the exceptional copies.
* `UniversalSourceExtension.quotientPrefix`: inverse images of the first exceptional copies.
* `UniversalSourceExtension.prefixKernelEquiv`: every intermediate subobject has the
  preceding prefix as the kernel of projection onto the next exceptional copy.

Source: companion revision 6b849680, `models-proposition-1`, source-composition-flag paragraph.
These are actual subobjects of the prescribed extension, with its stored quotient map.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Quiver.{0} Q]
variable {a e : Q → ℕ} {E : CoordRep k Q e} {U : CoordRep k Q a}

namespace UniversalSourceExtension

variable (T : UniversalSourceExtension E U)

/-- The quotient identification is an actual representation morphism. -/
def quotientMap : homSpace T.total (piRep (fun _ : Fin T.multiplicity ↦ E)) :=
  homComp (⟨fun v ↦ (T.quotientBasis v).toLinearMap, by
    rw [mem_homSpace]
    intro v w c
    refine LinearMap.ext fun x ↦ ?_
    have h := congrArg (fun A ↦ A v w c (T.quotientBasis v x)) T.quotient_eq
    change T.quotientBasis w
      (T.subobject.quotient v w c ((T.quotientBasis v).symm (T.quotientBasis v x))) = _ at h
    rw [LinearEquiv.symm_apply_apply] at h
    exact h.symm⟩ : homSpace T.subobject.quotient
      (piRep (fun _ : Fin T.multiplicity ↦ E))) T.subobject.projection

/-- The stored quotient map is surjective at every old vertex. -/
theorem quotientMap_surjective (v : Q) : Function.Surjective (T.quotientMap.val v) :=
  (T.quotientBasis v).surjective.comp (T.subobject.carrier v).mkQ_surjective

/-- Projection onto one of the specified exceptional quotient copies. -/
def quotientComponent (j : Fin T.multiplicity) : homSpace T.total E :=
  homSpacePiEquiv T.total (fun _ : Fin T.multiplicity ↦ E) T.quotientMap j

/-- The inverse image of the first r exceptional quotient copies. -/
def quotientPrefix (r : ℕ) : Subrep T.total where
  carrier v := {
    carrier := {x | ∀ j : Fin T.multiplicity, r ≤ j.val → (T.quotientComponent j).val v x = 0}
    zero_mem' := by
      change ∀ j : Fin T.multiplicity, r ≤ j.val → (T.quotientComponent j).val v 0 = 0
      intros
      exact map_zero _
    add_mem' := fun hx hy j hj ↦ by rw [map_add, hx j hj, hy j hj, add_zero]
    smul_mem' := fun c _ hx j hj ↦ by rw [map_smul, hx j hj, smul_zero] }
  map_le v w c := by
    rintro _ ⟨x, hx, rfl⟩ j hj
    have h := congrArg (fun f ↦ f x)
      ((mem_homSpace _ _ _).mp (T.quotientComponent j).property v w c)
    change E v w c ((T.quotientComponent j).val v x) =
      (T.quotientComponent j).val w (T.total v w c x) at h
    exact h.symm.trans (by rw [hx j hj, map_zero])

/-- Prefixes increase as actual old subobjects. -/
theorem prefix_mono {r s : ℕ} (hrs : r ≤ s) (v : Q) :
    (T.quotientPrefix r).carrier v ≤ (T.quotientPrefix s).carrier v :=
  fun _ hx j hj ↦ hx j (hrs.trans hj)

/-- The final prefix is the whole old representation. -/
theorem prefix_top (v : Q) : (T.quotientPrefix T.multiplicity).carrier v = ⊤ :=
  top_unique fun _ _ j hj ↦ (Nat.not_le_of_lt j.isLt hj).elim

/-- The first prefix is precisely the stored copy of the source. -/
theorem prefix_zero (v : Q) : (T.quotientPrefix 0).carrier v = T.subobject.carrier v := by
  apply le_antisymm
  · intro x hx
    apply (Submodule.Quotient.mk_eq_zero _).mp
    apply (T.quotientBasis v).injective
    change T.quotientMap.val v x = T.quotientBasis v 0
    rw [map_zero]
    funext j
    exact hx j (Nat.zero_le _)
  · intro x hx j _
    change T.quotientBasis v ((T.subobject.carrier v).mkQ x) j = 0
    have hxq : (T.subobject.carrier v).mkQ x = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hx
    rw [hxq, map_zero]
    rfl

/-- Projection of an actual intermediate subobject to the next exceptional quotient copy. -/
def prefixComponent (r : ℕ) (hr : r < T.multiplicity) (S : Subrep T.total) :
    homSpace S.restrict E := homComp (T.quotientComponent ⟨r, hr⟩) S.inclusion

/-- The kernel inside every intermediate subobject is the same preceding old prefix. -/
def prefixKernelEquiv (r : ℕ) (hr : r < T.multiplicity) (S : Subrep T.total)
    (hlo : ∀ v, (T.quotientPrefix r).carrier v ≤ S.carrier v)
    (hhi : ∀ v, S.carrier v ≤ (T.quotientPrefix (r + 1)).carrier v) (v : Q) :
    LinearMap.ker ((T.prefixComponent r hr S).val v) ≃ₗ[k] (T.quotientPrefix r).carrier v where
  toFun x := ⟨x.val.val, by
    intro j hj
    by_cases h : j.val = r
    · have heq : j = ⟨r, hr⟩ := Fin.ext h
      subst j
      exact x.property
    · exact hhi v x.val.property j (by lia)⟩
  invFun x := ⟨⟨x.val, hlo v x.property⟩, x.property ⟨r, hr⟩ (le_refl _)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The kernel identification commutes with the actual old arrow maps. -/
def prefixKernelMap (r : ℕ) (hr : r < T.multiplicity) (S : Subrep T.total)
    (hlo : ∀ v, (T.quotientPrefix r).carrier v ≤ S.carrier v)
    (hhi : ∀ v, S.carrier v ≤ (T.quotientPrefix (r + 1)).carrier v) :
    homSpace (Subrep.ker (T.prefixComponent r hr S)).restrict (T.quotientPrefix r).restrict :=
  ⟨fun v ↦ (T.prefixKernelEquiv r hr S hlo hhi v).toLinearMap, by
    rw [mem_homSpace]
    intros
    exact LinearMap.ext fun _ ↦ Subtype.ext rfl⟩

/-- Every next exceptional component is attained by its preceding finite prefix. -/
theorem prefixComponent_surjective (r : ℕ) (hr : r < T.multiplicity) (v : Q) :
    Function.Surjective ((T.prefixComponent r hr (T.quotientPrefix (r + 1))).val v) := by
  classical
  intro z
  obtain ⟨x, hx⟩ := T.quotientMap_surjective v (Pi.single ⟨r, hr⟩ z)
  have hmem : x ∈ (T.quotientPrefix (r + 1)).carrier v := by
    intro j hj
    change T.quotientMap.val v x j = 0
    rw [hx]
    have hne : j ≠ ⟨r, hr⟩ := fun h ↦ by subst h; simp at hj
    simp [hne]
  refine ⟨⟨x, hmem⟩, ?_⟩
  change T.quotientMap.val v x ⟨r, hr⟩ = z
  rw [hx]
  simp

/-- Consecutive actual prefixes differ by precisely one exceptional dimension vector. -/
theorem prefix_finrank_step (r : ℕ) (hr : r < T.multiplicity) (v : Q) :
    Module.finrank k ((T.quotientPrefix (r + 1)).carrier v) =
      Module.finrank k ((T.quotientPrefix r).carrier v) + e v := by
  let f := (T.prefixComponent r hr (T.quotientPrefix (r + 1))).val v
  have hk := (T.prefixKernelEquiv r hr (T.quotientPrefix (r + 1))
    (fun w ↦ T.prefix_mono (Nat.le_succ r) w) (fun _ ↦ le_refl _) v).finrank_eq
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (T.prefixComponent_surjective r hr v), finrank_top] at h
  change Module.finrank k (Fin (e v) → k) + Module.finrank k (LinearMap.ker f) =
    Module.finrank k ((T.quotientPrefix (r + 1)).carrier v) at h
  change Module.finrank k (LinearMap.ker f) = _ at hk
  rw [hk] at h
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, add_comm] using h.symm

/-- Every actual quotient prefix has its full expected old dimension. -/
theorem prefix_finrank (r : ℕ) (hr : r ≤ T.multiplicity) (v : Q) :
    Module.finrank k ((T.quotientPrefix r).carrier v) = a v + r * e v := by
  induction r with
  | zero =>
    rw [T.prefix_zero]
    simpa only [zero_mul, add_zero, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] using (T.base v).finrank_eq
  | succ r ih =>
    rw [T.prefix_finrank_step r (by lia) v, ih (by lia)]
    ring

/-- Every intermediate subobject projects to an actual exceptional subobject of the difference
dimension. This supplies the stable-cover criterion without a composition-factor oracle. -/
theorem prefix_subquotient_dimension (r : ℕ) (hr : r < T.multiplicity) (S : Subrep T.total)
    (hlo : ∀ v, (T.quotientPrefix r).carrier v ≤ S.carrier v)
    (hhi : ∀ v, S.carrier v ≤ (T.quotientPrefix (r + 1)).carrier v) :
    HasSubrepOfDim E (fun v ↦ Module.finrank k (S.carrier v) -
      Module.finrank k ((T.quotientPrefix r).carrier v)) := by
  let f := T.prefixComponent r hr S
  refine ⟨Subrep.range f, fun v ↦ ?_⟩
  have hk := (T.prefixKernelEquiv r hr S hlo hhi v).finrank_eq
  have h := (f.val v).finrank_range_add_finrank_ker
  change Module.finrank k (LinearMap.ker (f.val v)) = _ at hk
  change Module.finrank k (LinearMap.range (f.val v)) = _
  rw [hk] at h
  lia

/-- The stored base identification is an actual representation morphism. -/
def baseMap : homSpace T.subobject.restrict U :=
  ⟨fun v ↦ (T.base v).toLinearMap, by
    rw [mem_homSpace]
    intro v w c
    refine LinearMap.ext fun x ↦ ?_
    have h := congrArg (fun A ↦ A v w c (T.base v x)) T.base_eq
    change T.base w (T.subobject.restrict v w c ((T.base v).symm (T.base v x))) = _ at h
    rw [LinearEquiv.symm_apply_apply] at h
    exact h.symm⟩

/-- Every actual subobject of the initial prefix embeds into the prescribed old source. -/
def initialPrefixMap (S : Subrep T.total)
    (hS : ∀ v, S.carrier v ≤ (T.quotientPrefix 0).carrier v) : homSpace S.restrict U :=
  homComp T.baseMap ⟨fun v ↦ {
    toFun x := ⟨x.val, by rw [← T.prefix_zero]; exact hS v x.property⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }, by
      rw [mem_homSpace]
      intros
      exact LinearMap.ext fun _ ↦ Subtype.ext rfl⟩

/-- The base injection retains every vertex dimension of the initial-prefix subobject. -/
theorem initialPrefixMap_injective (S : Subrep T.total)
    (hS : ∀ v, S.carrier v ≤ (T.quotientPrefix 0).carrier v) (v : Q) :
    Function.Injective ((T.initialPrefixMap S hS).val v) := by
  intro x y h
  apply Subtype.ext
  have hxy := (T.base v).injective h
  exact congrArg (fun z : T.subobject.carrier v ↦ z.val) hxy

end UniversalSourceExtension

end Quiver.RepSpace.Reduction
