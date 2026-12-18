/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SupportVanishing
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularProjectives
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableDecomposition

/-! # Actual universal extensions of the vertex projectives -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

open Module

variable {k Q : Type} [Field k] [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Endomorphism dimension one makes every endomorphism a scalar identity, over any field. -/
theorem scalar_identity_of_hom_finrank_one {e : Q → ℕ} (E : CoordRep k Q e)
    (hEnd : Module.finrank k (homSpace E E) = 1) (f : homSpace E E) :
    ∃ c : k, f = c • homSpaceId E := by
  classical
  have he : e ≠ 0 := by
    intro hz
    have hdim (i : Q) : e i = 0 := congrFun hz i
    let _ (i : Q) : Subsingleton (Fin (e i) → k) := by rw [hdim]; infer_instance
    have hzero : Module.finrank k (homSpace E E) = 0 := Module.finrank_zero_of_subsingleton
    lia
  obtain ⟨i, hi⟩ := Function.ne_iff.mp he
  have hpos : 0 < e i := Nat.pos_of_ne_zero hi
  have hid : homSpaceId E ≠ 0 := by
    intro hz
    have hh := congrArg (fun g : homSpace E E ↦ g.val i (fun _ ↦ 1) ⟨0, hpos⟩) hz
    simp [homSpaceId] at hh
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (homSpaceId E) hid).mp hEnd f
  exact ⟨c, hc.symm⟩

section Cochains

variable {V : Q → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable {e : Q → ℕ} (U : RepSpace k Q V) (E : CoordRep k Q e)
variable {I : Type} [Fintype I]

/-- A cochain family is inserted as the upper-right arrow block. No quiver relations
need to be checked, since these are representations of an unbound quiver. -/
def cochainExtension (ξ : I → ArrowMaps k Q (fun i ↦ Fin (e i) → k) V) :
    RepSpace k Q (fun i ↦ V i × (I → (Fin (e i) → k))) :=
  fun i j a ↦
    ((U i j a).comp (LinearMap.fst k _ _) +
      ∑ l, (ξ l i j a).comp ((LinearMap.proj l).comp (LinearMap.snd k _ _))).prod
      ((piRep (fun _ : I ↦ E) i j a).comp (LinearMap.snd k _ _))

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
theorem cochainExtension_apply (ξ : I → ArrowMaps k Q (fun i ↦ Fin (e i) → k) V)
    (i j : Q) (a : i ⟶ j) (x : V i × (I → (Fin (e i) → k))) :
    cochainExtension U E ξ i j a x =
      (U i j a x.1 + ∑ l, ξ l i j a (x.2 l), fun l ↦ E i j a (x.2 l)) := by
  apply Prod.ext
  · simp [cochainExtension]
  · funext l
    rfl

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- The summand projection of a morphism to the block extension is an endomorphism of E. -/
def extensionEnd (ξ : I → ArrowMaps k Q (fun i ↦ Fin (e i) → k) V)
    (f : homSpace E (cochainExtension U E ξ)) (l : I) : homSpace E E :=
  ⟨fun i ↦ (LinearMap.proj l).comp ((LinearMap.snd k _ _).comp (f.val i)), by
    rw [mem_homSpace]
    intro i j a
    apply LinearMap.ext
    intro x
    exact congrArg (fun y ↦ y.2 l)
      (LinearMap.congr_fun ((mem_homSpace _ _ _).mp f.property i j a) x)⟩

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Linear independence of the extension classes forces every morphism from E to the
middle object to vanish. This proves injectivity of the actual connecting map later. -/
theorem cochainExtension_hom_subsingleton
    (hEnd : Module.finrank k (homSpace E E) = 1) (hHom : Subsingleton (homSpace E U))
    (ξ : I → ArrowMaps k Q (fun i ↦ Fin (e i) → k) V)
    (hind : LinearIndependent k (fun l ↦
      (LinearMap.range (homDifferential E U)).mkQ (ξ l))) :
    Subsingleton (homSpace E (cochainExtension U E ξ)) := by
  classical
  have hzero (f : homSpace E (cochainExtension U E ξ)) : f = 0 := by
    choose c hc using fun l ↦ scalar_identity_of_hom_finrank_one E hEnd
      (extensionEnd U E ξ f l)
    have hfE (l : I) (i : Q) (x : Fin (e i) → k) :
        (f.val i x).2 l = c l • x := by
      exact congrArg (fun g : homSpace E E ↦ g.val i x) (hc l)
    let y : VertexMaps k Q (fun i ↦ Fin (e i) → k) V :=
      fun i ↦ (LinearMap.fst k _ _).comp (f.val i)
    have hdiff : homDifferential E U y = -(∑ l, c l • ξ l) := by
      funext i j a
      apply LinearMap.ext
      intro x
      have hh := congrArg Prod.fst
        (LinearMap.congr_fun ((mem_homSpace _ _ _).mp f.property i j a) x)
      simp only [LinearMap.comp_apply] at hh
      rw [cochainExtension_apply] at hh
      simp only [hfE, map_smul] at hh
      simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, LinearMap.neg_apply,
        LinearMap.sum_apply, LinearMap.smul_apply]
      change U i j a (f.val i x).1 - (f.val j (E i j a x)).1 =
        -(∑ l, c l • ξ l i j a x)
      rw [← hh]
      abel
    have hq : (LinearMap.range (homDifferential E U)).mkQ
        (homDifferential E U y) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, rfl⟩
    rw [hdiff] at hq
    have hsum : ∑ l, c l • (LinearMap.range (homDifferential E U)).mkQ (ξ l) = 0 := by
      simpa only [map_neg, map_sum, map_smul, neg_eq_zero] using hq
    have hc0 : ∀ l, c l = 0 := Fintype.linearIndependent_iff.mp hind c hsum
    let g : homSpace E U := ⟨y, by
      rw [mem_homSpace]
      intro i j a
      apply LinearMap.ext
      intro x
      have hh := congrArg Prod.fst
        (LinearMap.congr_fun ((mem_homSpace _ _ _).mp f.property i j a) x)
      simp only [LinearMap.comp_apply] at hh
      rw [cochainExtension_apply] at hh
      change U i j a (f.val i x).1 = (f.val j (E i j a x)).1
      simpa only [hfE, hc0, zero_smul, map_zero, Finset.sum_const_zero, add_zero] using hh⟩
    have hg : g = 0 := hHom.elim _ _
    apply Subtype.ext
    funext i
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · exact congrArg (fun z : homSpace E U ↦ z.val i x) hg
    · funext l
      change (f.val i x).2 l = 0
      rw [hfE, hc0, zero_smul]
  exact ⟨fun f g ↦ (hzero f).trans (hzero g).symm⟩

end Cochains

namespace SplitCochainExtension

variable {V : Q → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable {e q : Q → ℕ} {I : Type} [Fintype I]
variable (U : RepSpace k Q V) (E : CoordRep k Q e)
variable (ξ : I → ArrowMaps k Q (fun i ↦ Fin (e i) → k) V)
variable (s : ∀ i, (V i × (I → (Fin (e i) → k))) ≃ₗ[k] (Fin (q i) → k))

/-- The quotient projection, in the chosen coordinates of the total space. -/
def projection (i : Q) : (Fin (q i) → k) →ₗ[k] (I → (Fin (e i) → k)) :=
  (LinearMap.snd k _ _).comp (s i).symm.toLinearMap

omit [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] [Fintype I] in
theorem projection_surjective (i : Q) : Function.Surjective (projection s i) := by
  intro x
  exact ⟨s i (0, x), by simp [projection]⟩

/-- The kernel is the old representation as an actual subobject of the coordinate extension. -/
def subobject : Subrep (transport s (cochainExtension U E ξ)) where
  carrier i := LinearMap.ker (projection s i)
  map_le := by
    intro i j a
    rintro _ ⟨x, hx, rfl⟩
    change projection s j (transport s (cochainExtension U E ξ) i j a x) = 0
    have hx' : ((s i).symm x).2 = 0 := hx
    simp [projection, transport, cochainExtension_apply, hx']
    rfl

/-- The kernel has the prescribed old vertex spaces, not just their dimensions. -/
def base (i : Q) : (subobject U E ξ s).carrier i ≃ₗ[k] V i where
  toFun x := ((s i).symm x.val).1
  invFun x := ⟨s i (x, 0), by simp [subobject, projection]⟩
  left_inv x := by
    apply Subtype.ext
    apply (s i).symm.injective
    have hx : ((s i).symm x.val).2 = 0 := x.property
    simp only [LinearEquiv.symm_apply_apply]
    exact Prod.ext rfl hx.symm
  right_inv x := by simp
  map_add' x y := by simp
  map_smul' c x := by simp

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
theorem base_eq : transport (base U E ξ s) (subobject U E ξ s).restrict = U := by
  funext i j a
  apply LinearMap.ext
  intro x
  simp [transport, base, Subrep.restrict_apply, cochainExtension_apply]

/-- The actual quotient is the repeated exceptional representation. -/
def quotientBasis (i : Q) :
    ((Fin (q i) → k) ⧸ (subobject U E ξ s).carrier i) ≃ₗ[k]
      (I → (Fin (e i) → k)) :=
  (projection s i).quotKerEquivOfSurjective (projection_surjective s i)

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
theorem quotientBasis_mk (i : Q) (x : Fin (q i) → k) :
    quotientBasis U E ξ s i (((subobject U E ξ s).carrier i).mkQ x) = projection s i x :=
  LinearMap.quotKerEquivOfSurjective_apply_mk _ _ x

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
theorem quotient_eq : transport (quotientBasis U E ξ s)
    (subobject U E ξ s).quotient = piRep (fun _ : I ↦ E) := by
  funext i j a
  apply LinearMap.ext
  intro x
  have hinv : (quotientBasis U E ξ s i).symm x =
      ((subobject U E ξ s).carrier i).mkQ (s i (0, x)) := by
    apply (quotientBasis U E ξ s i).injective
    rw [LinearEquiv.apply_symm_apply, quotientBasis_mk]
    simp [projection]
  change quotientBasis U E ξ s j
    ((subobject U E ξ s).quotient i j a ((quotientBasis U E ξ s i).symm x)) = _
  rw [hinv, Subrep.quotient_apply, quotientBasis_mk]
  simp [projection, transport, cochainExtension_apply, piRep]
  rfl

end SplitCochainExtension

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Construct the record's actual connecting isomorphism by choosing an Ext basis.
Only scalar endomorphisms and Hom(E,P_v)=0 are needed for this construction. -/
theorem universalProjectiveExtension_nonempty {height : Q → ℕ}
    (hQ : IsAcyclicBy height) {e : Q → ℕ} (E : CoordRep k Q e)
    (hEnd : Module.finrank k (homSpace E E) = 1) (v : Q)
    (hHom : Subsingleton (homSpace E (vertexProjective (k := k) v)))
    [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] :
    Nonempty (UniversalProjectiveExtension E v) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : ∀ i j : Q, Fintype (i ⟶ j) := fun _ _ ↦ Fintype.ofFinite _
  let _ : ∀ i, Finite (Path v i) := fun i ↦ finite_paths_of_height hQ v i
  let U := vertexProjective (k := k) v
  let m := Module.finrank k (extSpace E U)
  let B : Basis (Fin m) k (extSpace E U) := Module.finBasis k (extSpace E U)
  let π := (LinearMap.range (homDifferential E U)).mkQ
  choose ξ hξ using fun l : Fin m ↦ (LinearMap.range (homDifferential E U)).mkQ_surjective (B l)
  have hind : LinearIndependent k (fun l ↦ π (ξ l)) := by
    simpa only [π, hξ] using B.linearIndependent
  let q := fun i ↦ Module.finrank k ((Path v i →₀ k) × (Fin m → (Fin (e i) → k)))
  let s (i : Q) : ((Path v i →₀ k) × (Fin m → (Fin (e i) → k))) ≃ₗ[k]
      (Fin (q i) → k) := LinearEquiv.ofFinrankEq _ _ (by simp [q])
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
  exact ⟨⟨q, X, K, base, hbase, m, quotientBasis, hquot, ⟨hinj, hsurj⟩⟩⟩

/-- The previously isolated universal-projective-extension existence input is algebraic. -/
theorem universalProjectiveExtensionsExist : UniversalProjectiveExtensionsExist k Q :=
  fun _ hQ _ E hEnd _ hHom v ↦ universalProjectiveExtension_nonempty hQ E hEnd v (hHom v)

namespace UniversalProjectiveExtension

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Exceptionality and Hom(E,P_v)=0 discharge the two vanishings in the stored connecting
calculation. No perpendicular-category equivalence is assumed. -/
theorem perpendicular_of_exceptional {e : Q → ℕ} {E : CoordRep k Q e} {v : Q}
    (T : UniversalProjectiveExtension E v)
    (hHom : Subsingleton (homSpace E (vertexProjective (k := k) v)))
    (hExt : Subsingleton (extSpace E E)) [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] :
    Subsingleton (homSpace E T.total) ∧ Subsingleton (extSpace E T.total) := by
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
  exact T.perpendicular hK hQ

end UniversalProjectiveExtension

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Actual objects in the perpendicular category representing every vertex evaluation
and having vanishing Ext to every perpendicular target. -/
theorem exists_perpendicular_projectives {height : Q → ℕ} (hQ : IsAcyclicBy height)
    {e : Q → ℕ} (E : CoordRep k Q e) (hEnd : Module.finrank k (homSpace E E) = 1)
    (hExt : Subsingleton (extSpace E E))
    (hHom : ∀ v, Subsingleton (homSpace E (vertexProjective (k := k) v)))
    [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] :
    ∃ T : ∀ v, UniversalProjectiveExtension E v,
      (∀ v, Subsingleton (homSpace E (T v).total) ∧ Subsingleton (extSpace E (T v).total)) ∧
      ∀ (b : Q → ℕ) (W : CoordRep k Q b),
        Subsingleton (homSpace E W) → Subsingleton (extSpace E W) →
        ∀ v, Nonempty (homSpace (T v).total W ≃ₗ[k] (Fin (b v) → k)) ∧
          Subsingleton (extSpace (T v).total W) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : ∀ i j : Q, Fintype (i ⟶ j) := fun _ _ ↦ Fintype.ofFinite _
  let T (v : Q) : UniversalProjectiveExtension E v :=
    Classical.choice (universalProjectiveExtension_nonempty hQ E hEnd v (hHom v))
  refine ⟨T, fun v ↦ (T v).perpendicular_of_exceptional (hHom v) hExt, ?_⟩
  intro b W hH hE v
  let _ : ∀ i, Finite (Path v i) := fun i ↦ finite_paths_of_height hQ v i
  exact ⟨⟨(T v).homEquiv W hH hE⟩, (T v).ext_subsingleton W hH hE⟩

end Quiver.RepSpace.Reduction
