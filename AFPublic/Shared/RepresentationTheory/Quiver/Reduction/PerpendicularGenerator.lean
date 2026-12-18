/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.UniversalProjectiveConstruction
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SupportVanishing
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularProjectives

/-! # Perpendicular projectives from a sincere target -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Quiver.{0} Q]

section Image

variable {V W X : Q → Type}
variable [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
variable [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)]
variable {A : RepSpace k Q V} {B : RepSpace k Q W}

/-- Factor a morphism through its actual image subrepresentation. -/
def homRangeFactor (f : homSpace A B) : homSpace A (Subrep.range f).restrict :=
  ⟨fun i ↦ (f.val i).rangeRestrict, by
    rw [mem_homSpace]
    intro i j c
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    exact LinearMap.congr_fun ((mem_homSpace _ _ _).mp f.property i j c) x⟩

/-- Precompose with the epimorphism to the image, retaining the actual coordinate maps. -/
def homRangePrecomp (f : homSpace A B) (C : RepSpace k Q X) :
    homSpace (Subrep.range f).restrict C →ₗ[k] homSpace A C where
  toFun g := ⟨fun i ↦ (g.val i).comp ((homRangeFactor f).val i), by
    rw [mem_homSpace]
    intro i j c
    have hg := (mem_homSpace _ _ _).mp g.property i j c
    have hf := (mem_homSpace _ _ _).mp (homRangeFactor f).property i j c
    rw [← LinearMap.comp_assoc, hg, LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem homRangePrecomp_injective (f : homSpace A B) (C : RepSpace k Q X) :
    Function.Injective (homRangePrecomp f C) := by
  intro g h he
  refine Subtype.ext (funext fun i ↦ LinearMap.ext fun y ↦ ?_)
  obtain ⟨x, hx⟩ := y.property
  have hy : (homRangeFactor f).val i x = y := Subtype.ext hx
  have hh := congrArg (fun t : homSpace A C ↦ t.val i x) he
  change g.val i ((homRangeFactor f).val i x) = h.val i ((homRangeFactor f).val i x) at hh
  rwa [hy] at hh

end Image

variable [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]

/-- If Hom(E,B)=0 for a sincere B, no morphism from E to a vertex projective survives.
Its nonzero image would be a subprojective with positive Euler pairing with b, whereas
precomposition makes Hom(image,B)=0. Exceptionality of E is not required. -/
theorem hom_vertexProjective_subsingleton_of_sincere_perp
    {height : Q → ℕ} (hQ : IsAcyclicBy height) {e b : Q → ℕ}
    (E : CoordRep k Q e) (B : CoordRep k Q b) (hb : ∀ i, 0 < b i)
    (hH : Subsingleton (homSpace E B)) (v : Q) :
    Subsingleton (homSpace E (vertexProjective (k := k) v)) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ (i j : Q) : Fintype (i ⟶ j) := Fintype.ofFinite (i ⟶ j)
  let _ (i : Q) : Finite (Path v i) := finite_paths_of_height hQ v i
  have hzero (f : homSpace E (vertexProjective (k := k) v)) : f = 0 := by
    by_contra hf
    let R := Subrep.range f
    have hdim : (fun i ↦ Module.finrank k (R.carrier i)) ≠ 0 := by
      intro hz
      exact hf (Subtype.ext (funext fun i ↦ LinearMap.range_eq_bot.mp
        (Submodule.finrank_eq_zero.mp (congrFun hz i))))
    have hHR : Subsingleton (homSpace R.restrict B) := by
      let _ := hH
      exact (homRangePrecomp_injective f B).subsingleton
    have hExt (i : Q) :
        Subsingleton (extSpace R.restrict (0 : CoordRep k Q (Pi.single i (1 : ℕ)))) :=
      subsingleton_extSpace_restrict (vertexProjective_ext_subsingleton v _) R
    have hpos := projective_euler_pos_on_support hQ R.restrict b hdim (fun i _ ↦ hb i) hExt
    let _ := hHR
    have heuler := finrank_homSpace_sub_finrank_extSpace R.restrict B
    simp only [Module.finrank_zero_of_subsingleton, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin, Nat.cast_zero, zero_sub] at heuler
    lia
  exact ⟨fun f g ↦ (hzero f).trans (hzero g).symm⟩

/-- The boundary case constructs all universal projectives directly from sincerity and
perpendicularity; the old Hom(E,P_v)=0 hypotheses are discharged. -/
theorem exists_perpendicular_projectives_of_sincere_perp
    {height : Q → ℕ} (hQ : IsAcyclicBy height) {e b : Q → ℕ}
    (E : CoordRep k Q e) (B : CoordRep k Q b) (hb : ∀ i, 0 < b i)
    (hH : Subsingleton (homSpace E B))
    (hEnd : Module.finrank k (homSpace E E) = 1) (hExt : Subsingleton (extSpace E E)) :
    ∃ T : ∀ v, UniversalProjectiveExtension E v,
      (∀ v, Subsingleton (homSpace E (T v).total) ∧ Subsingleton (extSpace E (T v).total)) ∧
      ∀ (d : Q → ℕ) (M : CoordRep k Q d),
        Subsingleton (homSpace E M) → Subsingleton (extSpace E M) →
        ∀ v, Nonempty (homSpace (T v).total M ≃ₗ[k] (Fin (d v) → k)) ∧
          Subsingleton (extSpace (T v).total M) :=
  exists_perpendicular_projectives hQ E hEnd hExt
    (hom_vertexProjective_subsingleton_of_sincere_perp hQ E B hb hH)

namespace UniversalProjectiveExtension

variable {e : Q → ℕ} {E : CoordRep k Q e} {v : Q}

/-- The old path generator, as a vector in the actual extension. -/
def generatorVector (T : UniversalProjectiveExtension E v) : Fin (T.q v) → k :=
  ((T.base v).symm (Finsupp.single Path.nil 1) : T.subobject.carrier v)

/-- Every target vector is the value of an actual morphism on the old path generator. -/
theorem exists_hom_generatorVector (T : UniversalProjectiveExtension E v)
    {b : Q → ℕ} (B : CoordRep k Q b)
    (hH : Subsingleton (homSpace E B)) (hExt : Subsingleton (extSpace E B))
    (x : Fin (b v) → k) :
    ∃ f : homSpace T.total B, f.val v T.generatorVector = x := by
  classical
  have hbase (i j : Q) (c : i ⟶ j) (y : T.subobject.carrier i) :
      (T.base j) (T.subobject.restrict i j c y) =
        vertexProjective (k := k) v i j c (T.base i y) := by
    have h := congrArg (fun A ↦ A i j c (T.base i y)) T.base_eq
    simpa only [transport, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] using h
  let g : homSpace T.subobject.restrict B :=
    ⟨fun i ↦ ((vertexProjectiveHom v B x).val i).comp (T.base i).toLinearMap, by
      rw [mem_homSpace]
      intro i j c
      refine LinearMap.ext fun y ↦ ?_
      change B i j c ((vertexProjectiveHom v B x).val i (T.base i y)) =
        (vertexProjectiveHom v B x).val j (T.base j (T.subobject.restrict i j c y))
      rw [hbase]
      exact LinearMap.congr_fun
        ((mem_homSpace _ _ _).mp (vertexProjectiveHom v B x).property i j c) (T.base i y)⟩
  obtain ⟨hQH, hQE⟩ := T.quotient_perpendicular B hH hExt
  let _ := hQH
  let _ := hQE
  obtain ⟨f, hf⟩ := (homRestrict_bijective_of_perp T.subobject B).surjective g
  refine ⟨f, ?_⟩
  have hh := congrArg (fun t : homSpace T.subobject.restrict B ↦
    t.val v ((T.base v).symm (Finsupp.single Path.nil 1))) hf
  change f.val v T.generatorVector = _ at hh
  simpa [g, vertexProjectiveHom, pathAction] using hh

end UniversalProjectiveExtension

/-- The finite direct sum of the constructed universal projectives has enough maps to
surject onto every perpendicular representation, using one copy for every vertex basis
vector. This supplies generation, not merely a Hom-dimension calculation. -/
theorem perpendicularGenerator_surjection {e : Q → ℕ} (E : CoordRep k Q e)
    (T : ∀ v, UniversalProjectiveExtension E v)
    {b : Q → ℕ} (B : CoordRep k Q b)
    (hH : Subsingleton (homSpace E B)) (hExt : Subsingleton (extSpace E B)) :
    ∃ f : homSpace (piRep (fun i : Σ v, Fin (b v) ↦ (T i.1).total)) B,
      ∀ v, Function.Surjective (f.val v) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let I := Σ v, Fin (b v)
  choose φ hφ using fun i : I ↦ (T i.1).exists_hom_generatorVector B hH hExt
    (Pi.single i.2 1)
  let H := homSpacePiSourceEquiv (fun i : I ↦ (T i.1).total) B
  let f := H.symm φ
  refine ⟨f, fun v ↦ LinearMap.range_eq_top.mp ?_⟩
  apply top_unique
  rw [← (Pi.basisFun k (Fin (b v))).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨r, rfl⟩
  let i : I := ⟨v, r⟩
  have hh := congrArg (fun F ↦ (F i).val v (T v).generatorVector) (H.apply_symm_apply φ)
  change f.val v (Pi.single i (T v).generatorVector) = _ at hh
  have he := hh.trans (hφ i)
  exact ⟨Pi.single i (T v).generatorVector, by simpa [i] using he⟩

/-- The source of the evaluation surjection really lies in the perpendicular category
and has no Ext to any perpendicular target. Finite generation and projectivity are
proved for the actual direct sum, without replacing them by dimension identities. -/
theorem perpendicularGenerator_properties {height : Q → ℕ} (hQ : IsAcyclicBy height)
    {e : Q → ℕ} (E : CoordRep k Q e) (T : ∀ v, UniversalProjectiveExtension E v)
    (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
      Subsingleton (extSpace E (T v).total))
    {b : Q → ℕ} (B : CoordRep k Q b)
    (hH : Subsingleton (homSpace E B)) (hExt : Subsingleton (extSpace E B)) :
    let G := piRep (fun i : Σ v, Fin (b v) ↦ (T i.1).total)
    Subsingleton (homSpace E G) ∧ Subsingleton (extSpace E G) ∧
      Subsingleton (extSpace G B) ∧
      ∃ f : homSpace G B, ∀ v, Function.Surjective (f.val v) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let I := Σ v, Fin (b v)
  let G := piRep (fun i : I ↦ (T i.1).total)
  have hGH : Subsingleton (homSpace E G) := by
    let _ (i : I) := (hT i.1).1
    exact (homSpacePiEquiv E (fun i : I ↦ (T i.1).total)).injective.subsingleton
  have hGE : Subsingleton (extSpace E G) := by
    apply (Module.finrank_zero_iff (R := k)).mp
    rw [finrank_extSpace_pi]
    apply Finset.sum_eq_zero
    intro i _
    let _ := (hT i.1).2
    exact Module.finrank_zero_of_subsingleton
  have hGB : Subsingleton (extSpace G B) := by
    apply (Module.finrank_zero_iff (R := k)).mp
    rw [finrank_extSpace_pi_source]
    apply Finset.sum_eq_zero
    intro i _
    let _ (j : Q) : Finite (Path i.1 j) := finite_paths_of_height hQ i.1 j
    let _ := (T i.1).ext_subsingleton B hH hExt
    exact Module.finrank_zero_of_subsingleton
  exact ⟨hGH, hGE, hGB, perpendicularGenerator_surjection E T B hH hExt⟩

end Quiver.RepSpace.Reduction
