/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.AlgebraicGeometry.AffineVariety.ModuleZariski
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Subrepresentation
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Forward
import AFPublic.Shared.RepresentationTheory.Quiver.Hereditary
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-! # General subrepresentations and hereditary Ext bounds -/

@[expose] public section

universe u v w

namespace Quiver

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]

/-- Transport coordinate representations along equality of dimension vectors. -/
def CoordRep.cast {d d' : Q → ℕ} (h : d = d') :
    CoordRep k Q d ≃ₗ[k] CoordRep k Q d' := by
  subst d'
  exact LinearEquiv.refl k _

namespace RepSpace

variable {δ ε α β d d' e e' : Q → ℕ}

/-- A general representation of dimension `α` has a subrepresentation of dimension `δ`. -/
def GeneralSub (k : Type u) [Field k] (δ α : Q → ℕ) : Prop :=
  MvPolynomial.Generically k fun y : RepVar α → k ↦
    HasSubrepOfDim ((arrowCoords α α k).symm y) δ

/-- The sum convention used by the graph chart agrees with `GeneralSub`. -/
theorem generalSub_add_iff :
    GeneralSub k α (fun i ↦ α i + β i) ↔ GeneralSubrep α β k := Iff.rfl

/-- Transport the subrepresentation dimension and ambient dimension together. -/
theorem hasSubrepOfDim_cast (h : d = d') (hδ : δ = ε) (A : CoordRep k Q d) :
    HasSubrepOfDim (CoordRep.cast h A) ε ↔ HasSubrepOfDim A δ := by
  subst d'
  subst ε
  rfl

/-- General subrepresentations depend only on the two dimension vectors. -/
theorem generalSub_cast (hδ : δ = ε) (hα : α = β) :
    GeneralSub k δ α ↔ GeneralSub k ε β := by
  subst ε
  subst β
  rfl

/-- A subrepresentation dimension cannot exceed the ambient dimension. -/
theorem GeneralSub.le [Infinite k] (h : GeneralSub k δ α) : δ ≤ α := by
  obtain ⟨y, K, hK⟩ := h.exists_point
  intro i
  have hi := Submodule.finrank_le (K.carrier i)
  simpa only [hK i, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hi

omit [Quiver Q] in
/-- Equality of an ambient dimension with its subspace-plus-quotient decomposition. -/
theorem add_sub_dim_eq (h : δ ≤ α) : (fun i ↦ δ i + (α i - δ i)) = α := by
  funext i
  exact Nat.add_sub_of_le (h i)

/-- The G1 theorem in difference notation (DW Theorem 2.7). -/
theorem generalSub_iff_genericExt_eq_zero [Fintype Q]
    [∀ i j : Q, Finite (i ⟶ j)] [IsAlgClosed k] [CharZero k] (h : δ ≤ α) :
    GeneralSub k δ α ↔ genericExt δ (α - δ) k = 0 := by
  have hcast : GeneralSub k δ (fun i ↦ δ i + (α - δ) i) ↔ GeneralSub k δ α :=
    generalSub_cast rfl (add_sub_dim_eq h)
  exact hcast.symm.trans (generalSub_add_iff.trans
    (generalSubrep_iff_genericExt_eq_zero δ (α - δ) k))

section Transport

variable {V W V' W' : Q → Type*}
variable [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
variable [∀ i, AddCommGroup (V' i)] [∀ i, Module k (V' i)]
variable [∀ i, AddCommGroup (W' i)] [∀ i, Module k (W' i)]

/-- Change the vector space at each vertex by a linear equivalence. -/
def transport (s : ∀ i, V i ≃ₗ[k] V' i) (A : RepSpace k Q V) : RepSpace k Q V' :=
  fun i j a ↦ (s j).toLinearMap.comp ((A i j a).comp (s i).symm.toLinearMap)

/-- Transport of morphisms under changes of vertex spaces. -/
def homSpaceTransport (s : ∀ i, V i ≃ₗ[k] V' i) (t : ∀ i, W i ≃ₗ[k] W' i)
    (A : RepSpace k Q V) (B : RepSpace k Q W) :
    homSpace A B ≃ₗ[k] homSpace (transport s A) (transport t B) where
  toFun f := ⟨fun i ↦ (t i).toLinearMap.comp ((f.val i).comp (s i).symm.toLinearMap), by
    apply (mem_homSpace _ _ _).mpr
    intro i j a
    ext x
    have hf := DFunLike.congr_fun ((mem_homSpace A B f.val).mp f.property i j a)
      ((s i).symm x)
    simpa [transport, LinearMap.comp_apply] using congrArg (t j) hf⟩
  invFun f := ⟨fun i ↦ (t i).symm.toLinearMap.comp ((f.val i).comp (s i).toLinearMap), by
    apply (mem_homSpace _ _ _).mpr
    intro i j a
    ext x
    have hf := DFunLike.congr_fun
      ((mem_homSpace _ _ f.val).mp f.property i j a) (s i x)
    have he := congrArg (t j).symm hf
    simpa [transport, LinearMap.comp_apply] using he⟩
  left_inv f := by ext i x; simp [LinearMap.comp_apply]
  right_inv f := by ext i x; simp [LinearMap.comp_apply]
  map_add' f g := by ext i x; simp [LinearMap.comp_apply]
  map_smul' c f := by ext i x; simp [LinearMap.comp_apply]

/-- An injective representation morphism carries subrepresentations to subrepresentations
of the same dimension. -/
theorem HasSubrepOfDim.of_injective {A : RepSpace k Q V} {B : RepSpace k Q W}
    (f : homSpace A B) (hf : ∀ i, Function.Injective (f.val i))
    (h : HasSubrepOfDim A δ) : HasSubrepOfDim B δ := by
  obtain ⟨K, hK⟩ := h
  let L : Subrep B :=
    { carrier := fun i ↦ (K.carrier i).map (f.val i)
      map_le := by
        intro i j a z hz
        rcases hz with ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨A i j a x, K.map_le i j a ⟨x, hx, rfl⟩, ?_⟩
        exact (DFunLike.congr_fun ((mem_homSpace A B f.val).mp f.property i j a) x).symm }
  refine ⟨L, fun i ↦ ?_⟩
  change Module.finrank k ((K.carrier i).map (f.val i)) = δ i
  exact (Submodule.equivMapOfInjective (f.val i) (hf i) (K.carrier i)).finrank_eq.symm
    |>.trans (hK i)

end Transport

private theorem hasSubrepOfDim_chart_of_A {δ α β : Q → ℕ}
    (x : ChartVar α β → k)
    (hx : HasSubrepOfDim ((arrowCoords α α k).symm
      (fun z ↦ x (.inr (.inl z)))) δ) :
    HasSubrepOfDim ((arrowCoords _ _ k).symm (chartMap x)) δ := by
  let A : CoordRep k Q α := fun i j a ↦ Matrix.toLin' ((chartPtEquiv x).A i j a)
  have hA : HasSubrepOfDim A δ := hx
  let f : homSpace A ((arrowCoords _ _ k).symm (chartMap x)) :=
    ⟨fun i ↦ graphLinear ((chartPtEquiv x).C i), (mem_homSpace _ _ _).mpr
      (fun i j a ↦ chartMap_comp_graphLinear x i j a)⟩
  apply hA.of_injective f
  intro i y z hyz
  funext r
  have he := congrFun hyz (finSumFinEquiv (.inl r))
  change graphLinear ((chartPtEquiv x).C i) y (finSumFinEquiv (.inl r)) =
    graphLinear ((chartPtEquiv x).C i) z (finSumFinEquiv (.inl r)) at he
  simpa only [graphLinear_apply_inl] using he

/-- Transitivity in the sum convention, by restricting the dominant graph chart to the
basic open where its subrepresentation block has the required subrepresentation. -/
theorem generalSub_trans_add [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] [IsAlgClosed k]
    (h₁ : GeneralSub k δ ε) (h₂ : GeneralSubrep ε β k) :
    GeneralSub k δ (fun i ↦ ε i + β i) := by
  classical
  obtain ⟨f, hf, hsub⟩ := h₁
  let ι : RepVar ε → ChartVar ε β := fun z ↦ .inr (.inl z)
  have hι : Function.Injective ι := fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)
  have hf' : MvPolynomial.rename ι f ≠ 0 :=
    (MvPolynomial.rename_eq_zero_iff_of_injective f hι).not.mpr hf
  obtain ⟨g, hg, himage⟩ :=
    AlgebraicIndependent.exists_ne_zero_setOf_eval_ne_zero_subset_image_basicOpen
      (algebraicIndependent_chartPoly_of_generalSubrep ε β k h₂) hf'
  refine ⟨g, hg, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, hxy⟩ := himage hy
  have hxy' : chartMap x = y := by simpa only [eval_chartPoly] using hxy
  rw [← hxy']
  apply hasSubrepOfDim_chart_of_A x
  apply hsub
  simpa only [Set.mem_ofPred_eq, MvPolynomial.eval_rename, Function.comp_def, ι] using hx

/-- General subrepresentation dimensions form a transitive relation. -/
theorem GeneralSub.trans [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] [IsAlgClosed k]
    (h₁ : GeneralSub k δ ε) (h₂ : GeneralSub k ε α) : GeneralSub k δ α := by
  have heq : (fun i ↦ ε i + (α - ε) i) = α := add_sub_dim_eq h₂.le
  have h₂' : GeneralSubrep ε (α - ε) k := by rwa [← generalSub_add_iff, heq]
  have h := generalSub_trans_add h₁ h₂'
  rwa [heq] at h

section Finite

variable [Fintype Q] [∀ i j : Q, Finite (i ⟶ j)]

section Pointwise

variable {V W : Q → Type*}
variable [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
variable [∀ i, FiniteDimensional k (V i)] [∀ i, FiniteDimensional k (W i)]
variable {A : RepSpace k Q V} {B : RepSpace k Q W}

omit [Fintype Q] in
/-- Restricting the first argument of hereditary Ext cannot increase its dimension. -/
theorem finrank_extSpace_restrict_le [Finite Q] (K : Subrep A) (B : RepSpace k Q W) :
    Module.finrank k (extSpace K.restrict B) ≤ Module.finrank k (extSpace A B) :=
  LinearMap.finrank_le_finrank_of_surjective (extSpace_restrict_surjective K B)

omit [Fintype Q] in
/-- Passing to a quotient in the second argument cannot increase hereditary Ext. -/
theorem finrank_extSpace_quotient_le [Finite Q] (A : RepSpace k Q V) (L : Subrep B) :
    Module.finrank k (extSpace A L.quotient) ≤ Module.finrank k (extSpace A B) :=
  LinearMap.finrank_le_finrank_of_surjective (extSpace_quotient_surjective A L)

/-- The generic minimum bounds Ext for arbitrary finite-dimensional vertex spaces of the
specified dimensions. This includes nongeneral subrepresentations. -/
theorem genericExt_le_of_finrank (A : RepSpace k Q V) (B : RepSpace k Q W)
    (hV : ∀ i, Module.finrank k (V i) = α i)
    (hW : ∀ i, Module.finrank k (W i) = β i) :
    genericExt α β k ≤ Module.finrank k (extSpace A B) := by
  classical
  let _ : ∀ i j : Q, Fintype (i ⟶ j) := fun i j ↦ Fintype.ofFinite (i ⟶ j)
  let s : ∀ i, V i ≃ₗ[k] (Fin (α i) → k) := fun i ↦
    LinearEquiv.ofFinrankEq _ _ (by simpa using hV i)
  let t : ∀ i, W i ≃ₗ[k] (Fin (β i) → k) := fun i ↦
    LinearEquiv.ofFinrankEq _ _ (by simpa using hW i)
  have hH := (homSpaceTransport s t A B).finrank_eq
  have hE := finrank_homSpace_sub_finrank_extSpace A B
  have hE' := finrank_homSpace_sub_finrank_extSpace (transport s A) (transport t B)
  simp only [hV, hW] at hE
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hE'
  have hle := genericExt_le (d := α) (e := β) (transport s A) (transport t B)
  lia

/-- Compare the generic minimum with the value at any subrepresentation of the right dimension. -/
theorem genericExt_le_finrank_extSpace_of_subrep
    (K : Subrep A) (B : CoordRep k Q β)
    (hK : ∀ i, Module.finrank k (K.carrier i) = δ i) :
    genericExt δ β k ≤ Module.finrank k (extSpace A B) :=
  (genericExt_le_of_finrank K.restrict B hK (fun i ↦ by simp)).trans
    (finrank_extSpace_restrict_le K B)

end Pointwise

/-- The Euler bound at a subrepresentation, with the entire target retained. -/
theorem neg_eulerForm_le_finrank_extSpace_of_subrep [∀ i j : Q, Fintype (i ⟶ j)]
    (A : CoordRep k Q α) (B : CoordRep k Q β) (K : Subrep A)
    (hK : ∀ i, Module.finrank k (K.carrier i) = δ i) :
    -eulerForm Q (fun i ↦ (δ i : ℤ)) (fun i ↦ (β i : ℤ)) ≤
      Module.finrank k (extSpace A B) := by
  have he := finrank_homSpace_sub_finrank_extSpace K.restrict B
  have hle := finrank_extSpace_restrict_le K B
  simp only [hK, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at he
  lia

omit [Fintype Q] [∀ i j : Q, Finite (i ⟶ j)] in
private theorem generically_hasSubrep_left (h : GeneralSub k δ α) :
    MvPolynomial.Generically k fun x : RepVar α ⊕ RepVar β → k ↦
      HasSubrepOfDim ((pairCoordsEquiv α β k).symm x).1 δ := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨MvPolynomial.rename Sum.inl f,
    (MvPolynomial.rename_eq_zero_iff_of_injective f Sum.inl_injective).not.mpr hf, ?_⟩
  intro x hx
  apply h (x ∘ Sum.inl)
  simpa only [MvPolynomial.eval_rename] using hx

omit [Fintype Q] [∀ i j : Q, Finite (i ⟶ j)] in
private theorem generically_hasSubrep_right (h : GeneralSub k ε β) :
    MvPolynomial.Generically k fun x : RepVar α ⊕ RepVar β → k ↦
      HasSubrepOfDim ((pairCoordsEquiv α β k).symm x).2 ε := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨MvPolynomial.rename Sum.inr f,
    (MvPolynomial.rename_eq_zero_iff_of_injective f Sum.inr_injective).not.mpr hf, ?_⟩
  intro x hx
  apply h (x ∘ Sum.inr)
  simpa only [MvPolynomial.eval_rename] using hx

/-- The lower bound in the source-variable maximum of DW Theorem 2.19. -/
theorem neg_eulerForm_le_genericExt_of_generalSub [Infinite k]
    [∀ i j : Q, Fintype (i ⟶ j)] (h : GeneralSub k δ α) :
    -eulerForm Q (fun i ↦ (δ i : ℤ)) (fun i ↦ (β i : ℤ)) ≤ genericExt α β k := by
  obtain ⟨x, ⟨K, hK⟩, hE⟩ :=
    ((generically_hasSubrep_left (β := β) h).and
      (generically_extDimension_eq α β k)).exists_point
  have hb := neg_eulerForm_le_finrank_extSpace_of_subrep
    ((pairCoordsEquiv α β k).symm x).1 ((pairCoordsEquiv α β k).symm x).2 K hK
  change Module.finrank k (extSpace _ _) = genericExt α β k at hE
  rwa [hE] at hb

/-- The lower bound in the quotient-variable maximum of DW Theorem 2.19. -/
theorem neg_eulerForm_le_genericExt_of_generalSub_right [Infinite k]
    [∀ i j : Q, Fintype (i ⟶ j)] (h : GeneralSub k ε β) :
    -eulerForm Q (fun i ↦ (α i : ℤ)) (fun i ↦ ((β i - ε i : ℕ) : ℤ)) ≤
      genericExt α β k := by
  obtain ⟨x, ⟨L, hL⟩, hE⟩ :=
    ((generically_hasSubrep_right (α := α) h).and
      (generically_extDimension_eq α β k)).exists_point
  let A := ((pairCoordsEquiv α β k).symm x).1
  have he := finrank_homSpace_sub_finrank_extSpace A L.quotient
  have hle := finrank_extSpace_quotient_le A L
  have hq (i) : Module.finrank k ((Fin (β i) → k) ⧸ L.carrier i) = β i - ε i := by
    have hd := (L.carrier i).finrank_quotient_add_finrank
    simp only [hL, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
    lia
  simp only [hq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at he
  change Module.finrank k (extSpace A _) = genericExt α β k at hE
  rw [hE] at hle
  lia

/-- Left perpendicularity of dimension vectors (DW Definition 2.6). -/
def Perp (α β : Q → ℕ) (k : Type u) [Field k] : Prop :=
  genericHom α β k = 0 ∧ genericExt α β k = 0

/-- Generic DW Remark 2.4. The integral determinant is mapped to the ground field;
this formulation also works in positive characteristic. The equivalence `τ` encodes
vanishing Euler pairing. -/
theorem genericHom_eq_zero_iff_schofieldDetPoly_ne_zero [Infinite k]
    [∀ i j : Q, Fintype (i ⟶ j)] (τ : AIdx α β ≃ VIdx α β) :
    genericHom α β k = 0 ↔
      MvPolynomial.map (Int.castRingHom k) (schofieldDetPoly α β τ) ≠ 0 := by
  constructor
  · intro h
    obtain ⟨A, B, hH, _⟩ := exists_pair_finrank_homSpace_extSpace_eq α β k
    have hb : homSpace A B = ⊥ := Submodule.finrank_eq_zero.mp (hH.trans h)
    have hdet := (schofieldDet_ne_zero_iff τ A B).mpr hb
    intro hp
    apply hdet
    rw [schofieldDet_eq_aeval]
    have hv := congrArg (MvPolynomial.eval (coords A B)) hp
    simpa only [MvPolynomial.eval_map, MvPolynomial.aeval_def,
      algebraMap_int_eq, map_zero] using hv
  · intro hp
    obtain ⟨x, hx⟩ := (show MvPolynomial.Generically k
      (fun x ↦ MvPolynomial.eval x
        (MvPolynomial.map (Int.castRingHom k) (schofieldDetPoly α β τ)) ≠ 0) from
        ⟨_, hp, fun _ hx ↦ hx⟩).exists_point
    let A := ((pairCoordsEquiv α β k).symm x).1
    let B := ((pairCoordsEquiv α β k).symm x).2
    have hd : schofieldDet τ A B ≠ 0 := by
      rw [schofieldDet_eq_aeval]
      change MvPolynomial.aeval (coords
        ((pairCoordsEquiv α β k).symm x).1 ((pairCoordsEquiv α β k).symm x).2)
        (schofieldDetPoly α β τ) ≠ 0
      simpa only [MvPolynomial.eval_map, MvPolynomial.aeval_def, algebraMap_int_eq,
        coords_pairCoordsEquiv_symm] using hx
    have hb := (schofieldDet_ne_zero_iff τ A B).mp hd
    exact Nat.eq_zero_of_le_zero ((genericHom_le A B).trans_eq
      (Submodule.finrank_eq_zero.mpr hb))

end Finite
end RepSpace
end Quiver
