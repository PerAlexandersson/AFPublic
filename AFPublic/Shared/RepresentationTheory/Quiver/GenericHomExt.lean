/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.SchofieldDeterminant
import AFPublic.Shared.LinearAlgebra.Matrix.GenericRankZariski
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Generically
public import AFPublic.Shared.AlgebraicGeometry.AffineVariety.KernelBundle
public import AFPublic.Shared.AlgebraicGeometry.AffineVariety.BorelOrbit
public import AFPublic.Shared.LinearAlgebra.Matrix.GenericRank

/-! # Generic Hom and Ext dimensions of coordinate representations -/

@[expose] public section

open AlgebraicGeometry

namespace Quiver.RepSpace

universe u v w

variable {Q : Type v} [Quiver.{w} Q] (d e : Q → ℕ) (k : Type u) [Field k]

/-- Affine coordinates on a pair of representations, with disjoint arrow variables. -/
noncomputable def pairCoordsEquiv :
    (CoordRep k Q d × CoordRep k Q e) ≃ₗ[k] (RepVar d ⊕ RepVar e → k) :=
  ((arrowCoords d d k).prodCongr (arrowCoords e e k)).trans
    (LinearEquiv.sumArrowLequivProdArrow (RepVar d) (RepVar e) k k).symm

variable {d e k}

@[simp] theorem pairCoordsEquiv_apply (A : CoordRep k Q d) (B : CoordRep k Q e) :
    pairCoordsEquiv d e k (A, B) = coords A B := rfl

@[simp] theorem coords_pairCoordsEquiv_symm (x : RepVar d ⊕ RepVar e → k) :
    coords ((pairCoordsEquiv d e k).symm x).1 ((pairCoordsEquiv d e k).symm x).2 = x :=
  (pairCoordsEquiv d e k).apply_symm_apply x

/-- Hom dimension as a function on affine coordinates of a pair of representations. -/
noncomputable def homDimension (x : RepVar d ⊕ RepVar e → k) : ℕ :=
  Module.finrank k (homSpace ((pairCoordsEquiv d e k).symm x).1
    ((pairCoordsEquiv d e k).symm x).2)

/-- Ext dimension as a function on affine coordinates of a pair of representations. -/
noncomputable def extDimension (x : RepVar d ⊕ RepVar e → k) : ℕ :=
  Module.finrank k (extSpace ((pairCoordsEquiv d e k).symm x).1
    ((pairCoordsEquiv d e k).symm x).2)

@[simp] theorem homDimension_coords (A : CoordRep k Q d) (B : CoordRep k Q e) :
    homDimension (coords A B) = Module.finrank k (homSpace A B) := by
  rw [homDimension, ← pairCoordsEquiv_apply, LinearEquiv.symm_apply_apply]

@[simp] theorem extDimension_coords (A : CoordRep k Q d) (B : CoordRep k Q e) :
    extDimension (coords A B) = Module.finrank k (extSpace A B) := by
  rw [extDimension, ← pairCoordsEquiv_apply, LinearEquiv.symm_apply_apply]

variable [Fintype Q] [∀ i j : Q, Finite (i ⟶ j)]

variable (d e k) in
/-- The integral universal differential, with coefficients mapped into the ground field. -/
noncomputable def homDifferentialPoly :
    Matrix (AIdx d e) (VIdx d e) (MvPolynomial (RepVar d ⊕ RepVar e) k) :=
  (diffMatrixPoly d e).map (MvPolynomial.map (Int.castRingHom k))

omit [∀ i j : Q, Finite (i ⟶ j)] in
/-- Evaluation of the ground-field polynomial matrix recovers the Hom differential matrix. -/
theorem evalMatrix_homDifferentialPoly (A : CoordRep k Q d) (B : CoordRep k Q e) :
    evalMatrix (homDifferentialPoly d e k) (coords A B) = diffMatrix A B := by
  rw [diffMatrix_eq_aeval]
  ext i j
  change MvPolynomial.eval (coords A B)
    (MvPolynomial.map (Int.castRingHom k) (diffMatrixPoly d e i j)) = _
  rw [MvPolynomial.eval_map]
  rfl

omit [∀ i j : Q, Finite (i ⟶ j)] in
/-- The differential matrix has the same rank as the original linear map. -/
theorem rank_diffMatrix (A : CoordRep k Q d) (B : CoordRep k Q e) :
    (diffMatrix A B).rank = Module.finrank k (LinearMap.range (homDifferential A B)) := by
  classical
  change Module.finrank k (LinearMap.range (Matrix.toLin' (LinearMap.toMatrix'
    (((arrowCoords d e k).toLinearMap.comp (homDifferential A B)).comp
      (vertexCoords d e k).symm.toLinearMap)))) = _
  rw [Matrix.toLin'_toMatrix', LinearMap.range_comp_of_range_eq_top _
    (vertexCoords d e k).symm.range, LinearMap.range_comp]
  exact (arrowCoords d e k).finrank_map_eq _

omit [∀ i j : Q, Finite (i ⟶ j)] in
/-- Hom dimension is the nullity of the polynomial matrix at the corresponding pair. -/
theorem finrank_homSpace_eq_finrank_ker (A : CoordRep k Q d) (B : CoordRep k Q e) :
    Module.finrank k (homSpace A B) = Module.finrank k
      (LinearMap.ker (evalMatrix (homDifferentialPoly d e k) (coords A B)).mulVecLin) := by
  rw [evalMatrix_homDifferentialPoly]
  have h₁ := (homDifferential A B).finrank_range_add_finrank_ker
  have h₂ := (diffMatrix A B).mulVecLin.finrank_range_add_finrank_ker
  have hv := (vertexCoords d e k).finrank_eq
  rw [Module.finrank_fintype_fun_eq_card] at hv h₂
  have hr := rank_diffMatrix A B
  change Module.finrank k (LinearMap.range (diffMatrix A B).mulVecLin) = _ at hr
  change Module.finrank k (LinearMap.ker (homDifferential A B)) = _
  lia

/-- Ext dimension is the corank of the polynomial matrix at the corresponding pair. -/
theorem finrank_extSpace_eq_finrank_coker (A : CoordRep k Q d) (B : CoordRep k Q e) :
    Module.finrank k (extSpace A B) = Module.finrank k
      ((AIdx d e → k) ⧸ LinearMap.range
        (evalMatrix (homDifferentialPoly d e k) (coords A B)).mulVecLin) := by
  let _ : ∀ i j : Q, Fintype (i ⟶ j) := fun i j ↦ Fintype.ofFinite (i ⟶ j)
  rw [evalMatrix_homDifferentialPoly]
  have h₁ := (LinearMap.range (homDifferential A B)).finrank_quotient_add_finrank
  have h₂ := (LinearMap.range (diffMatrix A B).mulVecLin).finrank_quotient_add_finrank
  have ha := (arrowCoords d e k).finrank_eq
  rw [Module.finrank_fintype_fun_eq_card] at ha h₂
  have hr := rank_diffMatrix A B
  change Module.finrank k (LinearMap.range (diffMatrix A B).mulVecLin) = _ at hr
  change Module.finrank k (_ ⧸ LinearMap.range (homDifferential A B)) = _
  lia

omit [∀ i j : Q, Finite (i ⟶ j)] in
/-- In affine coordinates, Hom dimension is the evaluated nullity. -/
theorem homDimension_eq_finrank_ker (x : RepVar d ⊕ RepVar e → k) :
    homDimension x =
      Module.finrank k (LinearMap.ker (evalMatrix (homDifferentialPoly d e k) x).mulVecLin) := by
  have h := finrank_homSpace_eq_finrank_ker
    ((pairCoordsEquiv d e k).symm x).1 ((pairCoordsEquiv d e k).symm x).2
  rwa [coords_pairCoordsEquiv_symm] at h

/-- In affine coordinates, Ext dimension is the evaluated corank. -/
theorem extDimension_eq_finrank_coker (x : RepVar d ⊕ RepVar e → k) :
    extDimension x = Module.finrank k
      ((AIdx d e → k) ⧸ LinearMap.range (evalMatrix (homDifferentialPoly d e k) x).mulVecLin) := by
  have h := finrank_extSpace_eq_finrank_coker
    ((pairCoordsEquiv d e k).symm x).1 ((pairCoordsEquiv d e k).symm x).2
  rwa [coords_pairCoordsEquiv_symm] at h

variable (d e k)

/-- The generic morphism dimension `hom(d,e)`, computed by generic nullity. -/
noncomputable def genericHom : ℕ :=
  Fintype.card (VIdx d e) - (homDifferentialPoly d e k).genericRank

/-- The generic extension dimension `ext(d,e)`, computed by generic corank. -/
noncomputable def genericExt : ℕ :=
  Nat.card (AIdx d e) - (homDifferentialPoly d e k).genericRank

omit [Fintype Q] in
/-- Hom dimension is upper semicontinuous in affine pair coordinates. -/
theorem isUpperSemicontinuousPoset_homDimension [Finite Q] :
    @IsUpperSemicontinuousPoset (RepVar d ⊕ RepVar e → k) ℕ
      (affineZariskiTopology k (RepVar d ⊕ RepVar e)) _ (homDimension (d := d) (e := e)) := by
  let _ : Fintype Q := Fintype.ofFinite Q
  simp_rw [funext homDimension_eq_finrank_ker]
  exact isUpperSemicontinuousPoset_finrank_ker (homDifferentialPoly d e k)

omit [Fintype Q] in
/-- Ext dimension is upper semicontinuous in affine pair coordinates. -/
theorem isUpperSemicontinuousPoset_extDimension [Finite Q] :
    @IsUpperSemicontinuousPoset (RepVar d ⊕ RepVar e → k) ℕ
      (affineZariskiTopology k (RepVar d ⊕ RepVar e)) _ (extDimension (d := d) (e := e)) := by
  let _ : Fintype Q := Fintype.ofFinite Q
  simp_rw [funext extDimension_eq_finrank_coker]
  exact isUpperSemicontinuousPoset_finrank_coker (homDifferentialPoly d e k)

omit [Fintype Q] [∀ i j : Q, Finite (i ⟶ j)] in
/-- Hom dimension has finite image on every subset. -/
theorem finite_homDimension_image [Finite Q] (U : Set (RepVar d ⊕ RepVar e → k)) :
    (homDimension '' U).Finite := by
  let _ : Fintype Q := Fintype.ofFinite Q
  simp_rw [funext homDimension_eq_finrank_ker]
  exact finite_finrank_ker_evalMatrix_image (homDifferentialPoly d e k) U

omit [Fintype Q] in
/-- Ext dimension has finite image on every subset. -/
theorem finite_extDimension_image [Finite Q] (U : Set (RepVar d ⊕ RepVar e → k)) :
    (extDimension '' U).Finite := by
  let _ : Fintype Q := Fintype.ofFinite Q
  simp_rw [funext extDimension_eq_finrank_coker]
  exact finite_finrank_coker_evalMatrix_image (homDifferentialPoly d e k) U

/-- `hom(d,e)` is the Hom dimension at a generic pair. -/
theorem generically_homDimension_eq :
    MvPolynomial.Generically k fun x : RepVar d ⊕ RepVar e → k ↦
      homDimension x = genericHom d e k := by
  simpa only [homDimension_eq_finrank_ker, genericHom] using
    (homDifferentialPoly d e k).generically_finrank_ker_eq

/-- `ext(d,e)` is the Ext dimension at a generic pair. -/
theorem generically_extDimension_eq :
    MvPolynomial.Generically k fun x : RepVar d ⊕ RepVar e → k ↦
      extDimension x = genericExt d e k := by
  let _ : ∀ i j : Q, Fintype (i ⟶ j) := fun i j ↦ Fintype.ofFinite (i ⟶ j)
  simpa only [extDimension_eq_finrank_coker, genericExt, Nat.card_eq_fintype_card] using
    (homDifferentialPoly d e k).generically_finrank_coker_eq

variable {d e k}

/-- Every pair has Hom dimension at least the generic value. -/
theorem genericHom_le (A : CoordRep k Q d) (B : CoordRep k Q e) :
    genericHom d e k ≤ Module.finrank k (homSpace A B) := by
  have hr := (homDifferentialPoly d e k).rank_map_eval_le_genericRank (coords A B)
  change (evalMatrix (homDifferentialPoly d e k) (coords A B)).rank ≤ _ at hr
  rw [evalMatrix_homDifferentialPoly, rank_diffMatrix] at hr
  have hd := (homDifferential A B).finrank_range_add_finrank_ker
  have hv := (vertexCoords d e k).finrank_eq
  rw [Module.finrank_fintype_fun_eq_card] at hv
  unfold genericHom homSpace
  lia

/-- Every pair has Ext dimension at least the generic value. -/
theorem genericExt_le (A : CoordRep k Q d) (B : CoordRep k Q e) :
    genericExt d e k ≤ Module.finrank k (extSpace A B) := by
  let _ : ∀ i j : Q, Fintype (i ⟶ j) := fun i j ↦ Fintype.ofFinite (i ⟶ j)
  have hr := (homDifferentialPoly d e k).rank_map_eval_le_genericRank (coords A B)
  change (evalMatrix (homDifferentialPoly d e k) (coords A B)).rank ≤ _ at hr
  rw [evalMatrix_homDifferentialPoly, rank_diffMatrix] at hr
  have hd := (LinearMap.range (homDifferential A B)).finrank_quotient_add_finrank
  have ha := (arrowCoords d e k).finrank_eq
  rw [Module.finrank_fintype_fun_eq_card] at ha
  unfold genericExt extSpace
  rw [Nat.card_eq_fintype_card]
  lia

variable (d e k) [Infinite k]

/-- The generic Hom value is the topological generic minimum on the pair space. -/
theorem genericHom_eq_genericMinValue :
    genericHom d e k =
      @genericMinValue (RepVar d ⊕ RepVar e → k) ℕ
        (affineZariskiTopology k (RepVar d ⊕ RepVar e)) _ homDimension Set.univ
        isIrreducible_affineZariski_univ (isUpperSemicontinuousPoset_homDimension d e k)
        (finite_homDimension_image d e k Set.univ) := by
  exact (generically_homDimension_eq d e k).eq_of_eq
    (MvPolynomial.generically_eq_genericMinValue _
      (isUpperSemicontinuousPoset_homDimension d e k) (finite_homDimension_image d e k Set.univ))

/-- The generic Ext value is the topological generic minimum on the pair space. -/
theorem genericExt_eq_genericMinValue :
    genericExt d e k =
      @genericMinValue (RepVar d ⊕ RepVar e → k) ℕ
        (affineZariskiTopology k (RepVar d ⊕ RepVar e)) _ extDimension Set.univ
        isIrreducible_affineZariski_univ (isUpperSemicontinuousPoset_extDimension d e k)
        (finite_extDimension_image d e k Set.univ) := by
  exact (generically_extDimension_eq d e k).eq_of_eq
    (MvPolynomial.generically_eq_genericMinValue _
      (isUpperSemicontinuousPoset_extDimension d e k) (finite_extDimension_image d e k Set.univ))

/-- Both generic values are attained simultaneously by a pair of representations. -/
theorem exists_pair_finrank_homSpace_extSpace_eq :
    ∃ (A : CoordRep k Q d) (B : CoordRep k Q e),
      Module.finrank k (homSpace A B) = genericHom d e k ∧
      Module.finrank k (extSpace A B) = genericExt d e k := by
  obtain ⟨x, hxH, hxE⟩ :=
    ((generically_homDimension_eq d e k).and (generically_extDimension_eq d e k)).exists_point
  exact ⟨((pairCoordsEquiv d e k).symm x).1, ((pairCoordsEquiv d e k).symm x).2, hxH, hxE⟩

/-- The generic Hom and Ext values satisfy the Euler identity (DW Lemma 2.1). -/
theorem genericHom_sub_genericExt [∀ i j : Q, Fintype (i ⟶ j)] :
    (genericHom d e k : ℤ) - genericExt d e k =
      eulerForm Q (fun i ↦ (d i : ℤ)) (fun i ↦ (e i : ℤ)) := by
  obtain ⟨A, B, hH, hE⟩ := exists_pair_finrank_homSpace_extSpace_eq d e k
  have h := finrank_homSpace_sub_finrank_extSpace A B
  simpa only [hH, hE, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using h

end Quiver.RepSpace
