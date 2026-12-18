/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FixedDivisor.Incidence
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Constructible
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.MarkedChartCover
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Generically
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.FiberDimension

/-!
# Closure of the standard marked chart

## Main declarations

* `vertexRank_homSpaceTransport`: changes of bases preserve the rank vector.
* `rankChartClosure`: the standard marked chart has the closure of the full rank stratum.

We interpolate changes of bases from the identity to independent coordinate permutations.
The matrices are invertible on a nonempty open of the affine line containing both endpoints.
If the initial morphism is standard marked, a nonempty open of this curve stays standard
marked. Its density puts the other endpoint in the chart closure. The finite permutation
cover then puts every rank-stratum point in that closure.

Source: companion `fixed-lemma-divisor`; Derksen--Weyman, arXiv:math/0608288v2,
Appendix `H(α,β)`. No Grassmannian or general smoothness theorem is needed.
-/

public section

namespace Quiver.RepSpace

open AlgebraicGeometry MvPolynomial Matrix

universe u v w

variable {k : Type u} [Field k]

private noncomputable def matrixEquiv {n : ℕ} (M : Matrix (Fin n) (Fin n) k)
    (hM : M.det ≠ 0) : (Fin n → k) ≃ₗ[k] (Fin n → k) :=
  (Matrix.GeneralLinearGroup.toLin
    (Matrix.GeneralLinearGroup.mk'' M (isUnit_iff_ne_zero.mpr hM))).toLinearEquiv

private theorem matrixEquiv_matrix {n : ℕ} (M : Matrix (Fin n) (Fin n) k)
    (hM : M.det ≠ 0) : LinearMap.toMatrix' (matrixEquiv M hM).toLinearMap = M := by
  exact LinearMap.toMatrix'_toLin' _

private theorem matrixEquiv_symm_matrix {n : ℕ} (M : Matrix (Fin n) (Fin n) k)
    (hM : M.det ≠ 0) : LinearMap.toMatrix' (matrixEquiv M hM).symm.toLinearMap = M⁻¹ := by
  exact LinearMap.toMatrix'_toLin' _

private noncomputable def matrixPath {n : ℕ} (g : (Fin n → k) ≃ₗ[k] (Fin n → k)) :
    Matrix (Fin n) (Fin n) (MvPolynomial Unit k) :=
  (1 - X () : MvPolynomial Unit k) • 1 +
    (X () : MvPolynomial Unit k) • (LinearMap.toMatrix' g.toLinearMap).map MvPolynomial.C

private theorem matrixPath_zero {n : ℕ} (g : (Fin n → k) ≃ₗ[k] (Fin n → k)) :
    (matrixPath g).map (eval (fun _ ↦ 0)) = 1 := by
  classical
  ext r s
  by_cases hrs : r = s <;> simp [matrixPath, Matrix.one_apply, hrs]

private theorem matrixPath_one {n : ℕ} (g : (Fin n → k) ≃ₗ[k] (Fin n → k)) :
    (matrixPath g).map (eval (fun _ ↦ 1)) = LinearMap.toMatrix' g.toLinearMap := by
  classical
  ext r s
  simp [matrixPath]

private theorem det_equiv_matrix_ne_zero {n : ℕ}
    (g : (Fin n → k) ≃ₗ[k] (Fin n → k)) :
    (LinearMap.toMatrix' g.toLinearMap).det ≠ 0 := by
  rw [LinearMap.det_toMatrix']
  exact g.isUnit_det'.ne_zero

private theorem eval_matrix_fraction {a b : ℕ}
    (G : Matrix (Fin a) (Fin a) (MvPolynomial Unit k))
    (H : Matrix (Fin b) (Fin b) (MvPolynomial Unit k))
    (M : Matrix (Fin b) (Fin a) k) (t : Unit → k) (r : Fin b) (s : Fin a) :
    eval t ((H * M.map MvPolynomial.C * G.adjugate :
      Matrix (Fin b) (Fin a) (MvPolynomial Unit k)) r s) / eval t G.det =
      (H.map (eval t) * M * (G.map (eval t))⁻¹ : Matrix (Fin b) (Fin a) k) r s := by
  have hm : (M.map MvPolynomial.C).map (eval t) = M := by ext i j; simp
  change ((H * M.map MvPolynomial.C * G.adjugate :
    Matrix (Fin b) (Fin a) (MvPolynomial Unit k)).map (eval t)) r s / eval t G.det = _
  have hadj : G.adjugate.map (eval t) = (G.map (eval t)).adjugate :=
    (eval t).map_adjugate G
  rw [Matrix.map_mul, Matrix.map_mul, hm, hadj, RingHom.map_det,
    Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul, Matrix.smul_apply]
  simp only [smul_eq_mul, div_eq_mul_inv]
  change _ * (G.map (eval t)).det⁻¹ = _
  exact mul_comm _ _

variable {Q : Type v} [Quiver.{w} Q]
variable {α β : Q → ℕ}

private abbrev CurveOut (α β : Q → ℕ) := (RepVar α ⊕ RepVar β) ⊕ VIdx α β

private noncomputable def curveNum (A : CoordRep k Q α) (B : CoordRep k Q β)
    (φ : homSpace A B)
    (g : ∀ i, (Fin (α i) → k) ≃ₗ[k] (Fin (α i) → k))
    (h : ∀ i, (Fin (β i) → k) ≃ₗ[k] (Fin (β i) → k)) :
    CurveOut α β → MvPolynomial Unit k :=
  Sum.elim (Sum.elim
    (fun z ↦ (matrixPath (g z.1.2.1) *
      (LinearMap.toMatrix' (A z.1.1 z.1.2.1 z.1.2.2)).map MvPolynomial.C *
      (matrixPath (g z.1.1)).adjugate :
      Matrix (Fin (α z.1.2.1)) (Fin (α z.1.1)) (MvPolynomial Unit k)) z.2.1 z.2.2)
    (fun z ↦ (matrixPath (h z.1.2.1) *
      (LinearMap.toMatrix' (B z.1.1 z.1.2.1 z.1.2.2)).map MvPolynomial.C *
      (matrixPath (h z.1.1)).adjugate :
      Matrix (Fin (β z.1.2.1)) (Fin (β z.1.1)) (MvPolynomial Unit k)) z.2.1 z.2.2))
    (fun z ↦ (matrixPath (h z.1) * (LinearMap.toMatrix' (φ.val z.1)).map MvPolynomial.C *
      (matrixPath (g z.1)).adjugate :
      Matrix (Fin (β z.1)) (Fin (α z.1)) (MvPolynomial Unit k)) z.2.1 z.2.2)

private noncomputable def curveDen
    (g : ∀ i, (Fin (α i) → k) ≃ₗ[k] (Fin (α i) → k))
    (h : ∀ i, (Fin (β i) → k) ≃ₗ[k] (Fin (β i) → k)) :
    CurveOut α β → MvPolynomial Unit k :=
  Sum.elim (Sum.elim (fun z ↦ (matrixPath (g z.1.1)).det)
    (fun z ↦ (matrixPath (h z.1.1)).det)) (fun z ↦ (matrixPath (g z.1)).det)

private def curveOpen
    (g : ∀ i, (Fin (α i) → k) ≃ₗ[k] (Fin (α i) → k))
    (h : ∀ i, (Fin (β i) → k) ≃ₗ[k] (Fin (β i) → k)) : Set (Unit → k) :=
  {t | (∀ i, eval t (matrixPath (g i)).det ≠ 0) ∧
    ∀ i, eval t (matrixPath (h i)).det ≠ 0}

omit [Quiver Q] in
private theorem isOpen_curveOpen [Finite Q]
    (g : ∀ i, (Fin (α i) → k) ≃ₗ[k] (Fin (α i) → k))
    (h : ∀ i, (Fin (β i) → k) ≃ₗ[k] (Fin (β i) → k)) :
    @IsOpen _ (affineZariskiTopology k Unit) (curveOpen g h) := by
  let _ : TopologicalSpace (Unit → k) := affineZariskiTopology k Unit
  change IsOpen ({t | ∀ i, eval t (matrixPath (g i)).det ≠ 0} ∩
    {t | ∀ i, eval t (matrixPath (h i)).det ≠ 0})
  simpa only [Set.ofPred_forall] using
    (isOpen_iInter_of_finite fun i ↦
      isOpen_affineZariski_eval_ne_zero (matrixPath (g i)).det).inter
      (isOpen_iInter_of_finite fun i ↦
        isOpen_affineZariski_eval_ne_zero (matrixPath (h i)).det)

omit [Quiver Q] in
private theorem zero_mem_curveOpen
    (g : ∀ i, (Fin (α i) → k) ≃ₗ[k] (Fin (α i) → k))
    (h : ∀ i, (Fin (β i) → k) ≃ₗ[k] (Fin (β i) → k)) :
    (fun _ ↦ 0) ∈ curveOpen g h := by
  constructor <;> intro i
  · have he := (eval (fun _ : Unit ↦ (0 : k))).map_det (matrixPath (g i))
    rw [show (eval (fun _ ↦ (0 : k))).mapMatrix (matrixPath (g i)) = 1 from
      matrixPath_zero _] at he
    rw [he, Matrix.det_one]
    exact one_ne_zero
  · have he := (eval (fun _ : Unit ↦ (0 : k))).map_det (matrixPath (h i))
    rw [show (eval (fun _ ↦ (0 : k))).mapMatrix (matrixPath (h i)) = 1 from
      matrixPath_zero _] at he
    rw [he, Matrix.det_one]
    exact one_ne_zero

omit [Quiver Q] in
private theorem one_mem_curveOpen
    (g : ∀ i, (Fin (α i) → k) ≃ₗ[k] (Fin (α i) → k))
    (h : ∀ i, (Fin (β i) → k) ≃ₗ[k] (Fin (β i) → k)) :
    (fun _ ↦ 1) ∈ curveOpen g h := by
  constructor <;> intro i
  · have he := (eval (fun _ : Unit ↦ (1 : k))).map_det (matrixPath (g i))
    exact he.trans (congrArg Matrix.det (matrixPath_one (g i))) ▸
      det_equiv_matrix_ne_zero (g i)
  · have he := (eval (fun _ : Unit ↦ (1 : k))).map_det (matrixPath (h i))
    exact he.trans (congrArg Matrix.det (matrixPath_one (h i))) ▸
      det_equiv_matrix_ne_zero (h i)

private noncomputable def curve (A : CoordRep k Q α) (B : CoordRep k Q β)
    (φ : homSpace A B)
    (g : ∀ i, (Fin (α i) → k) ≃ₗ[k] (Fin (α i) → k))
    (h : ∀ i, (Fin (β i) → k) ≃ₗ[k] (Fin (β i) → k))
    (t : Unit → k) : CurveOut α β → k :=
  fun z ↦ eval t (curveNum A B φ g h z) / eval t (curveDen g h z)

private theorem continuous_curve (A : CoordRep k Q α) (B : CoordRep k Q β)
    (φ : homSpace A B)
    (g : ∀ i, (Fin (α i) → k) ≃ₗ[k] (Fin (α i) → k))
    (h : ∀ i, (Fin (β i) → k) ≃ₗ[k] (Fin (β i) → k)) :
    @Continuous (curveOpen g h) (CurveOut α β → k)
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k Unit))
      (affineZariskiTopology k _) (fun t ↦ curve A B φ g h t.val) := by
  apply continuous_rationalMap_affineZariski
  rintro t ht ((z | z) | z)
  · exact ht.1 _
  · exact ht.2 _
  · exact ht.1 _

private noncomputable def curveEquiv
    (g : ∀ i, (Fin (α i) → k) ≃ₗ[k] (Fin (α i) → k))
    (h : ∀ i, (Fin (β i) → k) ≃ₗ[k] (Fin (β i) → k))
    (t : curveOpen g h) (i : Q) : (Fin (α i) → k) ≃ₗ[k] (Fin (α i) → k) :=
  matrixEquiv ((matrixPath (g i)).map (eval t.val))
    (by
      change ((eval t.val).mapMatrix (matrixPath (g i))).det ≠ 0
      rw [← RingHom.map_det]
      exact t.property.1 i)

private theorem curve_eq_coords (A : CoordRep k Q α) (B : CoordRep k Q β)
    (φ : homSpace A B)
    (g : ∀ i, (Fin (α i) → k) ≃ₗ[k] (Fin (α i) → k))
    (h : ∀ i, (Fin (β i) → k) ≃ₗ[k] (Fin (β i) → k)) (t : curveOpen g h) :
    curve A B φ g h t.val =
      Sum.elim (coords (d := α) (e := β) (transport (curveEquiv g h t) A) (transport
        (curveEquiv h g ⟨t.val, t.property.2, t.property.1⟩) B))
        (vertexCoords α β k (homSpaceTransport (curveEquiv g h t)
          (curveEquiv h g ⟨t.val, t.property.2, t.property.1⟩) A B φ).val) := by
  ext ((z | z) | z)
  all_goals
    dsimp only [curve, curveNum, curveDen, Sum.elim_inl, Sum.elim_inr]
    rw [eval_matrix_fraction]
  · change _ = (LinearMap.toMatrix'
      ((curveEquiv g h t z.1.2.1).toLinearMap.comp
        ((A z.1.1 z.1.2.1 z.1.2.2).comp (curveEquiv g h t z.1.1).symm.toLinearMap)))
      z.2.1 z.2.2
    simp only [LinearMap.toMatrix'_comp, curveEquiv,
      matrixEquiv_matrix, matrixEquiv_symm_matrix, Matrix.mul_assoc]
  · change _ = (LinearMap.toMatrix'
      ((curveEquiv h g ⟨t.val, t.property.2, t.property.1⟩ z.1.2.1).toLinearMap.comp
        ((B z.1.1 z.1.2.1 z.1.2.2).comp
          (curveEquiv h g ⟨t.val, t.property.2, t.property.1⟩ z.1.1).symm.toLinearMap)))
      z.2.1 z.2.2
    simp only [LinearMap.toMatrix'_comp, curveEquiv,
      matrixEquiv_matrix, matrixEquiv_symm_matrix, Matrix.mul_assoc]
  · change _ = (LinearMap.toMatrix'
      ((curveEquiv h g ⟨t.val, t.property.2, t.property.1⟩ z.1).toLinearMap.comp
        ((φ.val z.1).comp (curveEquiv g h t z.1).symm.toLinearMap))) z.2.1 z.2.2
    simp only [LinearMap.toMatrix'_comp, curveEquiv,
      matrixEquiv_matrix, matrixEquiv_symm_matrix, Matrix.mul_assoc]

omit [Quiver Q] in
private theorem curveEquiv_one
    (g : ∀ i, (Fin (α i) → k) ≃ₗ[k] (Fin (α i) → k))
    (h : ∀ i, (Fin (β i) → k) ≃ₗ[k] (Fin (β i) → k)) (i : Q) :
    curveEquiv g h ⟨fun _ ↦ 1, one_mem_curveOpen g h⟩ i = g i := by
  apply LinearEquiv.ext
  intro x
  change Matrix.toLin' ((matrixPath (g i)).map (eval (fun _ ↦ 1))) x = g i x
  rw [matrixPath_one, Matrix.toLin'_toMatrix']
  rfl

/-- Independent changes of bases preserve the rank vector of a morphism. -/
theorem vertexRank_homSpaceTransport (A : CoordRep k Q α) (B : CoordRep k Q β)
    (φ : homSpace A B)
    (g : ∀ i, (Fin (α i) → k) ≃ₗ[k] (Fin (α i) → k))
    (h : ∀ i, (Fin (β i) → k) ≃ₗ[k] (Fin (β i) → k)) :
    vertexRank (homSpaceTransport g h A B φ) = vertexRank φ := by
  funext i
  change Module.finrank k (LinearMap.range ((h i).toLinearMap.comp
    ((φ.val i).comp (g i).symm.toLinearMap))) = _
  rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ (g i).symm.range]
  exact (Submodule.equivMapOfInjective (h i).toLinearMap (h i).injective _).finrank_eq.symm

private theorem curve_zero (A : CoordRep k Q α) (B : CoordRep k Q β)
    (φ : homSpace A B)
    (g : ∀ i, (Fin (α i) → k) ≃ₗ[k] (Fin (α i) → k))
    (h : ∀ i, (Fin (β i) → k) ≃ₗ[k] (Fin (β i) → k)) :
    curve A B φ g h (fun _ ↦ 0) = Sum.elim (coords A B) (vertexCoords α β k φ.val) := by
  ext ((z | z) | z)
  all_goals
    dsimp only [curve, curveNum, curveDen, Sum.elim_inl, Sum.elim_inr]
    rw [eval_matrix_fraction, matrixPath_zero, matrixPath_zero]
    simp only [Matrix.one_mul, inv_one, Matrix.mul_one]
    rfl

private theorem curve_one (A : CoordRep k Q α) (B : CoordRep k Q β)
    (φ : homSpace A B)
    (g : ∀ i, (Fin (α i) → k) ≃ₗ[k] (Fin (α i) → k))
    (h : ∀ i, (Fin (β i) → k) ≃ₗ[k] (Fin (β i) → k)) :
    curve A B φ g h (fun _ ↦ 1) =
      Sum.elim (coords (d := α) (e := β) (transport g A) (transport h B))
        (vertexCoords α β k (homSpaceTransport g h A B φ).val) := by
  have he := curve_eq_coords A B φ g h ⟨fun _ ↦ 1, one_mem_curveOpen g h⟩
  have hg : curveEquiv g h ⟨fun _ ↦ 1, one_mem_curveOpen g h⟩ = g :=
    funext (curveEquiv_one g h)
  have hh : curveEquiv h g ⟨fun _ ↦ 1, one_mem_curveOpen h g⟩ = h :=
    funext (curveEquiv_one h g)
  rw [hg, hh] at he
  exact he

variable [Fintype Q] [Infinite k] {e γ c : Q → ℕ}

private noncomputable def markedMinorPoly : MvPolynomial (CurveOut (e + γ) (γ + c)) k :=
  ∏ i : Q, (Matrix.of fun r s : Fin (γ i) ↦
    X (Sum.inr ⟨i, finSumFinEquiv (.inl r), finSumFinEquiv (.inr s)⟩)).det

omit [Infinite k] in
private theorem eval_markedMinorPoly (A : CoordRep k Q (e + γ))
    (B : CoordRep k Q (γ + c)) (φ : homSpace A B) :
    eval (Sum.elim (coords A B) (vertexCoords (e + γ) (γ + c) k φ.val))
      (markedMinorPoly (k := k) (e := e) (γ := γ) (c := c)) =
        ∏ i, (stdMarkedM φ.val i).det := by
  classical
  rw [markedMinorPoly, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [RingHom.map_det]
  congr 1
  ext r s
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, eval_X,
    Sum.elim_inr]
  rfl

private theorem curve_one_mem_closure_markedMap (A : CoordRep k Q (e + γ))
    (B : CoordRep k Q (γ + c)) (φ : homSpace A B) (hφ : IsStdMarked φ.val)
    (g : ∀ i, (Fin ((e + γ) i) → k) ≃ₗ[k] (Fin ((e + γ) i) → k))
    (h : ∀ i, (Fin ((γ + c) i) → k) ≃ₗ[k] (Fin ((γ + c) i) → k)) :
    coords (d := e + γ) (e := γ + c) (transport g A) (transport h B) ∈
      @closure _ (affineZariskiTopology k _)
        (markedMap '' {x : MarkedVar e γ c → k | eval x (markedDet e γ c k) ≠ 0}) := by
  classical
  let _ : TopologicalSpace (Unit → k) := affineZariskiTopology k Unit
  let _ : TopologicalSpace (CurveOut (e + γ) (γ + c) → k) := affineZariskiTopology k _
  let _ : TopologicalSpace (RepVar (e + γ) ⊕ RepVar (γ + c) → k) := affineZariskiTopology k _
  let U := curveOpen g h
  have hU : IsIrreducible U := isIrreducible_affineZariski_open_nonempty
    (isOpen_curveOpen g h) ⟨fun _ ↦ 0, zero_mem_curveOpen g h⟩
  let : IrreducibleSpace U := Subtype.irreducibleSpace hU
  let F : U → (CurveOut (e + γ) (γ + c) → k) := fun t ↦ curve A B φ g h t.val
  have hF : Continuous F := continuous_curve A B φ g h
  let D := markedMinorPoly (k := k) (e := e) (γ := γ) (c := c)
  let O : Set U := {t | eval (F t) D ≠ 0}
  have hO : IsOpen O := (isOpen_affineZariski_eval_ne_zero D).preimage hF
  have hOne : O.Nonempty := by
    refine ⟨⟨fun _ ↦ 0, zero_mem_curveOpen g h⟩, ?_⟩
    change eval (curve A B φ g h (fun _ ↦ 0)) D ≠ 0
    rw [curve_zero, eval_markedMinorPoly]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hφ.canonical.1 i)
  have hden : Dense O := hO.dense hOne
  let Fpair : U → (RepVar (e + γ) ⊕ RepVar (γ + c) → k) := fun t ↦ F t ∘ Sum.inl
  have hp : Continuous Fpair := (continuous_precomp_affineZariski Sum.inl).comp hF
  let Z := markedMap '' {x : MarkedVar e γ c → k | eval x (markedDet e γ c k) ≠ 0}
  have hsub : O ⊆ Fpair ⁻¹' closure Z := by
    intro t ht
    let gt := curveEquiv g h t
    let ht' := curveEquiv h g ⟨t.val, t.property.2, t.property.1⟩
    let ψ := homSpaceTransport gt ht' A B φ
    have he := curve_eq_coords A B φ g h t
    have hprod : ∏ i, (stdMarkedM ψ.val i).det ≠ 0 := by
      rw [← eval_markedMinorPoly]
      change eval (Sum.elim (coords (d := e + γ) (e := γ + c) (transport gt A) (transport ht' B))
        (vertexCoords (e + γ) (γ + c) k ψ.val)) D ≠ 0
      rw [← he]
      exact ht
    have hs : IsStdMarked ψ.val := (isStdMarked_iff_vertexRank_and_det ψ).mpr
      ⟨(vertexRank_homSpaceTransport A B φ gt ht').trans hφ.vertexRank,
        fun i ↦ Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ _)⟩
    apply subset_closure
    have hmem := (mem_image_markedMap_iff (transport gt A) (transport ht' B)).mpr ⟨ψ, hs⟩
    have hepair := congrArg (fun z ↦ z ∘ Sum.inl) he
    change Fpair t = coords (d := e + γ) (e := γ + c) (transport gt A) (transport ht' B) at hepair
    rwa [hepair]
  have ht1 := closure_minimal hsub (isClosed_closure.preimage hp)
    (hden ⟨fun _ ↦ 1, one_mem_curveOpen g h⟩)
  change (curve A B φ g h (fun _ ↦ 1)) ∘ Sum.inl ∈ closure Z at ht1
  rw [curve_one] at ht1
  exact ht1

/-- The standard marked chart is dense in the full rank stratum. A rational path of
invertible changes of bases joins any permutation chart to the standard chart. -/
theorem rankChartClosure : RankChartClosure k Q := by
  intro e γ c
  let _ : TopologicalSpace (RepVar (e + γ) ⊕ RepVar (γ + c) → k) := affineZariskiTopology k _
  apply le_antisymm
  · apply closure_minimal _ isClosed_closure
    rintro x ⟨φ, hφ⟩
    let A := ((pairCoordsEquiv (e + γ) (γ + c) k).symm x).1
    let B := ((pairCoordsEquiv (e + γ) (γ + c) k).symm x).2
    obtain ⟨π, ρ, ψ, hψ⟩ := exists_perm_isStdMarked φ hφ
    let g (i : Q) := (LinearEquiv.funCongrLeft k k (π i)).symm
    let h (i : Q) := (LinearEquiv.funCongrLeft k k (ρ i)).symm
    have hA : transport g (permRep π A) = A := by
      funext i j a
      apply LinearMap.ext
      intro y
      change (LinearEquiv.funCongrLeft k k (π j)).symm
        (permRep π A i j a ((LinearEquiv.funCongrLeft k k (π i)) y)) = A i j a y
      rw [permRep_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    have hB : transport h (permRep ρ B) = B := by
      funext i j a
      apply LinearMap.ext
      intro y
      change (LinearEquiv.funCongrLeft k k (ρ j)).symm
        (permRep ρ B i j a ((LinearEquiv.funCongrLeft k k (ρ i)) y)) = B i j a y
      rw [permRep_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    have hm := curve_one_mem_closure_markedMap (permRep π A) (permRep ρ B) ψ hψ g h
    rw [hA, hB, coords_pairCoordsEquiv_symm] at hm
    exact hm
  · apply closure_mono
    rintro _ ⟨y, hy, rfl⟩
    let p : MarkedPt e γ c k := markedPtEquiv y
    have hd : ∀ i, (p.M i).det ≠ 0 := by
      have hp : eval y (markedDet e γ c k) ≠ 0 := hy
      rw [eval_markedDet, Finset.prod_ne_zero_iff] at hp
      exact fun i ↦ hp i (Finset.mem_univ _)
    have hm : coords p.srcRep p.tgtRep ∈ rankLocus (k := k) (e + γ) (γ + c) γ := by
      change ∃ ψ : homSpace
        ((pairCoordsEquiv (e + γ) (γ + c) k).symm (coords p.srcRep p.tgtRep)).1
        ((pairCoordsEquiv (e + γ) (γ + c) k).symm (coords p.srcRep p.tgtRep)).2,
        vertexRank ψ = γ
      rw [← pairCoordsEquiv_apply,
        (pairCoordsEquiv (e + γ) (γ + c) k).symm_apply_apply (p.srcRep, p.tgtRep)]
      exact ⟨p.toHom, (p.isStdMarked hd).vertexRank⟩
    rwa [MarkedPt.coords_srcRep_tgtRep] at hm

end Quiver.RepSpace
