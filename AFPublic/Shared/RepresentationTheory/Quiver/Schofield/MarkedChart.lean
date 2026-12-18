/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Chart
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic

/-! # Polynomial charts for marked morphisms of quiver representations -/

@[expose] public section

namespace Quiver.RepSpace

open Matrix

universe u v w

variable {Q : Type v} [Quiver.{w} Q]

/-- Entries of `S`, `R`, `M`, `Z`, `AK`, `X`, `BC`, and `Y`, in that order. -/
abbrev MarkedVar (e γ c : Q → ℕ) :=
  VIdx e γ ⊕ (VIdx γ c ⊕ (VIdx γ γ ⊕
    (RepVar γ ⊕ (RepVar e ⊕ (AIdx γ e ⊕ (RepVar c ⊕ AIdx c γ))))))

/-- Parameters of a marked-map chart, before flattening the eight matrix families. -/
@[ext] structure MarkedPt (e γ c : Q → ℕ) (R : Type*) where
  S : ∀ i, Matrix (Fin (γ i)) (Fin (e i)) R
  R' : ∀ i, Matrix (Fin (c i)) (Fin (γ i)) R
  M : ∀ i, Matrix (Fin (γ i)) (Fin (γ i)) R
  Z : ∀ i j, (i ⟶ j) → Matrix (Fin (γ j)) (Fin (γ i)) R
  AK : ∀ i j, (i ⟶ j) → Matrix (Fin (e j)) (Fin (e i)) R
  X : ∀ i j, (i ⟶ j) → Matrix (Fin (e j)) (Fin (γ i)) R
  BC : ∀ i j, (i ⟶ j) → Matrix (Fin (c j)) (Fin (c i)) R
  Y : ∀ i j, (i ⟶ j) → Matrix (Fin (γ j)) (Fin (c i)) R

variable {e γ c : Q → ℕ} {R T : Type*}

namespace MarkedPt

/-- Apply a coefficient map to all eight blocks. -/
def map (f : R → T) (p : MarkedPt e γ c R) : MarkedPt e γ c T where
  S i := (p.S i).map f
  R' i := (p.R' i).map f
  M i := (p.M i).map f
  Z i j a := (p.Z i j a).map f
  AK i j a := (p.AK i j a).map f
  X i j a := (p.X i j a).map f
  BC i j a := (p.BC i j a).map f
  Y i j a := (p.Y i j a).map f

end MarkedPt

/-- Entries identify the affine parameter space with the eight blocks. -/
def markedPtEquiv : (MarkedVar e γ c → R) ≃ MarkedPt e γ c R where
  toFun x :=
    ⟨fun i r s ↦ x (.inl ⟨i, r, s⟩),
      fun i r s ↦ x (.inr (.inl ⟨i, r, s⟩)),
      fun i r s ↦ x (.inr (.inr (.inl ⟨i, r, s⟩))),
      fun i j a r s ↦ x (.inr (.inr (.inr (.inl ⟨⟨i, j, a⟩, r, s⟩)))),
      fun i j a r s ↦ x (.inr (.inr (.inr (.inr (.inl ⟨⟨i, j, a⟩, r, s⟩))))),
      fun i j a r s ↦ x (.inr (.inr (.inr (.inr (.inr (.inl ⟨⟨i, j, a⟩, r, s⟩)))))),
      fun i j a r s ↦ x (.inr (.inr (.inr (.inr (.inr (.inr
        (.inl ⟨⟨i, j, a⟩, r, s⟩))))))),
      fun i j a r s ↦ x (.inr (.inr (.inr (.inr (.inr (.inr
        (.inr ⟨⟨i, j, a⟩, r, s⟩)))))))⟩
  invFun p := Sum.elim (fun t ↦ p.S t.1 t.2.1 t.2.2)
    (Sum.elim (fun t ↦ p.R' t.1 t.2.1 t.2.2)
      (Sum.elim (fun t ↦ p.M t.1 t.2.1 t.2.2)
        (Sum.elim (fun t ↦ p.Z t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2)
          (Sum.elim (fun t ↦ p.AK t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2)
            (Sum.elim (fun t ↦ p.X t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2)
              (Sum.elim (fun t ↦ p.BC t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2)
                (fun t ↦ p.Y t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2)))))))
  left_inv x := by
    funext t
    rcases t with t | (t | (t | (t | (t | (t | (t | t)))))) <;> rfl
  right_inv p := rfl

section Ring

variable [CommRing R] [CommRing T]

namespace MarkedPt

/-- The quotient arrow block, with denominators cleared. -/
noncomputable def AQ (p : MarkedPt e γ c R) (i j : Q) (a : i ⟶ j) :
    Matrix (Fin (γ j)) (Fin (γ i)) R :=
  (p.M i).det • ((p.M j).adjugate * p.Z i j a)

/-- The image arrow block, with denominators cleared. -/
noncomputable def BI (p : MarkedPt e γ c R) (i j : Q) (a : i ⟶ j) :
    Matrix (Fin (γ j)) (Fin (γ i)) R :=
  (p.M j).det • (p.Z i j a * (p.M i).adjugate)

/-- The marked vertex map `[1;R] M [S,1]`. -/
def hom (p : MarkedPt e γ c R) (i : Q) :
    Matrix (Fin (γ i) ⊕ Fin (c i)) (Fin (e i) ⊕ Fin (γ i)) R :=
  Matrix.fromRows 1 (p.R' i) * p.M i * Matrix.fromCols (p.S i) 1

/-- The upper-triangular source data, with kernel graph `-S`. -/
noncomputable def srcPt (p : MarkedPt e γ c R) : ChartPt e γ R :=
  ⟨fun i ↦ -p.S i, p.AK, p.AQ, p.X⟩

/-- The upper-triangular target data, with image graph `R`. -/
noncomputable def tgtPt (p : MarkedPt e γ c R) : ChartPt γ c R :=
  ⟨p.R', p.BI, p.BC, p.Y⟩

/-- Source arrows preserving the kernel graph. -/
noncomputable def src (p : MarkedPt e γ c R) (i j : Q) (a : i ⟶ j) :
    Matrix (Fin (e j) ⊕ Fin (γ j)) (Fin (e i) ⊕ Fin (γ i)) R :=
  chartBlock p.srcPt i j a

/-- Target arrows preserving the image graph. -/
noncomputable def tgt (p : MarkedPt e γ c R) (i j : Q) (a : i ⟶ j) :
    Matrix (Fin (γ j) ⊕ Fin (c j)) (Fin (γ i) ⊕ Fin (c i)) R :=
  chartBlock p.tgtPt i j a

/-- The two cleared blocks satisfy the marked commuting equation identically. -/
theorem M_mul_AQ (p : MarkedPt e γ c R) (i j : Q) (a : i ⟶ j) :
    p.M j * p.AQ i j a = p.BI i j a * p.M i := by
  simp only [AQ, BI, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
    Matrix.mul_adjugate]
  rw [Matrix.mul_assoc (p.Z i j a), Matrix.adjugate_mul]
  simp [smul_smul, mul_comm]

/-- The source induces `AQ` on the quotient by its kernel graph. -/
theorem homQuot_mul_src (p : MarkedPt e γ c R) (i j : Q) (a : i ⟶ j) :
    Matrix.fromCols (p.S j) 1 * p.src i j a =
      p.AQ i j a * Matrix.fromCols (p.S i) 1 := by
  simp only [src, chartBlock, srcPt, Matrix.fromCols_mul_fromBlocks, Matrix.mul_fromCols,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
    sub_neg_eq_add, Matrix.mul_add, Matrix.mul_assoc]
  congr 1 <;> abel

/-- Every parameter point gives commuting arrows, over a commutative ring. -/
theorem tgt_mul_hom (p : MarkedPt e γ c R) (i j : Q) (a : i ⟶ j) :
    p.tgt i j a * p.hom i = p.hom j * p.src i j a := by
  have ht := chartBlock_mul_graph p.tgtPt i j a
  change p.tgt i j a * Matrix.fromRows 1 (p.R' i) =
    Matrix.fromRows 1 (p.R' j) * p.BI i j a at ht
  unfold hom
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (p.tgt i j a), ht]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (p.BI i j a), ← M_mul_AQ]
  simp only [Matrix.mul_assoc]
  rw [homQuot_mul_src]

/-- The marked matrix commutes with coefficient maps. -/
theorem hom_map (f : R →+* T) (p : MarkedPt e γ c R) (i : Q) :
    (p.hom i).map f = (p.map f).hom i := by
  unfold hom
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.fromRows_map, Matrix.fromCols_map]
  rw [Matrix.map_one _ f.map_zero f.map_one]
  rfl

/-- Naturality of the cleared quotient block. -/
theorem AQ_map (f : R →+* T) (p : MarkedPt e γ c R) (i j : Q) (a : i ⟶ j) :
    (p.AQ i j a).map f = (p.map f).AQ i j a := by
  unfold AQ
  rw [Matrix.map_smul' _ _ _ f.map_mul, Matrix.map_mul]
  change f (p.M i).det • (f.mapMatrix (p.M j).adjugate * (p.Z i j a).map f) = _
  rw [f.map_adjugate, f.map_det]
  rfl

/-- Naturality of the cleared image block. -/
theorem BI_map (f : R →+* T) (p : MarkedPt e γ c R) (i j : Q) (a : i ⟶ j) :
    (p.BI i j a).map f = (p.map f).BI i j a := by
  unfold BI
  rw [Matrix.map_smul' _ _ _ f.map_mul, Matrix.map_mul]
  change f (p.M j).det • ((p.Z i j a).map f * f.mapMatrix (p.M i).adjugate) = _
  rw [f.map_adjugate, f.map_det]
  rfl

/-- Naturality of the source arrows. -/
theorem src_map (f : R →+* T) (p : MarkedPt e γ c R) (i j : Q) (a : i ⟶ j) :
    (p.src i j a).map f = (p.map f).src i j a := by
  rw [src, chartBlock_map]
  congr 1
  refine ChartPt.ext ?_ rfl ?_ rfl
  · funext i; ext r s; exact f.map_neg _
  · funext i j a; exact AQ_map f p i j a

/-- Naturality of the target arrows. -/
theorem tgt_map (f : R →+* T) (p : MarkedPt e γ c R) (i j : Q) (a : i ⟶ j) :
    (p.tgt i j a).map f = (p.map f).tgt i j a := by
  rw [tgt, chartBlock_map]
  congr 1
  exact ChartPt.ext rfl (funext₃ (BI_map f p)) rfl rfl

end MarkedPt

/-- Forget the marked morphism and flatten the two representations. -/
noncomputable def markedMap (x : MarkedVar e γ c → R) :
    RepVar (e + γ) ⊕ RepVar (γ + c) → R :=
  Sum.elim (flattenBlocks (markedPtEquiv x).src) (flattenBlocks (markedPtEquiv x).tgt)

/-- Universal polynomial coordinates of the marked-map chart. -/
noncomputable def markedPoly (e γ c : Q → ℕ) (k : Type u) [CommRing k] :
    RepVar (e + γ) ⊕ RepVar (γ + c) → MvPolynomial (MarkedVar e γ c) k :=
  markedMap MvPolynomial.X

/-- The determinant product specifying the marked open set. -/
noncomputable def markedDet [Fintype Q] (e γ c : Q → ℕ) (k : Type u) [CommRing k] :
    MvPolynomial (MarkedVar e γ c) k :=
  ∏ i, ((markedPtEquiv MvPolynomial.X : MarkedPt e γ c _).M i).det

/-- Evaluation of the universal point is the chosen parameter point. -/
theorem markedPtEquiv_map_eval (x : MarkedVar e γ c → R) :
    (markedPtEquiv (MvPolynomial.X : MarkedVar e γ c → MvPolynomial _ R)).map
      (MvPolynomial.eval x) = markedPtEquiv x := by
  ext <;> exact MvPolynomial.eval_X _

/-- Evaluation recovers the ring-valued marked chart. -/
theorem eval_markedPoly (x : MarkedVar e γ c → R) (t) :
    MvPolynomial.eval x (markedPoly e γ c R t) = markedMap x t := by
  rcases t with t | t
  · have h := MarkedPt.src_map (MvPolynomial.eval x) (markedPtEquiv MvPolynomial.X)
      t.1.1 t.1.2.1 t.1.2.2
    rw [markedPtEquiv_map_eval] at h
    exact congrFun (congrFun h (finSumFinEquiv.symm t.2.1)) (finSumFinEquiv.symm t.2.2)
  · have h := MarkedPt.tgt_map (MvPolynomial.eval x) (markedPtEquiv MvPolynomial.X)
      t.1.1 t.1.2.1 t.1.2.2
    rw [markedPtEquiv_map_eval] at h
    exact congrFun (congrFun h (finSumFinEquiv.symm t.2.1)) (finSumFinEquiv.symm t.2.2)

/-- The marked open set is exactly the locus of invertible marked blocks. -/
theorem eval_markedDet [Fintype Q] (x : MarkedVar e γ c → R) :
    MvPolynomial.eval x (markedDet e γ c R) = ∏ i, ((markedPtEquiv x).M i).det := by
  simp only [markedDet, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [RingHom.map_det]
  exact congrArg Matrix.det (congrArg (fun p : MarkedPt e γ c R ↦ p.M i)
    (markedPtEquiv_map_eval x))

end Ring

section Cardinalities

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The marked chart has the dimension of the marked-map incidence stratum. -/
theorem card_markedVar :
    (Fintype.card (MarkedVar e γ c) : ℤ) =
      Fintype.card (RepVar (e + γ)) + Fintype.card (RepVar (γ + c)) +
        eulerForm Q (fun i ↦ ((e + γ) i : ℤ)) (fun i ↦ ((γ + c) i : ℤ)) -
          eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ)) := by
  simp only [MarkedVar, RepVar, VIdx, AIdx, Fintype.card_sum, Fintype.card_sigma,
    Fintype.card_prod, Fintype.card_fin, eulerForm, Nat.cast_add, Nat.cast_sum,
    Nat.cast_mul, Pi.add_apply, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  push_cast
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  simp only [mul_comm, mul_assoc]
  ring

end Cardinalities

section Field

variable {k : Type u} [Field k]

namespace MarkedPt

/-- The source representation in standard `Fin` coordinates. -/
noncomputable def srcRep (p : MarkedPt e γ c k) : CoordRep k Q (e + γ) :=
  (arrowCoords (e + γ) (e + γ) k).symm (flattenBlocks p.src)

/-- The target representation in standard `Fin` coordinates. -/
noncomputable def tgtRep (p : MarkedPt e γ c k) : CoordRep k Q (γ + c) :=
  (arrowCoords (γ + c) (γ + c) k).symm (flattenBlocks p.tgt)

/-- The marked vertex maps in standard `Fin` coordinates. -/
noncomputable def vertexHom (p : MarkedPt e γ c k) :
    VertexMaps k Q (fun i ↦ Fin ((e + γ) i) → k) (fun i ↦ Fin ((γ + c) i) → k) :=
  fun i ↦ Matrix.toLin' ((p.hom i).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)

/-- The marked vertex maps form a representation homomorphism. -/
theorem vertexHom_mem (p : MarkedPt e γ c k) : p.vertexHom ∈ homSpace p.srcRep p.tgtRep := by
  rw [mem_homSpace]
  intro i j a
  change (Matrix.toLin' ((p.tgt i j a).submatrix finSumFinEquiv.symm
      finSumFinEquiv.symm)).comp (Matrix.toLin' ((p.hom i).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm)) =
    (Matrix.toLin' ((p.hom j).submatrix finSumFinEquiv.symm
      finSumFinEquiv.symm)).comp (Matrix.toLin' ((p.src i j a).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm))
  rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, tgt_mul_hom]

/-- The chart's marked homomorphism. -/
noncomputable def toHom (p : MarkedPt e γ c k) : homSpace p.srcRep p.tgtRep :=
  ⟨p.vertexHom, p.vertexHom_mem⟩

/-- The flattened pair is the value of the marked chart. -/
theorem coords_srcRep_tgtRep (p : MarkedPt e γ c k) :
    coords p.srcRep p.tgtRep = markedMap (markedPtEquiv.symm p) := by
  simp only [coords, srcRep, tgtRep, LinearEquiv.apply_symm_apply, markedMap,
    Equiv.apply_symm_apply]

end MarkedPt

/-- Standard marked position: an invertible central block, kernel graph `-S`, image graph `R`.
The factorization also forces the rank to be `γ`; no rank hypothesis is hidden in the arrows. -/
def IsStdMarked
    (f : VertexMaps k Q (fun i ↦ Fin ((e + γ) i) → k)
      (fun i ↦ Fin ((γ + c) i) → k)) : Prop :=
  ∃ (S : ∀ i, Matrix (Fin (γ i)) (Fin (e i)) k)
    (R : ∀ i, Matrix (Fin (c i)) (Fin (γ i)) k)
    (M : ∀ i, Matrix (Fin (γ i)) (Fin (γ i)) k),
    (∀ i, (M i).det ≠ 0) ∧ ∀ i,
      (LinearMap.toMatrix' (f i)).submatrix finSumFinEquiv finSumFinEquiv =
        Matrix.fromRows 1 (R i) * M i * Matrix.fromCols (S i) 1

/-- Every point of the marked open set gives a morphism in standard marked position. -/
theorem MarkedPt.isStdMarked (p : MarkedPt e γ c k) (hp : ∀ i, (p.M i).det ≠ 0) :
    IsStdMarked p.vertexHom := by
  refine ⟨p.S, p.R', p.M, hp, fun i ↦ ?_⟩
  simp only [vertexHom, LinearMap.toMatrix'_toLin', Matrix.submatrix_submatrix,
    Equiv.symm_comp_self, Matrix.submatrix_id_id, hom]

end Field

section Reconstruction

variable {k : Type u} [Field k]

/-- Recover free arrow blocks from a marked morphism in graph position. -/
noncomputable def markedPtOfBlocks
    (S : ∀ i, Matrix (Fin (γ i)) (Fin (e i)) k)
    (R : ∀ i, Matrix (Fin (c i)) (Fin (γ i)) k)
    (M : ∀ i, Matrix (Fin (γ i)) (Fin (γ i)) k)
    (A : ∀ i j, (i ⟶ j) →
      Matrix (Fin (e j) ⊕ Fin (γ j)) (Fin (e i) ⊕ Fin (γ i)) k)
    (B : ∀ i j, (i ⟶ j) →
      Matrix (Fin (γ j) ⊕ Fin (c j)) (Fin (γ i) ⊕ Fin (c i)) k) :
    MarkedPt e γ c k where
  S := S
  R' := R
  M := M
  Z i j a := ((M i).det * (M j).det)⁻¹ •
    (M j * ((A i j a).toBlocks₂₂ + S j * (A i j a).toBlocks₁₂))
  AK i j a := (A i j a).toBlocks₁₁ - (A i j a).toBlocks₁₂ * S i
  X i j a := (A i j a).toBlocks₁₂
  BC i j a := (B i j a).toBlocks₂₂ - R j * (B i j a).toBlocks₁₂
  Y i j a := (B i j a).toBlocks₁₂

/-- Reconstruction of the quotient block by adjugate cancellation. -/
theorem AQ_markedPtOfBlocks
    (S : ∀ i, Matrix (Fin (γ i)) (Fin (e i)) k)
    (R : ∀ i, Matrix (Fin (c i)) (Fin (γ i)) k)
    (M : ∀ i, Matrix (Fin (γ i)) (Fin (γ i)) k)
    (A : ∀ i j, (i ⟶ j) →
      Matrix (Fin (e j) ⊕ Fin (γ j)) (Fin (e i) ⊕ Fin (γ i)) k)
    (B : ∀ i j, (i ⟶ j) →
      Matrix (Fin (γ j) ⊕ Fin (c j)) (Fin (γ i) ⊕ Fin (c i)) k)
    (hM : ∀ i, (M i).det ≠ 0) (i j : Q) (a : i ⟶ j) :
    (markedPtOfBlocks S R M A B).AQ i j a =
      (A i j a).toBlocks₂₂ + S j * (A i j a).toBlocks₁₂ := by
  have hd : (M i).det * (((M i).det * (M j).det)⁻¹ * (M j).det) = 1 := by
    field_simp [hM i, hM j]
  simp only [MarkedPt.AQ, markedPtOfBlocks, Matrix.mul_smul, ← Matrix.mul_assoc,
    Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul, hd, one_smul]

/-- The arrow reconstruction in standard marked position. -/
theorem markedPtOfBlocks_reconstruct
    (S : ∀ i, Matrix (Fin (γ i)) (Fin (e i)) k)
    (R : ∀ i, Matrix (Fin (c i)) (Fin (γ i)) k)
    (M : ∀ i, Matrix (Fin (γ i)) (Fin (γ i)) k)
    (A : ∀ i j, (i ⟶ j) →
      Matrix (Fin (e j) ⊕ Fin (γ j)) (Fin (e i) ⊕ Fin (γ i)) k)
    (B : ∀ i j, (i ⟶ j) →
      Matrix (Fin (γ j) ⊕ Fin (c j)) (Fin (γ i) ⊕ Fin (c i)) k)
    (hM : ∀ i, (M i).det ≠ 0)
    (hcomm : ∀ i j (a : i ⟶ j),
      B i j a * (Matrix.fromRows 1 (R i) * M i * Matrix.fromCols (S i) 1) =
        (Matrix.fromRows 1 (R j) * M j * Matrix.fromCols (S j) 1) * A i j a) :
    (∀ i j a, (markedPtOfBlocks S R M A B).src i j a = A i j a) ∧
      (∀ i j a, (markedPtOfBlocks S R M A B).tgt i j a = B i j a) := by
  let p := markedPtOfBlocks S R M A B
  have hAQ := AQ_markedPtOfBlocks S R M A B hM
  have hBI (i j : Q) (a : i ⟶ j) :
      p.BI i j a = (B i j a).toBlocks₁₁ + (B i j a).toBlocks₁₂ * R i := by
    apply Matrix.mul_left_injective_of_inv (M i) (M i)⁻¹
      (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hM i)))
    have he := hcomm i j a
    rw [← Matrix.fromBlocks_toBlocks (A i j a),
      ← Matrix.fromBlocks_toBlocks (B i j a)] at he
    have he := congrArg Matrix.toBlocks₁₂ he
    have hrel : ((B i j a).toBlocks₁₁ + (B i j a).toBlocks₁₂ * R i) * M i =
        M j * ((A i j a).toBlocks₂₂ + S j * (A i j a).toBlocks₁₂) := by
      simpa [Matrix.fromBlocks_multiply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
        add_comm] using he
    change p.BI i j a * p.M i = _
    rw [← p.M_mul_AQ]
    exact (congrArg (M j * ·) (hAQ i j a)).trans hrel.symm
  have hMA (i j : Q) (a : i ⟶ j) :
      M j * ((A i j a).toBlocks₂₂ + S j * (A i j a).toBlocks₁₂) =
        ((B i j a).toBlocks₁₁ + (B i j a).toBlocks₁₂ * R i) * M i := by
    have hrel := p.M_mul_AQ i j a
    rwa [hBI, hAQ] at hrel
  have hker (i j : Q) (a : i ⟶ j) :
      ((A i j a).toBlocks₂₂ + S j * (A i j a).toBlocks₁₂) * S i =
        S j * (A i j a).toBlocks₁₁ + (A i j a).toBlocks₂₁ := by
    apply Matrix.mul_right_injective_of_inv (M j)⁻¹ (M j)
      (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hM j)))
    have he := hcomm i j a
    rw [← Matrix.fromBlocks_toBlocks (A i j a),
      ← Matrix.fromBlocks_toBlocks (B i j a)] at he
    have he := congrArg Matrix.toBlocks₁₁ he
    dsimp only at ⊢
    rw [← Matrix.mul_assoc, hMA i j a]
    simpa [Matrix.fromBlocks_multiply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
        add_comm] using he
  have himg (i j : Q) (a : i ⟶ j) :
      (B i j a).toBlocks₂₁ + (B i j a).toBlocks₂₂ * R i =
        R j * ((B i j a).toBlocks₁₁ + (B i j a).toBlocks₁₂ * R i) := by
    apply Matrix.mul_left_injective_of_inv (M i) (M i)⁻¹
      (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hM i)))
    have he := hcomm i j a
    rw [← Matrix.fromBlocks_toBlocks (A i j a),
      ← Matrix.fromBlocks_toBlocks (B i j a)] at he
    have he := congrArg Matrix.toBlocks₂₂ he
    dsimp only at ⊢
    rw [Matrix.mul_assoc, ← hMA i j a]
    simpa [Matrix.fromBlocks_multiply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
        add_comm] using he
  constructor
  · intro i j a
    apply Matrix.ext_iff_blocks.mpr
    refine ⟨?_, rfl, ?_, ?_⟩
    · change (A i j a).toBlocks₁₁ - (A i j a).toBlocks₁₂ * S i -
        (A i j a).toBlocks₁₂ * (-S i) = _
      rw [Matrix.mul_neg]
      abel
    · change (-S j) * ((A i j a).toBlocks₁₁ - (A i j a).toBlocks₁₂ * S i) -
        p.AQ i j a * (-S i) - (-S j) * (A i j a).toBlocks₁₂ * (-S i) = _
      rw [hAQ]
      simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_sub, neg_neg,
        Matrix.mul_assoc, sub_neg_eq_add, Matrix.add_mul]
      have he := hker i j a
      simp only [Matrix.add_mul, Matrix.mul_assoc] at he
      linear_combination (norm := abel) he
    · change p.AQ i j a + (-S j) * (A i j a).toBlocks₁₂ = _
      rw [hAQ, Matrix.neg_mul]
      abel
  · intro i j a
    change chartBlock p.tgtPt i j a = _
    rw [show p.tgtPt = chartPtOfBlocks R B from ChartPt.ext rfl (funext₃ hBI) rfl rfl]
    exact chartBlock_reconstruct R B i j a (himg i j a)

end Reconstruction

section Inverse

variable {k : Type u} [Field k]

/-- Split standard representation matrices into the two prescribed coordinate blocks. -/
noncomputable def splitRep {a b : Q → ℕ} (A : CoordRep k Q (a + b))
    (i j : Q) (h : i ⟶ j) :
    Matrix (Fin (a j) ⊕ Fin (b j)) (Fin (a i) ⊕ Fin (b i)) k :=
  (LinearMap.toMatrix' (A i j h)).submatrix finSumFinEquiv finSumFinEquiv

/-- Flattening after splitting recovers the standard arrow coordinates. -/
theorem flattenBlocks_splitRep {a b : Q → ℕ} (A : CoordRep k Q (a + b)) :
    flattenBlocks (splitRep A) = arrowCoords (a + b) (a + b) k A := by
  funext t
  simp only [flattenBlocks, splitRep, Matrix.submatrix_apply, Equiv.apply_symm_apply]
  rfl

/-- The distinguished square minor of a vertex map. -/
noncomputable def stdMarkedM
    (f : VertexMaps k Q (fun i ↦ Fin ((e + γ) i) → k)
      (fun i ↦ Fin ((γ + c) i) → k)) (i : Q) : Matrix (Fin (γ i)) (Fin (γ i)) k :=
  ((LinearMap.toMatrix' (f i)).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₂

/-- The kernel-graph coordinates, rational in the marked morphism. -/
noncomputable def stdMarkedS
    (f : VertexMaps k Q (fun i ↦ Fin ((e + γ) i) → k)
      (fun i ↦ Fin ((γ + c) i) → k)) (i : Q) : Matrix (Fin (γ i)) (Fin (e i)) k :=
  (stdMarkedM f i)⁻¹ *
    ((LinearMap.toMatrix' (f i)).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁

/-- The image-graph coordinates, rational in the marked morphism. -/
noncomputable def stdMarkedR
    (f : VertexMaps k Q (fun i ↦ Fin ((e + γ) i) → k)
      (fun i ↦ Fin ((γ + c) i) → k)) (i : Q) : Matrix (Fin (c i)) (Fin (γ i)) k :=
  ((LinearMap.toMatrix' (f i)).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₂ *
    (stdMarkedM f i)⁻¹

omit [Quiver Q] in
/-- In standard position, the rationally recovered blocks give the marked factorization. -/
theorem IsStdMarked.canonical
    {f : VertexMaps k Q (fun i ↦ Fin ((e + γ) i) → k)
      (fun i ↦ Fin ((γ + c) i) → k)} (hf : IsStdMarked f) :
    (∀ i, (stdMarkedM f i).det ≠ 0) ∧ ∀ i,
      (LinearMap.toMatrix' (f i)).submatrix finSumFinEquiv finSumFinEquiv =
        Matrix.fromRows 1 (stdMarkedR f i) * stdMarkedM f i *
          Matrix.fromCols (stdMarkedS f i) 1 := by
  obtain ⟨S, R, M, hM, hF⟩ := hf
  have hblocks (i : Q) :
      (LinearMap.toMatrix' (f i)).submatrix finSumFinEquiv finSumFinEquiv =
        Matrix.fromBlocks (M i * S i) (M i) (R i * M i * S i) (R i * M i) := by
    rw [hF, Matrix.fromRows_mul, Matrix.one_mul, Matrix.fromRows_mul_fromCols]
    simp only [Matrix.mul_one]
  have hm (i : Q) : stdMarkedM f i = M i := by
    unfold stdMarkedM
    rw [hblocks]
    rfl
  have hs (i : Q) : stdMarkedS f i = S i := by
    unfold stdMarkedS
    rw [hm, hblocks]
    exact Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (hM i))
  have hr (i : Q) : stdMarkedR f i = R i := by
    unfold stdMarkedR
    rw [hm, hblocks]
    exact Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr (hM i))
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hm]
    exact hM i
  · rw [hm, hs, hr]
    exact hF i

/-- The parameter point reconstructed from a standard marked homomorphism.
All coordinates are explicit rational functions of `A`, `B`, and `f`. -/
noncomputable def markedPtOf
    (A : CoordRep k Q (e + γ)) (B : CoordRep k Q (γ + c))
    (f : homSpace A B) (_hf : IsStdMarked f.val) : MarkedVar e γ c → k :=
  markedPtEquiv.symm (markedPtOfBlocks (stdMarkedS f.val) (stdMarkedR f.val)
    (stdMarkedM f.val) (splitRep A) (splitRep B))

/-- A homomorphism in standard position reconstructs a point of the marked open set. -/
theorem markedPtOf_spec
    (A : CoordRep k Q (e + γ)) (B : CoordRep k Q (γ + c))
    (f : homSpace A B) (hf : IsStdMarked f.val) :
    markedMap (markedPtOf A B f hf) = coords A B ∧
      (markedPtEquiv (markedPtOf A B f hf)).vertexHom = f.val ∧
        ∀ i, ((markedPtEquiv (markedPtOf A B f hf)).M i).det ≠ 0 := by
  let S := stdMarkedS f.val
  let R := stdMarkedR f.val
  let M := stdMarkedM f.val
  obtain ⟨hM, hF⟩ := hf.canonical
  have hcomm (i j : Q) (a : i ⟶ j) :
      splitRep B i j a * (Matrix.fromRows 1 (R i) * M i * Matrix.fromCols (S i) 1) =
        (Matrix.fromRows 1 (R j) * M j * Matrix.fromCols (S j) 1) * splitRep A i j a := by
    rw [← hF i, ← hF j]
    unfold splitRep
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp,
      (mem_homSpace A B f.val).mp f.property i j a]
  let p := markedPtOfBlocks S R M (splitRep A) (splitRep B)
  obtain ⟨hA, hB⟩ := markedPtOfBlocks_reconstruct S R M (splitRep A) (splitRep B) hM hcomm
  change markedMap (markedPtEquiv.symm p) = coords A B ∧
    (markedPtEquiv (markedPtEquiv.symm p)).vertexHom = f.val ∧
      ∀ i, ((markedPtEquiv (markedPtEquiv.symm p)).M i).det ≠ 0
  refine ⟨?_, ?_, ?_⟩
  · simp only [markedMap, Equiv.apply_symm_apply, coords]
    congr 1
    · rw [show p.src = splitRep A from funext fun i ↦ funext fun j ↦ funext (hA i j)]
      exact flattenBlocks_splitRep A
    · rw [show p.tgt = splitRep B from funext fun i ↦ funext fun j ↦ funext (hB i j)]
      exact flattenBlocks_splitRep B
  · rw [Equiv.apply_symm_apply]
    funext i
    apply LinearMap.toMatrix'.injective
    rw [MarkedPt.vertexHom, LinearMap.toMatrix'_toLin']
    have he := congrArg (fun N ↦ N.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) (hF i)
    simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm,
      Matrix.submatrix_id_id, p, MarkedPt.hom, markedPtOfBlocks] using he.symm
  · simpa only [Equiv.apply_symm_apply, p, markedPtOfBlocks] using hM

/-- Reconstruction recovers both representation coordinates. -/
theorem markedMap_markedPtOf
    (A : CoordRep k Q (e + γ)) (B : CoordRep k Q (γ + c))
    (f : homSpace A B) (hf : IsStdMarked f.val) :
    markedMap (markedPtOf A B f hf) = coords A B :=
  (markedPtOf_spec A B f hf).1

/-- Reconstruction recovers the marked homomorphism itself. -/
theorem hom_markedPtOf
    (A : CoordRep k Q (e + γ)) (B : CoordRep k Q (γ + c))
    (f : homSpace A B) (hf : IsStdMarked f.val) :
    (markedPtEquiv (markedPtOf A B f hf)).vertexHom = f.val :=
  (markedPtOf_spec A B f hf).2.1

/-- The reconstructed point has nonzero marked determinants. -/
theorem det_markedPtOf
    (A : CoordRep k Q (e + γ)) (B : CoordRep k Q (γ + c))
    (f : homSpace A B) (hf : IsStdMarked f.val) (i : Q) :
    ((markedPtEquiv (markedPtOf A B f hf)).M i).det ≠ 0 :=
  (markedPtOf_spec A B f hf).2.2 i

/-- The image of the marked open set consists exactly of pairs with a standard marked morphism. -/
theorem mem_image_markedMap_iff [Fintype Q]
    (A : CoordRep k Q (e + γ)) (B : CoordRep k Q (γ + c)) :
    coords A B ∈ markedMap '' {x | MvPolynomial.eval x (markedDet e γ c k) ≠ 0} ↔
      ∃ f : homSpace A B, IsStdMarked f.val := by
  constructor
  · rintro ⟨x, hx, hpair⟩
    let p := markedPtEquiv x
    have hp : ∀ i, (p.M i).det ≠ 0 := by
      change MvPolynomial.eval x (markedDet e γ c k) ≠ 0 at hx
      rw [eval_markedDet] at hx
      exact fun i ↦ (Finset.prod_ne_zero_iff.mp hx) i (Finset.mem_univ i)
    have he : coords p.srcRep p.tgtRep = coords A B := by
      rw [p.coords_srcRep_tgtRep]
      simpa only [p, Equiv.symm_apply_apply] using hpair
    have hA : p.srcRep = A := by
      apply (arrowCoords (e + γ) (e + γ) k).injective
      simpa only [coords, Function.comp_def, Sum.elim_inl] using
        congrArg (fun y ↦ y ∘ Sum.inl) he
    have hB : p.tgtRep = B := by
      apply (arrowCoords (γ + c) (γ + c) k).injective
      simpa only [coords, Function.comp_def, Sum.elim_inr] using
        congrArg (fun y ↦ y ∘ Sum.inr) he
    refine ⟨⟨p.vertexHom, ?_⟩, p.isStdMarked hp⟩
    rw [← hA, ← hB]
    exact p.vertexHom_mem
  · rintro ⟨f, hf⟩
    refine ⟨markedPtOf A B f hf, ?_, markedMap_markedPtOf A B f hf⟩
    change MvPolynomial.eval _ (markedDet e γ c k) ≠ 0
    rw [eval_markedDet]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ det_markedPtOf A B f hf i

end Inverse

section Bijection

variable {k : Type u} [Field k]

namespace MarkedPt

/-- The four blocks of the marked vertex map. -/
theorem hom_blocks (p : MarkedPt e γ c k) (i : Q) :
    p.hom i = Matrix.fromBlocks (p.M i * p.S i) (p.M i)
      (p.R' i * p.M i * p.S i) (p.R' i * p.M i) := by
  rw [hom, Matrix.fromRows_mul, Matrix.one_mul, Matrix.fromRows_mul_fromCols]
  simp only [Matrix.mul_one]

/-- Splitting the source representation recovers its sum-indexed arrow matrix. -/
theorem splitRep_srcRep (p : MarkedPt e γ c k) (i j : Q) (a : i ⟶ j) :
    splitRep p.srcRep i j a = p.src i j a := by
  unfold splitRep
  change (LinearMap.toMatrix' (Matrix.toLin'
    ((p.src i j a).submatrix finSumFinEquiv.symm finSumFinEquiv.symm))).submatrix
      finSumFinEquiv finSumFinEquiv = _
  rw [LinearMap.toMatrix'_toLin', Matrix.submatrix_submatrix]
  simp only [Equiv.symm_comp_self, Matrix.submatrix_id_id]

/-- Splitting the target representation recovers its sum-indexed arrow matrix. -/
theorem splitRep_tgtRep (p : MarkedPt e γ c k) (i j : Q) (a : i ⟶ j) :
    splitRep p.tgtRep i j a = p.tgt i j a := by
  unfold splitRep
  change (LinearMap.toMatrix' (Matrix.toLin'
    ((p.tgt i j a).submatrix finSumFinEquiv.symm finSumFinEquiv.symm))).submatrix
      finSumFinEquiv finSumFinEquiv = _
  rw [LinearMap.toMatrix'_toLin', Matrix.submatrix_submatrix]
  simp only [Equiv.symm_comp_self, Matrix.submatrix_id_id]

/-- The marked central block is recovered from the marked morphism. -/
theorem stdMarkedM_vertexHom (p : MarkedPt e γ c k) (i : Q) :
    stdMarkedM p.vertexHom i = p.M i := by
  unfold stdMarkedM vertexHom
  rw [LinearMap.toMatrix'_toLin', Matrix.submatrix_submatrix]
  simp only [Equiv.symm_comp_self, Matrix.submatrix_id_id, hom_blocks,
    Matrix.toBlocks_fromBlocks₁₂]

/-- The kernel graph is recovered from the marked morphism. -/
theorem stdMarkedS_vertexHom (p : MarkedPt e γ c k) (hp : ∀ i, (p.M i).det ≠ 0) (i : Q) :
    stdMarkedS p.vertexHom i = p.S i := by
  unfold stdMarkedS
  rw [stdMarkedM_vertexHom]
  unfold vertexHom
  rw [LinearMap.toMatrix'_toLin', Matrix.submatrix_submatrix]
  simp only [Equiv.symm_comp_self, Matrix.submatrix_id_id, hom_blocks,
    Matrix.toBlocks_fromBlocks₁₁]
  exact Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (hp i))

/-- The image graph is recovered from the marked morphism. -/
theorem stdMarkedR_vertexHom (p : MarkedPt e γ c k) (hp : ∀ i, (p.M i).det ≠ 0) (i : Q) :
    stdMarkedR p.vertexHom i = p.R' i := by
  unfold stdMarkedR
  rw [stdMarkedM_vertexHom]
  unfold vertexHom
  rw [LinearMap.toMatrix'_toLin', Matrix.submatrix_submatrix]
  simp only [Equiv.symm_comp_self, Matrix.submatrix_id_id, hom_blocks,
    Matrix.toBlocks_fromBlocks₂₂]
  exact Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr (hp i))

/-- Reconstruction of the free arrow blocks is inverse to the chart on its marked open set. -/
theorem markedPtOfBlocks_self (p : MarkedPt e γ c k) (hp : ∀ i, (p.M i).det ≠ 0) :
    markedPtOfBlocks p.S p.R' p.M p.src p.tgt = p := by
  refine MarkedPt.ext rfl rfl rfl ?_ ?_ rfl ?_ rfl
  · funext i j a
    change ((p.M i).det * (p.M j).det)⁻¹ •
      (p.M j * ((p.AQ i j a + (-p.S j) * p.X i j a) + p.S j * p.X i j a)) = _
    have he : (p.AQ i j a + (-p.S j) * p.X i j a) + p.S j * p.X i j a =
        p.AQ i j a := by
      rw [Matrix.neg_mul]
      abel
    rw [he]
    simp only [AQ, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_adjugate,
      Matrix.smul_mul, Matrix.one_mul, smul_smul]
    rw [inv_mul_cancel₀ (mul_ne_zero (hp i) (hp j)), one_smul]
  · funext i j a
    change (p.AK i j a - p.X i j a * (-p.S i)) - p.X i j a * p.S i = _
    rw [Matrix.mul_neg]
    abel
  · funext i j a
    change (p.BC i j a + p.R' j * p.Y i j a) - p.R' j * p.Y i j a = _
    abel

/-- The explicit inverse recovers every parameter point of the marked open set. -/
theorem markedPtOf_toHom (p : MarkedPt e γ c k) (hp : ∀ i, (p.M i).det ≠ 0) :
    markedPtOf p.srcRep p.tgtRep p.toHom (p.isStdMarked hp) = markedPtEquiv.symm p := by
  unfold markedPtOf toHom
  congr 1
  have hS : stdMarkedS p.vertexHom = p.S := funext (p.stdMarkedS_vertexHom hp)
  have hR : stdMarkedR p.vertexHom = p.R' := funext (p.stdMarkedR_vertexHom hp)
  have hM : stdMarkedM p.vertexHom = p.M := funext p.stdMarkedM_vertexHom
  have hA : splitRep p.srcRep = p.src :=
    funext fun i ↦ funext fun j ↦ funext (p.splitRep_srcRep i j)
  have hB : splitRep p.tgtRep = p.tgt :=
    funext fun i ↦ funext fun j ↦ funext (p.splitRep_tgtRep i j)
  rw [hS, hR, hM, hA, hB]
  exact p.markedPtOfBlocks_self hp

end MarkedPt

end Bijection

end Quiver.RepSpace
