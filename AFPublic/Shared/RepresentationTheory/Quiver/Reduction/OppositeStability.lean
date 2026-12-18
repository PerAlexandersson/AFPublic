/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FintypeOpposite

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SpanningComparison
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Connectivity
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-! # Opposite transpose and strict stability -/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Quiver.{0} Q]

/-- Coordinate duality in the standard basis. -/
def coordinateDual (n : ℕ) : (Fin n → k) ≃ₗ[k] Module.Dual k (Fin n → k) :=
  (Pi.basisFun k (Fin n)).toDualEquiv

theorem coordinateDual_apply {n : ℕ} (x y : Fin n → k) :
    coordinateDual n x y = dotProduct x y := by
  have h : coordinateDual n x = dotProductBilin k k x := by
    refine (Pi.basisFun k (Fin n)).ext fun i ↦ ?_
    rw [coordinateDual, Module.Basis.toDualEquiv_apply, Module.Basis.toDual_apply_left]
    simp
  exact congrArg (fun f : Module.Dual k (Fin n → k) ↦ f y) h

/-- The transpose is adjoint for the standard bilinear pairing. -/
theorem transposeCoordMap_pairing {m n : ℕ}
    (f : (Fin m → k) →ₗ[k] (Fin n → k)) (x : Fin n → k) (y : Fin m → k) :
    dotProduct (transposeCoordMap f x) y = dotProduct x (f y) := by
  rw [transposeCoordMap, Matrix.toLin'_apply, ← Matrix.vecMul_transpose,
    ← Matrix.dotProduct_mulVec, Matrix.transpose_transpose, LinearMap.toMatrix'_mulVec]

@[simp] theorem transposeCoordMap_transpose {m n : ℕ}
    (f : (Fin m → k) →ₗ[k] (Fin n → k)) :
    transposeCoordMap (transposeCoordMap f) = f := by
  simp [transposeCoordMap]

/-- Orthogonal complement for the standard bilinear pairing. -/
def coordinateAnnihilator {n : ℕ} (K : Submodule k (Fin n → k)) :
    Submodule k (Fin n → k) := K.dualAnnihilator.comap (coordinateDual n).toLinearMap

theorem mem_coordinateAnnihilator {n : ℕ} (K : Submodule k (Fin n → k))
    (x : Fin n → k) :
    x ∈ coordinateAnnihilator K ↔ ∀ y ∈ K, dotProduct x y = 0 := by
  simp only [coordinateAnnihilator, Submodule.mem_comap,
    Submodule.mem_dualAnnihilator, LinearEquiv.coe_coe, coordinateDual_apply]

theorem finrank_coordinateAnnihilator {n : ℕ} (K : Submodule k (Fin n → k)) :
    Module.finrank k (coordinateAnnihilator K) + Module.finrank k K = n := by
  have he := ((coordinateDual (k := k) n).ofSubmodule' K.dualAnnihilator).finrank_eq
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq K
  change Module.finrank k (coordinateAnnihilator K) = _ at he
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
  lia

/-- A subobject of the opposite transpose has an annihilator subobject of the original. -/
def oppositeAnnihilator {a : Q → ℕ} (A : CoordRep k Q a) (K : Subrep (opCoordRep A)) :
    Subrep A where
  carrier i := coordinateAnnihilator (K.carrier (Opposite.op i))
  map_le := by
    intro i j f z hz
    obtain ⟨x, hx, rfl⟩ := hz
    change x ∈ coordinateAnnihilator (K.carrier (Opposite.op i)) at hx
    rw [mem_coordinateAnnihilator] at hx ⊢
    intro y hy
    rw [dotProduct_comm, ← transposeCoordMap_pairing, dotProduct_comm]
    exact hx _ (K.map_le (Opposite.op j) (Opposite.op i) f.op ⟨y, hy, rfl⟩)

theorem oppositeAnnihilator_finrank {a : Q → ℕ} (A : CoordRep k Q a)
    (K : Subrep (opCoordRep A)) (i : Q) :
    Module.finrank k ((oppositeAnnihilator A K).carrier i) +
      Module.finrank k (K.carrier (Opposite.op i)) = a i :=
  finrank_coordinateAnnihilator _

variable [Fintype Q]

omit [Quiver Q] in
/-- Reindexing vertices does not change the character pairing. -/
theorem weight_opposite (θ : Q → ℤ) (d : Qᵒᵖ → ℕ) :
    weight (fun i : Qᵒᵖ ↦ -θ i.unop) d =
      -weight θ (fun i ↦ d (Opposite.op i)) := by
  unfold weight
  rw [← Equiv.sum_comp (Opposite.equivToOpposite (α := Q))]
  simp only [Opposite.equivToOpposite, Equiv.coe_fn_mk, Opposite.unop_op,
    neg_mul, Finset.sum_neg_distrib]

/-- Complementary annihilator dimensions reverse every strict stability inequality. -/
theorem isDimensionStable_opCoordRep {a : Q → ℕ} {θ : Q → ℤ}
    {A : CoordRep k Q a} (hA : IsDimensionStable θ A) :
    IsDimensionStable (fun i : Qᵒᵖ ↦ -θ i.unop) (opCoordRep A) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · exact fun hz ↦ hA.1 (funext fun i ↦ congrFun hz (Opposite.op i))
  · rw [weight_opposite]
    simpa using hA.2.1
  · intro d hd0 hda hd
    obtain ⟨K, hK⟩ := hd
    let L := oppositeAnnihilator A K
    let e : Q → ℕ := fun i ↦ Module.finrank k (L.carrier i)
    have he (i : Q) : e i + d (Opposite.op i) = a i := by
      simpa only [hK] using oppositeAnnihilator_finrank A K i
    have he0 : e ≠ 0 := by
      intro hz
      apply hda
      ext i
      have hh := he i.unop
      simp only [hz, Pi.zero_apply, zero_add, Opposite.op_unop] at hh
      exact hh
    have hea : e ≠ a := by
      intro hz
      apply hd0
      ext i
      have hh := he i.unop
      simp only [hz, Opposite.op_unop] at hh
      change d i = 0
      lia
    have hneg := hA.2.2 e he0 hea ⟨L, fun _ ↦ rfl⟩
    have hw : weight θ e + weight θ (fun i ↦ d (Opposite.op i)) = 0 := by
      rw [weight, weight, ← Finset.sum_add_distrib]
      simp_rw [← mul_add, ← Nat.cast_add, he]
      exact hA.2.1
    rw [weight_opposite]
    lia

omit [Fintype Q] in
/-- Transpose of an intertwining morphism. -/
def opHom {a b : Q → ℕ} (A : CoordRep k Q a) (B : CoordRep k Q b) :
    homSpace A B →ₗ[k] homSpace (opCoordRep B) (opCoordRep A) where
  toFun f := ⟨fun i ↦ transposeCoordMap (f.val i.unop), by
    rw [mem_homSpace]
    intro i j c
    have hh := congrArg transposeCoordMap
      ((mem_homSpace A B f.val).mp f.property j.unop i.unop c.unop)
    simpa [opCoordRep, transposeCoordMap, LinearMap.toMatrix'_comp,
      Matrix.transpose_mul, Matrix.toLin'_mul] using hh.symm⟩
  map_add' f g := Subtype.ext (funext fun i ↦ by simp [transposeCoordMap])
  map_smul' c f := Subtype.ext (funext fun i ↦ by simp [transposeCoordMap])

omit [Fintype Q] in
/-- Opposite transpose is a linear equivalence on the actual Hom spaces. -/
def opHomEquiv {a b : Q → ℕ} (A : CoordRep k Q a) (B : CoordRep k Q b) :
    homSpace A B ≃ₗ[k] homSpace (opCoordRep B) (opCoordRep A) :=
  LinearEquiv.ofBijective (opHom A B) (by
    constructor
    · intro f g h
      apply Subtype.ext
      funext i
      have hh := congrArg (fun h ↦ transposeCoordMap (h.val (Opposite.op i))) h
      simpa [opHom] using hh
    · intro g
      let f : homSpace A B := ⟨fun i ↦ transposeCoordMap (g.val (Opposite.op i)), by
        rw [mem_homSpace]
        intro i j c
        have hh := congrArg transposeCoordMap
          ((mem_homSpace _ _ g.val).mp g.property (Opposite.op j) (Opposite.op i) c.op)
        simpa [opCoordRep, transposeCoordMap, LinearMap.toMatrix'_comp,
          Matrix.transpose_mul, Matrix.toLin'_mul] using hh.symm⟩
      refine ⟨f, ?_⟩
      apply Subtype.ext
      funext i
      simp [opHom, f])

variable [∀ i j : Q, Fintype (i ⟶ j)]

/-- Reversal interchanges the two Euler arguments. -/
theorem eulerForm_opposite_nat (a b : Q → ℕ) :
    eulerForm Qᵒᵖ (fun i ↦ (b i.unop : ℤ)) (fun i ↦ (a i.unop : ℤ)) =
      eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (b i : ℤ)) := by
  rw [← card_VIdx_sub_card_AIdx, ← card_VIdx_sub_card_AIdx,
    Fintype.card_congr (oppositeVertexIndexEquiv a b).symm,
    Fintype.card_congr (oppositeArrowIndexEquiv a b).symm]

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Euler and actual Hom duality give equality of the extension dimensions. -/
theorem finrank_extSpace_opCoordRep {a b : Q → ℕ}
    [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    (A : CoordRep k Q a) (B : CoordRep k Q b) :
    Module.finrank k (extSpace (opCoordRep B) (opCoordRep A)) =
      Module.finrank k (extSpace A B) := by
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ (i j : Q) : Fintype (i ⟶ j) := Fintype.ofFinite (i ⟶ j)
  have h := finrank_homSpace_sub_finrank_extSpace A B
  have hop := finrank_homSpace_sub_finrank_extSpace (opCoordRep B) (opCoordRep A)
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h hop
  rw [eulerForm_opposite_nat, ← (opHomEquiv A B).finrank_eq] at hop
  lia

end Quiver.RepSpace.Reduction
