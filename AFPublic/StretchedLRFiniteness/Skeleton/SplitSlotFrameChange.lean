/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization

public import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma1Split
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Polynomial split slots and constant frame changes

## Main declarations

* `ReducedDeterminant.ResidualSlotData.polynomialCoordinates`: coordinates of the actual split.
* `ReducedDeterminant.ResidualSlotData.determinant_product_polynomial`: one constant scalar.
* `ReducedDeterminant.ResidualSlotData.permutationGauge`: the constant block permutation.
* `supportedSplitSlotFrameChangeInput`: the algebraic input to supported core lemma 1.

Source: companion `core-lemma-1`, final paragraph; worksheet C1--C4 in
`lr-s2-work/plan2/C-supported-diagonals.md`.
-/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace
open Quiver.RepSpace.Reduction (coordinatePairEquiv coordinatePairEquiv_coordProd)

section OrderedFrames

variable {k Q : Type} [Field k] [Quiver Q]

/-- Transport a coordinate frame along equality of dimension vectors. -/
def splitCastFrame {b d : Q → ℕ} (h : b = d) (i : Q) :
    (Fin (b i) → k) ≃ₗ[k] (Fin (d i) → k) := by
  subst d
  exact LinearEquiv.refl k _

private theorem splitCastFrame_arrow {b d : Q → ℕ} (h : b = d)
    (B : CoordRep k Q b) (i j : Q) (a : i ⟶ j) (x : Fin (b i) → k) :
    (h ▸ B) i j a (splitCastFrame h i x) = splitCastFrame h j (B i j a x) := by
  subst d
  rfl

/-- Linear transport of coordinate representations. -/
def splitCastLinear {b d : Q → ℕ} (h : b = d) :
    CoordRep k Q b ≃ₗ[k] CoordRep k Q d := by
  subst d
  exact LinearEquiv.refl k _

@[simp] theorem splitCastLinear_apply {b d : Q → ℕ} (h : b = d)
    (B : CoordRep k Q b) : splitCastLinear h B = h ▸ B := by
  subst d
  rfl

/-- Separate the first component of a dependent finite product. -/
def splitHeadFrame {n : ℕ} (V : Fin (n + 1) → Type)
    [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)] :
    (∀ j, V j) ≃ₗ[k] (V 0 × ∀ j : Fin n, V j.succ) where
  toFun x := (x 0, fun j ↦ x j.succ)
  invFun x := Fin.cases x.1 x.2
  left_inv x := by funext j; exact Fin.cases rfl (fun _ ↦ rfl) j
  right_inv x := by cases x; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The fixed ordered frame used by `coordinateDirectSum`, including empty blocks. -/
def splitSumFrame : ∀ {n : ℕ} (b : Fin n → Q → ℕ) (i : Q),
    (∀ j, Fin (b j i) → k) ≃ₗ[k] (Fin (∑ j, b j i) → k)
  | 0, b, i => by
    simp only [Fin.sum_univ_zero]
    exact LinearEquiv.ofSubsingleton (R := k) _ _
  | n + 1, b, i =>
    let h : (fun v ↦ b 0 v + ∑ j : Fin n, b j.succ v) =
        (fun v ↦ ∑ j : Fin (n + 1), b j v) := by
      funext v
      exact (Fin.sum_univ_succ (fun j ↦ b j v)).symm
    (((splitHeadFrame (fun j ↦ Fin (b j i) → k)).trans
      ((LinearEquiv.refl k _).prodCongr (splitSumFrame (fun j ↦ b j.succ) i))).trans
        (coordinatePairEquiv (b 0 i) (∑ j : Fin n, b j.succ i))).trans (splitCastFrame h i)

/-- In the ordered frame, the direct sum acts separately on each block. -/
theorem splitSumFrame_arrow {n : ℕ} (b : Fin n → Q → ℕ)
    (B : ∀ j, CoordRep k Q (b j)) (i j : Q) (a : i ⟶ j)
    (x : ∀ t, Fin (b t i) → k) :
    coordinateDirectSum b B i j a (splitSumFrame b i x) =
      splitSumFrame b j (fun t ↦ B t i j a (x t)) := by
  induction n with
  | zero =>
    have : Subsingleton (Fin (∑ t : Fin 0, b t j) → k) := by
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      infer_instance
    exact Subsingleton.elim _ _
  | succ n ih =>
    simp only [coordinateDirectSum, splitSumFrame, LinearEquiv.trans_apply,
      LinearEquiv.prodCongr_apply, splitHeadFrame]
    rw [splitCastFrame_arrow, coordinatePairEquiv_coordProd, ih]
    rfl

/-- Direct sum is linear in its family of arrow maps. -/
def splitSumLinear {n : ℕ} (b : Fin n → Q → ℕ) :
    (∀ j, CoordRep k Q (b j)) →ₗ[k] CoordRep k Q (fun v ↦ ∑ j, b j v) where
  toFun := coordinateDirectSum b
  map_add' B D := by
    apply Quiver.RepSpace.ext
    intro i j a
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := (splitSumFrame b i).surjective x
    change coordinateDirectSum b (B + D) i j a (splitSumFrame b i z) =
      coordinateDirectSum b B i j a (splitSumFrame b i z) +
        coordinateDirectSum b D i j a (splitSumFrame b i z)
    rw [splitSumFrame_arrow, splitSumFrame_arrow, splitSumFrame_arrow]
    exact map_add (splitSumFrame (k := k) b j)
      (fun t ↦ B t i j a (z t)) (fun t ↦ D t i j a (z t))
  map_smul' c B := by
    apply Quiver.RepSpace.ext
    intro i j a
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := (splitSumFrame b i).surjective x
    change coordinateDirectSum b (c • B) i j a (splitSumFrame b i z) =
      c • coordinateDirectSum b B i j a (splitSumFrame b i z)
    rw [splitSumFrame_arrow, splitSumFrame_arrow]
    exact map_smul (splitSumFrame (k := k) b j) c (fun t ↦ B t i j a (z t))

end OrderedFrames

section Evaluation

variable {σ τ ν : Type}

/-- Evaluation commutes with polynomial substitution in the target variables. -/
theorem eval_substituteTargetPolynomials (y : τ → MvPolynomial ν ℂ)
    (F : MvPolynomial (σ ⊕ τ) ℂ) (x : σ → ℂ) (z : ν → ℂ) :
    MvPolynomial.eval (Sum.elim x z) (substituteTargetPolynomials y F) =
      MvPolynomial.eval (Sum.elim x (fun t ↦ MvPolynomial.eval z (y t))) F := by
  have he : (MvPolynomial.eval (Sum.elim x z)).comp
      (substituteTargetPolynomials y) =
      MvPolynomial.eval (Sum.elim x (fun t ↦ MvPolynomial.eval z (y t))) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [substituteTargetPolynomials]
    · rintro (s | t)
      · simp [substituteTargetPolynomials]
      · simp [substituteTargetPolynomials, MvPolynomial.eval_rename, Function.comp_def]
  exact DFunLike.congr_fun he F

/-- Complex field specialization is ordinary partial polynomial evaluation. -/
theorem atFieldTarget_complex (F : MvPolynomial (σ ⊕ τ) ℂ) (z : τ → ℂ) :
    atFieldTarget F z = MvPolynomial.specializeRight z F := by
  rw [atFieldTarget_eq_eval₂Hom]
  rfl

/-- A slot polynomial evaluates using just the coordinates in that slot. -/
theorem eval_slotPolynomial {I : Type} (j : I) (F : MvPolynomial (σ ⊕ τ) ℂ)
    (x : σ → ℂ) (z : I × τ → ℂ) :
    MvPolynomial.eval (Sum.elim x z) (MvPolynomial.slotPolynomial j F) =
      MvPolynomial.eval x (MvPolynomial.specializeRight (fun v ↦ z (j, v)) F) := by
  rw [MvPolynomial.eval_specializeRight]
  simp only [MvPolynomial.slotPolynomial, MvPolynomial.eval_rename]
  apply congrArg (fun w ↦ MvPolynomial.eval w F)
  funext v
  cases v <;> rfl

/-- Reindexing slots sends their values to the correspondingly reindexed tuple. -/
theorem eval_permuteSlots {I : Type} (π : Equiv.Perm I)
    (F : MvPolynomial (σ ⊕ (I × τ)) ℂ) (x : σ → ℂ) (y : I × τ → ℂ) :
    MvPolynomial.eval (Sum.elim x y) (MvPolynomial.permuteSlots π F) =
      MvPolynomial.eval (Sum.elim x (fun t ↦ y (π t.1, t.2))) F := by
  rw [← MvPolynomial.eval_specializeRight, MvPolynomial.specializeRight_permuteSlots,
    MvPolynomial.eval_specializeRight]

end Evaluation

namespace ReducedDeterminant.ResidualSlotData

variable {Q : Type} [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {α β : Q → ℕ} {P : ReducedDeterminant α β} {γ χ : Q → ℤ} {M : ℕ}
  (S : P.ResidualSlotData γ χ M)

/-- The fixed frame for the actual residual-slot target. -/
def splitFrame (i : Q) : (∀ j, Fin (S.dimensions j i) → ℂ) ≃ₗ[ℂ] (Fin (β i) → ℂ) :=
  (splitSumFrame S.dimensions i).trans (splitCastFrame S.dimensions_sum i)

/-- The actual target is block diagonal in its fixed frame. -/
theorem splitFrame_arrow (E : Fin M → CoordRep ℂ Q S.primitiveDimension)
    (i j : Q) (a : i ⟶ j) (x : ∀ t, Fin (S.dimensions t i) → ℂ) :
    S.splitTarget E i j a (S.splitFrame i x) =
      S.splitFrame j (fun t ↦ S.targets E t i j a (x t)) := by
  unfold splitTarget splitFrame
  rw [LinearEquiv.trans_apply, splitCastFrame_arrow, splitSumFrame_arrow]
  rfl

/-- The varying slots as a linear map, with the two fixed blocks set to zero. -/
def varyingSlots : ((Fin M × RepVar S.primitiveDimension) → ℂ) →ₗ[ℂ]
    (∀ j, CoordRep ℂ Q (S.dimensions j)) where
  toFun x := Fin.cases 0 (Fin.cases 0
    (fun j ↦ (arrowCoords S.primitiveDimension S.primitiveDimension ℂ).symm
      (fun v ↦ x (j, v))))
  map_add' x y := by
    funext j
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · change (0 : CoordRep ℂ Q S.residualDimension) = 0 + 0
      simp
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · change (0 : CoordRep ℂ Q S.gcdDimension) = 0 + 0
      simp
    change (arrowCoords S.primitiveDimension S.primitiveDimension ℂ).symm
      ((fun v ↦ x (j, v)) + (fun v ↦ y (j, v))) = _
    exact map_add (arrowCoords S.primitiveDimension S.primitiveDimension ℂ).symm _ _
  map_smul' c x := by
    funext j
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · change (0 : CoordRep ℂ Q S.residualDimension) = c • 0
      simp
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · change (0 : CoordRep ℂ Q S.gcdDimension) = c • 0
      simp
    change (arrowCoords S.primitiveDimension S.primitiveDimension ℂ).symm
      (c • (fun v ↦ x (j, v))) = _
    exact map_smul (arrowCoords S.primitiveDimension S.primitiveDimension ℂ).symm c _

/-- The linear coordinate part of the split target. -/
def slotLinear : ((Fin M × RepVar S.primitiveDimension) → ℂ) →ₗ[ℂ] (RepVar β → ℂ) :=
  (arrowCoords β β ℂ).toLinearMap.comp
    ((splitCastLinear S.dimensions_sum).toLinearMap.comp
      ((splitSumLinear S.dimensions).comp S.varyingSlots))

/-- The split coordinates are affine linear in the primitive-slot coordinates. -/
theorem splitTarget_affine (E : Fin M → CoordRep ℂ Q S.primitiveDimension) :
    arrowCoords β β ℂ (S.splitTarget E) =
      arrowCoords β β ℂ (S.splitTarget (fun _ ↦ 0)) +
        S.slotLinear (fun t ↦ arrowCoords _ _ ℂ (E t.1) t.2) := by
  have ht : S.targets E = S.targets (fun _ ↦ 0) +
      S.varyingSlots (fun t ↦ arrowCoords _ _ ℂ (E t.1) t.2) := by
    funext j
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · change S.residualTarget = S.residualTarget + 0
      exact (add_zero _).symm
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · change S.gcdTarget = S.gcdTarget + 0
      exact (add_zero _).symm
    let B : CoordRep ℂ Q S.primitiveDimension :=
      (arrowCoords S.primitiveDimension S.primitiveDimension ℂ).symm
        (arrowCoords S.primitiveDimension S.primitiveDimension ℂ (E j))
    change E j = (0 : CoordRep ℂ Q S.primitiveDimension) + B
    rw [zero_add]
    exact (LinearEquiv.symm_apply_apply _ _).symm
  simp only [splitTarget, ← splitCastLinear_apply]
  change arrowCoords β β ℂ (splitCastLinear S.dimensions_sum
    ((splitSumLinear S.dimensions) (S.targets E))) = _
  rw [ht, map_add, map_add]
  exact map_add (arrowCoords β β ℂ) _ _

/-- Polynomial coordinates of the actual split target; no denominator is introduced. -/
def polynomialCoordinates (v : RepVar β) :
    MvPolynomial (Fin M × RepVar S.primitiveDimension) ℂ := by
  classical
  exact MvPolynomial.C (arrowCoords β β ℂ (S.splitTarget (fun _ ↦ 0)) v) +
    ∑ t, MvPolynomial.C (S.slotLinear (Pi.single t 1) v) * MvPolynomial.X t

/-- The polynomial coordinates evaluate to the specified target, also at empty slots. -/
theorem polynomialCoordinates_agree
    (E : Fin M → CoordRep ℂ Q S.primitiveDimension) (v : RepVar β) :
    MvPolynomial.eval (fun t ↦ arrowCoords _ _ ℂ (E t.1) t.2)
      (S.polynomialCoordinates v) = arrowCoords β β ℂ (S.splitTarget E) v := by
  classical
  let x : (Fin M × RepVar S.primitiveDimension) → ℂ :=
    fun t ↦ arrowCoords _ _ ℂ (E t.1) t.2
  have hx : (∑ t, x t • (Pi.single t 1 : (Fin M × RepVar S.primitiveDimension) → ℂ)) = x := by
    ext t
    simp [Pi.single_apply]
  have he := congrFun (congrArg S.slotLinear hx) v
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
  simp only [polynomialCoordinates, map_add, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  rw [show (∑ t, S.slotLinear (Pi.single t 1) v * x t) = S.slotLinear x v by
    simpa only [mul_comm] using he]
  exact (congrFun (S.splitTarget_affine E) v).symm

private theorem schofieldPolyLeft_split_cast {b d : Q → ℕ} (h : b = d)
    (τ : AIdx α d ≃ VIdx α d) (B : CoordRep ℂ Q b) :
    schofieldPolyLeft τ (h ▸ B) = schofieldPolyLeft (h.symm ▸ τ) B := by
  subst d
  rfl

/-- The determinant identity uses one scalar chosen before varying any primitive slot. -/
theorem split_slots_constant : ∃ c : ℂˣ,
    ∀ E : Fin M → CoordRep ℂ Q S.primitiveDimension,
      atFieldTarget P.polynomial (arrowCoords β β ℂ (S.splitTarget E)) =
        MvPolynomial.C (c : ℂ) * ∏ j, schofieldPolyLeft S.primitiveIndexing (E j) := by
  obtain ⟨ε, hε⟩ := schofieldPolyLeft_prod_right_fin (k := ℂ) α S.dimensions
    (S.dimensions_sum.symm ▸ P.indexing) S.indexings
  obtain ⟨d, hd⟩ := exists_scalar_mul_of_associated S.gcd_associated
  let e : ℂˣ := Units.map (Int.castRingHom ℂ) ε
  have hs (q : MvPolynomial (RepVar α) ℂ) : ε • q = MvPolynomial.C (e : ℂ) * q := by
    simp [e, Units.smul_def, zsmul_eq_mul]
  refine ⟨e * S.residualUnit * d, fun E ↦ ?_⟩
  apply mul_left_cancel₀ P.isGcd.1
  have hfull : schofieldPolyLeft P.indexing (S.splitTarget E) =
      ε • (schofieldPolyLeft S.residualIndexing S.residualTarget *
        (schofieldPolyLeft S.gcdIndexing S.gcdTarget *
          ∏ j, schofieldPolyLeft S.primitiveIndexing (E j))) := by
    unfold splitTarget
    rw [schofieldPolyLeft_split_cast, hε, Fin.prod_univ_succ, Fin.prod_univ_succ]
    rfl
  have hf := P.field_factorization (S.splitTarget E)
  simp only [Algebra.algebraMap_self, MvPolynomial.map_id] at hf
  rw [← hf, hfull, S.residual_constant, hd, hs]
  simp only [Units.val_mul, map_mul]
  ring

/-- The split determinant identity holds jointly in all source and slot variables,
with the same constant unit as its pointwise version. -/
theorem determinant_product_polynomial : ∃ c : ℂˣ,
    substituteTargetPolynomials S.polynomialCoordinates P.polynomial =
      MvPolynomial.C (c : ℂ) * ∏ j : Fin M,
        MvPolynomial.slotPolynomial j (determinantPolynomial S.primitiveIndexing) := by
  obtain ⟨c, hc⟩ := S.split_slots_constant
  refine ⟨c, MvPolynomial.funext fun z ↦ ?_⟩
  let x : RepVar α → ℂ := fun v ↦ z (Sum.inl v)
  let y : (Fin M × RepVar S.primitiveDimension) → ℂ := fun v ↦ z (Sum.inr v)
  let E : Fin M → CoordRep ℂ Q S.primitiveDimension :=
    fun j ↦ (arrowCoords _ _ ℂ).symm (fun v ↦ y (j, v))
  have hE : (fun t ↦ arrowCoords _ _ ℂ (E t.1) t.2) = y := by
    funext t
    simp [E]
  have hy : (fun v ↦ MvPolynomial.eval y (S.polynomialCoordinates v)) =
      arrowCoords β β ℂ (S.splitTarget E) := by
    rw [← hE]
    exact funext (S.polynomialCoordinates_agree E)
  have hz : z = Sum.elim x y := by funext v; cases v <;> rfl
  rw [hz, eval_substituteTargetPolynomials, hy, map_mul, MvPolynomial.eval_C, map_prod]
  rw [← MvPolynomial.eval_specializeRight, ← atFieldTarget_complex, hc, map_mul,
    MvPolynomial.eval_C, map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  have hj : arrowCoords _ _ ℂ (E j) = (fun v ↦ y (j, v)) := by simp [E]
  rw [eval_slotPolynomial, ← hj, specializeRight_determinantPolynomial]

/-- Reindex only the primitive blocks, retaining the residual and gcd blocks. -/
def slotBlockPermutation (π : Equiv.Perm (Fin M)) (i : Q) :
    (∀ j, Fin (S.dimensions j i) → ℂ) ≃ₗ[ℂ] (∀ j, Fin (S.dimensions j i) → ℂ) where
  toFun x := Fin.cases (x 0) (Fin.cases (x (Fin.succ 0))
    (fun j ↦ x (π j).succ.succ))
  invFun x := Fin.cases (x 0) (Fin.cases (x (Fin.succ 0))
    (fun j ↦ x (π.symm j).succ.succ))
  left_inv x := by
    funext j
    refine Fin.cases rfl (fun j ↦ ?_) j
    refine Fin.cases rfl (fun j ↦ ?_) j
    change x (π (π.symm j)).succ.succ = x j.succ.succ
    rw [Equiv.apply_symm_apply]
  right_inv x := by
    funext j
    refine Fin.cases rfl (fun j ↦ ?_) j
    refine Fin.cases rfl (fun j ↦ ?_) j
    change x (π.symm (π j)).succ.succ = x j.succ.succ
    rw [Equiv.symm_apply_apply]
  map_add' x y := by
    funext j
    refine Fin.cases rfl (fun j ↦ ?_) j
    exact Fin.cases rfl (fun _ ↦ rfl) j
  map_smul' c x := by
    funext j
    refine Fin.cases rfl (fun j ↦ ?_) j
    exact Fin.cases rfl (fun _ ↦ rfl) j

/-- Conjugate the block permutation by the fixed ordered coordinate frames.
The permutation is chosen so that slot `j` receives the old slot `π j`. -/
def permutationGauge (π : Equiv.Perm (Fin M)) :
    GaugeGroup ℂ Q (fun i ↦ Fin (β i) → ℂ) :=
  fun i ↦ ((S.splitFrame i).symm.trans (S.slotBlockPermutation π i)).trans (S.splitFrame i)

/-- A constant gauge realizes each permutation of the independently varying slots. -/
theorem splitTarget_permutation (π : Equiv.Perm (Fin M))
    (E : Fin M → CoordRep ℂ Q S.primitiveDimension) :
    S.splitTarget (E ∘ π) = S.permutationGauge π • S.splitTarget E := by
  apply Quiver.RepSpace.ext
  intro i j a
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := (S.splitFrame i).surjective x
  change S.splitTarget (E ∘ π) i j a (S.splitFrame i z) =
    S.permutationGauge π j
      (S.splitTarget E i j a ((S.permutationGauge π i).symm (S.splitFrame i z)))
  simp only [permutationGauge, LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm, LinearEquiv.symm_apply_apply]
  rw [S.splitFrame_arrow, S.splitFrame_arrow]
  simp only [LinearEquiv.symm_apply_apply]
  apply (S.splitFrame j).congr_arg
  funext t
  refine Fin.cases rfl (fun t ↦ ?_) t
  refine Fin.cases rfl (fun t ↦ ?_) t
  change E (π t) i j a (z t.succ.succ) =
    E (π t) i j a (z (π.symm (π t)).succ.succ)
  rw [Equiv.symm_apply_apply]

/-- Every generic target-character polynomial has the fixed character scalar under
slot permutation. Divisibility is unnecessary for this stronger transport statement. -/
theorem frame_change_polynomial
    (F : MvPolynomial (RepVar α ⊕ RepVar β) ℂ) (η : Q → ℤ)
    (hF : atGenericTarget (MvPolynomial.rename Sum.swap F) ∈
      semiInvariants (TargetFunctionField α) β η) (π : Equiv.Perm (Fin M)) :
    MvPolynomial.permuteSlots π (substituteTargetPolynomials S.polynomialCoordinates F) =
      MvPolynomial.C (weightCharacter η (S.permutationGauge π)⁻¹ : ℂ) *
        substituteTargetPolynomials S.polynomialCoordinates F := by
  apply MvPolynomial.funext
  intro z
  let x : RepVar α → ℂ := fun v ↦ z (Sum.inl v)
  let y : (Fin M × RepVar S.primitiveDimension) → ℂ := fun v ↦ z (Sum.inr v)
  let E : Fin M → CoordRep ℂ Q S.primitiveDimension :=
    fun j ↦ (arrowCoords _ _ ℂ).symm (fun v ↦ y (j, v))
  have hE : (fun t ↦ arrowCoords _ _ ℂ (E t.1) t.2) = y := by
    funext t
    simp [E]
  have hπE : (fun t : Fin M × RepVar S.primitiveDimension ↦
      arrowCoords _ _ ℂ ((E ∘ π) t.1) t.2) =
      (fun t ↦ y (π t.1, t.2)) := by
    funext t
    change arrowCoords S.primitiveDimension S.primitiveDimension ℂ
      ((arrowCoords S.primitiveDimension S.primitiveDimension ℂ).symm
        (fun v ↦ y (π t.1, v))) t.2 = _
    exact congrFun (LinearEquiv.apply_symm_apply _ _) t.2
  have hy : (fun v ↦ MvPolynomial.eval y (S.polynomialCoordinates v)) =
      arrowCoords β β ℂ (S.splitTarget E) := by
    rw [← hE]
    exact funext (S.polynomialCoordinates_agree E)
  have hyπ : (fun v ↦ MvPolynomial.eval (fun t ↦ y (π t.1, t.2))
      (S.polynomialCoordinates v)) = arrowCoords β β ℂ (S.splitTarget (E ∘ π)) := by
    rw [← hπE]
    exact funext (S.polynomialCoordinates_agree (E ∘ π))
  have hchar := specializeRight_mem_semiInvariants_of_generic hF x
  let q := MvPolynomial.specializeRight x (MvPolynomial.rename Sum.swap F)
  have hg := congrArg (MvPolynomial.eval (arrowCoords β β ℂ (S.splitTarget E)))
    (hchar (S.permutationGauge π)⁻¹)
  rw [eval_polynomialGaugePullback, inverseGaugeCoords_apply, inv_inv] at hg
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C] at hg
  have hvalue (B : CoordRep ℂ Q β) :
      MvPolynomial.eval (arrowCoords β β ℂ B) q =
        MvPolynomial.eval (Sum.elim x (arrowCoords β β ℂ B)) F := by
    rw [MvPolynomial.eval_specializeRight, MvPolynomial.eval_rename]
    apply congrArg (fun w ↦ MvPolynomial.eval w F)
    funext v
    cases v <;> rfl
  change MvPolynomial.eval _ q = _ * MvPolynomial.eval _ q at hg
  rw [hvalue, hvalue, ← S.splitTarget_permutation π E] at hg
  have hz : z = Sum.elim x y := by funext v; cases v <;> rfl
  rw [hz, map_mul, MvPolynomial.eval_C, eval_permuteSlots,
    eval_substituteTargetPolynomials, hyπ, eval_substituteTargetPolynomials, hy]
  exact hg

/-- All three fields of the exact polynomial split specialization are constructed. -/
def polynomialSplitSpecialization : PolynomialSplitSpecialization S where
  targetCoordinates := S.polynomialCoordinates
  coordinates_agree := S.polynomialCoordinates_agree
  determinant_product := by
    obtain ⟨c, hc⟩ := S.determinant_product_polynomial
    rw [hc]
    exact associated_unit_mul_left _ _ (c.isUnit.map MvPolynomial.C)
  frame_change F η _hdiv hF π := by
    rw [S.frame_change_polynomial F η hF π]
    exact associated_unit_mul_left _ _
      ((weightCharacter η (S.permutationGauge π)⁻¹).isUnit.map MvPolynomial.C)

end ReducedDeterminant.ResidualSlotData

/-- The residual-slot frame-change construction is algebraic and unconditional. -/
theorem supportedSplitSlotFrameChangeInput : SupportedSplitSlotFrameChangeInput := by
  intro Q α β P χ M S
  exact ⟨S.polynomialSplitSpecialization⟩

/-- Supported character exclusion now requires only the global DW spanning input. -/
theorem supported_character_exclusion_of_globalSpanning
    (hDW : GlobalFactorDeterminantalSpanningInput) (Q : FiniteAcyclicQuiver)
    {α β : Q.Vertex → ℕ} (P : ReducedDeterminant α β) : SupportedCharacterExclusion P := by
  exact supported_character_exclusion_of_globalDeterminantalSpanning hDW
    supportedSplitSlotFrameChangeInput Q P

end StretchedLRFiniteness.Skeleton
