/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.InteriorRank
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-! # The determinant on two extension charts with a common middle term -/

public section

noncomputable section

namespace Quiver.RepSpace

open Matrix MvPolynomial

variable {Q : Type*} [Quiver Q] {a b c : Q → ℕ} {k L : Type*} [Field k] [Field L]

private def middleMatrix (m n p : ℕ) : Matrix (Fin (n + p)) (Fin (m + n)) L :=
  (fromBlocks (0 : Matrix (Fin n) (Fin m) L) 1 (0 : Matrix (Fin p) (Fin m) L) 0).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

/-- Two triangular families with identical middle representation have a
nonzero morphism for every choice of extension entries. -/
theorem homSpace_ne_bot_of_shared_diagonal (hb : b ≠ 0)
    (x : ChartVar a b → L) (y : ChartVar b c → L)
    (hx : (chartPtEquiv x).C = 0) (hy : (chartPtEquiv y).C = 0)
    (hm : (chartPtEquiv x).B = (chartPtEquiv y).A) :
    homSpace ((arrowCoords _ _ L).symm (chartMap x))
      ((arrowCoords _ _ L).symm (chartMap y)) ≠ ⊥ := by
  let f := fun i => Matrix.toLin' (middleMatrix (L := L) (a i) (b i) (c i))
  have hf : f ∈ homSpace ((arrowCoords _ _ L).symm (chartMap x))
      ((arrowCoords _ _ L).symm (chartMap y)) := by
    apply (mem_homSpace _ _ _).mpr
    intro i j h
    change (Matrix.toLin' ((chartBlock (chartPtEquiv y) i j h).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm)).comp (f i) =
      (f j).comp (Matrix.toLin' ((chartBlock (chartPtEquiv x) i j h).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm))
    simp only [f, ← Matrix.toLin'_mul, middleMatrix, Matrix.submatrix_mul_equiv]
    simp [chartBlock, hx, hy, hm, Matrix.fromBlocks_multiply]
  intro hz
  rw [hz, Submodule.mem_bot] at hf
  apply hb
  funext i
  change b i = 0
  by_contra hn
  let r : Fin (b i) := ⟨0, Nat.pos_of_ne_zero hn⟩
  have he : Matrix.toLin' (middleMatrix (L := L) (a i) (b i) (c i)) = 0 := congrFun hf i
  have he' := congrArg LinearMap.toMatrix' he
  rw [LinearMap.toMatrix'_toLin', map_zero] at he'
  have h := congrFun (congrFun he' (finSumFinEquiv (.inl r))) (finSumFinEquiv (.inr r))
  simp [middleMatrix] at h

variable {σ : Type*}

private abbrev DiagField (k σ : Type*) [Field k] := FractionRing (MvPolynomial σ k)

private def diagEmbed (k : Type*) [Field k] (u : ChartDiagonalVar a b ↪ σ) :
    ChartDiagonalField k a b →+* DiagField k σ :=
  IsFractionRing.lift (g := (algebraMap (MvPolynomial σ k) (DiagField k σ)).comp
    (rename u).toRingHom) ((IsFractionRing.injective _ _).comp (rename_injective u u.injective))

private def extPoint (u : ChartDiagonalVar a b ↪ σ) (x : AIdx b a → ChartDiagonalField k a b) :
    ChartVar a b → DiagField k σ :=
  let v := fun i => algebraMap (MvPolynomial σ k) (DiagField k σ) (X (u i))
  Sum.elim (fun _ => 0) (Sum.elim (fun i => v (.inl i))
    (Sum.elim (fun i => v (.inr i)) (fun j => diagEmbed k u (x j))))

private theorem eval_extPoint (u : ChartDiagonalVar a b ↪ σ)
    (x : AIdx b a → ChartDiagonalField k a b)
    (p : MvPolynomial (RepVar (fun i => a i + b i)) k) :
    diagEmbed k u (eval x (chartExtensionRestriction k a b p)) =
      aeval (chartMap (extPoint u x)) p := by
  let φ := ((diagEmbed k u).comp (eval x)).comp
    ((eval₂Hom C (Sum.elim (fun _ => 0) X)).comp (chartGenericMap (a := a) (b := b) k))
  have he : φ = (aeval (extPoint u x)).toRingHom := by
    apply ringHom_ext
    · intro t
      simp [φ, chartGenericMap, chartCoefficientEquiv, diagEmbed, DiagField,
        ChartDiagonalField]
      rfl
    · rintro (g | (l | (r | z))) <;>
        simp [φ, chartGenericMap, chartCoefficientEquiv, chartVariableEquiv,
          extPoint, diagEmbed, DiagField, ChartDiagonalField]
  have hf : φ.comp (eval₂Hom C (chartPoly a b k)) =
      (aeval (chartMap (extPoint u x))).toRingHom := by
    rw [he]
    apply ringHom_ext
    · simp
    · simp [aeval_chartPoly]
  exact DFunLike.congr_fun hf p

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] {ι : Type*} [Fintype ι]

private theorem eval_pairing_eq_det [Algebra k L] {s t : Q → ℕ}
    (τ : AIdx s t ≃ VIdx s t) (f : ι → MvPolynomial (RepVar s) k)
    (g : ι → MvPolynomial (RepVar t) k)
    (h : MvPolynomial.map (Int.castRingHom k) (schofieldDetPoly s t τ) =
      ∑ i, rename Sum.inl (f i) * rename Sum.inr (g i))
    (x : RepVar s → L) (y : RepVar t → L) :
    ∑ i, aeval x (f i) * aeval y (g i) =
      schofieldDet τ ((arrowCoords _ _ L).symm x) ((arrowCoords _ _ L).symm y) := by
  let z := Sum.elim x y
  have he : (aeval (R := k) z).toRingHom.comp (MvPolynomial.map (Int.castRingHom k)) =
      (aeval (R := ℤ) z).toRingHom := by
    apply ringHom_ext
    · simp
    · simp
  have hv := DFunLike.congr_fun he (schofieldDetPoly s t τ)
  rw [RingHom.comp_apply, h] at hv
  have hz : coords ((arrowCoords s s L).symm x) ((arrowCoords t t L).symm y) = z := by
    change Sum.elim (arrowCoords s s L ((arrowCoords s s L).symm x))
      (arrowCoords t t L ((arrowCoords t t L).symm y)) = z
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rw [schofieldDet_eq_aeval τ ((arrowCoords s s L).symm x) ((arrowCoords t t L).symm y), hz]
  simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sum, map_mul, aeval_rename,
    z, Sum.elim_comp_inl, Sum.elim_comp_inr] using hv

private abbrev TripleVar (a b c : Q → ℕ) := RepVar a ⊕ RepVar b ⊕ RepVar c

private def srcVars (a b c : Q → ℕ) : ChartDiagonalVar a b ↪ TripleVar a b c :=
  (Function.Embedding.refl _).sumMap ⟨Sum.inl, Sum.inl_injective⟩

private def tgtVars (a b c : Q → ℕ) : ChartDiagonalVar b c ↪ TripleVar a b c :=
  ⟨Sum.inr, Sum.inr_injective⟩

private theorem interior_pairing_zero {θ η : Q → ℤ}
    (B : Module.Basis ι k (semiInvariants k (fun i => a i + b i) θ))
    (D : Module.Basis ι k (semiInvariants k (fun i => b i + c i) η))
    (hb : b ≠ 0)
    (τ : AIdx (fun i => a i + b i) (fun i => b i + c i) ≃
      VIdx (fun i => a i + b i) (fun i => b i + c i))
    (h : MvPolynomial.map (Int.castRingHom k) (schofieldDetPoly _ _ τ) =
      ∑ i, rename Sum.inl (B i).val * rename Sum.inr (D i).val)
    (x : AIdx b a → ChartDiagonalField k a b) (y : AIdx c b → ChartDiagonalField k b c) :
    ∑ i, extensionBasisValues B (diagEmbed k (srcVars a b c)) i x *
      extensionBasisValues D (diagEmbed k (tgtVars a b c)) i y = 0 := by
  simp only [extensionBasisValues, eval_extPoint]
  rw [eval_pairing_eq_det τ (fun i => (B i).val) (fun i => (D i).val) h]
  by_contra hn
  exact homSpace_ne_bot_of_shared_diagonal hb (extPoint (srcVars a b c) x)
    (extPoint (tgtVars a b c) y) rfl rfl rfl ((schofieldDet_ne_zero_iff τ _ _).mp hn)

/-- Even at an endpoint, the other restriction is nonzero. A proper
nonzero image on at least one side forces three sections. -/
theorem three_le_card_of_common_image [CharZero k] [IsAlgClosed k] {θ η : Q → ℤ}
    (B : Module.Basis ι k (semiInvariants k (fun i => a i + b i) θ))
    (D : Module.Basis ι k (semiInvariants k (fun i => b i + c i) η))
    (τ : AIdx (fun i => a i + b i) (fun i => b i + c i) ≃
      VIdx (fun i => a i + b i) (fun i => b i + c i))
    (h : MvPolynomial.map (Int.castRingHom k) (schofieldDetPoly _ _ τ) =
      ∑ i, rename Sum.inl (B i).val * rename Sum.inr (D i).val)
    (hb : b ≠ 0) (hproper : a ≠ 0 ∨ c ≠ 0)
    (hab : genericExt a b k = 0) (hbc : genericExt b c k = 0)
    {A : CoordRep k Q (fun i => a i + b i)} (hA : Reduction.IsDimensionStable θ A)
    {W : CoordRep k Q (fun i => b i + c i)} (hW : Reduction.IsDimensionStable η W)
    (hV : semiInvariants k (fun i => a i + b i) θ ≠ ⊥)
    (hU : semiInvariants k (fun i => b i + c i) η ≠ ⊥)
    (hgcd : ∀ p : MvPolynomial (RepVar (fun i => a i + b i)) k,
      Irreducible p → ∃ f ∈ semiInvariants k (fun i => a i + b i) θ, ¬ p ∣ f)
    (hgcd' : ∀ p : MvPolynomial (RepVar (fun i => b i + c i)) k,
      Irreducible p → ∃ f ∈ semiInvariants k (fun i => b i + c i) η, ¬ p ∣ f) :
    3 ≤ Fintype.card ι := by
  have hk := rank_add_rank_le_card_of_orthogonal _ _ (interior_pairing_zero B D hb τ h)
  let e := diagEmbed k (srcVars a b c)
  let d := diagEmbed k (tgtVars a b c)
  rcases hproper with ha | hc
  · have h₁ := two_le_rank_extensionBasisValues B e ha hb hab hA hV hgcd
    have h₂ := one_le_rank_extensionBasisValues D d hbc hU hgcd'
    exact (Nat.add_le_add h₁ h₂).trans hk
  · have h₁ := one_le_rank_extensionBasisValues B e hab hV hgcd
    have h₂ := two_le_rank_extensionBasisValues D d hb hc hbc hW hU hgcd'
    exact (Nat.add_le_add h₁ h₂).trans hk

/-- For a determinant expanded in dual unit bases, a genuine interior type
forces the common dimension to be at least four. -/
theorem four_le_card_of_interior_determinant [CharZero k] [IsAlgClosed k] {θ η : Q → ℤ}
    (B : Module.Basis ι k (semiInvariants k (fun i => a i + b i) θ))
    (D : Module.Basis ι k (semiInvariants k (fun i => b i + c i) η))
    (τ : AIdx (fun i => a i + b i) (fun i => b i + c i) ≃
      VIdx (fun i => a i + b i) (fun i => b i + c i))
    (h : MvPolynomial.map (Int.castRingHom k) (schofieldDetPoly _ _ τ) =
      ∑ i, rename Sum.inl (B i).val * rename Sum.inr (D i).val)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : genericExt a b k = 0) (hbc : genericExt b c k = 0)
    {A : CoordRep k Q (fun i => a i + b i)} (hA : Reduction.IsDimensionStable θ A)
    {W : CoordRep k Q (fun i => b i + c i)} (hW : Reduction.IsDimensionStable η W)
    (hV : semiInvariants k (fun i => a i + b i) θ ≠ ⊥)
    (hU : semiInvariants k (fun i => b i + c i) η ≠ ⊥)
    (hgcd : ∀ p : MvPolynomial (RepVar (fun i => a i + b i)) k,
      Irreducible p → ∃ f ∈ semiInvariants k (fun i => a i + b i) θ, ¬ p ∣ f)
    (hgcd' : ∀ p : MvPolynomial (RepVar (fun i => b i + c i)) k,
      Irreducible p → ∃ f ∈ semiInvariants k (fun i => b i + c i) η, ¬ p ∣ f) :
    4 ≤ Fintype.card ι :=
  four_le_card_of_interior_pairing B D _ _ ha hb hc hab hbc hA hW hV hU hgcd hgcd'
    (interior_pairing_zero B D hb τ h)

variable {Q k ι : Type} [Quiver.{0} Q] [Field k] [Fintype Q] [Fintype ι]
  [∀ i j : Q, Fintype (i ⟶ j)] {a b c : Q → ℕ} in
/-- When the coefficient is at most four, the two orthogonal interior extension
families each have rank two over the field of the three diagonal blocks. -/
theorem exists_target_rank_two_of_four [CharZero k] [IsAlgClosed k] {θ η : Q → ℤ}
    (B : Module.Basis ι k (semiInvariants k (fun i => a i + b i) θ))
    (D : Module.Basis ι k (semiInvariants k (fun i => b i + c i) η))
    (τ : AIdx (fun i => a i + b i) (fun i => b i + c i) ≃
      VIdx (fun i => a i + b i) (fun i => b i + c i))
    (h : MvPolynomial.map (Int.castRingHom k) (schofieldDetPoly _ _ τ) =
      ∑ i, rename Sum.inl (B i).val * rename Sum.inr (D i).val)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : genericExt a b k = 0) (hbc : genericExt b c k = 0)
    {A : CoordRep k Q (fun i => a i + b i)} (hA : Reduction.IsDimensionStable θ A)
    {W : CoordRep k Q (fun i => b i + c i)} (hW : Reduction.IsDimensionStable η W)
    (hV : semiInvariants k (fun i => a i + b i) θ ≠ ⊥)
    (hU : semiInvariants k (fun i => b i + c i) η ≠ ⊥)
    (hgcd : ∀ p : MvPolynomial (RepVar (fun i => a i + b i)) k,
      Irreducible p → ∃ f ∈ semiInvariants k (fun i => a i + b i) θ, ¬ p ∣ f)
    (hgcd' : ∀ p : MvPolynomial (RepVar (fun i => b i + c i)) k,
      Irreducible p → ∃ f ∈ semiInvariants k (fun i => b i + c i) η, ¬ p ∣ f)
    (hcard : Fintype.card ι ≤ 4) :
    ∃ (L : Type) (_ : Field L) (d : ChartDiagonalField k b c →+* L),
      Module.finrank L (rowSpan (extensionBasisValues D d)) = 2 := by
  let e := diagEmbed k (srcVars a b c)
  let d := diagEmbed k (tgtVars a b c)
  have hl := two_le_rank_extensionBasisValues B e ha hb hab hA hV hgcd
  have hr := two_le_rank_extensionBasisValues D d hb hc hbc hW hU hgcd'
  have hs := rank_add_rank_le_card_of_orthogonal (extensionBasisValues B e)
    (extensionBasisValues D d) (interior_pairing_zero B D hb τ h)
  refine ⟨DiagField k (TripleVar a b c), inferInstance, d, ?_⟩
  lia

/-- The subrepresentation coordinates in the generic diagonal field. -/
@[expose] def diagonalSource (k : Type*) [Field k] (a b : Q → ℕ) :
    RepVar a → ChartDiagonalField k a b :=
  fun i => algebraMap (MvPolynomial (ChartDiagonalVar a b) k) _ (X (.inl i))

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Evaluation on a free extension block keeps both generic diagonal blocks fixed. -/
theorem eval_chartExtensionRestriction (x : AIdx b a → ChartDiagonalField k a b)
    (q : MvPolynomial (RepVar (a + b)) k) :
    eval x (chartExtensionRestriction k a b q) =
      aeval (chartMap (α := a) (β := b) (Sum.elim 0 (Sum.elim (diagonalSource k a b)
        (Sum.elim (fun i => algebraMap (MvPolynomial (ChartDiagonalVar a b) k)
          (ChartDiagonalField k a b) (X (.inr i))) x)))) q := by
  let u := Function.Embedding.refl (ChartDiagonalVar a b)
  have he : diagEmbed k u = RingHom.id (ChartDiagonalField k a b) := by
    apply IsFractionRing.ringHom_ext (A := MvPolynomial (ChartDiagonalVar a b) k)
    intro p
    simp [diagEmbed, u, DiagField, ChartDiagonalField, Function.Embedding.coe_refl]
  have hh := eval_extPoint u x q
  unfold extPoint at hh
  rwa [he] at hh

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- The source arrow variables stay independent over the original field. -/
theorem diagonalSource_aeval_injective :
    Function.Injective (aeval (R := k) (diagonalSource k a b)) := by
  let g := algebraMap (MvPolynomial (ChartDiagonalVar a b) k) (ChartDiagonalField k a b)
  have he : (aeval (R := k) (diagonalSource k a b)).toRingHom =
      g.comp (rename Sum.inl).toRingHom := by
    apply ringHom_ext
    · intro t
      simp [g]
      rfl
    · intro i
      simp [diagonalSource, g]
  change Function.Injective (aeval (R := k) (diagonalSource k a b)).toRingHom
  rw [he]
  exact (IsFractionRing.injective (MvPolynomial (ChartDiagonalVar a b) k)
    (ChartDiagonalField k a b)).comp (rename_injective _ Sum.inl_injective)

/-- With the subrepresentation as source, the evaluated source basis is
in the kernel of the target restriction, over the actual diagonal field. -/
theorem diagonalSource_pairing_zero [Infinite k] (ha : a ≠ 0)
    (τ : AIdx a (a + b) ≃ VIdx a (a + b)) (f : ι → MvPolynomial (RepVar a) k)
    (g : ι → MvPolynomial (RepVar (a + b)) k)
    (h : MvPolynomial.map (Int.castRingHom k) (schofieldDetPoly _ _ τ) =
      ∑ i, rename Sum.inl (f i) * rename Sum.inr (g i)) :
    Fintype.linearCombination (ChartDiagonalField k a b)
      (fun i => chartExtensionRestriction k a b (g i))
      (fun i => aeval (diagonalSource k a b) (f i)) = 0 := by
  let F := ChartDiagonalField k a b
  let _ : Infinite F :=
    Infinite.of_injective _ ((IsFractionRing.injective (MvPolynomial (ChartDiagonalVar a b) k)
      F).comp (C_injective _ _))
  refine MvPolynomial.funext fun x ↦ ?_
  let y : ChartVar a b → F := Sum.elim 0 (Sum.elim (diagonalSource k a b)
    (Sum.elim (fun i => algebraMap (MvPolynomial (ChartDiagonalVar a b) k) F (X (.inr i))) x))
  simp only [Fintype.linearCombination_apply, map_sum, smul_eq_C_mul, map_mul, eval_C,
    eval_chartExtensionRestriction x, map_zero]
  rw [eval_pairing_eq_det τ f g h]
  by_contra hn
  have hz := (schofieldDet_ne_zero_iff τ _ _).mp hn
  let m := fun i => graphLinear ((chartPtEquiv y).C i)
  have hm : m ∈ homSpace ((arrowCoords _ _ F).symm (diagonalSource k a b))
      ((arrowCoords _ _ F).symm (chartMap y)) := by
    exact (mem_homSpace _ _ _).mpr (chartMap_comp_graphLinear y)
  have hm0 : m = 0 := hz.le hm
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  let r : Fin (a i) := ⟨0, Nat.pos_of_ne_zero hi⟩
  have h1 : m i (fun _ => 1) (finSumFinEquiv (.inl r)) = 1 := graphLinear_apply_inl _ _ _
  rw [hm0] at h1
  exact zero_ne_one h1

end Quiver.RepSpace
