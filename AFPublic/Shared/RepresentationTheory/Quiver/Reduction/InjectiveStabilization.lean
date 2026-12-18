/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FintypeOpposite

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.RepeatedFactor
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ExtVanishing
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeOrder
import all AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.King
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Closed
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SpanningComparison
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-! # Injective-dimension stabilization -/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {Q : Type} [Fintype Q] [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)]
variable {height : Q → ℕ}

/-- The nonnegative inverse of the negative right Euler weight. -/
def injectiveDimension (height : Q → ℕ) (hQ : IsAcyclicBy height)
    (c : Q → ℕ) (i : Q) : ℕ := by
  classical
  exact c i + ∑ j, if hij : Nonempty (i ⟶ j) then
    Fintype.card (i ⟶ j) * injectiveDimension height hQ c j else 0
termination_by (∑ j, height j) - height i
decreasing_by
  have hlt := hQ i j hij
  have hle : height j ≤ ∑ j, height j :=
    Finset.single_le_sum (fun j _ ↦ Nat.zero_le (height j)) (Finset.mem_univ j)
  lia

/-- The recursion equation, with empty arrow sets included as zero summands. -/
theorem injectiveDimension_eq (hQ : IsAcyclicBy height) (c : Q → ℕ) (i : Q) :
    injectiveDimension height hQ c i = c i +
      ∑ j, Fintype.card (i ⟶ j) * injectiveDimension height hQ c j := by
  classical
  rw [injectiveDimension]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hij
  · rfl
  · have : IsEmpty (i ⟶ j) := not_nonempty_iff.mp hij
    simp

/-- The socle multiplicity is the negative Euler weight of the recursive dimension. -/
theorem eulerWeightRight_injectiveDimension (hQ : IsAcyclicBy height) (c : Q → ℕ) :
    eulerWeightRight (injectiveDimension height hQ c) = fun i ↦ -(c i : ℤ) := by
  funext i
  have hi := congrArg (fun n : ℕ ↦ (n : ℤ)) (injectiveDimension_eq hQ c i)
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul] at hi
  rw [eulerWeightRight_apply, hi]
  ring

/-- Euler pairings into an injective dimension are nonnegative scalar products. -/
theorem eulerForm_injectiveDimension (hQ : IsAcyclicBy height) (c x : Q → ℕ) :
    eulerForm Q (fun i ↦ (x i : ℤ))
      (fun i ↦ (injectiveDimension height hQ c i : ℤ)) = ∑ i, (x i : ℤ) * c i := by
  have hw := weight_eulerWeightRight (injectiveDimension height hQ c) x
  rw [eulerWeightRight_injectiveDimension hQ c] at hw
  simp only [weight, mul_neg, Finset.sum_neg_distrib, mul_comm] at hw ⊢
  lia

/-- Schofield's maximum formula gives generic Ext vanishing into these dimensions. -/
theorem genericExt_injectiveDimension_eq_zero {k : Type} [Field k] [IsAlgClosed k]
    (hQ : IsAcyclicBy height) (c x : Q → ℕ) :
    genericExt x (injectiveDimension height hQ c) k = 0 := by
  refine genericExt_eq_zero_of_generalSub_weight_nonpos fun δ _ ↦ ?_
  rw [eulerForm_injectiveDimension]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (Int.natCast_nonneg _) (Int.natCast_nonneg _))

/-- Off-support socle multiplicities give Euler pairing zero. -/
theorem eulerForm_injectiveDimension_eq_zero (hQ : IsAcyclicBy height) (c a : Q → ℕ)
    (hc : ∀ i, a i ≠ 0 → c i = 0) :
    eulerForm Q (fun i ↦ (a i : ℤ))
      (fun i ↦ (injectiveDimension height hQ c i : ℤ)) = 0 := by
  rw [eulerForm_injectiveDimension]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : a i = 0 <;> simp [hi, hc i]

/-- All source determinants with these off-support target dimensions are constants. -/
theorem schofieldPolyLeft_injectiveDimension_mem_range_C {k : Type} [Field k] [Infinite k]
    (hQ : IsAcyclicBy height) (c a : Q → ℕ) (hc : ∀ i, a i ≠ 0 → c i = 0)
    (τ : AIdx a (injectiveDimension height hQ c) ≃ VIdx a (injectiveDimension height hQ c))
    (C : CoordRep k Q (injectiveDimension height hQ c)) :
    schofieldPolyLeft τ C ∈ Set.range (MvPolynomial.C : k → MvPolynomial (RepVar a) k) := by
  have hm := schofieldPolyLeft_mem_semiInvariants τ C
  have hw : semiInvariants k a (eulerWeightRight (injectiveDimension height hQ c)) =
      semiInvariants k a 0 :=
    semiInvariants_eq_of_weight_eq_on_support _ _ _ fun i hi ↦ by
      simp [eulerWeightRight_injectiveDimension, hc i hi]
  rw [hw] at hm
  exact (Set.ext_iff.mp (semiInvariants_zero_eq_range_C hQ) _).mp hm

/-- At least one of the constant determinants is nonzero. -/
theorem exists_nonzero_constant_schofield_injectiveDimension
    {k : Type} [Field k] [IsAlgClosed k]
    (hQ : IsAcyclicBy height) (c a : Q → ℕ) (hc : ∀ i, a i ≠ 0 → c i = 0)
    (τ : AIdx a (injectiveDimension height hQ c) ≃ VIdx a (injectiveDimension height hQ c)) :
    ∃ C : CoordRep k Q (injectiveDimension height hQ c),
      ∃ z : kˣ, schofieldPolyLeft τ C = MvPolynomial.C (z : k) := by
  have hExt := genericExt_injectiveDimension_eq_zero (k := k) hQ c a
  have hEuler := eulerForm_injectiveDimension_eq_zero hQ c a hc
  have he := genericHom_sub_genericExt a (injectiveDimension height hQ c) k
  have hHom : genericHom a (injectiveDimension height hQ c) k = 0 := by lia
  obtain ⟨A, C, hA, _⟩ :=
    exists_pair_finrank_homSpace_extSpace_eq a (injectiveDimension height hQ c) k
  have hdet := (schofieldDet_ne_zero_iff τ A C).mpr
    (Submodule.finrank_eq_zero.mp (hA.trans hHom))
  obtain ⟨z, hz⟩ := schofieldPolyLeft_injectiveDimension_mem_range_C hQ c a hc τ C
  have hz0 : z ≠ 0 := by
    intro hz0
    apply hdet
    rw [← eval_schofieldPolyLeft, ← hz, hz0, map_zero, map_zero]
  exact ⟨C, Units.mk0 z hz0, hz.symm⟩

section Determinants

variable {k : Type} [Field k] [Infinite k] {a b d : Q → ℕ}

/-- The ordered coordinate identification for a product of two vertex spaces. -/
def coordinatePairEquiv (m n : ℕ) :
    ((Fin m → k) × (Fin n → k)) ≃ₗ[k] (Fin (m + n) → k) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin n) k k).symm.trans
    (LinearEquiv.funCongrLeft k k finSumFinEquiv.symm)

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] [Infinite k] in
theorem coordinatePairEquiv_coordProd (B : CoordRep k Q b) (D : CoordRep k Q d)
    (i j : Q) (f : i ⟶ j) (x : (Fin (b i) → k) × (Fin (d i) → k)) :
    coordProd B D i j f (coordinatePairEquiv (b i) (d i) x) =
      coordinatePairEquiv (b j) (d j) (B i j f x.1, D i j f x.2) := by
  classical
  rcases x with ⟨x, y⟩
  apply (LinearEquiv.funCongrLeft k k (finSumFinEquiv :
    Fin (b j) ⊕ Fin (d j) ≃ Fin (b j + d j))).injective
  funext r
  rcases r with r | r
  · simpa [coordinatePairEquiv, coordProd, Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Matrix.reindex_apply, LinearEquiv.sumArrowLequivProdArrow] using
      congrFun (LinearMap.toMatrix'_mulVec (B i j f) x) r
  · simpa [coordinatePairEquiv, coordProd, Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Matrix.reindex_apply, LinearEquiv.sumArrowLequivProdArrow] using
      congrFun (LinearMap.toMatrix'_mulVec (D i j f) y) r

/-- A weight-zero subobject can be split when evaluating a semi-invariant.
This is the zero-exponent version of the elementary one-parameter calculation in King. -/
private theorem eval_splitConstant_of_weight_zero {U W : Q → Type}
    [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    [∀ i, FiniteDimensional k (U i)] [∀ i, FiniteDimensional k (W i)]
    {δ : Q → ℕ} {θ : Q → ℤ} {s : MvPolynomial (RepVar δ) k}
    (e : ∀ i, (U i × W i) ≃ₗ[k] (Fin (δ i) → k)) (C : CoordRep k Q δ)
    (htri : ∀ (i j : Q) (f : i ⟶ j) (x : U i),
      (Quiver.RepSpace.splitArrow e C i j f (x, 0)).2 = 0)
    (hs : s ∈ semiInvariants k δ θ)
    (hw : weight θ (fun i ↦ Module.finrank k (U i)) = 0) :
    MvPolynomial.eval (arrowCoords δ δ k C) s =
      MvPolynomial.eval (arrowCoords δ δ k (Quiver.RepSpace.splitConstant e C)) s := by
  obtain ⟨P, hP⟩ := Quiver.RepSpace.exists_polynomial_on_line
    (arrowCoords δ δ k (Quiver.RepSpace.splitConstant e C))
    (arrowCoords δ δ k (Quiver.RepSpace.splitLinear e C)) s
  have hp : P = Polynomial.C (MvPolynomial.eval (arrowCoords δ δ k C) s) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.toFinite ({0} : Set k)).infinite_compl.mono fun x hx ↦ ?_
    have hx0 : x ≠ 0 := by simpa using hx
    let c := Units.mk0 x hx0
    have he := Quiver.RepSpace.eval_eq_character_mul_eval_gauge hs C
      (Quiver.RepSpace.splitGauge e c)
    rw [Quiver.RepSpace.weightCharacter_splitGauge, hw, zpow_zero,
      Units.val_one, one_mul, Quiver.RepSpace.splitGauge_smul e C htri] at he
    have hcoords := ((arrowCoords δ δ k).map_add
      (Quiver.RepSpace.splitConstant e C) ((c : k) • Quiver.RepSpace.splitLinear e C)).trans
      (congrArg (fun z ↦ arrowCoords δ δ k (Quiver.RepSpace.splitConstant e C) + z)
        ((arrowCoords δ δ k).map_smul (c : k) (Quiver.RepSpace.splitLinear e C)))
    have hex := he.trans (congrArg (fun z : RepVar δ → k ↦ MvPolynomial.eval z s) hcoords)
    simpa [hP, c] using hex.symm
  have hzero := congrArg (Polynomial.eval (0 : k)) hp
  simpa [hP] using hzero.symm

/-- Splitting a target subrepresentation multiplies its source determinants, up to a
nonzero scalar independent of the source. This proves S5 by the elementary zero-weight
one-parameter calculation and the existing direct-sum determinant formula. -/
theorem schofieldPolyLeft_mul_of_subrep
    (C : CoordRep k Q (b + d)) (K : Subrep C)
    (hK : ∀ i, Module.finrank k (K.carrier i) = b i)
    (τ : AIdx a (b + d) ≃ VIdx a (b + d))
    (τB : AIdx a b ≃ VIdx a b) (τD : AIdx a d ≃ VIdx a d) :
    ∃ (B : CoordRep k Q b) (D : CoordRep k Q d) (z : kˣ),
      schofieldPolyLeft τ C = (z : k) • (schofieldPolyLeft τB B * schofieldPolyLeft τD D) := by
  classical
  choose L hL using fun i ↦ (K.carrier i).exists_isCompl
  let p (i : Q) := (K.carrier i).prodEquivOfIsCompl (L i) (hL i)
  let s (i : Q) : (Fin (b i) → k) ≃ₗ[k] K.carrier i :=
    LinearEquiv.ofFinrankEq _ _ (by simpa using (hK i).symm)
  have hd (i : Q) : Module.finrank k (L i) = d i := by
    have he := (p i).finrank_eq
    simp only [Module.finrank_prod, hK, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] at he
    change b i + Module.finrank k (L i) = b i + d i at he
    lia
  let t (i : Q) : (Fin (d i) → k) ≃ₗ[k] L i :=
    LinearEquiv.ofFinrankEq _ _ (by simpa using (hd i).symm)
  let e (i : Q) := ((s i).prodCongr (t i)).trans (p i)
  have htri : ∀ (i j : Q) (f : i ⟶ j) (x : Fin (b i) → k),
      (Quiver.RepSpace.splitArrow e C i j f (x, 0)).2 = 0 := by
    intro i j f x
    have hx : e i (x, 0) = (s i x : Fin ((b + d) i) → k) := by simp [e, p]
    have hm : C i j f (e i (x, 0)) ∈ K.carrier j := by
      rw [hx]
      exact K.map_le i j f ⟨s i x, (s i x).property, rfl⟩
    have hz := (Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero
      (K.carrier j) (L j) (hL j)).mpr hm
    simpa [Quiver.RepSpace.splitArrow, e, p, LinearMap.comp_apply, hz] using
      congrArg (t j).symm hz
  let B : CoordRep k Q b := fun i j f ↦
    ((LinearMap.fst k _ _).comp (Quiver.RepSpace.splitArrow e C i j f)).comp
      (LinearMap.inl k _ _)
  let D : CoordRep k Q d := fun i j f ↦
    ((LinearMap.snd k _ _).comp (Quiver.RepSpace.splitArrow e C i j f)).comp
      (LinearMap.inr k _ _)
  let g : GaugeGroup k Q (fun i ↦ Fin ((b + d) i) → k) :=
    fun i ↦ (coordinatePairEquiv (b i) (d i)).symm.trans (e i)
  have hsplit : Quiver.RepSpace.splitConstant e C = g • coordProd B D := by
    refine Quiver.RepSpace.ext fun i j f ↦ ?_
    refine LinearMap.ext fun x ↦ ?_
    apply (e j).symm.injective
    simp only [Quiver.RepSpace.splitConstant, gaugeSmul_apply, g,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
      LinearEquiv.symm_apply_apply]
    rw [coordinatePairEquiv_coordProd]
    simp [B, D, LinearMap.prodMap_apply]
  obtain ⟨ε, hε⟩ := schofieldDet_prod_right (k := k) τ τB τD
  let z : kˣ := Units.mk0 (χ_right a g) (by
    unfold χ_right
    exact Units.ne_zero _)
  let u : kˣ := z * (ε.map (Int.castRingHom k))
  refine ⟨B, D, u, ?_⟩
  refine MvPolynomial.funext fun x ↦ ?_
  let A : CoordRep k Q a := (arrowCoords a a k).symm x
  have hx : arrowCoords a a k A = x := LinearEquiv.apply_symm_apply _ x
  rw [← hx, MvPolynomial.smul_eval, map_mul, eval_schofieldPolyLeft,
    eval_schofieldPolyLeft, eval_schofieldPolyLeft]
  have hw : weight (coordLeftEulerWeight a) b = 0 := by
    rw [weight_coordLeftEulerWeight]
    have hc := card_VIdx_sub_card_AIdx (d := a) (e := b)
    have hcard := Fintype.card_congr τB
    lia
  have he := eval_splitConstant_of_weight_zero e C htri
    (schofieldPolyRight_mem_semiInvariants τ A)
    (by simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hw)
  rw [eval_schofieldPolyRight, eval_schofieldPolyRight, hsplit,
    schofieldDet_smul_right, hε] at he
  simpa [u, z, Units.smul_def, zsmul_eq_mul, smul_eq_mul, mul_assoc] using he

/-- The polynomial direct-sum identity with its uniform nonzero indexing scalar. -/
theorem schofieldPolyLeft_prod_right
    (τ : AIdx a (b + d) ≃ VIdx a (b + d))
    (τB : AIdx a b ≃ VIdx a b) (τD : AIdx a d ≃ VIdx a d) :
    ∃ z : kˣ, ∀ (B : CoordRep k Q b) (D : CoordRep k Q d),
      schofieldPolyLeft τ (coordProd B D) =
        (z : k) • (schofieldPolyLeft τB B * schofieldPolyLeft τD D) := by
  obtain ⟨ε, hε⟩ := schofieldDet_prod_right (k := k) τ τB τD
  refine ⟨ε.map (Int.castRingHom k), fun B D ↦ ?_⟩
  refine MvPolynomial.funext fun x ↦ ?_
  let A : CoordRep k Q a := (arrowCoords a a k).symm x
  have hx : arrowCoords a a k A = x := LinearEquiv.apply_symm_apply _ x
  rw [← hx, MvPolynomial.smul_eval, map_mul, eval_schofieldPolyLeft,
    eval_schofieldPolyLeft, eval_schofieldPolyLeft, hε]
  simp [Units.smul_def, zsmul_eq_mul]

/-- A canonical determinant span, including the empty span for a nonsquare Hom complex. -/
def sourceDeterminantSpan (a b : Q → ℕ) : Submodule k (MvPolynomial (RepVar a) k) :=
  Submodule.span k {p | ∃ (τ : AIdx a b ≃ VIdx a b) (B : CoordRep k Q b),
    schofieldPolyLeft τ B = p}

/-- For a square Hom complex the canonical span is the usual fixed-index span. -/
theorem sourceDeterminantSpan_eq (τ : AIdx a b ≃ VIdx a b) :
    sourceDeterminantSpan (k := k) a b =
      Submodule.span k (Set.range fun B : CoordRep k Q b ↦ schofieldPolyLeft τ B) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨σ, B, rfl⟩
    rw [← schofieldPolyLeft_span_eq σ τ]
    exact Submodule.subset_span (Set.mem_range_self B)
  · apply Submodule.span_le.mpr
    rintro _ ⟨B, rfl⟩
    exact Submodule.subset_span ⟨τ, B, rfl⟩

/-- Every square indexing witnesses Euler orthogonality. -/
theorem eulerForm_eq_zero_of_schofieldIndex (τ : AIdx a b ≃ VIdx a b) :
    eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (b i : ℤ)) = 0 := by
  have hc := card_VIdx_sub_card_AIdx (d := a) (e := b)
  have he := Fintype.card_congr τ
  lia

/-- A square indexing chosen from Euler orthogonality. -/
def schofieldIndexOfEulerZero (a b : Q → ℕ)
    (hE : eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (b i : ℤ)) = 0) :
    AIdx a b ≃ VIdx a b := by
  classical
  apply Fintype.equivOfCardEq
  have hc := card_VIdx_sub_card_AIdx (d := a) (e := b)
  lia

theorem eulerForm_add_right_nat (a b d : Q → ℕ) :
    eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ ((b + d) i : ℤ)) =
      eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (b i : ℤ)) +
        eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (d i : ℤ)) := by
  simp only [eulerForm, Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  ring

end Determinants

/-- S6: adding an injective dimension supported off the source leaves its span unchanged.
The canonical empty-span convention also covers nonorthogonal dimensions. -/
theorem sourceDeterminantSpan_add_injectiveDimension
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    (hQ : IsAcyclicBy height) (c a b : Q → ℕ) (hc : ∀ i, a i ≠ 0 → c i = 0) :
    sourceDeterminantSpan (k := k) a (b + injectiveDimension height hQ c) =
      sourceDeterminantSpan (k := k) a b := by
  classical
  let q := injectiveDimension height hQ c
  have hEq : eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (q i : ℤ)) = 0 :=
    eulerForm_injectiveDimension_eq_zero hQ c a hc
  let τq := schofieldIndexOfEulerZero a q hEq
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨τ, C, rfl⟩
    have hEb := eulerForm_eq_zero_of_schofieldIndex τ
    rw [eulerForm_add_right_nat, hEq, add_zero] at hEb
    let τb := schofieldIndexOfEulerZero a b hEb
    have hExt : genericExt b q k = 0 := genericExt_injectiveDimension_eq_zero hQ c b
    obtain ⟨K, hK⟩ := forall_hasSubrepOfDim_iff_genericExt_eq_zero.mpr hExt C
    obtain ⟨B, D, z, hz⟩ := schofieldPolyLeft_mul_of_subrep C K hK τ τb τq
    obtain ⟨r, hr⟩ := schofieldPolyLeft_injectiveDimension_mem_range_C hQ c a hc τq D
    rw [hz, ← hr, mul_comm (schofieldPolyLeft τb B), ← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨τb, B, rfl⟩))
  · apply Submodule.span_le.mpr
    rintro _ ⟨τb, B, rfl⟩
    have hEb := eulerForm_eq_zero_of_schofieldIndex τb
    have hEsum : eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ ((b + q) i : ℤ)) = 0 := by
      rw [eulerForm_add_right_nat, hEb, hEq, add_zero]
    let τ := schofieldIndexOfEulerZero a (b + q) hEsum
    obtain ⟨D, z, hz⟩ := exists_nonzero_constant_schofield_injectiveDimension (k := k) hQ c a hc τq
    obtain ⟨u, hu⟩ := schofieldPolyLeft_prod_right (k := k) τ τb τq
    have hprod := hu B D
    rw [hz, mul_comm (schofieldPolyLeft τb B), ← MvPolynomial.smul_eq_C_mul, smul_smul] at hprod
    have hp : schofieldPolyLeft τ (coordProd B D) ∈
        sourceDeterminantSpan (k := k) a (b + q) :=
      Submodule.subset_span ⟨τ, coordProd B D, rfl⟩
    rw [hprod] at hp
    have hh := Submodule.smul_mem (sourceDeterminantSpan (k := k) a (b + q))
      ((u * z)⁻¹ : kˣ).val hp
    change schofieldPolyLeft τb B ∈ sourceDeterminantSpan (k := k) a (b + q)
    simpa only [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] using hh

/-- S7: supported weight equality gives equality of the prescribed target spans. -/
theorem sourceDeterminantSpan_eq_of_weight_eq_on_support
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    (hQ : IsAcyclicBy height) (a b γ : Q → ℕ)
    (hwt : ∀ i, a i ≠ 0 → eulerWeightRight b i = eulerWeightRight γ i) :
    sourceDeterminantSpan (k := k) a b = sourceDeterminantSpan (k := k) a γ := by
  classical
  let w : Q → ℤ := eulerWeightRight b - eulerWeightRight γ
  let cp : Q → ℕ := fun i ↦ (w i).toNat
  let cm : Q → ℕ := fun i ↦ (-w i).toNat
  have hcp : ∀ i, a i ≠ 0 → cp i = 0 := fun i hi ↦ by simp [cp, w, hwt i hi]
  have hcm : ∀ i, a i ≠ 0 → cm i = 0 := fun i hi ↦ by simp [cm, w, hwt i hi]
  have hdim : b + injectiveDimension height hQ cp = γ + injectiveDimension height hQ cm := by
    apply eulerWeightRight_injective_of_acyclic hQ
    rw [eulerWeightRight_add, eulerWeightRight_add,
      eulerWeightRight_injectiveDimension, eulerWeightRight_injectiveDimension]
    funext i
    change eulerWeightRight b i + -(cp i : ℤ) = eulerWeightRight γ i + -(cm i : ℤ)
    have hw : w i = eulerWeightRight b i - eulerWeightRight γ i := rfl
    dsimp [cp, cm]
    lia
  rw [← sourceDeterminantSpan_add_injectiveDimension hQ cp a b hcp, hdim,
    sourceDeterminantSpan_add_injectiveDimension hQ cm a γ hcm]

/-- The supported determinant-span comparison is proved on every finite acyclic quiver. -/
theorem supportedDeterminantSpanComparison_of_acyclic
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    (hQ : IsAcyclicBy height) : SupportedDeterminantSpanComparison k Q := by
  intro a b γ τ σ hw
  rw [← sourceDeterminantSpan_eq σ, ← sourceDeterminantSpan_eq τ,
    sourceDeterminantSpan_eq_of_weight_eq_on_support hQ a b γ hw]

/-- Prescribed-target spanning now needs only the original existential spanning input. -/
theorem sourceDeterminantalSpanningInput_of_acyclic
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    (hQ : IsAcyclicBy height) (hD : ∀ a : Q → ℕ, DeterminantalSpanning k a) :
    SourceDeterminantalSpanningInput k Q := by
  exact sourceDeterminantalSpanningInput_of_comparison hD
    (supportedDeterminantSpanComparison_of_acyclic hQ)

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Reverse an acyclic height on the opposite quiver. -/
theorem isAcyclicBy_opposite (hQ : IsAcyclicBy height) :
    IsAcyclicBy (fun i : Qᵒᵖ ↦ (Finset.univ.sup height) - height i.unop) := by
  intro i j hf
  obtain ⟨f⟩ := hf
  have hij := hQ j.unop i.unop ⟨f.unop⟩
  have hi : height i.unop ≤ Finset.univ.sup height := Finset.le_sup (Finset.mem_univ _)
  lia

/-- Target spanning from existential spanning on the opposite acyclic quiver. -/
theorem targetDeterminantalSpanningInput_of_acyclic
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    (hQ : IsAcyclicBy height)
    (hDop : ∀ a : Qᵒᵖ → ℕ, DeterminantalSpanning k a) :
    TargetDeterminantalSpanningInput k Q := by
  exact targetDeterminantalSpanningInput_of_source_opposite
    (sourceDeterminantalSpanningInput_of_acyclic (isAcyclicBy_opposite hQ) hDop)

/-- Complete reciprocity from existential spanning on the two acyclic orientations. -/
theorem circleReciprocityInput_of_determinantalSpanning_acyclic
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    (hQ : IsAcyclicBy height)
    (hD : ∀ a : Q → ℕ, DeterminantalSpanning k a)
    (hDop : ∀ b : Qᵒᵖ → ℕ, DeterminantalSpanning k b) : CircleReciprocityInput k Q := by
  exact circleReciprocityInput_of_spanning
    (sourceDeterminantalSpanningInput_of_acyclic hQ hD)
    (targetDeterminantalSpanningInput_of_acyclic hQ hDop)

/-- Reciprocal Fulton with its two supported span comparisons discharged. -/
theorem reciprocalFultonAt_of_determinantalSpanning_acyclic
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    (hQ : IsAcyclicBy height)
    (hD : ∀ a : Q → ℕ, DeterminantalSpanning k a)
    (hDop : ∀ b : Qᵒᵖ → ℕ, DeterminantalSpanning k b) (a b : Q → ℕ) :
    ReciprocalFultonAt (k := k) a b := by
  exact reciprocalFultonAt_of_spanning_comparison hQ hD hDop
    (supportedDeterminantSpanComparison_of_acyclic hQ)
    (supportedDeterminantSpanComparison_of_acyclic (isAcyclicBy_opposite hQ)) a b

/-- Divisibility of an acyclic Euler weight forces divisibility of the dimension vector.
A maximal-height vertex where divisibility fails gives a contradiction. -/
theorem dvd_dimension_of_dvd_eulerWeightRight (hQ : IsAcyclicBy height)
    (M : ℕ) (d : Q → ℕ) (hw : ∀ i, (M : ℤ) ∣ eulerWeightRight d i) :
    ∀ i, M ∣ d i := by
  classical
  by_contra! h
  let S := Finset.univ.filter fun i ↦ ¬ M ∣ d i
  have hS : S.Nonempty := by obtain ⟨i, hi⟩ := h; exact ⟨i, by simp [S, hi]⟩
  obtain ⟨i, hi, hmax⟩ := S.exists_max_image height hS
  have hsum : (M : ℤ) ∣ ∑ j, (Fintype.card (i ⟶ j) : ℤ) * d j := by
    refine Finset.dvd_sum fun j _ ↦ ?_
    by_cases hf : Nonempty (i ⟶ j)
    · have hj : M ∣ d j := by
        by_contra hj
        have hji := hmax j (by simp [S, hj])
        have hij := hQ i j hf
        lia
      exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hj) _
    · have : IsEmpty (i ⟶ j) := not_nonempty_iff.mp hf
      simp
  have hdi : (M : ℤ) ∣ (d i : ℤ) := by
    convert hsum.sub (hw i) using 1
    rw [eulerWeightRight_apply]
    ring
  exact (Finset.mem_filter.mp hi).2 (Int.natCast_dvd_natCast.mp hdi)

/-- Residue correction off the source support makes an effective target divisible.
The correction is explicitly an injective dimension. -/
theorem exists_divisible_injective_stabilization (hQ : IsAcyclicBy height)
    (a γ : Q → ℕ) (χ : Q → ℤ) {M : ℕ} (hM : 0 < M)
    (hwt : ∀ i, a i ≠ 0 → eulerWeightRight γ i = (M : ℤ) * χ i) :
    ∃ c β : Q → ℕ, (∀ i, a i ≠ 0 → c i = 0) ∧
      γ + injectiveDimension height hQ c = M • β ∧
      (∀ i, a i ≠ 0 → eulerWeightRight β i = χ i) := by
  classical
  let c : Q → ℕ := fun i ↦ (eulerWeightRight γ i % (M : ℤ)).toNat
  have hM0 : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hc_cast (i : Q) : (c i : ℤ) = eulerWeightRight γ i % (M : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hM0)
  have hc : ∀ i, a i ≠ 0 → c i = 0 := fun i hi ↦ by simp [c, hwt i hi]
  let q := injectiveDimension height hQ c
  have hw (i : Q) : (M : ℤ) ∣ eulerWeightRight (γ + q) i := by
    rw [eulerWeightRight_add, eulerWeightRight_injectiveDimension]
    change (M : ℤ) ∣ eulerWeightRight γ i - (c i : ℤ)
    rw [hc_cast]
    exact Int.dvd_self_sub_emod
  have hdiv := dvd_dimension_of_dvd_eulerWeightRight hQ M (γ + q) hw
  let β : Q → ℕ := fun i ↦ (γ + q) i / M
  have hd : γ + q = M • β := by
    funext i
    exact (Nat.mul_div_cancel' (hdiv i)).symm
  refine ⟨c, β, hc, hd, ?_⟩
  intro i hi
  apply mul_left_cancel₀ hM0
  calc
    (M : ℤ) * eulerWeightRight β i = eulerWeightRight (M • β) i := by
      rw [eulerWeightRight_nsmul]
      simp only [Pi.smul_apply, nsmul_eq_mul]
    _ = eulerWeightRight (γ + q) i := by rw [hd]
    _ = (M : ℤ) * χ i := by
      simp [eulerWeightRight_add, q, eulerWeightRight_injectiveDimension, hc i hi, hwt i hi]

/-- Saturation for arbitrary integral characters on an acyclic quiver.
Only the original existential determinantal-spanning input remains. Source-supported
weight equality identifies the corrected character spaces directly in A4. -/
theorem semiInvariants_nsmul_ne_bot_iff_general_weight
    {k : Type} [Field k] [IsAlgClosed k]
    (hQ : IsAcyclicBy height) {a : Q → ℕ} (hDS : DeterminantalSpanning k a)
    {χ : Q → ℤ} {M : ℕ} (hM : 0 < M) :
    semiInvariants k a (M • χ) ≠ ⊥ ↔ semiInvariants k a χ ≠ ⊥ := by
  constructor
  · intro hs
    obtain ⟨γ, _, hw, hE, _, _⟩ := hDS.exists_data hs
    obtain ⟨c, β, hc, hd, hβ⟩ := exists_divisible_injective_stabilization hQ a γ χ hM
      (fun i hi ↦ by simpa only [Pi.smul_apply, nsmul_eq_mul] using (hw i hi).symm)
    have hscale : eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ ((M • β) i : ℤ)) =
        (M : ℤ) * eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (β i : ℤ)) := by
      simp [eulerForm, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum,
        mul_left_comm]
    rw [← hd, eulerForm_add_right_nat, hE,
      eulerForm_injectiveDimension_eq_zero hQ c a hc, zero_add] at hscale
    have hEb : eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (β i : ℤ)) = 0 :=
      (mul_eq_zero.mp hscale.symm).resolve_left (by exact_mod_cast hM.ne')
    let τ := schofieldIndexOfEulerZero a β hEb
    have hspace : semiInvariants k a (M • χ) =
        semiInvariants k a (M • eulerWeightRight β) :=
      semiInvariants_eq_of_weight_eq_on_support _ _ _ fun i hi ↦ by simp [hβ i hi]
    rw [hspace] at hs
    have hsβ := (semiInvariants_nsmul_ne_bot_iff hDS τ hM).mp hs
    rwa [semiInvariants_eq_of_weight_eq_on_support a (eulerWeightRight β) χ hβ] at hsβ
  · intro hs
    exact semiInvariants_nsmul_ne_bot_of_ne_bot hs M

end Quiver.RepSpace.Reduction
