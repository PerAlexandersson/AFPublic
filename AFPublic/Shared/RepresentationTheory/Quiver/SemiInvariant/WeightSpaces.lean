/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Pi

public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ExtVanishing
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GeneralSub
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Weight spaces of quiver semi-invariants -/

public section

noncomputable section

namespace Quiver.RepSpace

universe u v w

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
variable {α β : Q → ℕ} {ε η θ : Q → ℤ}

/-- Division by a nonzero semi-invariant subtracts its weight. -/
theorem semiInvariants_of_mul_mem {f s : MvPolynomial (RepVar α) k}
    (hf : f ∈ semiInvariants k α ε) (hf0 : f ≠ 0)
    (h : f * s ∈ semiInvariants k α (ε + η)) : s ∈ semiInvariants k α η := by
  intro g
  have hc : weightCharacter (ε + η) g = weightCharacter ε g * weightCharacter η g := by
    simp [weightCharacter, zpow_add, Finset.prod_mul_distrib]
  have he := h g
  rw [map_mul, hf g, hc, Units.val_mul] at he
  have hn : (weightCharacter ε g : k) • f ≠ 0 :=
    smul_ne_zero (Units.ne_zero _) hf0
  apply mul_left_cancel₀ hn
  simpa only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm] using he

/-- The constant polynomial one has weight zero. -/
theorem one_mem_semiInvariants :
    (1 : MvPolynomial (RepVar α) k) ∈ semiInvariants k α 0 := by
  intro g
  simp [weightCharacter]

/-- Powers multiply weights. -/
theorem pow_mem_semiInvariants {f : MvPolynomial (RepVar α) k}
    (hf : f ∈ semiInvariants k α ε) (N : ℕ) :
    f ^ N ∈ semiInvariants k α (N • ε) := by
  induction N with
  | zero => simpa using (one_mem_semiInvariants (k := k) (α := α))
  | succ N ih =>
    simpa only [pow_succ, add_nsmul, one_nsmul] using mul_mem_semiInvariants ih hf

/-- A height function witnesses that the quiver has no oriented cycles. -/
@[expose]
def IsAcyclicBy (h : Q → ℕ) : Prop := ∀ i j : Q, Nonempty (i ⟶ j) → h i < h j

private theorem totalDegree_det_le_card {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial σ k)) (hM : ∀ i j, (M i j).totalDegree ≤ 1) :
    M.det.totalDegree ≤ Fintype.card ι := by
  rw [Matrix.det_apply']
  apply MvPolynomial.totalDegree_finsetSum_le
  intro p _
  have hsign : (↑↑(Equiv.Perm.sign p) : MvPolynomial σ k) =
      MvPolynomial.C (↑↑(Equiv.Perm.sign p) : k) := by
    simp only [map_intCast]
  rw [hsign]
  apply (MvPolynomial.totalDegree_mul _ _).trans
  simp only [MvPolynomial.totalDegree_C, zero_add]
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hM (p i) i)

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Each specialized Schofield matrix entry is affine-linear in the source coordinates. -/
private theorem totalDegree_specialized_diffMatrixPoly_le
    (B : CoordRep k Q β) (a : AIdx α β) (c : VIdx α β) :
    (MvPolynomial.eval₂Hom (Int.castRingHom _)
      (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C (arrowCoords β β k B j)))
      (diffMatrixPoly α β a c)).totalDegree ≤ 1 := by
  classical
  simp only [diffMatrixPoly, LinearMap.toMatrix'_apply, matrixDifferential,
    LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_sum, map_mul, MvPolynomial.eval₂Hom_X']
  apply (MvPolynomial.totalDegree_sub _ _).trans
  apply max_le <;> apply MvPolynomial.totalDegree_finsetSum_le
  all_goals
    intro t _
    simp only [Pi.single_apply]
    split_ifs <;> simp

/-- The determinant's total degree is at most the dimension of its vertex term. -/
theorem totalDegree_schofieldPolyLeft_le (τ : AIdx α β ≃ VIdx α β)
    (B : CoordRep k Q β) :
    (schofieldPolyLeft τ B).totalDegree ≤ Fintype.card (VIdx α β) := by
  classical
  unfold schofieldPolyLeft schofieldDetPoly
  rw [RingHom.map_det]
  rw [← Fintype.card_congr τ]
  apply totalDegree_det_le_card
  intro a c
  exact totalDegree_specialized_diffMatrixPoly_le B a (τ c)

/-- A uniform degree bound on a determinantal weight space. -/
theorem semiInvariants_le_restrictTotalDegree_of_span
    (τ : AIdx α β ≃ VIdx α β)
    (hs : semiInvariants k α θ =
      Submodule.span k (Set.range fun B : CoordRep k Q β ↦ schofieldPolyLeft τ B)) :
    semiInvariants k α θ ≤
      MvPolynomial.restrictTotalDegree (RepVar α) k (Fintype.card (VIdx α β)) := by
  rw [hs]
  apply Submodule.span_le.mpr
  rintro _ ⟨B, rfl⟩
  exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
    (totalDegree_schofieldPolyLeft_le τ B)

/-- Determinantal spanning makes every weight space finite-dimensional. -/
theorem DeterminantalSpanning.finiteDimensional (h : DeterminantalSpanning k α)
    (θ : Q → ℤ) : FiniteDimensional k (semiInvariants k α θ) := by
  by_cases hθ : semiInvariants k α θ = ⊥
  · rw [hθ]
    infer_instance
  obtain ⟨β, τ, _, hs⟩ := h θ hθ
  exact Module.Finite.of_injective
    (Submodule.inclusion (semiInvariants_le_restrictTotalDegree_of_span τ hs))
    (Submodule.inclusion_injective _)

/-- Nonzero span of determinants contains a nonzero determinant. -/
theorem exists_schofieldPolyLeft_ne_zero_of_span
    (τ : AIdx α β ≃ VIdx α β)
    (hs : semiInvariants k α θ =
      Submodule.span k (Set.range fun B : CoordRep k Q β ↦ schofieldPolyLeft τ B))
    (hθ : semiInvariants k α θ ≠ ⊥) :
    ∃ B : CoordRep k Q β, schofieldPolyLeft τ B ≠ 0 := by
  by_contra! hB
  apply hθ
  rw [hs, Submodule.span_eq_bot]
  rintro _ ⟨B, rfl⟩
  exact hB B

/-- The data supplied by determinantal spanning include Euler orthogonality and
vanishing generic Hom, rather than only the spanning equality. -/
theorem DeterminantalSpanning.exists_data [Infinite k] (h : DeterminantalSpanning k α)
    (hθ : semiInvariants k α θ ≠ ⊥) :
    ∃ (β : Q → ℕ) (τ : AIdx α β ≃ VIdx α β),
      (∀ i, α i ≠ 0 → θ i = eulerWeightRight β i) ∧
      eulerForm Q (fun i ↦ (α i : ℤ)) (fun i ↦ (β i : ℤ)) = 0 ∧
      genericHom α β k = 0 ∧
      semiInvariants k α θ =
        Submodule.span k (Set.range fun B : CoordRep k Q β ↦ schofieldPolyLeft τ B) := by
  obtain ⟨β, τ, hθβ, hs⟩ := h θ hθ
  obtain ⟨B, hB⟩ := exists_schofieldPolyLeft_ne_zero_of_span τ hs hθ
  obtain ⟨x, hx⟩ := (show MvPolynomial.Generically k
    (fun x ↦ MvPolynomial.eval x (schofieldPolyLeft τ B) ≠ 0) from
      ⟨_, hB, fun _ hx ↦ hx⟩).exists_point
  let A : CoordRep k Q α := (arrowCoords α α k).symm x
  have hd : schofieldDet τ A B ≠ 0 := by
    rw [← eval_schofieldPolyLeft]
    simpa only [A, LinearEquiv.apply_symm_apply] using hx
  have hH := (schofieldDet_ne_zero_iff τ A B).mp hd
  have he := card_VIdx_sub_card_AIdx α β
  rw [Fintype.card_congr τ] at he
  refine ⟨β, τ, hθβ, by lia, ?_, hs⟩
  exact Nat.eq_zero_of_le_zero ((genericHom_le A B).trans_eq
    (Submodule.finrank_eq_zero.mpr hH))

/-- The source-side circle pairing (DW Definition 2.5).
Under determinantal spanning the weight space is finite-dimensional. -/
@[expose]
def circ (k : Type u) [Field k] (α β : Q → ℕ) : ℕ :=
  Module.finrank k (semiInvariants k α (eulerWeightRight β))

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Generic vanishing Hom is unchanged by extending the field when the Euler pairing is zero.
This follows directly by mapping the universal determinant. -/
theorem genericHom_eq_zero_iff_of_field_extension [Infinite k]
    [∀ i j : Q, Finite (i ⟶ j)]
    (K : Type*) [Field K] [Infinite K] [Algebra k K]
    (τ : AIdx α β ≃ VIdx α β) :
    genericHom α β k = 0 ↔ genericHom α β K = 0 := by
  let (i j : Q) : Fintype (i ⟶ j) := Fintype.ofFinite _
  rw [genericHom_eq_zero_iff_schofieldDetPoly_ne_zero τ,
    genericHom_eq_zero_iff_schofieldDetPoly_ne_zero τ]
  have he : MvPolynomial.map (Int.castRingHom K) (schofieldDetPoly α β τ) =
      MvPolynomial.map (algebraMap k K)
        (MvPolynomial.map (Int.castRingHom k) (schofieldDetPoly α β τ)) := by
    have hc : (algebraMap k K).comp (Int.castRingHom k) = Int.castRingHom K := by
      ext n
      simp
    rw [MvPolynomial.map_map, hc]
  rw [he]
  exact ⟨fun hp hz ↦ hp (MvPolynomial.map_injective _ (algebraMap k K).injective
    (by simpa using hz)), fun hp hz ↦ hp (by simp [hz])⟩

/-- Perpendicular dimension vectors give a nonzero semi-invariant of the Euler weight. -/
theorem semiInvariants_ne_bot_of_genericHom_eq_zero [Infinite k]
    (τ : AIdx α β ≃ VIdx α β) (hH : genericHom α β k = 0) :
    semiInvariants k α (eulerWeightRight β) ≠ ⊥ := by
  obtain ⟨A, B, hA, _⟩ := exists_pair_finrank_homSpace_extSpace_eq α β k
  have hd := (schofieldDet_ne_zero_iff τ A B).mpr
    (Submodule.finrank_eq_zero.mp (hA.trans hH))
  intro hs
  have hm := schofieldPolyLeft_mem_semiInvariants τ B
  rw [hs, Submodule.mem_bot] at hm
  apply hd
  rw [← eval_schofieldPolyLeft τ A B, hm, map_zero]

/-- Euler weights equal on the support have the same generic Ext inequalities over an algebraically
closed field; hence any effective Euler weight with zero pairing is perpendicular. -/
private theorem genericHom_eq_zero_of_eulerWeightRight_eq_on_support [IsAlgClosed k]
    {γ : Q → ℕ} (hβ : eulerForm Q (fun i ↦ (α i : ℤ)) (fun i ↦ (β i : ℤ)) = 0)
    (hγ : eulerForm Q (fun i ↦ (α i : ℤ)) (fun i ↦ (γ i : ℤ)) = 0)
    (hθ : ∀ i, α i ≠ 0 → eulerWeightRight β i = eulerWeightRight γ i)
    (hH : genericHom α γ k = 0) :
    genericHom α β k = 0 := by
  have heγ := genericHom_sub_genericExt α γ k
  have hEγ : genericExt α γ k = 0 := by lia
  have hEβ : genericExt α β k = 0 := by
    apply genericExt_eq_zero_of_generalSub_weight_nonpos
    intro δ hδ
    rw [← weight_eulerWeightRight,
      weight_eq_of_weight_eq_on_support α δ _ _ hθ hδ.le, weight_eulerWeightRight]
    exact (genericExt_eq_zero_iff_generalSub_weight_nonpos.mp hEγ) δ hδ
  have heβ := genericHom_sub_genericExt α β k
  lia

/-- Determinantal spanning detects perpendicularity for a prescribed Euler weight.
No sincerity assumption is needed: supported equality of weights suffices, even if the
spanning hypothesis initially supplies a different target dimension vector. -/
theorem genericHom_eq_zero_of_semiInvariants_ne_bot [Infinite k]
    (h : DeterminantalSpanning k α) (τ : AIdx α β ≃ VIdx α β)
    (hθ : semiInvariants k α (eulerWeightRight β) ≠ ⊥) :
    genericHom α β k = 0 := by
  obtain ⟨γ, τγ, hθγ, hγ, hHγ, _⟩ := h.exists_data hθ
  have he := card_VIdx_sub_card_AIdx α β
  rw [Fintype.card_congr τ] at he
  have hβ : eulerForm Q (fun i ↦ (α i : ℤ)) (fun i ↦ (β i : ℤ)) = 0 := by lia
  apply (genericHom_eq_zero_iff_of_field_extension (k := k) (AlgebraicClosure k) τ).mpr
  apply genericHom_eq_zero_of_eulerWeightRight_eq_on_support hβ hγ hθγ
  exact (genericHom_eq_zero_iff_of_field_extension (k := k) (AlgebraicClosure k) τγ).mp hHγ

/-- Positivity of the circle pairing is equivalent to generic Hom vanishing.
The row-to-column equivalence records the zero Euler pairing. -/
theorem circ_pos_iff [Infinite k] (h : DeterminantalSpanning k α)
    (τ : AIdx α β ≃ VIdx α β) :
    0 < circ k α β ↔ genericHom α β k = 0 := by
  have := h.finiteDimensional (eulerWeightRight β)
  rw [circ, Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot]
  exact ⟨genericHom_eq_zero_of_semiInvariants_ne_bot h τ,
    semiInvariants_ne_bot_of_genericHom_eq_zero τ⟩

/-- DW Theorem 2.9 for effective Euler weights, under determinantal spanning. -/
theorem semiInvariants_ne_bot_iff_forall_generalSub [IsAlgClosed k]
    (h : DeterminantalSpanning k α) (τ : AIdx α β ≃ VIdx α β) :
    semiInvariants k α (eulerWeightRight β) ≠ ⊥ ↔
      ∀ δ, GeneralSub k δ α →
        -eulerForm Q (fun i ↦ (δ i : ℤ)) (fun i ↦ (β i : ℤ)) ≤ 0 := by
  have he := card_VIdx_sub_card_AIdx α β
  rw [Fintype.card_congr τ] at he
  have hEuler := genericHom_sub_genericExt α β k
  constructor
  · intro hθ
    have hH := genericHom_eq_zero_of_semiInvariants_ne_bot h τ hθ
    have hE : genericExt α β k = 0 := by lia
    exact genericExt_eq_zero_iff_generalSub_weight_nonpos.mp hE
  · intro hθ
    have hE := genericExt_eq_zero_of_generalSub_weight_nonpos hθ
    apply semiInvariants_ne_bot_of_genericHom_eq_zero τ
    lia

private def heightGauge (h : Q → ℕ) (u : kˣ) :
    GaugeGroup k Q (fun i ↦ Fin (α i) → k) :=
  fun i ↦ LinearEquiv.smulOfUnit (u ^ h i)

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
private theorem heightGauge_smul (h : Q → ℕ) (hQ : IsAcyclicBy h)
    (u : kˣ) (A : CoordRep k Q α) (i j : Q) (a : i ⟶ j) :
    (heightGauge (α := α) h u • A) i j a =
      ((u ^ (h j - h i) : kˣ) : k) • A i j a := by
  apply LinearMap.ext
  intro x
  funext r
  change ((u ^ h j : kˣ) : k) *
    A i j a (((((u ^ h i)⁻¹ : kˣ) : k)) • x) r = _
  rw [map_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
  have he : u ^ h j * (u ^ h i)⁻¹ = u ^ (h j - h i) := by
    rw [pow_sub u (hQ i j ⟨a⟩).le]
  rw [← Units.val_mul, he]
  rfl

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- The arrow-entry coordinates of the height gauge action. -/
private theorem inverseGaugeCoords_heightGauge (h : Q → ℕ) (hQ : IsAcyclicBy h)
    (u : kˣ) (x : RepVar α → k) (a : RepVar α) :
    inverseGaugeCoords α (heightGauge h u)⁻¹ x a =
      (u : k) ^ (h a.1.2.1 - h a.1.1) * x a := by
  let A : CoordRep k Q α := (arrowCoords α α k).symm x
  have hx : arrowCoords α α k A = x := (arrowCoords α α k).apply_symm_apply x
  rw [← hx, inverseGaugeCoords_apply, inv_inv]
  change LinearMap.toMatrix' ((heightGauge (α := α) h u • A) a.1.1 a.1.2.1 a.1.2.2)
    a.2.1 a.2.2 = _
  rw [heightGauge_smul h hQ]
  simp only [map_smul, Matrix.smul_apply, smul_eq_mul, Units.val_pow_eq_pow_val]
  rfl

/-- An invariant on an acyclic quiver is constant: the height gauge contracts every
arrow to zero, and invariance extends to the contracting parameter's zero value. -/
theorem semiInvariants_zero_eq_range_C [Infinite k] {h : Q → ℕ}
    (hQ : IsAcyclicBy h) :
    (semiInvariants k α 0 : Set (MvPolynomial (RepVar α) k)) = Set.range MvPolynomial.C := by
  classical
  ext f
  constructor
  · intro hf
    refine ⟨MvPolynomial.eval (fun _ ↦ 0) f, ?_⟩
    apply MvPolynomial.funext
    intro x
    let p : Polynomial k := MvPolynomial.aeval
      (fun a : RepVar α ↦ Polynomial.C (x a) *
        Polynomial.X ^ (h a.1.2.1 - h a.1.1)) f
    have hp (t : k) : p.eval t = MvPolynomial.eval
        (fun a : RepVar α ↦ x a * t ^ (h a.1.2.1 - h a.1.1)) f := by
      change (Polynomial.aeval t) (MvPolynomial.aeval _ f) = _
      rw [MvPolynomial.comp_aeval_apply]
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_self, RingHom.id_apply]
      rfl
    have hpconst : p = Polynomial.C (MvPolynomial.eval x f) := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Set.infinite_univ.sdiff (Set.finite_singleton 0)).mono
      intro t ht
      have ht0 : t ≠ 0 := by simpa using ht
      change p.eval t = (Polynomial.C (MvPolynomial.eval x f)).eval t
      rw [Polynomial.eval_C, hp]
      let u : kˣ := Units.mk0 t ht0
      have he := congrArg (MvPolynomial.eval x) (hf (heightGauge (α := α) h u)⁻¹)
      rw [eval_polynomialGaugePullback] at he
      have hg := funext (inverseGaugeCoords_heightGauge h hQ u x)
      rw [hg] at he
      simpa only [u, Units.val_mk0, weightCharacter,
        Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one, one_smul,
        mul_comm] using he
    have hz : p.eval 0 = MvPolynomial.eval (fun _ ↦ 0) f := by
      rw [hp]
      apply congrArg (fun y ↦ MvPolynomial.eval y f)
      funext a
      have hpos : 0 < h a.1.2.1 - h a.1.1 :=
        Nat.sub_pos_of_lt (hQ a.1.1 a.1.2.1 ⟨a.1.2.2⟩)
      simp [zero_pow hpos.ne']
    simpa only [hpconst, Polynomial.eval_C, MvPolynomial.eval_C] using hz.symm
  · rintro ⟨c, rfl⟩ g
    simp [polynomialGaugePullback, weightCharacter]

@[expose]
def coordinateScale {n : ℕ} (j : Fin n) (u : kˣ) :
    (Fin n → k) ≃ₗ[k] (Fin n → k) :=
  LinearEquiv.piCongrRight fun r ↦ LinearEquiv.smulOfUnit (if r = j then u else 1)

theorem det_coordinateScale {n : ℕ} (j : Fin n) (u : kˣ) :
    LinearEquiv.det (coordinateScale j u) = u := by
  classical
  apply Units.ext
  rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix']
  have he : LinearMap.toMatrix' (coordinateScale j u).toLinearMap =
      Matrix.diagonal (fun r ↦ if r = j then (u : k) else 1) := by
    ext r s
    simp [LinearMap.toMatrix'_apply, coordinateScale, LinearEquiv.piCongrRight_apply,
      LinearEquiv.smulOfUnit, Matrix.diagonal_apply, Pi.single_apply]
    split_ifs <;> simp_all [Units.smul_def]
  rw [he, Matrix.det_diagonal]
  simp

private theorem eq_zero_of_forall_units_zpow_eq_one [Infinite k] (e : ℤ)
    (he : ∀ u : kˣ, u ^ e = 1) : e = 0 := by
  have hp : (Polynomial.X : Polynomial k) ^ e.natAbs = 1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_univ.sdiff (Set.finite_singleton 0)).mono
    intro t ht
    have ht0 : t ≠ 0 := by simpa using ht
    have hu := (pow_natAbs_eq_one).mpr (he (Units.mk0 t ht0))
    have hv := congrArg (fun u : kˣ ↦ (u : k)) hu
    simpa using hv
  have hd := congrArg Polynomial.natDegree hp
  simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hd
  exact Int.natAbs_eq_zero.mp hd

/-- A nonzero constant cannot have a nontrivial weight on a sincere dimension vector. -/
theorem eq_zero_of_C_mem_semiInvariants [Infinite k] {c : k} (hc : c ≠ 0)
    (h : MvPolynomial.C c ∈ semiInvariants k α η) (hα : ∀ i, 0 < α i) : η = 0 := by
  classical
  have hχ (g : GaugeGroup k Q (fun i ↦ Fin (α i) → k)) : weightCharacter η g = 1 := by
    apply Units.ext
    have he := congrArg (MvPolynomial.eval (fun _ ↦ (0 : k))) (h g)
    have hs : c = (weightCharacter η g : k) * c := by
      simpa [polynomialGaugePullback, MvPolynomial.smul_eq_C_mul] using he
    exact (mul_right_cancel₀ hc (by simpa using hs.symm) : (weightCharacter η g : k) = 1)
  funext i
  apply eq_zero_of_forall_units_zpow_eq_one (k := k)
  intro u
  let j : Fin (α i) := ⟨0, hα i⟩
  let g : GaugeGroup k Q (fun r ↦ Fin (α r) → k) :=
    Function.update 1 i (coordinateScale j u)
  have hi := hχ g
  have hd (r : Q) : LinearEquiv.det (g r) = if r = i then u else 1 := by
    by_cases hr : r = i
    · subst r
      simp [g, det_coordinateScale]
    · simp [g, hr]
  simp only [weightCharacter] at hi
  simp_rw [hd] at hi
  simpa using hi

/-- Saturation for effective Euler weights. A positive multiple has a nonzero
semi-invariant exactly when the original weight does. -/
theorem semiInvariants_nsmul_ne_bot_iff [IsAlgClosed k]
    (h : DeterminantalSpanning k α) (τ : AIdx α β ≃ VIdx α β)
    {N : ℕ} (hN : 0 < N) :
    semiInvariants k α (N • eulerWeightRight β) ≠ ⊥ ↔
      semiInvariants k α (eulerWeightRight β) ≠ ⊥ := by
  constructor
  · intro hs
    obtain ⟨γ, _, hθγ, hγ, hHγ, _⟩ := h.exists_data hs
    have heγ := genericHom_sub_genericExt α γ k
    have hEγ : genericExt α γ k = 0 := by lia
    apply (semiInvariants_ne_bot_iff_forall_generalSub h τ).mpr
    intro δ hδ
    have hi := (genericExt_eq_zero_iff_generalSub_weight_nonpos.mp hEγ) δ hδ
    have hw : weight (N • eulerWeightRight β) δ =
        (N : ℤ) * weight (eulerWeightRight β) δ := by
      simp [weight, Pi.smul_apply, Finset.mul_sum, mul_assoc]
    rw [← weight_eulerWeightRight γ δ,
      ← weight_eq_of_weight_eq_on_support α δ _ _ hθγ hδ.le,
      hw, weight_eulerWeightRight] at hi
    exact nonpos_of_mul_nonpos_right hi (by exact_mod_cast hN)
  · intro hs
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs
    exact (semiInvariants k α (N • eulerWeightRight β)).ne_bot_iff.mpr
      ⟨f ^ N, pow_mem_semiInvariants hf N, pow_ne_zero N hf0⟩

/-- The invariant space of an acyclic quiver consists of one-dimensional constants. -/
theorem finrank_semiInvariants_zero [Infinite k] {h : Q → ℕ} (hQ : IsAcyclicBy h) :
    Module.finrank k (semiInvariants k α 0) = 1 := by
  have he : semiInvariants k α 0 =
      LinearMap.range (Algebra.linearMap k (MvPolynomial (RepVar α) k)) := by
    apply SetLike.coe_injective
    simpa only [LinearMap.coe_range, Algebra.coe_linearMap, MvPolynomial.algebraMap_eq] using
      semiInvariants_zero_eq_range_C (k := k) (α := α) hQ
  rw [he, LinearMap.finrank_range_of_inj]
  · exact Module.finrank_self k
  · exact MvPolynomial.C_injective (RepVar α) k

end Quiver.RepSpace
