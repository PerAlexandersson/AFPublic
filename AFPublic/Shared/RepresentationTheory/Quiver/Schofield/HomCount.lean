/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.AlgebraicGeometry.AffineVariety.ModuleZariski
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.MarkedChartCover
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GeneralRank
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.MarkedChart
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Generically
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.FiberDimension
public import Mathlib.Topology.KrullDimension
public import Mathlib.RingTheory.KrullDimension.Basic

/-! # Dimension of marked Hom fibres -/

public section

open AlgebraicGeometry MvPolynomial

namespace AlgebraicGeometry

/-- A continuous section of a polynomial map embeds a nonempty affine open in its target. -/
theorem le_topologicalKrullDim_of_continuous_section
    {K ι σ : Type*} [Field K] [Infinite K] [Finite ι]
    {T : Set (σ → K)} {O : Set (ι → K)}
    (hO : @IsOpen _ (affineZariskiTopology K ι) O) (hne : O.Nonempty)
    (s : O → T)
    (hs : @Continuous O T
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K ι))
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) s)
    (inv : T → (ι → K))
    (hi : @Continuous T (ι → K)
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ))
      (affineZariskiTopology K ι) inv)
    (hinv : ∀ t : O, inv (s t) = t.val) :
    (Nat.card ι : WithBot ℕ∞) ≤ @topologicalKrullDim T
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) := by
  let _ : TopologicalSpace (ι → K) := affineZariskiTopology K ι
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  have he : Topology.IsInducing s := by
    apply Topology.IsInducing.of_comp hs hi
    have heq : inv ∘ s =
        (Subtype.val : O → (ι → K)) := funext hinv
    rw [heq]
    exact Topology.IsInducing.subtypeVal
  rw [← topologicalKrullDim_affineZariski_open_eq hO hne]
  exact he.topologicalKrullDim_le

/-- A rational section with polynomial left inverse embeds a nonempty open of `K^h` in `T`. -/
theorem le_topologicalKrullDim_of_rational_section
    {K σ : Type*} [Field K] [Infinite K] [Finite σ] {h : ℕ}
    {T : Set (σ → K)} (O : Set (Fin h → K))
    (hO : @IsOpen _ (affineZariskiTopology K (Fin h)) O) (hne : O.Nonempty)
    (num den : σ → MvPolynomial (Fin h) K)
    (hden : ∀ t ∈ O, ∀ s, eval t (den s) ≠ 0)
    (hT : ∀ t ∈ O, (fun s ↦ eval t (num s) / eval t (den s)) ∈ T)
    (inv : Fin h → MvPolynomial σ K)
    (hinv : ∀ t ∈ O,
      (fun l ↦ eval (fun s ↦ eval t (num s) / eval t (den s)) (inv l)) = t) :
    (h : WithBot ℕ∞) ≤ @topologicalKrullDim T
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) := by
  let _ : TopologicalSpace (Fin h → K) := affineZariskiTopology K (Fin h)
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  have hs := continuous_rationalMap_affineZariski num den
    (by simpa only [aeval_eq_eval] using hden)
  have hi := (continuous_affineZariski_poly inv).comp
    (continuous_subtype_val : Continuous (Subtype.val : T → (σ → K)))
  simpa only [Nat.card_fin] using le_topologicalKrullDim_of_continuous_section hO hne
    (fun t ↦ ⟨_, hT t.val t.property⟩)
    (hs.subtype_mk _)
    (fun x l ↦ eval x.val (inv l)) hi (fun t ↦ hinv t.val t.property)

end AlgebraicGeometry

/-! We keep the elementary closure of rational coordinate functions private to this module. -/

private def RatOn {K ι : Type*} [Field K] (O : Set (ι → K))
    (f : (ι → K) → K) : Prop :=
  ∃ p q : MvPolynomial ι K, (∀ t ∈ O, eval t q ≠ 0) ∧
    ∀ t ∈ O, f t = eval t p / eval t q

private theorem rat_const {K ι : Type*} [Field K] (O : Set (ι → K)) (a : K) :
    RatOn O (fun _ ↦ a) :=
  ⟨C a, 1, by simp, by simp⟩

private theorem rat_eval {K ι : Type*} [Field K] (O : Set (ι → K))
    (p : MvPolynomial ι K) : RatOn O (fun t ↦ eval t p) :=
  ⟨p, 1, by simp, by simp⟩

private theorem rat_add {K ι : Type*} [Field K] {O : Set (ι → K)}
    {f g : (ι → K) → K} (hf : RatOn O f) (hg : RatOn O g) :
    RatOn O (fun t ↦ f t + g t) := by
  obtain ⟨p, q, hq, hf⟩ := hf
  obtain ⟨r, s, hs, hg⟩ := hg
  refine ⟨p * s + r * q, q * s, ?_, ?_⟩
  · intro t ht
    simpa using mul_ne_zero (hq t ht) (hs t ht)
  · intro t ht
    simp only [map_add, map_mul, hf t ht, hg t ht]
    simpa only [mul_comm] using div_add_div (eval t p) (eval t r) (hq t ht) (hs t ht)

private theorem rat_mul {K ι : Type*} [Field K] {O : Set (ι → K)}
    {f g : (ι → K) → K} (hf : RatOn O f) (hg : RatOn O g) :
    RatOn O (fun t ↦ f t * g t) := by
  obtain ⟨p, q, hq, hf⟩ := hf
  obtain ⟨r, s, hs, hg⟩ := hg
  refine ⟨p * r, q * s, ?_, ?_⟩
  · intro t ht
    simpa using mul_ne_zero (hq t ht) (hs t ht)
  · intro t ht
    simp only [map_mul, hf t ht, hg t ht, div_mul_div_comm]

private theorem rat_neg {K ι : Type*} [Field K] {O : Set (ι → K)}
    {f : (ι → K) → K} (hf : RatOn O f) : RatOn O (fun t ↦ -f t) := by
  simpa using rat_mul (rat_const O (-1)) hf

private theorem rat_sub {K ι : Type*} [Field K] {O : Set (ι → K)}
    {f g : (ι → K) → K} (hf : RatOn O f) (hg : RatOn O g) :
    RatOn O (fun t ↦ f t - g t) := by
  simpa only [sub_eq_add_neg] using rat_add hf (rat_neg hg)

private theorem rat_inv {K ι : Type*} [Field K] {O : Set (ι → K)}
    {f : (ι → K) → K} (hf : RatOn O f) (hne : ∀ t ∈ O, f t ≠ 0) :
    RatOn O (fun t ↦ (f t)⁻¹) := by
  obtain ⟨p, q, hq, hf⟩ := hf
  refine ⟨q, p, ?_, ?_⟩
  · intro t ht hp
    exact hne t ht (by rw [hf t ht, hp, zero_div])
  · intro t ht
    simp only [hf t ht, inv_div]

private theorem rat_sum {K ι κ : Type*} [Field K] {O : Set (ι → K)}
    (s : Finset κ) {f : κ → (ι → K) → K} (hf : ∀ a ∈ s, RatOn O (f a)) :
    RatOn O (fun t ↦ ∑ a ∈ s, f a t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rat_const O 0
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      rat_add (hf a (Finset.mem_insert_self _ _))
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private theorem rat_prod {K ι κ : Type*} [Field K] {O : Set (ι → K)}
    (s : Finset κ) {f : κ → (ι → K) → K} (hf : ∀ a ∈ s, RatOn O (f a)) :
    RatOn O (fun t ↦ ∏ a ∈ s, f a t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rat_const O 1
  | @insert a s ha ih =>
    simpa only [Finset.prod_insert ha] using
      rat_mul (hf a (Finset.mem_insert_self _ _))
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private theorem rat_det {K ι n : Type*} [Field K] [Fintype n] [DecidableEq n]
    {O : Set (ι → K)} {M : (ι → K) → Matrix n n K}
    (hM : ∀ r s, RatOn O (fun t ↦ M t r s)) : RatOn O (fun t ↦ (M t).det) := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact rat_sum _ fun p _ ↦ rat_mul (rat_const _ _) (rat_prod _ fun i _ ↦ hM _ i)

private theorem rat_matrix_inv {K ι n : Type*} [Field K] [Fintype n] [DecidableEq n]
    {O : Set (ι → K)} {M : (ι → K) → Matrix n n K}
    (hM : ∀ r s, RatOn O (fun t ↦ M t r s))
    (hd : ∀ t ∈ O, (M t).det ≠ 0) (r s : n) :
    RatOn O (fun t ↦ (M t)⁻¹ r s) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  apply rat_mul (rat_inv (rat_det hM) hd)
  simp only [Matrix.adjugate_apply]
  apply rat_det
  intro a b
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact rat_const _ _
  · exact hM a b

private theorem rat_matrix_mul {K ι n m l : Type*} [Field K] [Fintype m]
    {O : Set (ι → K)} {A : (ι → K) → Matrix n m K} {B : (ι → K) → Matrix m l K}
    (hA : ∀ r s, RatOn O (fun t ↦ A t r s))
    (hB : ∀ r s, RatOn O (fun t ↦ B t r s)) (r : n) (s : l) :
    RatOn O (fun t ↦ (A t * B t) r s) :=
  rat_sum _ fun j _ ↦ rat_mul (hA r j) (hB j s)

private theorem exists_linear_poly {K ι : Type*} [Field K] [Finite ι]
    (l : (ι → K) →ₗ[K] K) : ∃ p : MvPolynomial ι K, ∀ t, eval t p = l t := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  refine ⟨∑ i, C (l (Pi.single i 1)) * X i, fun t ↦ ?_⟩
  simp only [map_sum, map_mul, eval_C, eval_X]
  conv_rhs => rw [pi_eq_sum_univ' t]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private theorem rat_linear {K ι : Type*} [Field K] [Finite ι]
    (O : Set (ι → K)) (l : (ι → K) →ₗ[K] K) : RatOn O l := by
  obtain ⟨p, hp⟩ := exists_linear_poly l
  simpa only [hp] using rat_eval O p

private theorem continuous_of_ratOn {K ι σ : Type*} [Field K]
    {O : Set (ι → K)} {f : (ι → K) → (σ → K)}
    (hf : ∀ j, RatOn O (fun t ↦ f t j)) :
    @Continuous O (σ → K)
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K ι))
      (affineZariskiTopology K σ) (fun t ↦ f t.val) := by
  classical
  choose p q hq he using hf
  have hc := continuous_rationalMap_affineZariski p q
    (fun t ht j ↦ hq j t ht)
  convert hc using 1
  ext t j
  exact he j t.val t.property

namespace Quiver.RepSpace

universe u v w

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
variable {e γ c : Q → ℕ}

private noncomputable def markedHomPoly :
    VIdx (e + γ) (γ + c) → MvPolynomial (MarkedVar e γ c) k :=
  fun s ↦ (markedPtEquiv (MvPolynomial.X : MarkedVar e γ c → MvPolynomial _ k)).hom
    s.1 (finSumFinEquiv.symm s.2.1) (finSumFinEquiv.symm s.2.2)

private theorem eval_markedHomPoly (x : MarkedVar e γ c → k) :
    (fun s ↦ eval x (markedHomPoly (e := e) (γ := γ) (c := c) s)) =
      vertexCoords (e + γ) (γ + c) k (markedPtEquiv x).vertexHom := by
  funext s
  have he := MarkedPt.hom_map (eval x) (markedPtEquiv MvPolynomial.X) s.1
  rw [markedPtEquiv_map_eval] at he
  change eval x (markedHomPoly s) =
    LinearMap.toMatrix' ((markedPtEquiv x).vertexHom s.1) s.2.1 s.2.2
  rw [MarkedPt.vertexHom, LinearMap.toMatrix'_toLin']
  exact congrFun (congrFun he (finSumFinEquiv.symm s.2.1)) (finSumFinEquiv.symm s.2.2)

private theorem rat_markedPtOf {ι : Type*} [Finite ι]
    (A : CoordRep k Q (e + γ)) (B : CoordRep k Q (γ + c))
    (a : (ι → k) →ₗ[k] homSpace A B) (O : Set (ι → k))
    (hO : ∀ t ∈ O, IsStdMarked (a t).val) :
    ∀ s, RatOn O (fun t ↦ markedPtEquiv.symm
      (markedPtOfBlocks (stdMarkedS (a t).val) (stdMarkedR (a t).val)
        (stdMarkedM (a t).val) (splitRep A) (splitRep B)) s) := by
  classical
  have hentry (i : Q) (r : Fin ((γ + c) i)) (s : Fin ((e + γ) i)) :
      RatOn O (fun t ↦ LinearMap.toMatrix' ((a t).val i) r s) := by
    exact rat_linear O
      ((LinearMap.proj ⟨i, r, s⟩).comp
        ((vertexCoords (e + γ) (γ + c) k).toLinearMap.comp
          ((homSpace A B).subtype.comp a)))
  have hm (i : Q) (r s : Fin (γ i)) :
      RatOn O (fun t ↦ stdMarkedM (a t).val i r s) := hentry _ _ _
  have hd (i : Q) : ∀ t ∈ O, (stdMarkedM (a t).val i).det ≠ 0 :=
    fun t ht ↦ (hO t ht).canonical.1 i
  have hs (i : Q) (r : Fin (γ i)) (s : Fin (e i)) :
      RatOn O (fun t ↦ stdMarkedS (a t).val i r s) :=
    rat_matrix_mul (rat_matrix_inv (hm i) (hd i)) (fun _ _ ↦ hentry _ _ _) r s
  have hr (i : Q) (r : Fin (c i)) (s : Fin (γ i)) :
      RatOn O (fun t ↦ stdMarkedR (a t).val i r s) :=
    rat_matrix_mul (fun _ _ ↦ hentry _ _ _) (rat_matrix_inv (hm i) (hd i)) r s
  intro s
  rcases s with s | (s | (s | (s | (s | (s | (s | s))))))
  · exact hs _ _ _
  · exact hr _ _ _
  · exact hm _ _ _
  · change RatOn O (fun t ↦
      ((stdMarkedM (a t).val s.1.1).det * (stdMarkedM (a t).val s.1.2.1).det)⁻¹ *
        (stdMarkedM (a t).val s.1.2.1 *
          ((splitRep A s.1.1 s.1.2.1 s.1.2.2).toBlocks₂₂ +
            stdMarkedS (a t).val s.1.2.1 *
              (splitRep A s.1.1 s.1.2.1 s.1.2.2).toBlocks₁₂)) s.2.1 s.2.2)
    apply rat_mul
    · exact rat_inv (rat_mul (rat_det (hm _)) (rat_det (hm _)))
        (fun t ht ↦ mul_ne_zero (hd _ t ht) (hd _ t ht))
    · apply rat_matrix_mul (hm _)
      intro r z
      apply rat_add (rat_const _ _)
      exact rat_matrix_mul (hs _) (fun r z ↦
        rat_const O ((splitRep A s.1.1 s.1.2.1 s.1.2.2).toBlocks₁₂ r z)) r z
  · apply rat_sub (rat_const _ _)
    exact rat_matrix_mul (fun r z ↦
      rat_const O ((splitRep A s.1.1 s.1.2.1 s.1.2.2).toBlocks₁₂ r z)) (hs _) _ _
  · exact rat_const _ _
  · apply rat_sub (rat_const _ _)
    exact rat_matrix_mul (hr _) (fun r z ↦
      rat_const O ((splitRep B s.1.1 s.1.2.1 s.1.2.2).toBlocks₁₂ r z)) _ _
  · exact rat_const _ _

/-- A linear family of standard marked morphisms embeds its parameter open in the chart fibre. -/
theorem le_topologicalKrullDim_fiber_markedMap_of_linear_section
    [Fintype Q] [Infinite k] {ι : Type*} [Finite ι]
    (A : CoordRep k Q (e + γ)) (B : CoordRep k Q (γ + c))
    (a : (ι → k) →ₗ[k] homSpace A B) (ha : Function.Injective a)
    (O : Set (ι → k)) (hO : @IsOpen _ (affineZariskiTopology k ι) O)
    (hne : O.Nonempty) (hstd : ∀ t ∈ O, IsStdMarked (a t).val) :
    (Nat.card ι : WithBot ℕ∞) ≤
      @topologicalKrullDim
        {x : MarkedVar e γ c → k // eval x (markedDet e γ c k) ≠ 0 ∧
          markedMap x = coords A B}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (MarkedVar e γ c))) := by
  classical
  let _ : TopologicalSpace (ι → k) := affineZariskiTopology k ι
  let _ : TopologicalSpace (MarkedVar e γ c → k) := affineZariskiTopology k (MarkedVar e γ c)
  let _ : TopologicalSpace (VIdx (e + γ) (γ + c) → k) :=
    affineZariskiTopology k (VIdx (e + γ) (γ + c))
  let L := (vertexCoords (e + γ) (γ + c) k).toLinearMap.comp
    ((homSpace A B).subtype.comp a)
  have hL : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot.mpr
    ((vertexCoords (e + γ) (γ + c) k).injective.comp (Subtype.val_injective.comp ha))
  let r : (ι → k) → (MarkedVar e γ c → k) := fun t ↦ markedPtEquiv.symm
    (markedPtOfBlocks (stdMarkedS (a t).val) (stdMarkedR (a t).val)
      (stdMarkedM (a t).val) (splitRep A) (splitRep B))
  have hr (t : ι → k) (ht : t ∈ O) : r t = markedPtOf A B (a t) (hstd t ht) := rfl
  let T : Set (MarkedVar e γ c → k) :=
    {x | eval x (markedDet e γ c k) ≠ 0 ∧ markedMap x = coords A B}
  have hmem (t : ι → k) (ht : t ∈ O) : r t ∈ T := by
    rw [hr t ht]
    refine ⟨?_, markedMap_markedPtOf A B (a t) (hstd t ht)⟩
    rw [eval_markedDet]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ det_markedPtOf A B (a t) (hstd t ht) i
  let s : O → T := fun t ↦ ⟨r t.val, hmem t.val t.property⟩
  have hs : Continuous s := (continuous_of_ratOn (rat_markedPtOf A B a O hstd)).subtype_mk _
  let inv : T → (ι → k) := fun x ↦
    L.leftInverse (vertexCoords (e + γ) (γ + c) k (markedPtEquiv x.val).vertexHom)
  have hi : Continuous inv := by
    have hc := (continuous_affineZariski_poly
      (markedHomPoly (k := k) (e := e) (γ := γ) (c := c))).comp
      (continuous_subtype_val : Continuous (Subtype.val : T → (MarkedVar e γ c → k)))
    have heval : (fun x ↦ fun s ↦ aeval x (markedHomPoly s)) =
        (fun x ↦ vertexCoords (e + γ) (γ + c) k (markedPtEquiv x).vertexHom) :=
      funext eval_markedHomPoly
    rw [heval] at hc
    exact L.leftInverse.continuous_affineZariski.comp hc
  apply le_topologicalKrullDim_of_continuous_section hO hne s hs inv hi
  intro t
  change L.leftInverse (vertexCoords (e + γ) (γ + c) k
    (markedPtEquiv (r t.val)).vertexHom) = t.val
  rw [hr t.val t.property, hom_markedPtOf]
  exact LinearMap.leftInverse_apply_of_inj hL t.val

private theorem isStdMarked_of_vertexRank_le
    {A : CoordRep k Q (e + γ)} {B : CoordRep k Q (γ + c)}
    (f : homSpace A B) (h : vertexRank f ≤ γ)
    (hd : ∀ i, (stdMarkedM f.val i).det ≠ 0) : IsStdMarked f.val := by
  apply (isStdMarked_iff_vertexRank_and_det f).mpr
  refine ⟨funext fun i ↦ le_antisymm (h i) ?_, hd⟩
  have hr := Matrix.rank_submatrix_le
    ((LinearMap.toMatrix' (f.val i)).submatrix finSumFinEquiv finSumFinEquiv) Sum.inl Sum.inr
  change (stdMarkedM f.val i).rank ≤ _ at hr
  rwa [Matrix.rank_of_det_ne_zero (hd i), Fintype.card_fin, Matrix.rank_submatrix,
    Matrix.rank, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix'] at hr

/-- At a pair where every morphism has rank at most `γ`, a nonempty marked fibre has dimension
at least the entire Hom dimension. No generic-Hom equality is required at that pair. -/
theorem finrank_homSpace_le_topologicalKrullDim_fiber_markedMap
    [Fintype Q] [Infinite k]
    (A : CoordRep k Q (e + γ)) (B : CoordRep k Q (γ + c))
    (hmax : ∀ f : homSpace A B, vertexRank f ≤ γ)
    (hstd : ∃ f : homSpace A B, IsStdMarked f.val) :
    (Module.finrank k (homSpace A B) : WithBot ℕ∞) ≤
      @topologicalKrullDim
        {x : MarkedVar e γ c → k // eval x (markedDet e γ c k) ≠ 0 ∧
          markedMap x = coords A B}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (MarkedVar e γ c))) := by
  classical
  let a := (Module.finBasis k (homSpace A B)).equivFun.symm
  let L := (vertexCoords (e + γ) (γ + c) k).toLinearMap.comp
    ((homSpace A B).subtype.comp a.toLinearMap)
  have hp (s : VIdx (e + γ) (γ + c)) :
      ∃ p : MvPolynomial (Fin (Module.finrank k (homSpace A B))) k,
        ∀ t, eval t p = L t s := exists_linear_poly ((LinearMap.proj s).comp L)
  choose p hp using hp
  let M (i : Q) : Matrix (Fin (γ i)) (Fin (γ i))
      (MvPolynomial (Fin (Module.finrank k (homSpace A B))) k) :=
    fun r s ↦ p ⟨i, finSumFinEquiv (.inl r), finSumFinEquiv (.inr s)⟩
  have hM (t : Fin (Module.finrank k (homSpace A B)) → k) (i : Q) :
      eval t (M i).det = (stdMarkedM (a t).val i).det := by
    rw [RingHom.map_det]
    congr 1
    ext r s
    exact hp _ t
  let D := ∏ i, (M i).det
  let O : Set (Fin (Module.finrank k (homSpace A B)) → k) := {t | eval t D ≠ 0}
  have hD (t) : t ∈ O ↔ ∀ i, (stdMarkedM (a t).val i).det ≠ 0 := by
    simp only [O, D, Set.mem_ofPred_eq, map_prod, hM, Finset.prod_ne_zero_iff,
      Finset.mem_univ, forall_const]
  obtain ⟨f, hf⟩ := hstd
  have hne : O.Nonempty := by
    refine ⟨a.symm f, (hD _).mpr ?_⟩
    simpa only [LinearEquiv.apply_symm_apply] using hf.canonical.1
  simpa only [Nat.card_fin] using le_topologicalKrullDim_fiber_markedMap_of_linear_section
    A B a.toLinearMap a.injective O (isOpen_affineZariski_eval_ne_zero D) hne
    (fun t ht ↦ isStdMarked_of_vertexRank_le (a t) (hmax _) ((hD t).mp ht))

private theorem markedDet_ne_zero [Fintype Q] : markedDet e γ c k ≠ 0 := by
  classical
  let p : MarkedPt e γ c k := ⟨0, 0, fun _ ↦ 1, 0, 0, 0, 0, 0⟩
  intro hz
  have he := eval_markedDet (markedPtEquiv.symm p)
  rw [hz, map_zero, Equiv.apply_symm_apply] at he
  exact zero_ne_one (by simpa only [p, Matrix.det_one, Finset.prod_const_one] using he)

/-- Schofield's Theorem 5.2, the Hom-count inequality, over any infinite field.
The dimension vectors are in sum form so no coordinate transports enter the chart. -/
theorem genericHom_le_eulerForm_sub [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
    [Infinite k] (hγ : γ = generalRank (e + γ) (γ + c) k) :
    (genericHom (e + γ) (γ + c) k : ℤ) ≤
      eulerForm Q (fun i ↦ ((e + γ) i : ℤ)) (fun i ↦ ((γ + c) i : ℤ)) -
        eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ)) := by
  classical
  let U : Set (MarkedVar e γ c → k) := {x | eval x (markedDet e γ c k) ≠ 0}
  let I := vanishingIdeal k (markedMap '' U)
  have hgen := generically_generalRank (α := e + γ) (β := γ + c) (k := k)
  rw [← hγ] at hgen
  have hdense := dense_image_markedMap_of_generically_exists_rank
    (hgen.mono fun _ h ↦ h.2)
  have hI : I = ⊥ := dense_affineZariski_iff_vanishingIdeal_eq_bot.mp hdense
  have hdim : ringKrullDim
      (MvPolynomial (RepVar (e + γ) ⊕ RepVar (γ + c)) k ⧸ I) =
      (Fintype.card (RepVar (e + γ) ⊕ RepVar (γ + c)) : WithBot ℕ∞) := by
    rw [hI, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card]
  obtain ⟨g, hg, hfiber⟩ :=
    exists_poly_notMem_vanishingIdeal_forall_topologicalKrullDim_fiber_le
      (markedPoly e γ c k) (markedDet_ne_zero (e := e) (γ := γ) (c := c) (k := k))
  have heval : (fun x ↦ fun j ↦ aeval x (markedPoly e γ c k j)) = markedMap :=
    funext fun x ↦ funext (eval_markedPoly x)
  rw [heval] at hg hfiber
  obtain ⟨p, hp, hprop⟩ := hgen
  have hgp : g * p ∉ I := by
    rw [hI, Ideal.mem_bot]
    apply mul_ne_zero _ hp
    exact fun hz ↦ hg (by simp [hz])
  have hex : ∃ y ∈ markedMap '' U, eval y (g * p) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hgp hn
  obtain ⟨y, hy, hyp⟩ := hex
  have hyg : eval y g ≠ 0 := (mul_ne_zero_iff.mp (by simpa using hyp)).1
  have hyp : eval y p ≠ 0 := (mul_ne_zero_iff.mp (by simpa using hyp)).2
  let A := ((pairCoordsEquiv (e + γ) (γ + c) k).symm y).1
  let B := ((pairCoordsEquiv (e + γ) (γ + c) k).symm y).2
  have hycoord : coords A B = y := coords_pairCoordsEquiv_symm y
  have hstd : ∃ f : homSpace A B, IsStdMarked f.val := by
    apply (mem_image_markedMap_iff A B).mp
    rwa [hycoord]
  have hlow := finrank_homSpace_le_topologicalKrullDim_fiber_markedMap A B
    (hprop y hyp).1 hstd
  rw [hycoord] at hlow
  have hmin : (genericHom (e + γ) (γ + c) k : WithBot ℕ∞) ≤
      (Module.finrank k (homSpace A B) : WithBot ℕ∞) := by
    exact_mod_cast genericHom_le A B
  have htotal := (add_le_add (hmin.trans hlow)
    (le_refl (ringKrullDim (MvPolynomial (RepVar (e + γ) ⊕ RepVar (γ + c)) k ⧸ I)))).trans
    (hfiber y hy hyg)
  rw [hdim, Nat.card_eq_fintype_card, ← Nat.cast_add] at htotal
  have hnat : genericHom (e + γ) (γ + c) k +
      Fintype.card (RepVar (e + γ) ⊕ RepVar (γ + c)) ≤
      Fintype.card (MarkedVar e γ c) := by exact_mod_cast htotal
  have hcard := card_markedVar (e := e) (γ := γ) (c := c)
  have hi : (genericHom (e + γ) (γ + c) k : ℤ) +
      Fintype.card (RepVar (e + γ) ⊕ RepVar (γ + c)) ≤
      Fintype.card (MarkedVar e γ c) := by exact_mod_cast hnat
  rw [Fintype.card_sum, Nat.cast_add] at hi
  lia

/-- The equivalent Ext form of the Hom count, using the generic Euler identity. -/
theorem genericExt_le_neg_eulerForm [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
    [Infinite k] (hγ : γ = generalRank (e + γ) (γ + c) k) :
    (genericExt (e + γ) (γ + c) k : ℤ) ≤
      -eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ)) := by
  have h := genericHom_le_eulerForm_sub hγ
  have he := genericHom_sub_genericExt (d := e + γ) (e := γ + c) (k := k)
  lia

private theorem isStdMarked_smul {A : CoordRep k Q (e + γ)}
    {B : CoordRep k Q (γ + c)} {f : homSpace A B} (hf : IsStdMarked f.val)
    {t : k} (ht : t ≠ 0) : IsStdMarked (t • f).val := by
  obtain ⟨S, R, M, hd, he⟩ := hf
  refine ⟨S, R, fun i ↦ t • M i, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ ht) (hd i)
  · change (LinearMap.toMatrix' (t • f.val i)).submatrix finSumFinEquiv finSumFinEquiv = _
    rw [map_smul]
    change t • ((LinearMap.toMatrix' (f.val i)).submatrix
      finSumFinEquiv finSumFinEquiv) = _
    rw [he i, Matrix.mul_smul, Matrix.smul_mul]

/-- Scaling a nonzero marked morphism embeds a punctured affine line in its fibre. -/
theorem one_le_topologicalKrullDim_fiber_markedMap [Fintype Q] [Infinite k]
    (hγ : γ ≠ 0) (A : CoordRep k Q (e + γ)) (B : CoordRep k Q (γ + c))
    (f : homSpace A B) (hf : IsStdMarked f.val) :
    (1 : WithBot ℕ∞) ≤
      @topologicalKrullDim
        {x : MarkedVar e γ c → k // eval x (markedDet e γ c k) ≠ 0 ∧
          markedMap x = coords A B}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (MarkedVar e γ c))) := by
  classical
  have hfne : f ≠ 0 := by
    intro hz
    have he := hf.vertexRank
    rw [hz, (vertexRank_eq_zero_iff _).mpr rfl] at he
    exact hγ he.symm
  let a : (Fin 1 → k) →ₗ[k] homSpace A B := (LinearMap.proj 0).smulRight f
  have ha : Function.Injective a := by
    intro t u he
    have htu : t 0 = u 0 := smul_left_injective k hfne he
    funext i
    fin_cases i
    exact htu
  let O : Set (Fin 1 → k) := {t | t 0 ≠ 0}
  have hO : @IsOpen _ (affineZariskiTopology k (Fin 1)) O := by
    simpa only [eval_X] using
      isOpen_affineZariski_eval_ne_zero (X (0 : Fin 1) : MvPolynomial (Fin 1) k)
  simpa only [Nat.card_fin, Nat.cast_one] using
    le_topologicalKrullDim_fiber_markedMap_of_linear_section A B a ha O hO
      ⟨fun _ ↦ 1, one_ne_zero⟩ (fun t ht ↦ isStdMarked_smul hf ht)

/-- The codimension variant used for `fixed-lemma-divisor`: a nonzero rank vector gives
at least a one-dimensional fibre, without dominance or a general-rank hypothesis. -/
theorem ringKrullDim_quotient_image_markedMap_add_one_le [Fintype Q]
    [∀ i j : Q, Fintype (i ⟶ j)] [Infinite k] (hγ : γ ≠ 0) :
    ringKrullDim (MvPolynomial (RepVar (e + γ) ⊕ RepVar (γ + c)) k ⧸
      vanishingIdeal k
        (markedMap '' {x : MarkedVar e γ c → k | eval x (markedDet e γ c k) ≠ 0})) + 1 ≤
      (Fintype.card (MarkedVar e γ c) : WithBot ℕ∞) := by
  have heval : (fun x ↦ fun j ↦ aeval x (markedPoly e γ c k j)) = markedMap :=
    funext fun x ↦ funext (eval_markedPoly x)
  have hbound := ringKrullDim_quotient_image_poly_basicOpen_add_le_of_fiber_ge
    (markedPoly e γ c k) (markedDet_ne_zero (e := e) (γ := γ) (c := c) (k := k)) (c := 1)
  rw [heval] at hbound
  rw [← Nat.card_eq_fintype_card]
  apply hbound
  intro y hy
  let A := ((pairCoordsEquiv (e + γ) (γ + c) k).symm y).1
  let B := ((pairCoordsEquiv (e + γ) (γ + c) k).symm y).2
  have hcoord : coords A B = y := coords_pairCoordsEquiv_symm y
  obtain ⟨f, hf⟩ := (mem_image_markedMap_iff A B).mp (hcoord.symm ▸ hy)
  have h := one_le_topologicalKrullDim_fiber_markedMap hγ A B f hf
  rwa [hcoord] at h

end Quiver.RepSpace
