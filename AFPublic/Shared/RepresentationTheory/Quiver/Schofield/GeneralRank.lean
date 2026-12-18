/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.AlgebraicGeometry.AffineVariety.KernelBundle

public import AFPublic.Shared.RepresentationTheory.Quiver.GenericHomExt
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Chart
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.FiberDimension
import Mathlib.Tactic
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Generically

/-! # General rank of a quiver homomorphism -/

open AlgebraicGeometry

/-! A nonempty open in a constant-rank kernel bundle projects onto a set containing a
nonempty open of the base. Fixing the free coordinates in a local trivialization gives
a rational section through any chosen point. -/

private theorem generically_exists_kernel_point {k σ m n : Type*} [Field k] [Infinite k]
    [Finite m] [Fintype n] (P : Matrix m n (MvPolynomial σ k))
    {B : Set (σ → k)} (hB : @IsOpen _ (affineZariskiTopology k σ) B)
    (r : ℕ) (hr : ∀ x ∈ B, (evalMatrix P x).rank = r)
    {W : Set (σ ⊕ n → k)} (hW : @IsOpen _ (affineZariskiTopology k (σ ⊕ n)) W)
    (hne : (kernelBundleSet P B ∩ W).Nonempty) :
    MvPolynomial.Generically k fun x : σ → k ↦
      x ∈ B ∧ ∃ v : n → k, Sum.elim x v ∈ kernelBundleSet P B ∩ W := by
  classical
  let _ : TopologicalSpace (σ → k) := affineZariskiTopology k σ
  let _ : TopologicalSpace (σ ⊕ n → k) := affineZariskiTopology k (σ ⊕ n)
  obtain ⟨p, hp, hpW⟩ := hne
  obtain ⟨Δ, freeCols, num, hpΔ, _, hbij, _, hinv⟩ :=
    exists_local_trivialization_kernelBundleSet P B r hr hp.1
  let t : {j // j ∈ freeCols} → k := fun j ↦ p (Sum.inr j.1)
  let S : Set (σ → k) := B ∩ {x | MvPolynomial.eval x Δ ≠ 0}
  have hS : IsOpen S := hB.inter (isOpen_affineZariski_eval_ne_zero Δ)
  let s : S → (σ ⊕ n → k) := fun x ↦
    Sum.elim x.1 fun j ↦
      (∑ l, MvPolynomial.eval x.1 (num j l) * t l) / MvPolynomial.eval x.1 Δ
  have hs : Continuous s := by
    let a : σ ⊕ n → MvPolynomial σ k :=
      Sum.elim MvPolynomial.X fun j ↦ ∑ l, num j l * MvPolynomial.C (t l)
    let b : σ ⊕ n → MvPolynomial σ k := Sum.elim (fun _ ↦ 1) (fun _ ↦ Δ)
    have hb : ∀ x ∈ S, ∀ j, MvPolynomial.aeval x (b j) ≠ 0 := by
      rintro x hx (j | j)
      · simp [b]
      · simpa [b, MvPolynomial.aeval_def] using hx.2
    convert continuous_rationalMap_affineZariski a b hb using 1
    ext x (j | j) <;> simp [s, a, b, MvPolynomial.aeval_def]
  have hs_mem (x : S) : s x ∈ kernelBundleSet P B :=
    (hbij.mapsTo (show Sum.elim x.1 t ∈
      {q | q ∘ Sum.inl ∈ B ∧ MvPolynomial.eval (q ∘ Sum.inl) Δ ≠ 0} from
      ⟨x.2.1, x.2.2⟩)).1
  have hs_p : s ⟨p ∘ Sum.inl, hp.1, hpΔ⟩ = p := hinv p hp hpΔ
  apply MvPolynomial.generically_iff_exists_isOpen_nonempty.2
  refine ⟨Subtype.val '' (s ⁻¹' W), hS.isOpenMap_subtype_val _ (hW.preimage hs),
    ⟨p ∘ Sum.inl, ⟨⟨p ∘ Sum.inl, hp.1, hpΔ⟩, ?_, rfl⟩⟩, ?_⟩
  · change s ⟨p ∘ Sum.inl, hp.1, hpΔ⟩ ∈ W
    rwa [hs_p]
  · rintro x ⟨y, hy, rfl⟩
    refine ⟨y.2.1, (s y) ∘ Sum.inr, ?_⟩
    have he : Sum.elim y.1 ((s y) ∘ Sum.inr) = s y := by
      ext (j | j) <;> rfl
    rw [he]
    exact ⟨hs_mem y, hy⟩

namespace Quiver.RepSpace

universe u v w

variable {Q : Type v} [Quiver.{w} Q] {k : Type u} [Field k]
variable {α β : Q → ℕ}

/-- The vertexwise ranks, equivalently the dimension vector of the image. -/
@[expose] public noncomputable def vertexRank {V W : Q → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    {A : RepSpace k Q V} {B : RepSpace k Q W} (f : homSpace A B) : Q → ℕ :=
  fun i ↦ Module.finrank k (LinearMap.range (f.val i))

public theorem vertexRank_le_left {A : CoordRep k Q α} {B : CoordRep k Q β}
    (f : homSpace A B) : vertexRank f ≤ α := by
  intro i
  simpa only [vertexRank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
    LinearMap.finrank_range_le (f.val i)

public theorem vertexRank_le_right {A : CoordRep k Q α} {B : CoordRep k Q β}
    (f : homSpace A B) : vertexRank f ≤ β := by
  intro i
  simpa only [vertexRank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
    Submodule.finrank_le (LinearMap.range (f.val i))

variable [Fintype Q] [∀ i j : Q, Finite (i ⟶ j)]

public abbrev HomParam (α β : Q → ℕ) := (RepVar α ⊕ RepVar β) ⊕ VIdx α β

@[expose] public noncomputable def rankAt (p : HomParam α β → k) : Q → ℕᵒᵈ :=
  fun i ↦ (Matrix.of fun r s ↦ p (Sum.inr ⟨i, r, s⟩)).rank

omit [Fintype Q] [∀ i j : Q, Finite (i ⟶ j)] in
public theorem rankAt_semicontinuous :
    @IsUpperSemicontinuousPoset (HomParam α β → k) (Q → ℕᵒᵈ)
      (affineZariskiTopology k (HomParam α β)) _ rankAt := by
  let _ : TopologicalSpace (HomParam α β → k) := affineZariskiTopology k (HomParam α β)
  intro γ
  have he : rankAt (α := α) (β := β) (k := k) ⁻¹' Set.Ici γ =
      ⋂ i, {p | @LE.le ℕ instLENat (rankAt p i) (γ i)} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_Ici, Pi.le_def, Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  rw [he]
  apply isClosed_iInter
  intro i
  simpa only [rankAt, evalMatrix, MvPolynomial.eval_X, Matrix.of_apply] using
    isClosed_affineZariski_rank_le
    (Matrix.of fun r s ↦ (MvPolynomial.X (Sum.inr ⟨i, r, s⟩) :
      MvPolynomial (HomParam α β) k)) (γ i)

omit [Fintype Q] [∀ i j : Q, Finite (i ⟶ j)] in
public theorem rankAt_finite [Finite Q] (U : Set (HomParam α β → k)) :
    (rankAt '' U).Finite := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let bounded : (HomParam α β → k) → ∀ i, Fin (α i + 1) := fun p i ↦
    ⟨rankAt p i, Nat.lt_succ_of_le (Matrix.rank_le_width _)⟩
  apply ((Set.finite_range (fun f : ∀ i, Fin (α i + 1) ↦
    fun i ↦ (f i : ℕᵒᵈ)))).subset
  rintro _ ⟨p, _, rfl⟩
  exact ⟨bounded p, rfl⟩

omit [∀ i j : Q, Finite (i ⟶ j)] in
public theorem kernelPoint_iff (x : RepVar α ⊕ RepVar β → k) (z : VIdx α β → k) :
    (evalMatrix (homDifferentialPoly α β k) x).mulVec z = 0 ↔
      (vertexCoords α β k).symm z ∈
        homSpace ((pairCoordsEquiv α β k).symm x).1
          ((pairCoordsEquiv α β k).symm x).2 := by
  classical
  let A := ((pairCoordsEquiv α β k).symm x).1
  let B := ((pairCoordsEquiv α β k).symm x).2
  have he : evalMatrix (homDifferentialPoly α β k) x = diffMatrix A B := by
    rw [← evalMatrix_homDifferentialPoly, coords_pairCoordsEquiv_symm]
  rw [he]
  change (diffMatrix A B).mulVecLin z = 0 ↔
    homDifferential A B ((vertexCoords α β k).symm z) = 0
  have hm : (diffMatrix A B).mulVecLin =
      ((arrowCoords α β k).toLinearMap.comp (homDifferential A B)).comp
        (vertexCoords α β k).symm.toLinearMap :=
    Matrix.toLin'_toMatrix' _
  rw [hm]
  change arrowCoords α β k (homDifferential A B ((vertexCoords α β k).symm z)) = 0 ↔ _
  exact (arrowCoords α β k).map_eq_zero_iff

omit [Fintype Q] [∀ i j : Q, Finite (i ⟶ j)] in
public theorem rankAt_vertexCoords {A : CoordRep k Q α} {B : CoordRep k Q β}
    (f : homSpace A B) (x : RepVar α ⊕ RepVar β → k) :
    rankAt (Sum.elim x (vertexCoords α β k f.val)) = vertexRank f := by
  funext i
  change (LinearMap.toMatrix' (f.val i)).rank = _
  change Module.finrank k (LinearMap.range (Matrix.toLin' (LinearMap.toMatrix' (f.val i)))) = _
  rw [Matrix.toLin'_toMatrix']
  rfl

omit [Fintype Q] in
private theorem exists_general_rank [Finite Q] [Infinite k] :
    ∃ γ : Q → ℕ, γ ≤ α ∧ γ ≤ β ∧
      MvPolynomial.Generically k fun x : RepVar α ⊕ RepVar β → k ↦
        let P := (pairCoordsEquiv α β k).symm x
        (∀ f : homSpace P.1 P.2, vertexRank f ≤ γ) ∧
        ∃ f : homSpace P.1 P.2, vertexRank f = γ := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let P := homDifferentialPoly α β k
  obtain ⟨q, hq, hqr⟩ := Matrix.generically_rank_map_eval_eq_genericRank P
  let B : Set (RepVar α ⊕ RepVar β → k) := {x | MvPolynomial.eval x q ≠ 0}
  let _ : TopologicalSpace (RepVar α ⊕ RepVar β → k) := affineZariskiTopology k _
  let _ : TopologicalSpace (HomParam α β → k) := affineZariskiTopology k _
  have hB : IsOpen B := isOpen_affineZariski_eval_ne_zero q
  have hBne : B.Nonempty := (show MvPolynomial.Generically k (· ∈ B) from
    ⟨q, hq, fun _ hx ↦ hx⟩).exists_point
  have hBirr : IsIrreducible B := by
    simpa using isIrreducible_affineZariski_inter_open
      (K := k) (τ := RepVar α ⊕ RepVar β) isIrreducible_affineZariski_univ hB
      (by simpa using hBne)
  have hr : ∀ x ∈ B, (evalMatrix P x).rank = P.genericRank := hqr
  let U := kernelBundleSet P B
  have hU : IsIrreducible U :=
    isIrreducible_affineZariski_kernelBundleSet P B P.genericRank hBirr hr
  let γ : Q → ℕᵒᵈ := genericMinValue rankAt U hU rankAt_semicontinuous (rankAt_finite U)
  have hγ := genericMinValue_spec hU rankAt_semicontinuous (rankAt_finite U)
  obtain ⟨⟨W, hW, hWeq⟩, hWne⟩ :=
    isOpen_inter_eq_min_of_isUpperSemicontinuousPoset rankAt_semicontinuous
      (rankAt_finite U) hγ.1 hγ.2
  have hmeet : (U ∩ W).Nonempty := hWeq ▸ hWne
  have hgen := generically_exists_kernel_point P hB P.genericRank hr hW hmeet
  have hresult : MvPolynomial.Generically k fun x : RepVar α ⊕ RepVar β → k ↦
      let R := (pairCoordsEquiv α β k).symm x
      (∀ f : homSpace R.1 R.2, vertexRank f ≤ (γ : Q → ℕ)) ∧
        ∃ f : homSpace R.1 R.2, vertexRank f = (γ : Q → ℕ) := by
    apply hgen.mono
    rintro x ⟨hxB, z, hzU, hzW⟩
    refine ⟨?_, ?_⟩
    · intro f
      have hmem : Sum.elim x (vertexCoords α β k f.val) ∈ U :=
        ⟨hxB, (kernelPoint_iff x _).2 (by simpa only [Function.comp_def, Sum.elim_inr,
          LinearEquiv.symm_apply_apply]
          using f.property)⟩
      have hle := hγ.2 _ hmem
      rwa [rankAt_vertexCoords] at hle
    · let f : homSpace ((pairCoordsEquiv α β k).symm x).1
          ((pairCoordsEquiv α β k).symm x).2 :=
        ⟨(vertexCoords α β k).symm z, (kernelPoint_iff x z).1 hzU.2⟩
      refine ⟨f, ?_⟩
      have hz : Sum.elim x z ∈ U ∩ W := ⟨hzU, hzW⟩
      rw [← hWeq] at hz
      have he : rankAt (Sum.elim x z) = γ := hz.2
      have hf : rankAt (Sum.elim x z) = vertexRank f := by
        simpa only [f, LinearEquiv.apply_symm_apply] using rankAt_vertexCoords f x
      exact hf.symm.trans he
  obtain ⟨x, _, f, hf⟩ := hresult.exists_point
  exact ⟨γ, hf ▸ vertexRank_le_left f, hf ▸ vertexRank_le_right f, hresult⟩

/-- The general rank between general representations. The fallback is zero when no generic
certificate exists; over infinite fields the existence theorem supplies a certificate. -/
@[expose] public noncomputable def generalRank (α β : Q → ℕ) (k : Type u) [Field k] :
    Q → ℕ :=
  open Classical in
  if h : ∃ γ : Q → ℕ, γ ≤ α ∧ γ ≤ β ∧
      MvPolynomial.Generically k fun x : RepVar α ⊕ RepVar β → k ↦
        let P := (pairCoordsEquiv α β k).symm x
        (∀ f : homSpace P.1 P.2, vertexRank f ≤ γ) ∧
          ∃ f : homSpace P.1 P.2, vertexRank f = γ
  then h.choose else 0

omit [Fintype Q] [∀ i j : Q, Finite (i ⟶ j)] in
public theorem generalRank_le_left : generalRank α β k ≤ α := by
  classical
  unfold generalRank
  split
  · next h => exact h.choose_spec.1
  · exact bot_le

omit [Fintype Q] [∀ i j : Q, Finite (i ⟶ j)] in
public theorem generalRank_le_right : generalRank α β k ≤ β := by
  classical
  unfold generalRank
  split
  · next h => exact h.choose_spec.2.1
  · exact bot_le

omit [Fintype Q] in
/-- Schofield's Lemma 5.1: on a nonempty open of pairs, all morphisms have rank bounded
by the general rank, and one morphism attains that rank at every vertex simultaneously. -/
public theorem generically_generalRank [Finite Q] [Infinite k] :
    MvPolynomial.Generically k fun x : RepVar α ⊕ RepVar β → k ↦
      let P := (pairCoordsEquiv α β k).symm x
      (∀ f : homSpace P.1 P.2, vertexRank f ≤ generalRank α β k) ∧
        ∃ f : homSpace P.1 P.2, vertexRank f = generalRank α β k := by
  classical
  unfold generalRank
  rw [dite_eq_left (exists_general_rank (α := α) (β := β) (k := k))]
  exact (exists_general_rank (α := α) (β := β) (k := k)).choose_spec.2.2

omit [Fintype Q] [∀ i j : Q, Finite (i ⟶ j)] in
/-- A homomorphism has zero vertex rank exactly when it is zero. -/
public theorem vertexRank_eq_zero_iff {A : CoordRep k Q α} {B : CoordRep k Q β}
    (f : homSpace A B) : vertexRank f = 0 ↔ f = 0 := by
  constructor
  · intro h
    apply Subtype.ext
    funext i
    apply LinearMap.range_eq_bot.1
    exact Submodule.finrank_eq_zero.1 (congrFun h i)
  · rintro rfl
    funext i
    simp [vertexRank]

/-- The general rank is zero exactly when the generic Hom space is zero. -/
public theorem generalRank_eq_zero_iff [Infinite k] :
    generalRank α β k = 0 ↔ genericHom α β k = 0 := by
  obtain ⟨x, hR, hH⟩ :=
    ((generically_generalRank (α := α) (β := β) (k := k)).and
      (generically_homDimension_eq α β k)).exists_point
  change Module.finrank k (homSpace ((pairCoordsEquiv α β k).symm x).1
    ((pairCoordsEquiv α β k).symm x).2) = genericHom α β k at hH
  constructor
  · intro hγ
    have hzero : ∀ f : homSpace ((pairCoordsEquiv α β k).symm x).1
        ((pairCoordsEquiv α β k).symm x).2, f = 0 := by
      intro f
      exact (vertexRank_eq_zero_iff f).1 (le_antisymm (by simpa only [hγ] using hR.1 f) bot_le)
    exact hH.symm.trans
      (Module.finrank_zero_iff.2 ⟨fun f g ↦ (hzero f).trans (hzero g).symm⟩)
  · intro hhom
    have := Module.finrank_zero_iff.1 (hH.trans hhom)
    obtain ⟨f, hf⟩ := hR.2
    exact hf.symm.trans ((vertexRank_eq_zero_iff f).2 (Subsingleton.elim f 0))

omit [Fintype Q] in
/-- The kernel of a morphism of general rank gives a general subrepresentation of dimension
`α - γ`. This states `GeneralSub` unfolded, so it does not depend on its separate API module. -/
public theorem generalSub_sub_generalRank [Finite Q] [Infinite k] :
    MvPolynomial.Generically k fun y : RepVar α → k ↦
      HasSubrepOfDim ((arrowCoords α α k).symm y) (α - generalRank α β k) := by
  have hg := (generically_generalRank (α := α) (β := β) (k := k)).mono
    (fun x hx ↦ hx.2)
  apply hg.sum_elim.mono
  intro y hy
  obtain ⟨z, f, hf⟩ := hy.exists_point
  have he : ((pairCoordsEquiv α β k).symm (Sum.elim y z)).1 =
      (arrowCoords α α k).symm y := by
    apply (arrowCoords α α k).injective
    have hc := congrArg (fun x ↦ x ∘ Sum.inl)
      (coords_pairCoordsEquiv_symm (d := α) (e := β) (k := k) (Sum.elim y z))
    simpa only [coords, LinearEquiv.apply_symm_apply, Function.comp_def, Sum.elim_inl] using hc
  rw [← he]
  refine ⟨Subrep.ker f, fun i ↦ ?_⟩
  have hd := (f.val i).finrank_range_add_finrank_ker
  have hr := congrFun hf i
  change Module.finrank k (LinearMap.range (f.val i)) = generalRank α β k i at hr
  change Module.finrank k (LinearMap.ker (f.val i)) = α i - generalRank α β k i
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hr] at hd
  lia

omit [Fintype Q] in
/-- The image of a morphism of general rank is a general subrepresentation of the target.
Equivalently, a general target has a quotient of dimension `β - γ`. -/
public theorem generalSub_generalRank [Finite Q] [Infinite k] :
    MvPolynomial.Generically k fun y : RepVar β → k ↦
      HasSubrepOfDim ((arrowCoords β β k).symm y) (generalRank α β k) := by
  have hg := (generically_generalRank (α := α) (β := β) (k := k)).mono
    (fun x hx ↦ hx.2)
  obtain ⟨q, hq, hqr⟩ := hg
  have hswap : MvPolynomial.Generically k fun x : RepVar β ⊕ RepVar α → k ↦
      ∃ f : homSpace ((pairCoordsEquiv α β k).symm (x ∘ Sum.swap)).1
        ((pairCoordsEquiv α β k).symm (x ∘ Sum.swap)).2,
        vertexRank f = generalRank α β k := by
    refine ⟨MvPolynomial.rename Sum.swap q, ?_, ?_⟩
    · exact (MvPolynomial.rename_eq_zero_iff_of_injective q
        Sum.swap_leftInverse.injective).not.mpr hq
    · intro x hx
      apply hqr
      simpa only [MvPolynomial.eval_rename] using hx
  apply hswap.sum_elim.mono
  intro y hy
  obtain ⟨z, f, hf⟩ := hy.exists_point
  have he : ((pairCoordsEquiv α β k).symm (Sum.elim y z ∘ Sum.swap)).2 =
      (arrowCoords β β k).symm y := by
    apply (arrowCoords β β k).injective
    have hc := congrArg (fun x ↦ x ∘ Sum.inr)
      (coords_pairCoordsEquiv_symm (d := α) (e := β) (k := k)
        (Sum.elim y z ∘ Sum.swap))
    simpa only [coords, LinearEquiv.apply_symm_apply, Function.comp_def, Sum.swap,
      Sum.elim_inl, Sum.elim_inr] using hc
  rw [← he]
  exact ⟨Subrep.range f, congrFun hf⟩

end Quiver.RepSpace
