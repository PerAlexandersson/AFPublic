/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.DiagonalMixedPrime
import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma1
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GenericSmoothness
import AFPublic.Shared.RepresentationTheory.Quiver.LocalLemmaSelection
import Mathlib.Tactic
import AFPublic.Shared.LinearAlgebra.Matrix.BottomRowFactor
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GeneralRank
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Generically
import AFPublic.Shared.LinearAlgebra.Matrix.GenericRankZariski
import AFPublic.Shared.RepresentationTheory.Quiver.LocalCount
import AFPublic.Shared.RepresentationTheory.Quiver.FixedDivisor.ChartClosure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.FiberDimension
public import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Hypersurface
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ExtVanishing
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.MarkedChart

/-! # Mixed-prime simplicity of the universal Hom determinant -/

public section

noncomputable section

open AlgebraicGeometry

namespace StretchedLRFiniteness.Skeleton

/-- Freeze the free coordinates in the Cramer trivialization. The base need not be open.
The resulting single principal-open condition preserves the specified total-space open. -/
theorem relative_kernel_section {k σ m n : Type*} [Field k]
    [Finite m] [Fintype n] (P : Matrix m n (MvPolynomial σ k))
    (B : Set (σ → k)) (r : ℕ) (hr : ∀ x ∈ B, (evalMatrix P x).rank = r)
    {W : Set (σ ⊕ n → k)}
    (hW : @IsOpen _ (affineZariskiTopology k (σ ⊕ n)) W)
    {p : σ ⊕ n → k} (hp : p ∈ kernelBundleSet P B) (hpW : p ∈ W) :
    ∃ u : MvPolynomial σ k, MvPolynomial.eval (p ∘ Sum.inl) u ≠ 0 ∧
      ∀ x ∈ B, MvPolynomial.eval x u ≠ 0 →
        ∃ v : n → k, Sum.elim x v ∈ kernelBundleSet P B ∩ W := by
  classical
  let _ : TopologicalSpace (σ → k) := affineZariskiTopology k σ
  let _ : TopologicalSpace (σ ⊕ n → k) := affineZariskiTopology k (σ ⊕ n)
  obtain ⟨Δ, freeCols, num, hpΔ, _, hbij, _, hinv⟩ :=
    exists_local_trivialization_kernelBundleSet P B r hr hp.1
  let t : {j // j ∈ freeCols} → k := fun j ↦ p (Sum.inr j.1)
  let S : Set (σ → k) := B ∩ {x | MvPolynomial.eval x Δ ≠ 0}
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
  have hs_mem (x : S) : s x ∈ kernelBundleSet P B := by
    exact (hbij.mapsTo (show Sum.elim x.1 t ∈
      {q | q ∘ Sum.inl ∈ B ∧ MvPolynomial.eval (q ∘ Sum.inl) Δ ≠ 0} from
      ⟨x.2.1, x.2.2⟩)).1
  have hs_p : s ⟨p ∘ Sum.inl, hp.1, hpΔ⟩ = p := hinv p hp hpΔ
  obtain ⟨V, hV, hVS⟩ := isOpen_induced_iff.mp (hW.preimage hs)
  have hpV : p ∘ Sum.inl ∈ V := by
    have hmem : (⟨p ∘ Sum.inl, hp.1, hpΔ⟩ : S) ∈ s ⁻¹' W := by
      change s _ ∈ W
      rwa [hs_p]
    rw [← hVS] at hmem
    exact hmem
  obtain ⟨a, hpa, haV⟩ := exists_principalOpen_subset_of_isOpen hV hpV
  refine ⟨Δ * a, by simpa only [map_mul] using mul_ne_zero hpΔ hpa, ?_⟩
  intro x hx hxu
  rw [map_mul] at hxu
  have hxΔ : MvPolynomial.eval x Δ ≠ 0 := (mul_ne_zero_iff.mp hxu).1
  have hxa : MvPolynomial.eval x a ≠ 0 := (mul_ne_zero_iff.mp hxu).2
  let y : S := ⟨x, hx, hxΔ⟩
  have hyW : s y ∈ W := by
    change y ∈ s ⁻¹' W
    rw [← hVS]
    exact haV hxa
  refine ⟨(s y) ∘ Sum.inr, ?_⟩
  have he : Sum.elim x ((s y) ∘ Sum.inr) = s y := by
    ext (j | j) <;> rfl
  rw [he]
  exact ⟨hs_mem y, hyW⟩

section RelativeHomRank

open Quiver Quiver.RepSpace

variable {Q : Type} [Quiver Q] {k : Type} [Field k]
  {α β : Q → ℕ}

variable [Fintype Q] [∀ i j : Q, Finite (i ⟶ j)]

omit [Fintype Q] in
/-- A single principal open of an irreducible hypersurface has constant Hom dimension,
a simultaneous maximal rank vector, and an attaining morphism at every point. The rank
bound applies to every Hom, not only to a chosen section. -/
theorem genericallyOnZeros_maximalHomRank [Finite Q] [Infinite k] [IsAlgClosed k]
    {f : MvPolynomial (RepVar α ⊕ RepVar β) k} (hf : Irreducible f) :
    ∃ (h : ℕ) (γ : Q → ℕ), γ ≤ α ∧ γ ≤ β ∧
      MvPolynomial.GenericallyOnZeros f fun x ↦
        let R := (pairCoordsEquiv α β k).symm x
        Module.finrank k (homSpace R.1 R.2) = h ∧
          (∀ φ : homSpace R.1 R.2, vertexRank φ ≤ γ) ∧
          ∃ φ : homSpace R.1 R.2, vertexRank φ = γ := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : TopologicalSpace (RepVar α ⊕ RepVar β → k) := affineZariskiTopology k _
  let _ : TopologicalSpace (HomParam α β → k) := affineZariskiTopology k _
  let Z : Set (RepVar α ⊕ RepVar β → k) := {x | MvPolynomial.eval x f = 0}
  have hZ : IsIrreducible Z := MvPolynomial.isIrreducible_zeros hf
  let H := homDimension (d := α) (e := β) (k := k)
  have hH := isUpperSemicontinuousPoset_homDimension α β k
  have hfin := finite_homDimension_image α β k Z
  let h := genericMinValue H Z hZ hH hfin
  have hh := genericMinValue_spec hZ hH hfin
  obtain ⟨⟨V, hV, hVeq⟩, x₀, hx₀, hxH⟩ :=
    isOpen_inter_eq_min_of_isUpperSemicontinuousPoset hH hfin hh.1 hh.2
  have hxV : x₀ ∈ V := (hVeq ▸ (show x₀ ∈ {x ∈ Z | H x = h} from ⟨hx₀, hxH⟩)).2
  obtain ⟨a, hax₀, haV⟩ := exists_principalOpen_subset_of_isOpen hV hxV
  let B : Set (RepVar α ⊕ RepVar β → k) := Z ∩ {x | MvPolynomial.eval x a ≠ 0}
  have hB : IsIrreducible B := isIrreducible_affineZariski_inter_open hZ
    (isOpen_affineZariski_eval_ne_zero a) ⟨x₀, hx₀, hax₀⟩
  have hBH : ∀ x ∈ B, H x = h := by
    intro x hx
    exact (hVeq.symm ▸ (show x ∈ Z ∩ V from ⟨hx.1, haV hx.2⟩)).2
  let P := homDifferentialPoly α β k
  let r := Fintype.card (VIdx α β) - h
  have hr : ∀ x ∈ B, (evalMatrix P x).rank = r := by
    intro x hx
    have he := (evalMatrix P x).mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card] at he
    have hHx : Module.finrank k (LinearMap.ker (evalMatrix P x).mulVecLin) = h := by
      rw [← homDimension_eq_finrank_ker]
      exact hBH x hx
    change (evalMatrix P x).rank + _ = _ at he
    dsimp [r]
    lia
  let U := kernelBundleSet P B
  have hU : IsIrreducible U := isIrreducible_affineZariski_kernelBundleSet P B r hB hr
  let γ : Q → ℕᵒᵈ := genericMinValue rankAt U hU rankAt_semicontinuous (rankAt_finite U)
  have hγ := genericMinValue_spec hU rankAt_semicontinuous (rankAt_finite U)
  obtain ⟨⟨W, hW, hWeq⟩, hWne⟩ :=
    isOpen_inter_eq_min_of_isUpperSemicontinuousPoset rankAt_semicontinuous
      (rankAt_finite U) hγ.1 hγ.2
  obtain ⟨p, hpU, hpW⟩ := (show (U ∩ W).Nonempty from hWeq ▸ hWne)
  obtain ⟨b, hpb, hb⟩ := relative_kernel_section P B r hr hW hpU hpW
  have hgen : MvPolynomial.GenericallyOnZeros f fun x ↦
      let R := (pairCoordsEquiv α β k).symm x
      Module.finrank k (homSpace R.1 R.2) = h ∧
        (∀ φ : homSpace R.1 R.2, vertexRank φ ≤ (γ : Q → ℕ)) ∧
        ∃ φ : homSpace R.1 R.2, vertexRank φ = (γ : Q → ℕ) := by
    refine ⟨a * b, ?_, ?_⟩
    · intro hd
      obtain ⟨q, hq⟩ := hd
      have hz : MvPolynomial.eval (p ∘ Sum.inl) (a * b) = 0 := by
        rw [hq, map_mul, hpU.1.1, zero_mul]
      exact (mul_ne_zero hpU.1.2 hpb) (by simpa only [map_mul] using hz)
    · intro x hfx hxab
      rw [map_mul, mul_ne_zero_iff] at hxab
      have hxB : x ∈ B := ⟨hfx, hxab.1⟩
      obtain ⟨z, hzU, hzW⟩ := hb x hxB hxab.2
      refine ⟨hBH x hxB, ?_, ?_⟩
      · intro φ
        have hmem : Sum.elim x (vertexCoords α β k φ.val) ∈ U :=
          ⟨hxB, (kernelPoint_iff x _).2 (by simpa only [Function.comp_def, Sum.elim_inr,
            LinearEquiv.symm_apply_apply] using φ.property)⟩
        have hle := hγ.2 _ hmem
        rwa [rankAt_vertexCoords (k := k)] at hle
      · let φ : homSpace ((pairCoordsEquiv α β k).symm x).1
            ((pairCoordsEquiv α β k).symm x).2 :=
          ⟨(vertexCoords α β k).symm z, (kernelPoint_iff x z).1 hzU.2⟩
        refine ⟨φ, ?_⟩
        have hz : Sum.elim x z ∈ U ∩ W := ⟨hzU, hzW⟩
        rw [← hWeq] at hz
        have he : rankAt (Sum.elim x z) = γ := hz.2
        have hφ : rankAt (Sum.elim x z) = vertexRank φ := by
          simpa only [φ, LinearEquiv.apply_symm_apply] using rankAt_vertexCoords φ x
        exact hφ.symm.trans he
  obtain ⟨x, _, _, _, φ, hφ⟩ := hgen.exists hf
  exact ⟨h, γ, hφ ▸ vertexRank_le_left φ, hφ ▸ vertexRank_le_right φ, hgen⟩

end RelativeHomRank

section MixedDominance

variable {σ τ : Type} {f : MvPolynomial (σ ⊕ τ) ℂ}

private theorem mixed_not_dvd_target (hmix : JointMixed f)
    {b : MvPolynomial τ ℂ} (hb : b ≠ 0) :
    ¬ f ∣ MvPolynomial.rename Sum.inr b := by
  intro hd
  have hu : IsUnit (MvPolynomial.genericRight
      (MvPolynomial.rename Sum.inr b : MvPolynomial (σ ⊕ τ) ℂ)) := by
    rw [MvPolynomial.genericRight_rename_inr]
    apply IsUnit.map MvPolynomial.C
    exact isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb)
  exact hmix.1 (isUnit_of_dvd_unit (map_dvd MvPolynomial.genericRight hd) hu)

/-- A property of general targets holds at general points of every mixed hypersurface. -/
theorem genericallyOnZeros_target_of_jointMixed (hmix : JointMixed f)
    {P : (τ → ℂ) → Prop} (hP : MvPolynomial.Generically ℂ P) :
    MvPolynomial.GenericallyOnZeros f fun x ↦ P (x ∘ Sum.inr) := by
  obtain ⟨b, hb, hPb⟩ := hP
  refine ⟨MvPolynomial.rename Sum.inr b, mixed_not_dvd_target hmix hb, ?_⟩
  intro x _ hxb
  apply hPb
  simpa only [MvPolynomial.eval_rename] using hxb

/-- The analogous source assertion, including an additional arbitrary principal-open
condition on the hypersurface through `GenericallyOnZeros.and`. -/
theorem genericallyOnZeros_source_of_jointMixed (hmix : JointMixed f)
    {P : (σ → ℂ) → Prop} (hP : MvPolynomial.Generically ℂ P) :
    MvPolynomial.GenericallyOnZeros f fun x ↦ P (x ∘ Sum.inl) := by
  obtain ⟨a, ha, hPa⟩ := hP
  have hflip : JointMixed (MvPolynomial.rename Sum.swap f) := by
    refine ⟨hmix.2, ?_⟩
    have hswap : (Sum.swap ∘ Sum.swap : σ ⊕ τ → σ ⊕ τ) = id := by
      funext i
      cases i <;> rfl
    simpa only [MvPolynomial.rename_rename, hswap, MvPolynomial.rename_id,
      AlgHom.id_apply] using hmix.1
  refine ⟨MvPolynomial.rename Sum.inl a, ?_, ?_⟩
  · intro hd
    apply mixed_not_dvd_target hflip ha
    simpa only [MvPolynomial.rename_rename, Function.comp_def, Sum.swap_inl] using
      map_dvd (MvPolynomial.rename (R := ℂ) Sum.swap) hd
  · intro x _ hxa
    apply hPa
    simpa only [MvPolynomial.eval_rename] using hxa

end MixedDominance

section ResidualDimensions

open Quiver Quiver.RepSpace

variable {Q : FiniteAcyclicQuiver} {α β γ : Q.Vertex → ℕ}

/-- Relative rank selection on a mixed component gives both general subdimensions.
The two generic coordinate properties are intersected on the hypersurface before choosing
a point, so no independence assertion about an arbitrary point of the divisor is used. -/
theorem generalSub_of_relativeHomRank
    {f : MvPolynomial (RepVar α ⊕ RepVar β) ℂ} (hf : Irreducible f)
    (hmix : JointMixed f)
    (hgen : MvPolynomial.GenericallyOnZeros f fun x ↦
      ∃ φ : homSpace ((pairCoordsEquiv α β ℂ).symm x).1
        ((pairCoordsEquiv α β ℂ).symm x).2, vertexRank φ = γ) :
    GeneralSub ℂ (α - γ) α ∧ GeneralSub ℂ γ β := by
  have hsrc := genericallyOnZeros_source_of_jointMixed hmix
    (generically_forall_hasSubrepOfDim_imp_generalSub (k := ℂ) α)
  have htgt := genericallyOnZeros_target_of_jointMixed hmix
    (generically_forall_hasSubrepOfDim_imp_generalSub (k := ℂ) β)
  obtain ⟨x, _, ⟨φ, hφ⟩, hsource, htarget⟩ :=
    (hgen.and hf.prime (hsrc.and hf.prime htgt)).exists hf
  have hA : ((pairCoordsEquiv α β ℂ).symm x).1 =
      (arrowCoords α α ℂ).symm (x ∘ Sum.inl) := rfl
  have hB : ((pairCoordsEquiv α β ℂ).symm x).2 =
      (arrowCoords β β ℂ).symm (x ∘ Sum.inr) := rfl
  constructor
  · apply hsource
    rw [← hA]
    refine ⟨Subrep.ker φ, fun i ↦ ?_⟩
    have hd := (φ.val i).finrank_range_add_finrank_ker
    have hr := congrFun hφ i
    change Module.finrank ℂ (LinearMap.range (φ.val i)) = γ i at hr
    change Module.finrank ℂ (LinearMap.ker (φ.val i)) = α i - γ i
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hr] at hd
    lia
  · apply htarget
    rw [← hB]
    exact ⟨Subrep.range φ, congrFun hφ⟩

/-- The residual generic Ext vanishes, and its Euler pairing is nonnegative. This step
only uses the relative rank selection, marginal dominance, and generic Ext monotonicity. -/
theorem residual_genericExt_eq_zero_of_relativeHomRank
    {f : MvPolynomial (RepVar α ⊕ RepVar β) ℂ} (hf : Irreducible f)
    (hmix : JointMixed f)
    (hgen : MvPolynomial.GenericallyOnZeros f fun x ↦
      ∃ φ : homSpace ((pairCoordsEquiv α β ℂ).symm x).1
        ((pairCoordsEquiv α β ℂ).symm x).2, vertexRank φ = γ)
    (hExt : genericExt α β ℂ = 0) :
    genericExt (α - γ) (β - γ) ℂ = 0 ∧
      0 ≤ eulerForm Q.Vertex (fun i ↦ ((α - γ) i : ℤ))
        (fun i ↦ ((β - γ) i : ℤ)) := by
  obtain ⟨hsource, htarget⟩ := generalSub_of_relativeHomRank hf hmix hgen
  have hquot : genericExt α (β - γ) ℂ = 0 :=
    Nat.eq_zero_of_le_zero ((genericExt_quotient_le_of_generalSub (α := α) htarget).trans_eq hExt)
  obtain ⟨hzero, he⟩ :=
    eulerForm_eq_genericHom_of_generalSub_of_genericExt_eq_zero hsource hquot
  exact ⟨hzero, he ▸ Int.natCast_nonneg _⟩

end ResidualDimensions

section SaturatedChart

open Quiver Quiver.RepSpace MvPolynomial

variable {Q : FiniteAcyclicQuiver} {e γ c : Q.Vertex → ℕ}

/-- The selected relative all-Hom rank yields a saturated principal open of the full marked
chart. Its image has precisely the given irreducible hypersurface as closure. -/
theorem exists_saturated_mixedChart
    {f : MvPolynomial (RepVar (e + γ) ⊕ RepVar (γ + c)) ℂ}
    (hf : Irreducible f) (hγ : γ ≠ 0) (hHom0 : genericHom (e + γ) (γ + c) ℂ = 0)
    {h : ℕ} (hgen : GenericallyOnZeros f fun x ↦
      let R := (pairCoordsEquiv (e + γ) (γ + c) ℂ).symm x
      Module.finrank ℂ (homSpace R.1 R.2) = h ∧
        (∀ φ : homSpace R.1 R.2, vertexRank φ ≤ γ) ∧
        ∃ φ : homSpace R.1 R.2, vertexRank φ = γ) :
    ∃ q : MvPolynomial (MarkedVar e γ c) ℂ, q ≠ 0 ∧
      let T := {x | eval x q ≠ 0}
      (∀ x ∈ T, eval x (markedDet e γ c ℂ) ≠ 0) ∧
      (∀ x, eval x (markedDet e γ c ℂ) ≠ 0 →
        markedMap x ∈ markedMap '' T → x ∈ T) ∧
      (∀ x ∈ T, eval (markedMap x) f = 0 ∧ homDimension (markedMap x) = h ∧
        ∀ φ : homSpace ((pairCoordsEquiv (e + γ) (γ + c) ℂ).symm (markedMap x)).1
          ((pairCoordsEquiv (e + γ) (γ + c) ℂ).symm (markedMap x)).2, vertexRank φ ≤ γ) ∧
      @closure _ (affineZariskiTopology ℂ _) (markedMap '' T) = {x | eval x f = 0} := by
  classical
  let _ : TopologicalSpace (RepVar (e + γ) ⊕ RepVar (γ + c) → ℂ) :=
    affineZariskiTopology ℂ _
  let _ : TopologicalSpace (MarkedVar e γ c → ℂ) := affineZariskiTopology ℂ _
  obtain ⟨u, hfu, hu⟩ := hgen
  let Z := {x | eval x f = 0}
  let U := Z ∩ {x | eval x u ≠ 0}
  let O := {x : MarkedVar e γ c → ℂ | eval x (markedDet e γ c ℂ) ≠ 0}
  have hUne : U.Nonempty := by
    obtain ⟨x, hfx, hux⟩ := (show GenericallyOnZeros f (fun x ↦ eval x u ≠ 0) from
      ⟨u, hfu, fun _ _ h ↦ h⟩).exists hf
    exact ⟨x, hfx, hux⟩
  have hZdense : Z ⊆ closure U := subset_closure_inter_of_isPreirreducible_of_isOpen
    (MvPolynomial.isIrreducible_zeros hf).isPreirreducible
    (isOpen_affineZariski_eval_ne_zero u) hUne
  have hUrank : U ⊆ rankLocus (k := ℂ) (e + γ) (γ + c) γ := by
    intro x hx
    exact (hu x hx.1 hx.2).2.2
  have hcharts := rankChartClosure (k := ℂ) (Q := Q.Vertex) e γ c
  have hOne : O.Nonempty := by
    let p : MarkedPt e γ c ℂ := ⟨0, 0, fun _ ↦ 1, 0, 0, 0, 0, 0⟩
    refine ⟨markedPtEquiv.symm p, ?_⟩
    change eval (markedPtEquiv.symm p) (markedDet e γ c ℂ) ≠ 0
    rw [eval_markedDet, markedPtEquiv.apply_symm_apply]
    simp [p]
  have hOi : IsIrreducible O := isIrreducible_affineZariski_open_nonempty
    (isOpen_affineZariski_eval_ne_zero _) hOne
  have heval : (fun x j ↦ aeval x (markedPoly e γ c ℂ j)) = markedMap :=
    funext fun x ↦ funext (eval_markedPoly x)
  have hφ : Continuous (markedMap (e := e) (γ := γ) (c := c) (R := ℂ)) := by
    rw [← heval]
    exact continuous_affineZariski_poly _
  have hclO : closure (markedMap '' O) = Z := by
    have hi := isIrreducible_affineZariski_image_poly (markedPoly e γ c ℂ) hOi
    rw [heval] at hi
    have hdom : Z ⊆ closure (markedMap '' O) :=
      hZdense.trans ((closure_mono hUrank).trans_eq hcharts)
    apply (MvPolynomial.eq_or_eq_univ_of_isIrreducible_of_zeros_subset hf
      isClosed_closure hi.closure hdom).resolve_right
    rw [← hcharts]
    exact closure_rankLocus_ne_univ hγ hHom0
  let q := markedDet e γ c ℂ * aeval (markedPoly e γ c ℂ) u
  let T := {x : MarkedVar e γ c → ℂ | eval x q ≠ 0}
  have hT (x : MarkedVar e γ c → ℂ) :
      x ∈ T ↔ x ∈ O ∧ eval (markedMap x) u ≠ 0 := by
    simp only [T, q, Set.mem_ofPred_eq, map_mul, mul_ne_zero_iff]
    rw [← aeval_eq_eval, comp_aeval_apply, ← heval]
    rfl
  have hTne : T.Nonempty := by
    obtain ⟨y, hyZ, hyu⟩ := hUne
    have hycl : y ∈ closure (markedMap '' O) := hclO.symm ▸ hyZ
    obtain ⟨z, hzu, x, hxO, rfl⟩ := mem_closure_iff.mp hycl
      {z | eval z u ≠ 0} (isOpen_affineZariski_eval_ne_zero u) hyu
    exact ⟨x, (hT x).mpr ⟨hxO, hzu⟩⟩
  have hq : q ≠ 0 := by
    obtain ⟨x, hx⟩ := hTne
    intro hz
    exact hx (by simp [hz])
  have hTo : IsOpen T := isOpen_affineZariski_eval_ne_zero q
  have hTdense : Dense T := dense_affineZariski_of_isOpen_nonempty hTo hTne
  have hclT : closure (markedMap '' T) = Z := by
    apply le_antisymm
    · rw [← hclO]
      exact closure_mono (Set.image_mono fun x hx ↦ ((hT x).mp hx).1)
    · rw [← hclO]
      apply closure_minimal _ isClosed_closure
      rintro _ ⟨x, _, rfl⟩
      exact image_closure_subset_closure_image hφ
        ⟨x, hTdense.closure_eq.symm ▸ Set.mem_univ x, rfl⟩
  refine ⟨q, hq, ?_, ?_, ?_, hclT⟩
  · intro x hx
    exact ((hT x).mp hx).1
  · intro x hx ⟨y, hy, hxy⟩
    apply (hT x).mpr
    exact ⟨hx, hxy ▸ ((hT y).mp hy).2⟩
  · intro x hx
    have hxO := ((hT x).mp hx).1
    have hxf : eval (markedMap x) f = 0 := by
      have hxcl := subset_closure (Set.mem_image_of_mem markedMap hxO)
      rw [hclO] at hxcl
      exact hxcl
    exact ⟨hxf, (hu _ hxf ((hT x).mp hx).2).1,
      (hu _ hxf ((hT x).mp hx).2).2.1⟩

/-- The saturated chart count on a mixed hypersurface forces Hom dimension at most one.
We use the additive fibre-dimension inequality directly, avoiding a choice of a natural
number for the hypersurface's Krull dimension. -/
theorem homDimension_le_one_of_saturated_mixedChart
    {f : MvPolynomial (RepVar (e + γ) ⊕ RepVar (γ + c)) ℂ}
    (hf : Irreducible f) {h : ℕ} (q : MvPolynomial (MarkedVar e γ c) ℂ) (hq : q ≠ 0)
    (hmarked : ∀ x, eval x q ≠ 0 → eval x (markedDet e γ c ℂ) ≠ 0)
    (hsaturated : ∀ x, eval x (markedDet e γ c ℂ) ≠ 0 →
      markedMap x ∈ markedMap '' {x | eval x q ≠ 0} → eval x q ≠ 0)
    (hmax : ∀ x, eval x q ≠ 0 →
      ∀ φ : homSpace ((pairCoordsEquiv (e + γ) (γ + c) ℂ).symm (markedMap x)).1
        ((pairCoordsEquiv (e + γ) (γ + c) ℂ).symm (markedMap x)).2, vertexRank φ ≤ γ)
    (hHom : ∀ x, eval x q ≠ 0 → homDimension (markedMap x) = h)
    (hcl : @closure _ (affineZariskiTopology ℂ _)
      (markedMap '' {x | eval x q ≠ 0}) = {x | eval x f = 0})
    (hbalance : eulerForm Q.Vertex (fun i ↦ ((e + γ) i : ℤ))
      (fun i ↦ ((γ + c) i : ℤ)) = 0)
    (hE : 0 ≤ eulerForm Q.Vertex (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ))) : h ≤ 1 := by
  let T := {x : MarkedVar e γ c → ℂ | aeval x q ≠ 0}
  have hTeq : T = {x | eval x q ≠ 0} := by simp only [T, aeval_eq_eval]
  have heval : (fun x j ↦ aeval x (markedPoly e γ c ℂ j)) = markedMap :=
    funext fun x ↦ funext (eval_markedPoly x)
  have hb := ringKrullDim_quotient_image_poly_basicOpen_add_le_of_fiber_ge
    (markedPoly e γ c ℂ) hq (c := h)
  rw [heval] at hb
  have hfiber : ∀ y ∈ markedMap '' T, (h : WithBot ℕ∞) ≤ @topologicalKrullDim
      {x : MarkedVar e γ c → ℂ // x ∈ T ∧ markedMap x = y}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (MarkedVar e γ c))) := by
    rintro y ⟨x, hx, rfl⟩
    have hxq : eval x q ≠ 0 := by simpa only [T, Set.mem_ofPred_eq, aeval_eq_eval] using hx
    let A := ((pairCoordsEquiv (e + γ) (γ + c) ℂ).symm (markedMap x)).1
    let B := ((pairCoordsEquiv (e + γ) (γ + c) ℂ).symm (markedMap x)).2
    have hcoord : coords A B = markedMap x := coords_pairCoordsEquiv_symm _
    have hstd : ∃ φ : homSpace A B, IsStdMarked φ.val := by
      apply (mem_image_markedMap_iff A B).mp
      exact ⟨x, hmarked x hxq, hcoord.symm⟩
    have hd := finrank_homSpace_le_fiber_dimension_on_stratum T A B
      (hmax x hxq) hstd (fun z hz ↦ hmarked z
        (by simpa only [T, Set.mem_ofPred_eq, aeval_eq_eval] using hz))
      (fun z hz hzy ↦ by
        have hzq := hsaturated z hz ⟨x, hxq, (hzy.trans hcoord).symm⟩
        simpa only [T, Set.mem_ofPred_eq, aeval_eq_eval] using hzq)
    have hh : Module.finrank ℂ (homSpace A B) = h := hHom x hxq
    rwa [hh, hcoord] at hd
  have hb' := hb hfiber
  have hI : vanishingIdeal ℂ (markedMap '' T) = Ideal.span {f} := by
    rw [← vanishingIdeal_zariskiClosure, ← closure_affineZariski_eq_zariskiClosure,
      hTeq, hcl, MvPolynomial.vanishingIdeal_zeroLocus_span_singleton hf]
  have hdim := congrArg
    (fun I : Ideal (MvPolynomial (RepVar (e + γ) ⊕ RepVar (γ + c)) ℂ) ↦
      ringKrullDim (MvPolynomial (RepVar (e + γ) ⊕ RepVar (γ + c)) ℂ ⧸ I)) hI
  rw [hdim] at hb'
  have hd := MvPolynomial.ringKrullDim_quotient_span_singleton_add_one
    hf.ne_zero hf.not_isUnit
  have hb1 := add_le_add hb' (le_refl (1 : WithBot ℕ∞))
  rw [add_right_comm _ (h : WithBot ℕ∞), hd] at hb1
  have hnat : Fintype.card (RepVar (e + γ) ⊕ RepVar (γ + c)) + h ≤
      Fintype.card (MarkedVar e γ c) + 1 := by
    have hn : Nat.card (RepVar (e + γ) ⊕ RepVar (γ + c)) + h ≤
        Nat.card (MarkedVar e γ c) + 1 := by exact_mod_cast hb1
    simpa only [Nat.card_eq_fintype_card] using hn
  have hint : (Fintype.card (RepVar (e + γ) ⊕ RepVar (γ + c)) : ℤ) + h ≤
      Fintype.card (MarkedVar e γ c) + 1 := by exact_mod_cast hnat
  have hcard := card_markedVar (e := e) (γ := γ) (c := c)
  rw [hbalance, add_zero] at hcard
  rw [Fintype.card_sum, Nat.cast_add] at hint
  lia

end SaturatedChart

section ActualResidual

open Quiver Quiver.RepSpace Matrix

variable {Q : FiniteAcyclicQuiver} {e γ c : Q.Vertex → ℕ}

private theorem graphLinear_injective {a b : ℕ} (C : Matrix (Fin b) (Fin a) ℂ) :
    Function.Injective (graphLinear C) := by
  intro x y h
  funext r
  exact (graphLinear_apply_inl C x r).symm.trans
    ((congrFun h (finSumFinEquiv (.inl r))).trans (graphLinear_apply_inl C y r))

/-- The factorization `[1;R] M [S,1]`, including the flattening equivalences. -/
theorem marked_vertexHom_eq_graph (p : MarkedPt e γ c ℂ) (i : Q.Vertex) :
    p.vertexHom i = (graphLinear (p.R' i)).comp
      ((Matrix.toLin' (p.M i)).comp (graphQuotientLinear (-p.S i))) := by
  rw [graphLinear, graphQuotientLinear, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul]
  simp only [neg_neg, MarkedPt.vertexHom, MarkedPt.hom]
  congr 1
  rw [Matrix.mul_assoc, Matrix.submatrix_mul _ _ finSumFinEquiv.symm id
    finSumFinEquiv.symm Function.bijective_id,
    Matrix.submatrix_mul (p.M i) _ id id finSumFinEquiv.symm Function.bijective_id,
    Matrix.submatrix_id_id]

/-- The actual kernel and image of the marked morphism are the two displayed graphs. -/
theorem marked_ker_range_graph (p : MarkedPt e γ c ℂ)
    (hp : ∀ i, (p.M i).det ≠ 0) :
    (∀ i, (Subrep.ker p.toHom).carrier i = graphSubmodule (-p.S i)) ∧
      ∀ i, (Subrep.range p.toHom).carrier i = graphSubmodule (p.R' i) := by
  constructor
  · intro i
    change LinearMap.ker (p.vertexHom i) = _
    rw [marked_vertexHom_eq_graph]
    rw [LinearMap.ker_comp_of_ker_eq_bot _
      (LinearMap.ker_eq_bot.mpr (graphLinear_injective _))]
    rw [LinearMap.ker_comp_of_ker_eq_bot _
      (LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hp i)))))]
    exact ker_graphQuotientLinear _
  · intro i
    change LinearMap.range (p.vertexHom i) = _
    rw [marked_vertexHom_eq_graph]
    have hsurj : Function.Surjective
        ((Matrix.toLin' (p.M i)).comp (graphQuotientLinear (-p.S i))) :=
      (Matrix.mulVec_surjective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hp i)))).comp
          (graphQuotientLinear_surjective _)
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)]
    rfl

/-- Independent source and target charts identify actual residual Ext with the free
kernel and cokernel blocks. This transports actual representations, rather than only
comparing dimension vectors. -/
noncomputable def marked_residualExtEquiv (p : MarkedPt e γ c ℂ)
    (hp : ∀ i, (p.M i).det ≠ 0) :
    extSpace (Subrep.ker p.toHom).restrict (Subrep.range p.toHom).quotient ≃ₗ[ℂ]
      extSpace (fun i j a ↦ Matrix.toLin' (p.AK i j a))
        (fun i j a ↦ Matrix.toLin' (p.BC i j a)) := by
  let K := Subrep.ker p.toHom
  let I := Subrep.range p.toHom
  obtain ⟨hK, hI⟩ := marked_ker_range_graph p hp
  let g (i : Q.Vertex) : (Fin (e i) → ℂ) →ₗ[ℂ] K.carrier i :=
    (graphLinear (-p.S i)).codRestrict _ fun z ↦ by
      rw [hK i]
      exact ⟨z, rfl⟩
  have hg (i : Q.Vertex) : Function.Bijective (g i) := by
    constructor
    · intro z z' hz
      exact graphLinear_injective _ (congrArg Subtype.val hz)
    · intro z
      have hz : (z : Fin ((e + γ) i) → ℂ) ∈ graphSubmodule (-p.S i) := by
        rw [← hK i]
        exact z.property
      obtain ⟨v, hv⟩ := hz
      exact ⟨v, Subtype.ext hv⟩
  let s (i : Q.Vertex) : (Fin (e i) → ℂ) ≃ₗ[ℂ] K.carrier i :=
    LinearEquiv.ofBijective (g i) (hg i)
  have hker (i : Q.Vertex) : LinearMap.ker (graphQuotientLinear (p.R' i)) =
      I.carrier i := (ker_graphQuotientLinear _).trans (hI i).symm
  let t (i : Q.Vertex) : ((Fin ((γ + c) i) → ℂ) ⧸ I.carrier i) ≃ₗ[ℂ]
      (Fin (c i) → ℂ) :=
    (Submodule.quotEquivOfEq _ _ (hker i).symm).trans
      ((graphQuotientLinear (p.R' i)).quotKerEquivOfSurjective
        (graphQuotientLinear_surjective _))
  have hs (i j : Q.Vertex) (a : i ⟶ j) (z : Fin (e i) → ℂ) :
      K.restrict i j a (s i z) = s j (Matrix.toLin' (p.AK i j a) z) := by
    apply Subtype.ext
    have hb := chartMap_comp_graphLinear (chartPtEquiv.symm p.srcPt) i j a
    have he := DFunLike.congr_fun hb z
    change p.srcRep i j a (graphLinear (-p.S i) z) =
      graphLinear (-p.S j) (Matrix.toLin' (p.AK i j a) z)
    exact he
  refine Quiver.RepSpace.extSpaceEquiv K.restrict I.quotient
    (fun i j a ↦ Matrix.toLin' (p.AK i j a))
    (fun i j a ↦ Matrix.toLin' (p.BC i j a))
    (fun i ↦ (s i).symm) t (fun i j a z ↦ ?_) (fun i j a z ↦ ?_)
  · apply (s j).injective
    rw [LinearEquiv.apply_symm_apply, ← hs, LinearEquiv.apply_symm_apply]
  · obtain ⟨z, rfl⟩ := (I.carrier i).mkQ_surjective z
    change Matrix.toLin' (p.BC i j a) (graphQuotientLinear (p.R' i) z) =
      graphQuotientLinear (p.R' j) (p.tgtRep i j a z)
    have hb := chartMap_comp_graphQuotientLinear (chartPtEquiv.symm p.tgtPt) i j a
    exact (DFunLike.congr_fun hb z).symm

/-- Intersect the saturated principal open with the pullback of a generic residual Ext
open. The latter is imposed only after the saturated dimension count. -/
theorem exists_actualResidual_ext_zero
    (q : MvPolynomial (MarkedVar e γ c) ℂ) (hq : q ≠ 0)
    (hmarked : ∀ x, MvPolynomial.eval x q ≠ 0 →
      MvPolynomial.eval x (markedDet e γ c ℂ) ≠ 0)
    (hExt : genericExt e c ℂ = 0) :
    ∃ x : MarkedVar e γ c → ℂ, MvPolynomial.eval x q ≠ 0 ∧
      Subsingleton (extSpace (Subrep.ker (markedPtEquiv x).toHom).restrict
        (Subrep.range (markedPtEquiv x).toHom).quotient) := by
  classical
  obtain ⟨b, hb, hbe⟩ := generically_extDimension_eq e c ℂ
  have hinj : Function.Injective (markedResidualIdx (e := e) (γ := γ) (c := c)) := by
    intro a b hab
    cases a <;> cases b <;> simp_all [markedResidualIdx]
  have hb' : (MvPolynomial.rename (markedResidualIdx (e := e) (γ := γ) (c := c)) b) ≠ 0 :=
    (MvPolynomial.rename_eq_zero_iff_of_injective b hinj).not.mpr hb
  obtain ⟨x, hx⟩ := (show MvPolynomial.Generically ℂ
    (fun x ↦ MvPolynomial.eval x
      (q * MvPolynomial.rename (markedResidualIdx (e := e) (γ := γ) (c := c)) b) ≠ 0) from
        ⟨_, mul_ne_zero hq hb', fun _ h ↦ h⟩).exists_point
  rw [map_mul, mul_ne_zero_iff] at hx
  refine ⟨x, hx.1, ?_⟩
  let p : MarkedPt e γ c ℂ := markedPtEquiv x
  have hp : ∀ i, (p.M i).det ≠ 0 := by
    have hm := hmarked x hx.1
    rw [eval_markedDet] at hm
    exact fun i ↦ (Finset.prod_ne_zero_iff.mp hm) i (Finset.mem_univ _)
  have hxb : MvPolynomial.eval (markedResidualMap x) b ≠ 0 := by
    simpa only [MvPolynomial.eval_rename, markedResidualMap] using hx.2
  have he := (hbe (markedResidualMap x) hxb).trans hExt
  change Module.finrank ℂ (extSpace
    (fun i j a ↦ Matrix.toLin' (p.AK i j a))
    (fun i j a ↦ Matrix.toLin' (p.BC i j a))) = 0 at he
  let := Module.finrank_zero_iff.mp he
  exact (marked_residualExtEquiv p hp).injective.subsingleton

end ActualResidual

section DeterminantLine

open Polynomial

/-- Specialization to the affine line with initial point `x` and direction `v`. -/
@[expose] def polynomialLine {σ : Type} (x v : σ → ℂ) :
    MvPolynomial σ ℂ →+* ℂ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i ↦ Polynomial.C (x i) + X * Polynomial.C (v i))

private theorem polynomialLine_constant {σ : Type} (x v : σ → ℂ)
    (P : MvPolynomial σ ℂ) :
    constantCoeff (polynomialLine x v P) = MvPolynomial.eval x P := by
  have he : constantCoeff.comp (polynomialLine x v) = MvPolynomial.eval x := by
    ext <;> simp [polynomialLine]
  exact DFunLike.congr_fun he P

/-- A repeated factor has zero linear coefficient along every line starting on its zero
set. This avoids any conversion between directional and coordinate partial derivatives. -/
theorem coeff_polynomialLine_eq_zero_of_square_dvd {σ : Type}
    {f P : MvPolynomial σ ℂ} (hdiv : f * f ∣ P) (x v : σ → ℂ)
    (hx : MvPolynomial.eval x f = 0) : (polynomialLine x v P).coeff 1 = 0 := by
  obtain ⟨H, rfl⟩ := hdiv
  have hf0 : (polynomialLine x v f).coeff 0 = 0 := by
    exact (polynomialLine_constant x v f).trans hx
  simp only [map_mul, Polynomial.mul_coeff_one, Polynomial.mul_coeff_zero,
    hf0, zero_mul, mul_zero, add_zero]

open Quiver Quiver.RepSpace Matrix

variable {Q : FiniteAcyclicQuiver} {α β : Q.Vertex → ℕ}

open Classical in
private theorem diffMatrix_mulVec_vertexCoords
    (A : CoordRep ℂ Q.Vertex α) (B : CoordRep ℂ Q.Vertex β)
    (v : VertexMaps ℂ Q.Vertex (fun i ↦ Fin (α i) → ℂ) (fun i ↦ Fin (β i) → ℂ)) :
    (diffMatrix A B).mulVec (vertexCoords α β ℂ v) =
      arrowCoords α β ℂ (homDifferential A B v) := by
  have hm : (diffMatrix A B).mulVecLin =
      ((arrowCoords α β ℂ).toLinearMap.comp (homDifferential A B)).comp
        (vertexCoords α β ℂ).symm.toLinearMap := Matrix.toLin'_toMatrix' _
  change (diffMatrix A B).mulVecLin (vertexCoords α β ℂ v) = _
  rw [hm]
  simp

open Classical in
/-- The universal Hom matrix is linear in the two representation coordinate blocks. -/
theorem polynomialLine_homDifferentialPoly
    (A dA : CoordRep ℂ Q.Vertex α) (B dB : CoordRep ℂ Q.Vertex β) :
    (homDifferentialPoly α β ℂ).map (polynomialLine (coords A B) (coords dA dB)) =
      (diffMatrix A B).map Polynomial.C +
        (X : ℂ[X]) • (diffMatrix dA dB).map Polynomial.C := by
  classical
  apply Matrix.ext
  intro a z
  simp only [diffMatrix, coordinateDifferential_eq]
  simp [homDifferentialPoly, diffMatrixPoly,
    LinearMap.toMatrix'_apply, matrixDifferential, polynomialLine,
    Pi.single_apply, coords, arrowCoords, apply_ite]
  have hadd (p : Prop) [Decidable p] (a b : ℂ[X]) :
      (if p then a + b else 0) = (if p then a else 0) + (if p then b else 0) := by
    split_ifs <;> simp
  simp only [hadd, Finset.sum_add_distrib]
  simp only [mul_sub, Finset.mul_sum, mul_ite, mul_zero]
  simp only [mul_comm]
  ring

open Classical in
private theorem determinantPolynomial_eq_det_homDifferentialPoly
    (τ : AIdx α β ≃ VIdx α β) :
    determinantPolynomial τ = ((homDifferentialPoly α β ℂ).submatrix id τ).det := by
  classical
  rw [determinantPolynomial, schofieldDetPoly, homDifferentialPoly]
  have he := (MvPolynomial.map (Int.castRingHom ℂ)).map_det
    ((diffMatrixPoly α β).submatrix id τ)
  change _ = (((diffMatrixPoly α β).submatrix id τ).map
    (MvPolynomial.map (Int.castRingHom ℂ))).det at he
  simpa only [Matrix.submatrix_map] using he

open Classical in
/-- C7's variation gives a line on which the actual determinant has nonzero linear term.
Combined with the repeated-factor line lemma, this excludes multiplicity two at the point. -/
theorem not_square_dvd_determinant_of_hom_one_ext_ker_coker_zero
    (τ : AIdx α β ≃ VIdx α β)
    (A : CoordRep ℂ Q.Vertex α) (B : CoordRep ℂ Q.Vertex β)
    (hHom : Module.finrank ℂ (homSpace A B) = 1)
    (φ : homSpace A B)
    (hExt : Subsingleton (extSpace (Subrep.ker φ).restrict (Subrep.range φ).quotient))
    {f : MvPolynomial (RepVar α ⊕ RepVar β) ℂ} (hfx : MvPolynomial.eval (coords A B) f = 0) :
    ¬ f * f ∣ determinantPolynomial τ := by
  classical
  have hrange : LinearMap.range (homDifferential A B) ≠ ⊤ := by
    intro htop
    have hr := (homDifferential A B).finrank_range_add_finrank_ker
    have hv := (vertexCoords α β ℂ).finrank_eq
    have ha := (arrowCoords α β ℂ).finrank_eq
    have hc := Fintype.card_congr τ
    rw [htop, finrank_top] at hr
    rw [Module.finrank_fintype_fun_eq_card] at hv ha
    change _ + Module.finrank ℂ (homSpace A B) = _ at hr
    lia
  obtain ⟨δ, hδ⟩ := exists_marked_variation_outside_range φ hExt hrange
  let D := (diffMatrix A B).submatrix id τ
  let E := (diffMatrix δ.1 δ.2).submatrix id τ
  let v := vertexCoords α β ℂ φ.val ∘ τ
  have hD (M : CoordRep ℂ Q.Vertex α) (N : CoordRep ℂ Q.Vertex β)
      (z : AIdx α β → ℂ) :
      ((diffMatrix M N).submatrix id τ).mulVec z =
        (diffMatrix M N).mulVec (z ∘ τ.symm) := by
    simpa only [Function.comp_id] using Matrix.submatrix_mulVec_equiv (diffMatrix M N) z id τ
  have hDv : D.mulVec v = 0 := by
    rw [hD]
    have he : v ∘ τ.symm = vertexCoords α β ℂ φ.val := by
      ext i
      simp [v]
    rw [he, diffMatrix_mulVec_vertexCoords]
    exact (arrowCoords α β ℂ).map_eq_zero_iff.mpr φ.property
  have hEv : E.mulVec v ∉ LinearMap.range D.mulVecLin := by
    rintro ⟨z, hz⟩
    apply hδ
    let w := (vertexCoords α β ℂ).symm (z ∘ τ.symm)
    refine ⟨w, ?_⟩
    apply (arrowCoords α β ℂ).injective
    change D.mulVec z = E.mulVec v at hz
    rw [hD, hD] at hz
    have he : v ∘ τ.symm = vertexCoords α β ℂ φ.val := by
      ext i
      simp [v]
    rw [he, diffMatrix_mulVec_vertexCoords] at hz
    have hw := diffMatrix_mulVec_vertexCoords A B w
    rw [LinearEquiv.apply_symm_apply] at hw
    exact hw.symm.trans hz
  have hr : D.rank + 1 = Fintype.card (AIdx α β) := by
    have hn := (homDifferential A B).finrank_range_add_finrank_ker
    have hd : D.rank = (diffMatrix A B).rank :=
      Matrix.rank_submatrix (diffMatrix A B) (Equiv.refl _) τ
    rw [hd, rank_diffMatrix]
    have hv := (vertexCoords α β ℂ).finrank_eq
    rw [Module.finrank_fintype_fun_eq_card] at hv
    change _ + Module.finrank ℂ (homSpace A B) = _ at hn
    rw [hHom] at hn
    exact hn.trans (hv.trans (Fintype.card_congr τ).symm)
  have hcoeff := Matrix.coeff_det_add_X_smul_ne_zero_of_corank_one D E hr v hDv hEv
  intro hdiv
  have hz := coeff_polynomialLine_eq_zero_of_square_dvd hdiv
    (coords A B) (coords δ.1 δ.2) hfx
  apply hcoeff
  rw [determinantPolynomial_eq_det_homDifferentialPoly,
    (polynomialLine _ _).map_det] at hz
  have hm : (((homDifferentialPoly α β ℂ).submatrix id τ).map
      (polynomialLine (coords A B) (coords δ.1 δ.2))) =
        D.map Polynomial.C + (X : ℂ[X]) • E.map Polynomial.C := by
    have he := polynomialLine_homDifferentialPoly A δ.1 B δ.2
    exact congrArg (fun M ↦ M.submatrix id τ) he
  exact hm ▸ hz

end DeterminantLine

section Assembly

open Quiver Quiver.RepSpace

variable {Q : FiniteAcyclicQuiver} {α β : Q.Vertex → ℕ}

private theorem eval_determinantPolynomial (τ : AIdx α β ≃ VIdx α β)
    (A : CoordRep ℂ Q.Vertex α) (B : CoordRep ℂ Q.Vertex β) :
    MvPolynomial.eval (coords A B) (determinantPolynomial τ) = schofieldDet τ A B := by
  rw [schofieldDet_eq_aeval, determinantPolynomial, MvPolynomial.eval_map]
  rfl

/-- Every mixed irreducible factor of a nonzero square universal Hom determinant has
multiplicity one. No parent reducedness, sincerity, primitivity, or DW spanning is needed. -/
theorem mixedPrimeSimple_of_determinant_ne_zero
    (τ : AIdx α β ≃ VIdx α β) (hdet : determinantPolynomial τ ≠ 0)
    {f : MvPolynomial (RepVar α ⊕ RepVar β) ℂ} (hf : Irreducible f)
    (hmix : JointMixed f) (hfdet : f ∣ determinantPolynomial τ) :
    ¬ f * f ∣ determinantPolynomial τ := by
  classical
  have hbalance : eulerForm Q.Vertex (fun i ↦ (α i : ℤ)) (fun i ↦ (β i : ℤ)) = 0 := by
    rw [← card_VIdx_sub_card_AIdx]
    have he := Fintype.card_congr τ
    exact sub_eq_zero.mpr (congrArg (fun n : ℕ ↦ (n : ℤ)) he.symm)
  have hHom0 : genericHom α β ℂ = 0 := by
    obtain ⟨x, hx⟩ := (show MvPolynomial.Generically ℂ
      (fun x ↦ MvPolynomial.eval x (determinantPolynomial τ) ≠ 0) from
        ⟨_, hdet, fun _ h ↦ h⟩).exists_point
    let A := ((pairCoordsEquiv α β ℂ).symm x).1
    let B := ((pairCoordsEquiv α β ℂ).symm x).2
    have hAB : homSpace A B = ⊥ := by
      apply (schofieldDet_ne_zero_iff τ A B).mp
      rw [← eval_determinantPolynomial, coords_pairCoordsEquiv_symm]
      exact hx
    have hle := genericHom_le A B
    rw [hAB, finrank_bot] at hle
    exact Nat.eq_zero_of_le_zero hle
  have hExt0 : genericExt α β ℂ = 0 := by
    have he := genericHom_sub_genericExt α β ℂ
    rw [hHom0, hbalance] at he
    lia
  obtain ⟨h, γ, hγα, hγβ, hgen⟩ := genericallyOnZeros_maximalHomRank hf
  obtain ⟨x₀, hx₀, hdim, hmax, φ₀, hφ₀⟩ := hgen.exists hf
  have hsing : homSpace ((pairCoordsEquiv α β ℂ).symm x₀).1
      ((pairCoordsEquiv α β ℂ).symm x₀).2 ≠ ⊥ := by
    intro hbot
    have hn := (schofieldDet_ne_zero_iff τ _ _).mpr hbot
    apply hn
    rw [← eval_determinantPolynomial, coords_pairCoordsEquiv_symm]
    obtain ⟨g, hg⟩ := hfdet
    rw [hg, map_mul, hx₀, zero_mul]
  have hhpos : 0 < h := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact hsing (Submodule.finrank_eq_zero.mp (hdim.trans hz))
  have hγ : γ ≠ 0 := by
    intro hzero
    have hall : ∀ φ : homSpace ((pairCoordsEquiv α β ℂ).symm x₀).1
        ((pairCoordsEquiv α β ℂ).symm x₀).2, φ = 0 := by
      intro φ
      apply (vertexRank_eq_zero_iff φ).mp
      apply le_antisymm
      · simpa only [hzero] using hmax φ
      · exact bot_le
    have : Subsingleton (homSpace ((pairCoordsEquiv α β ℂ).symm x₀).1
        ((pairCoordsEquiv α β ℂ).symm x₀).2) :=
      ⟨fun φ ψ ↦ (hall φ).trans (hall ψ).symm⟩
    have hd0 := Module.finrank_zero_of_subsingleton
      (R := ℂ) (M := homSpace ((pairCoordsEquiv α β ℂ).symm x₀).1
        ((pairCoordsEquiv α β ℂ).symm x₀).2)
    lia
  have hres := residual_genericExt_eq_zero_of_relativeHomRank hf hmix
    (hgen.mono fun _ hx ↦ hx.2.2) hExt0
  obtain ⟨e, he⟩ : ∃ e : Q.Vertex → ℕ, α = e + γ :=
    ⟨α - γ, funext fun i ↦ (Nat.sub_add_cancel (hγα i)).symm⟩
  obtain ⟨c, hc⟩ : ∃ c : Q.Vertex → ℕ, β = γ + c :=
    ⟨β - γ, (add_sub_dim_eq hγβ).symm⟩
  subst α
  subst β
  have hsube : e + γ - γ = e := by ext i; simp
  have hsubc : γ + c - γ = c := by ext i; simp
  rw [hsube, hsubc] at hres
  obtain ⟨q, hq, hmarked, hsaturated, hqprop, hcl⟩ :=
    exists_saturated_mixedChart hf hγ hHom0 hgen
  have hle := homDimension_le_one_of_saturated_mixedChart hf q hq hmarked hsaturated
    (fun x hx ↦ (hqprop x hx).2.2) (fun x hx ↦ (hqprop x hx).2.1) hcl hbalance hres.2
  have hh : h = 1 := by lia
  obtain ⟨x, hx, hactual⟩ := exists_actualResidual_ext_zero q hq hmarked hres.1
  let p : MarkedPt e γ c ℂ := markedPtEquiv x
  have hcoords : coords p.srcRep p.tgtRep = markedMap x := by
    simpa only [p, Equiv.symm_apply_apply] using p.coords_srcRep_tgtRep
  have hH : Module.finrank ℂ (homSpace p.srcRep p.tgtRep) = 1 := by
    rw [← homDimension_coords, hcoords, (hqprop x hx).2.1, hh]
  apply not_square_dvd_determinant_of_hom_one_ext_ker_coker_zero τ
    p.srcRep p.tgtRep hH p.toHom hactual
  rw [hcoords]
  exact (hqprop x hx).1

/-- Every reduced determinant inherits mixed-prime simplicity from its nonzero universal
matrix determinant, independently of its gcd normalization. -/
theorem ReducedDeterminant.mixedPrimeSimple (P : ReducedDeterminant α β) :
    P.MixedPrimeSimple := by
  intro f hf hmix hfdet
  exact mixedPrimeSimple_of_determinant_ne_zero P.indexing
    P.determinantPolynomial_ne_zero hf hmix hfdet

/-- The diagonal mixed-prime input is discharged by the universal determinant theorem. -/
theorem supportedDiagonalMixedPrimeSimplicityInput :
    SupportedDiagonalMixedPrimeSimplicityInput := by
  intro p _hp D t P
  exact P.mixedPrimeSimple

end Assembly

end StretchedLRFiniteness.Skeleton
