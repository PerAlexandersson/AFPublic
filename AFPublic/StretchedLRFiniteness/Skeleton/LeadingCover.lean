/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.DeterminantCover
public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.ConeRemainder
public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.MatrixPattern
public import AFPublic.Shared.RingTheory.MvPolynomial.LeadingLiftBasis
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeSurvival
import AFPublic.StretchedLRFiniteness.Skeleton.StabilityInterface
import AFPublic.Shared.Combinatorics.LatticePoints.EhrhartDegree
import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.Stretch
import AFPublic.StretchedLRFiniteness.Skeleton.FactorSplitRank
import AFPublic.StretchedLRFiniteness.Skeleton.GlobalSpanningAdapters
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegreeBound
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegree
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayAlgebraicDegree
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Reciprocity
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # From bounded leading lifts to uniform determinant covers -/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace Quiver.RepSpace.Reduction LittlewoodRichardson MvPolynomial

variable {Q : FiniteAcyclicQuiver} {b : Q.Vertex → ℕ} {χ : Q.Vertex → ℤ}
  {lam μ ν : YoungDiagram} {r B e : ℕ}

/-- An additive encoding of the LR patterns with actual sections up
to level `B`. The polynomial coordinates and order are the same in
every degree. -/
structure LeadingLifts (b : Q.Vertex → ℕ) (χ : Q.Vertex → ℤ) (r : ℕ)
    (lam μ ν : YoungDiagram) (B : ℕ) where
  σ : Type
  φ : MvPolynomial (RepVar b) ℂ →ₐ[ℂ] MvPolynomial σ ℂ
  order : MonomialOrder σ
  code : ℕ → (Fin (r + 1) × Fin r → ℤ) → (σ →₀ ℕ)
  inj : ∀ n : ℕ, 0 < n → Set.InjOn (code n) (lrLevel r lam μ ν n)
  add : ∀ i j : ℕ, 0 < i → 0 < j → ∀ x ∈ lrLevel r lam μ ν i,
    ∀ y ∈ lrLevel r lam μ ν j, code (i + j) (x + y) = code i x + code j y
  lift : ∀ n : ℕ, 0 < n → n ≤ B → ∀ x ∈ lrLevel r lam μ ν n,
    ∃ f ∈ semiInvariants ℂ b (n • χ), φ f ≠ 0 ∧ order.degree (φ f) = code n x

namespace LeadingLifts

variable (D : LeadingLifts b χ r lam μ ν B)
  (he : 0 < e) (heb : e ≤ B)
  (hs : ∀ n : ℕ, B < n → ∀ x ∈ lrLevel r lam μ ν n,
    ∃ y ∈ lrLevel r lam μ ν e, x - y ∈ lrLevel r lam μ ν (n - e))

include he heb hs in
private theorem extend (n : ℕ) (hn : 0 < n) (x) (hx : x ∈ lrLevel r lam μ ν n) :
    ∃ f ∈ semiInvariants ℂ b (n • χ), D.φ f ≠ 0 ∧ D.order.degree (D.φ f) = D.code n x ∧
      (B < n → f ∈ semiInvariants ℂ b (e • χ) * semiInvariants ℂ b ((n - e) • χ)) := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rcases le_or_gt n B with h | h
    · obtain ⟨f, hf, hf₀, hd⟩ := D.lift n hn h x hx
      exact ⟨f, hf, hf₀, hd, fun h' => False.elim (by lia)⟩
    obtain ⟨y, hy, hz⟩ := hs n h x hx
    obtain ⟨g, hg, hg₀, hdg⟩ := D.lift e he heb y hy
    obtain ⟨f, hf, hf₀, hdf, _⟩ := ih (n - e) (by lia) (by lia) (x - y) hz
    refine ⟨g * f, ?_, by rw [map_mul]; exact mul_ne_zero hg₀ hf₀, ?_,
      fun _ => Submodule.mul_mem_mul hg hf⟩
    · have hmem := mul_mem_semiInvariants hg hf
      rw [← add_smul, Nat.add_sub_of_le (by lia)] at hmem
      exact hmem
    · rw [map_mul, D.order.degree_mul hg₀ hf₀, hdg, hdf, ← D.add e (n - e) he (by lia) y hy _ hz,
        Nat.add_sub_of_le (by lia), add_sub_cancel]

variable (hcount : ∀ n : ℕ, 0 < n → (lrLevel r lam μ ν n).ncard =
  Module.finrank ℂ (semiInvariants ℂ b (n • χ)))

include D he heb hs hcount in
/-- The actual products span the complete space above the remainder bound. -/
theorem product_span (n : ℕ) (hn : B < n) :
    semiInvariants ℂ b (n • χ) =
      semiInvariants ℂ b (e • χ) * semiInvariants ℂ b ((n - e) • χ) := by
  classical
  let V := semiInvariants ℂ b (n • χ)
  let W := semiInvariants ℂ b (e • χ) * semiInvariants ℂ b ((n - e) • χ)
  let I := lrLevel r lam μ ν n
  let _ : Fintype I := ((lrPolytopeAt r lam μ ν).finite_intPoints (n := n) (by lia)).fintype
  let _ : Module.Finite ℂ V :=
    (Spanning.determinantalSpanning_charZero_of_acyclic b Q.increasing).finiteDimensional _
  choose f hf hf₀ hdeg hmem using fun x : I => D.extend he heb hs n (by lia) x.val x.property
  let g : I → V := fun x => ⟨f x, hf x⟩
  have hi : LinearIndependent ℂ g := by
    apply LinearIndependent.of_comp (D.φ.toLinearMap.comp V.subtype)
    apply D.order.linearIndependent_of_injective_degree (fun x => D.φ (f x)) hf₀
    intro x y heq
    apply Subtype.ext
    apply D.inj n (by lia) x.property y.property
    exact (hdeg x).symm.trans (heq.trans (hdeg y))
  have hc : Fintype.card I = Module.finrank ℂ V := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hcount n (by lia)
  apply le_antisymm
  · have hle : Submodule.span ℂ (Set.range g) ≤ W.comap V.subtype := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact hmem i hn
    rw [hi.span_eq_top_of_card_eq_finrank' hc] at hle
    exact fun x hx => hle (Submodule.mem_top : (⟨x, hx⟩ : V) ∈ ⊤)
  · apply Submodule.mul_le.mpr
    intro u hu v hv
    have h := mul_mem_semiInvariants hu hv
    rwa [← add_smul, Nat.add_sub_of_le (by lia)] at h

include D he heb hs hcount in
/-- A common bounded level covers the entire positive ray at every prime. -/
theorem rayOpen_iff (p : PrimeSpectrum (MvPolynomial (RepVar b) ℂ)) :
    p ∈ Moduli.rayOpen (k := ℂ) b χ ↔ ∃ s ∈ semiInvariants ℂ b (e • χ), s ∉ p.asIdeal := by
  rw [Moduli.mem_rayOpen_iff]
  constructor
  · rintro ⟨n, hn, s, hsn, hsp⟩
    by_contra! h
    apply hsp
    apply p.isPrime.mem_of_pow_mem (B + 1)
    have hm := pow_mem_semiInvariants hsn (B + 1)
    rw [← mul_smul, D.product_span he heb hs hcount _ (by nlinarith)] at hm
    exact Submodule.mul_induction_on hm (fun x hx y _ => p.asIdeal.mul_mem_right y (h x hx))
      (fun _ _ => p.asIdeal.add_mem)
  · rintro ⟨s, hs', hsp⟩
    exact ⟨e, he, s, hs', hsp⟩

end LeadingLifts
/-- Realize the reciprocal LR patterns in the target semi-invariants
up to a specified degree. The rank may include extra zero rows. -/
@[expose] def TargetLeadingLifts (p : Pair) (B : ℕ) : Prop :=
  ∃ T : LRTriple, LRRealization p T ∧ ∃ r : ℕ,
    T.lam.transpose.colLen 0 ≤ r ∧ T.mu.transpose.colLen 0 ≤ r ∧ T.nu.transpose.colLen 0 ≤ r ∧
    Nonempty (LeadingLifts p.target (eulerWeightLeft p.source) r
      T.lam.transpose T.mu.transpose T.nu.transpose B)

/-- Complete determinant spans give reciprocity even at zero coordinates. -/
theorem target_finrank_eq_circ {a : Q.Vertex → ℕ} (τ : AIdx a b ≃ VIdx a b) :
    Module.finrank ℂ (semiInvariants ℂ b (eulerWeightLeft a)) = circ ℂ a b := by
  rw [eulerWeightLeft_eq_coordLeftEulerWeight]
  have hDW := globalFactorDeterminantalSpanningInput_of_algebraicallyClosedSincere_input
    Spanning.algebraicallyClosedSincereSpanningInput
  obtain ⟨hs, ht⟩ := factorFixedDimensionSpanningInput_of_globalSpanning hDW Q
  exact (circ_eq_finrank_target_of_spans τ (hs a b τ) (ht a b τ)).symm

private theorem level_count (p : Pair) (hp : p.IsStableNegative) (T : LRTriple)
    (ht : LRRealization p T)
    (hl : T.lam.transpose.colLen 0 ≤ r) (hm : T.mu.transpose.colLen 0 ≤ r)
    (hn : T.nu.transpose.colLen 0 ≤ r) (n : ℕ) (h : 0 < n) :
    (lrLevel r T.lam.transpose T.mu.transpose T.nu.transpose n).ncard =
      Module.finrank ℂ (semiInvariants ℂ p.target (n • eulerWeightLeft p.source)) := by
  obtain ⟨τ⟩ := exists_schofieldIndex_nsmul hp.1.1 n
  have hw : coordLeftEulerWeight (n • p.source) = n • eulerWeightLeft p.source := by
    rw [coordLeftEulerWeight_nsmul]
    rfl
  change (lrPolytopeAt r T.lam.transpose T.mu.transpose T.nu.transpose).ehrhart n = _
  rw [ehrhart_lrPolytopeAt hl hm hn h, ← hw, ht.2 n h]
  rw [← eulerWeightLeft_eq_coordLeftEulerWeight]
  exact (target_finrank_eq_circ τ).symm

/-- Bounded lifts suffice for a uniform determinant cover in each
fixed reciprocal dimension and coefficient. -/
theorem exists_uniform_cover_of_leading_lifts {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    ∃ e B : ℕ, 0 < e ∧ e ≤ B ∧ ∀ p : Pair, p.IsStableNegative → p.coeff = k →
      p.targetDegree = d → TargetLeadingLifts p B →
      ∀ τ : AIdx (e • p.source) p.target ≃ VIdx (e • p.source) p.target,
        CoversRay τ (eulerWeightLeft p.source) := by
  classical
  obtain ⟨e, B, he, heb, hs⟩ := exists_uniform_lrLevel_subtraction hk d
  refine ⟨e, B, he, heb, ?_⟩
  rintro p hp hpk hpd ⟨T, ht, r, hl, hm, hn, ⟨D⟩⟩ τ w
  have hval : lrStretch T.lam.transpose T.mu.transpose T.nu.transpose 1 = k := by
    rw [ht.2 1 le_rfl, one_smul]
    exact hpk
  have hdim : lrDim T.lam.transpose T.mu.transpose T.nu.transpose = d := by
    obtain ⟨x, hx⟩ := ((pair_isStableNegative_iff_shared p).mp hp).2.2.2.1.exists_point
    have hw : coordLeftEulerWeight p.source = leftEulerWeight p.source :=
      funext fun i => coordLeftEulerWeight_eq_eulerForm p.source i
    rw [hw] at hx
    have hr : ReciprocalLRRealization p.source p.target T.lam T.mu T.nu := ht.2
    have hd := stable_reciprocal_lrDim_eq_eulerDegree_of_algebraicallyClosedSincere
      Spanning.algebraicallyClosedSincereSpanningInput p.quiver.increasing ⟨_, hx⟩ hr
    have hu := congrArg Int.toNat hd
    rw [Int.toNat_natCast] at hu
    exact hu.trans hpd
  have hw : eulerWeightLeft (e • p.source) = e • eulerWeightLeft p.source := by
    rw [eulerWeightLeft_eq_coordLeftEulerWeight, coordLeftEulerWeight_nsmul]
    rfl
  rw [D.rayOpen_iff he heb (hs _ _ _ r hl hm hn hval hdim) (level_count p hp T ht hl hm hn),
    ← hw, ← complete_target_span τ]
  constructor
  · rintro ⟨s, hs', hsw⟩
    by_contra! h
    have hle : Submodule.span ℂ (Set.range fun U => targetDeterminant τ U) ≤
        w.asIdeal.restrictScalars ℂ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨U, rfl⟩
      exact h U
    exact hsw (hle hs')
  · rintro ⟨U, hu⟩
    exact ⟨_, Submodule.subset_span ⟨U, rfl⟩, hu⟩

/-- Lifts up to a higher level also cover the smaller list of levels. -/
theorem TargetLeadingLifts.mono {p : Pair} {B C : ℕ} (h : TargetLeadingLifts p C) (hBC : B ≤ C) :
    TargetLeadingLifts p B := by
  obtain ⟨T, ht, r, hl, hm, hn, ⟨D⟩⟩ := h
  exact ⟨T, ht, r, hl, hm, hn, ⟨⟨D.σ, D.φ, D.order, D.code, D.inj, D.add,
    fun n h k => D.lift n h (k.trans hBC)⟩⟩⟩

/-- For sincere irreducible pairs with primitive target, a finite
range of leading lifts suffices for degree transfer. Both bounds are uniform over
the ranks, quivers, dimension vectors and LR realizations. -/
theorem source_bound_of_leading_lifts {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    ∃ B C : ℕ, ∀ p : Pair, p.IsStableNegative → Sincere p.source → Sincere p.target →
      PrimitiveDimension p.target → p.coeff = k → HasLRSubpairRealizations p →
      p.DetIrreducible → p.targetDegree ≤ d → TargetLeadingLifts p B → p.sourceDegree ≤ C := by
  classical
  choose e B he _ hc using fun i => exists_uniform_cover_of_leading_lifts hk i
  obtain ⟨C, hC⟩ := source_degree_le_cover_power hk d
  let I := Finset.range (d + 1)
  refine ⟨I.sup B, C * (I.sup e) ^ d + 2, ?_⟩
  intro p hp ha hb ht hpk hLR hi hd hl
  have hm : p.targetDegree ∈ I := Finset.mem_range.mpr (by lia)
  obtain ⟨τ⟩ := exists_schofieldIndex_nsmul hp.1.1 (e p.targetDegree)
  have hcov := hc p.targetDegree p hp hpk rfl (hl.mono (Finset.le_sup hm)) τ
  exact (hC p hp ha hb ht hpk hLR hi (by lia) _ (he _) τ hcov).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Finset.le_sup hm) d)) 2)

theorem leadingLifts_of_triangular
    (φ : MvPolynomial (RepVar b) ℂ →ₐ[ℂ] MvPolynomial (MatrixPair.Var r) ℂ)
    (hc : ∀ n : ℕ, 0 < n → n ≤ B → (lrLevel r lam μ ν n).ncard =
      Module.finrank ℂ (semiInvariants ℂ b (n • χ)))
    (hφ : ∀ n : ℕ, 0 < n → n ≤ B → ∀ f ∈ semiInvariants ℂ b (n • χ), f ≠ 0 →
      φ f ≠ 0 ∧ MatrixPair.Triangular (φ f) ∧
        MatrixPair.Weight (MonomialOrder.lex.degree (φ f)) lam μ ν n) :
    Nonempty (LeadingLifts b χ r lam μ ν B) := by
  refine ⟨⟨_, φ, MonomialOrder.lex, fun _ => MatrixPair.code, ?_, ?_, ?_⟩⟩
  · exact fun _ hn => MatrixPair.code_injOn hn
  · exact fun _ _ hi hj _ hx _ hy => MatrixPair.code_add hi hj hx hy
  intro n hn hB x hx
  let V := semiInvariants ℂ b (n • χ)
  let _ : Module.Finite ℂ V :=
    (Spanning.determinantalSpanning_charZero_of_acyclic b Q.increasing).finiteDimensional _
  obtain ⟨f, hf, he⟩ := MatrixPair.exists_leading_of_triangular
    (φ.toLinearMap.comp V.subtype) hn (hc n hn hB)
    (fun f hf => hφ n hn hB f.val f.property (fun he => hf (Subtype.ext he))) hx
  exact ⟨f.val, f.property, hf, he⟩

end StretchedLRFiniteness.Skeleton
