/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.MaximalSlopeQuotient
import Mathlib.Tactic

/-! # Strict decrease of the maximal slope key for a reverse extension -/

public section

namespace Quiver.RepSpace.MaximalSlopeSubrep

variable {k Q : Type*} [Field k] [Fintype Q] [Quiver Q]
  {V : Q → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, FiniteDimensional k (V i)] {A : RepSpace k Q V} {θ : Q → ℤ}
  {W : Q → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  [∀ i, FiniteDimensional k (W i)] {B : RepSpace k Q W}

variable (E : MaximalSlopeSubrep θ A)

private theorem full_image_of_key_le (K : Subrep B) (hK : K ≠ ⊥)
    (hkey : E.subrep.slopeKey θ ≤ K.slopeKey θ)
    (I : Subrep E.subrep.restrict) (L : Subrep E.subrep.quotient)
    (hd : ∀ i, I.dimensionVector i + L.dimensionVector i = K.dimensionVector i) :
    I = ⊤ ∧ L = ⊥ := by
  have hm : I.totalDimension + L.totalDimension = K.totalDimension := by
    simp only [Subrep.totalDimension, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hd i
  have hw : I.slopeDegree θ + L.slopeDegree θ = K.slopeDegree θ := by
    simp only [Subrep.slopeDegree, weight, ← Int.cast_add, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_add, ← Nat.cast_add, hd]
  have hs : (0 : ℚ) < K.totalDimension := by
    exact_mod_cast Nat.pos_of_ne_zero (K.totalDimension_eq_zero_iff.not.mpr hK)
  have he : E.slope * K.totalDimension =
      E.slope * I.totalDimension + E.slope * L.totalDimension := by
    rw [← hm, Nat.cast_add, mul_add]
  have hi := E.restriction_bound I
  have hk : E.slope = K.slopeRatio θ ∧ E.subrep.totalDimension ≤ K.totalDimension := by
    rcases Prod.Lex.toLex_le_toLex.mp hkey with hlt | heq
    · have hlt' := (lt_div_iff₀ hs).mp (show E.slope < K.slopeRatio θ from hlt)
      linarith [E.quotient_bound L]
    exact heq
  have hl : L = ⊥ := by
    by_contra hn
    have heq : K.slopeDegree θ = E.slope * K.totalDimension :=
      (div_eq_iff hs.ne').mp hk.1.symm
    linarith [E.quotient_strict L hn]
  refine ⟨?_, hl⟩
  have ht : (⊤ : Subrep E.subrep.restrict).totalDimension = E.subrep.totalDimension := by
    simp [Subrep.totalDimension, Subrep.dimensionVector]
  rw [hl, Subrep.totalDimension_bot, add_zero] at hm
  exact Subrep.eq_of_le_of_totalDimension_eq le_top
    (le_antisymm (Subrep.totalDimension_mono le_top) (ht.trans_le (hk.2.trans_eq hm.symm)))

/-- The projection of a subobject with at least the key of E is an
isomorphism whenever its kernel embeds in F. -/
theorem projection_bijective_of_key_le (K : Subrep B) (hK : K ≠ ⊥)
    (hkey : E.subrep.slopeKey θ ≤ K.slopeKey θ)
    (p : homSpace K.restrict E.subrep.restrict)
    (q : homSpace (Subrep.ker p).restrict E.subrep.quotient)
    (hq : ∀ i, Function.Injective (q.val i)) (i : Q) : Function.Bijective (p.val i) := by
  have hd (j : Q) : (Subrep.range q).dimensionVector j =
      (Subrep.ker p).dimensionVector j :=
    LinearMap.finrank_range_of_inj (hq j)
  obtain ⟨ht, hb⟩ := E.full_image_of_key_le K hK hkey (Subrep.range p) (Subrep.range q)
    (fun j => by rw [hd]; exact LinearMap.finrank_range_add_finrank_ker (p.val j))
  constructor
  · have hk : Subrep.ker p = ⊥ := by
      apply (Subrep.totalDimension_eq_zero_iff _).mp
      rw [← Subrep.totalDimension_eq_zero_iff] at hb
      simpa only [Subrep.totalDimension, hd] using hb
    exact LinearMap.ker_eq_bot.mp
      (congrArg (fun L : Subrep K.restrict => L.carrier i) hk)
  · exact LinearMap.range_eq_top.mp
      (congrArg (fun L : Subrep E.subrep.restrict => L.carrier i) ht)

/-- A reverse extension having a subobject of at least the original key
splits. The two projections are in arbitrary vertex coordinates. -/
theorem reverse_extension_mem_range_of_key_le
    (ξ : ArrowMaps k Q (fun i => E.subrep.carrier i) (fun i => V i ⧸ E.subrep.carrier i))
    (p : homSpace B E.subrep.restrict)
    (q : VertexMaps k Q W (fun i => V i ⧸ E.subrep.carrier i))
    (hinj : ∀ i x, p.val i x = 0 → q i x = 0 → x = 0)
    (hξ : ∀ i j (a : i ⟶ j) x,
      q j (B i j a x) = E.subrep.quotient i j a (q i x) + ξ i j a (p.val i x))
    (K : Subrep B) (hK : K ≠ ⊥) (hkey : E.subrep.slopeKey θ ≤ K.slopeKey θ) :
    ξ ∈ LinearMap.range (homDifferential E.subrep.restrict E.subrep.quotient) := by
  let P : homSpace K.restrict E.subrep.restrict :=
    ⟨fun i => (p.val i).comp (K.carrier i).subtype, (mem_homSpace _ _ _).mpr (by
      intro i j a
      apply LinearMap.ext
      exact fun x ↦ DFunLike.congr_fun ((mem_homSpace _ _ _).mp p.property i j a) x.val)⟩
  let T := Subrep.ker P
  let R : homSpace T.restrict E.subrep.quotient :=
    ⟨fun i => (q i).comp ((K.carrier i).subtype.comp (T.carrier i).subtype),
      (mem_homSpace _ _ _).mpr (by
        intro i j a
        ext x
        have hx : p.val i x.val.val = 0 := x.property
        have he := hξ i j a x.val.val
        rw [hx, map_zero, add_zero] at he
        exact he.symm)⟩
  have hR (i : Q) : Function.Injective (R.val i) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact Subtype.ext (Subtype.ext (hinj i x.val.val x.property hx))
  let e (i : Q) := LinearEquiv.ofBijective (P.val i)
    (E.projection_bijective_of_key_le K hK hkey P R hR i)
  let s (i : Q) := (K.carrier i).subtype.comp (e i).symm.toLinearMap
  have hs (i : Q) (x : E.subrep.carrier i) : p.val i (s i x) = x :=
    (e i).apply_symm_apply x
  have hcomm (i j : Q) (a : i ⟶ j) (x : E.subrep.carrier i) :
      s j (E.subrep.restrict i j a x) = B i j a (s i x) := by
    have hl : (e j).symm (E.subrep.restrict i j a x) =
        K.restrict i j a ((e i).symm x) := by
      apply (e j).injective
      rw [LinearEquiv.apply_symm_apply]
      have he := DFunLike.congr_fun ((mem_homSpace _ _ _).mp P.property i j a) ((e i).symm x)
      rwa [LinearMap.comp_apply, show P.val i ((e i).symm x) = x from hs i x] at he
    exact congrArg Subtype.val hl
  refine ⟨fun i => -((q i).comp (s i)), ?_⟩
  ext i j a x
  simp only [homDifferential_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.neg_apply, map_neg, hcomm, hξ, hs]
  abel

/-- The extension of the maximal-slope block by its quotient, expressed
in the ambient vertex spaces. A transverse nonzero block must represent
a nonzero class modulo the Hom differential. -/
@[expose] def IsNonsplitReverse (C : RepSpace k Q V) : Prop :=
  ∃ (ξ : ArrowMaps k Q (fun i => E.subrep.carrier i) (fun i => V i ⧸ E.subrep.carrier i))
    (p : homSpace C E.subrep.restrict)
    (q : VertexMaps k Q V (fun i => V i ⧸ E.subrep.carrier i)),
    (∀ i x, p.val i x = 0 → q i x = 0 → x = 0) ∧
    (∀ i j (a : i ⟶ j) x,
      q j (C i j a x) = E.subrep.quotient i j a (q i x) + ξ i j a (p.val i x)) ∧
    ξ ∉ LinearMap.range (homDifferential E.subrep.restrict E.subrep.quotient)

/-- The slope key drops strictly for every nonzero subobject of a
nonsplit reverse extension. -/
theorem key_lt_of_nonsplit_reverse {C : RepSpace k Q V} (hC : E.IsNonsplitReverse C)
    (K : Subrep C) (hK : K ≠ ⊥) : K.slopeKey θ < E.subrep.slopeKey θ := by
  obtain ⟨ξ, p, q, hinj, hξ, hn⟩ := hC
  exact lt_of_not_ge fun h => hn
    (E.reverse_extension_mem_range_of_key_le ξ p q hinj hξ K hK h)

/-- A nonempty support contains a semistable representation if it admits
a nonsplit reverse extension at each unstable point. The proof minimizes
the maximal slope key over the finite set of possible dimension vectors. -/
theorem exists_semistable_of_reverse_extensions (θ : Q → ℤ)
    (S : Set (RepSpace k Q V)) (hs : S.Nonempty)
    (hrev : ∀ A ∈ S, ¬ IsSemistable θ A → ∀ E : MaximalSlopeSubrep θ A,
      ∃ C ∈ S, E.IsNonsplitReverse C) :
    ∃ A ∈ S, IsSemistable θ A := by
  classical
  by_contra! h
  let D := ∀ i, Fin (Module.finrank k (V i) + 1)
  let dims (d : D) : Q → ℕ := fun i => (d i).val
  let t : Finset D := Finset.univ.filter fun d =>
    ∃ A ∈ S, ∃ E : MaximalSlopeSubrep θ A, E.subrep.dimensionVector = dims d
  have enc (A : RepSpace k Q V) (ha : A ∈ S) (E : MaximalSlopeSubrep θ A) :
      ∃ d ∈ t, E.subrep.dimensionVector = dims d := by
    let d : D := fun i => ⟨E.subrep.dimensionVector i,
      Nat.lt_succ_of_le (Submodule.finrank_le (E.subrep.carrier i))⟩
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, ha, E, rfl⟩, rfl⟩
  obtain ⟨A₀, ha₀⟩ := hs
  obtain ⟨E₀⟩ := exists_maximalSlopeSubrep_of_unstable θ (h A₀ ha₀)
  obtain ⟨d₀, hd₀, _⟩ := enc A₀ ha₀ E₀
  obtain ⟨d, hd, hmin⟩ :=
    t.exists_min_image (fun d => dimensionSlopeKey θ (dims d)) ⟨d₀, hd₀⟩
  obtain ⟨A, ha, E, he⟩ := (Finset.mem_filter.mp hd).2
  obtain ⟨C, hc, hC⟩ := hrev A ha (h A ha) E
  obtain ⟨L⟩ := exists_maximalSlopeSubrep_of_unstable θ (h C hc)
  obtain ⟨d', hd', hl⟩ := enc C hc L
  apply (E.key_lt_of_nonsplit_reverse hC L.subrep L.nonzero).not_ge
  rw [Subrep.slopeKey, Subrep.slopeKey, he, hl]
  exact hmin d' hd'

end Quiver.RepSpace.MaximalSlopeSubrep
