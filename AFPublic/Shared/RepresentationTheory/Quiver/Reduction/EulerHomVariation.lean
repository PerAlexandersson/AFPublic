/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableDecomposition
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerBookkeeping
import AFPublic.Shared.RepresentationTheory.Quiver.MarkedMap
import AFPublic.Shared.RepresentationTheory.Quiver.ExtPushforward
import AFPublic.Shared.LinearAlgebra.KernelVariation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Varying only the source against a fixed stable target

For the Euler case of King’s criterion (DW Theorem 2.41), choose a
source minimizing the dimension of Hom. Among all minimizing sources
and their morphisms, maximize the sum of the vertex ranks. Variation
gives a dimension inequality for the image subrepresentation.
-/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

open Module

variable {Q : Type} [Fintype Q] [Quiver.{0} Q]
  {a b : Q → ℕ}

private abbrev Vec (a : Q → ℕ) (i : Q) := Fin (a i) → ℂ

variable {A : CoordRep ℂ Q a} {B : CoordRep ℂ Q b}

private def cost (f : homSpace A B) : ℕ := ∑ i, finrank ℂ (LinearMap.ker (f.val i))

private def Optimal (f : homSpace A B) : Prop :=
  (∀ U : CoordRep ℂ Q a, finrank ℂ (homSpace A B) ≤ finrank ℂ (homSpace U B)) ∧
  ∀ (U : CoordRep ℂ Q a) (g : homSpace U B),
    finrank ℂ (homSpace U B) = finrank ℂ (homSpace A B) → cost f ≤ cost g

private theorem exists_optimal (a : Q → ℕ) (B : CoordRep ℂ Q b) :
    ∃ (A : CoordRep ℂ Q a) (f : homSpace A B), Optimal f := by
  classical
  have hn : ∃ n : ℕ, ∃ U : CoordRep ℂ Q a, finrank ℂ (homSpace U B) = n :=
    ⟨_, 0, rfl⟩
  obtain ⟨U, hu⟩ := Nat.find_spec hn
  have hm : ∃ m : ℕ, ∃ (A : CoordRep ℂ Q a) (f : homSpace A B),
      finrank ℂ (homSpace A B) = Nat.find hn ∧ cost f = m :=
    ⟨_, U, 0, hu, rfl⟩
  obtain ⟨A, f, ha, hf⟩ := Nat.find_spec hm
  refine ⟨A, f, fun V => ha.le.trans (Nat.find_min' hn ⟨V, rfl⟩), fun V g hg => ?_⟩
  exact hf.le.trans (Nat.find_min' hm ⟨V, g, hg.trans ha, rfl⟩)

private theorem Optimal.vary [∀ i j : Q, Finite (i ⟶ j)] {f : homSpace A B}
    (h : Optimal f) (ξ : CoordRep ℂ Q a) :
    ∃ g : VertexMaps ℂ Q (Vec a) (Vec b),
      (∀ i j e, homDifferential A B g i j e = (f.val j).comp (ξ i j e)) ∧
      ∀ i, ∀ u ∈ LinearMap.ker (f.val i), g i u ∈ LinearMap.range (f.val i) := by
  let : ∀ i j : Q, Fintype (i ⟶ j) := fun _ _ => Fintype.ofFinite _
  let D := homDifferential A B
  let P := homDifferential ξ (0 : CoordRep ℂ Q b)
  have he (t : ℂ) : D + t • P = homDifferential (A + t • ξ) B := by
    ext x i j e v
    simp [D, P, sub_eq_add_neg, add_assoc, add_comm]
  obtain ⟨g, hg, ht⟩ := LinearMap.exists_kernel_variation D P f.val f.property
    (X := Vec a) (Y := Vec b) (fun i => LinearMap.proj i)
    (fun t => by rw [he]; exact h.1 _) (by
      intro t z hz hmem
      rw [he] at hz hmem
      exact h.2 _ ⟨z, hmem⟩ hz)
  refine ⟨g, fun i j e => ?_, ht⟩
  have he' := congrFun (congrFun (congrFun hg i) j) e
  simpa [D, P, ← sub_eq_add_neg, sub_eq_zero] using he'

private abbrev Moving (f : homSpace A B) :=
  ∀ i, LinearMap.ker (markedArrowObstruction (f.val i) (f.val i))

private def movingMap (f : homSpace A B) :
    Moving f →ₗ[ℂ] VertexMaps ℂ Q (Vec a) (Vec b) :=
  LinearMap.pi fun i => (LinearMap.ker _).subtype.comp (LinearMap.proj i)

private theorem finrank_moving (f : homSpace A B) :
    let d := fun i => finrank ℂ ((Subrep.range f).carrier i)
    finrank ℂ (Moving f) = ∑ i, (a i * d i + d i * (b i - d i)) := by
  intro d
  unfold Moving
  rw [finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let M := markedArrowObstruction (f.val i) (f.val i)
  have he := M.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (markedArrowObstruction_surjective _ _),
    finrank_top, finrank_linearMap, finrank_linearMap] at he
  have hk := (f.val i).finrank_range_add_finrank_ker
  have hc := (LinearMap.range (f.val i)).finrank_quotient_add_finrank
  simp only [finrank_fintype_fun_eq_card, Fintype.card_fin] at he hk hc
  change finrank ℂ (LinearMap.ker M) = _
  change d i + _ = a i at hk
  change _ + d i = b i at hc
  have arith (x y r u v w : ℕ) (h : u * v + w = x * y) (hu : r + u = x)
      (hv : v + r = y) : w = x * r + r * (y - r) := by
    subst x y
    rw [Nat.add_sub_cancel]
    nlinarith
  exact arith _ _ _ _ _ _ he hk hc

private theorem Optimal.count [∀ i j : Q, Finite (i ⟶ j)]
    {f : homSpace A B} (h : Optimal f) (hf : f ≠ 0) :
    let R := Subrep.range f
    finrank ℂ (ArrowMaps ℂ Q (Vec a) (fun i => R.carrier i)) < finrank ℂ (Moving f) := by
  let : ∀ i j : Q, Fintype (i ⟶ j) := fun _ _ => Fintype.ofFinite _
  intro R
  let D := (homDifferential A B).comp (movingMap f)
  let L := arrowPostcomp (X := Vec a) R.inclusion
  have hi : Function.Injective L := by
    intro x y he
    funext i j e
    refine LinearMap.ext fun u ↦ ?_
    exact Subtype.ext (LinearMap.congr_fun (congrFun (congrFun (congrFun he i) j) e) u)
  have hle : LinearMap.range L ≤ LinearMap.range D := by
    rintro _ ⟨z, rfl⟩
    have hex (i j : Q) (e : i ⟶ j) :
        ∃ w : Vec a i →ₗ[ℂ] Vec a j, (f.val j).comp w = L z i j e := by
      obtain ⟨w, hw⟩ := Module.projective_lifting_property (f.val j).rangeRestrict
        (z i j e) (LinearMap.range_eq_top.mp (f.val j).range_rangeRestrict)
      exact ⟨w, LinearMap.ext fun u => congrArg Subtype.val (LinearMap.congr_fun hw u)⟩
    choose ξ hξ using hex
    obtain ⟨g, hg, ht⟩ := h.vary ξ
    have hm (i) : g i ∈ LinearMap.ker (markedArrowObstruction (f.val i) (f.val i)) := by
      rw [← range_markedArrowDifferential, mem_range_markedArrowDifferential]
      exact ht i
    exact ⟨fun i => ⟨g i, hm i⟩, funext fun i => funext fun j => funext fun e =>
      (hg i j e).trans (hξ i j e)⟩
  have hm (i) : f.val i ∈ LinearMap.ker (markedArrowObstruction (f.val i) (f.val i)) := by
    rw [← range_markedArrowDifferential, mem_range_markedArrowDifferential]
    exact fun x _ => ⟨x, rfl⟩
  let z : Moving f := fun i => ⟨f.val i, hm i⟩
  have hn : LinearMap.ker D ≠ ⊥ := by
    intro he
    have hz : z ∈ LinearMap.ker D := f.property
    rw [he, Submodule.mem_bot] at hz
    exact hf (Subtype.ext (congrArg (movingMap f) hz |>.trans (map_zero _)))
  have ht := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hi] at ht
  exact ht.trans_lt (by
    have hp : finrank ℂ (LinearMap.ker D) ≠ 0 := fun h => hn (Submodule.finrank_eq_zero.mp h)
    have hdim := D.finrank_range_add_finrank_ker
    lia)

variable [∀ i j : Q, Fintype (i ⟶ j)]

private theorem Optimal.image_weight {f : homSpace A B} (h : Optimal f) (hf : f ≠ 0) :
    let d := fun i => finrank ℂ ((Subrep.range f).carrier i)
    0 < weight (leftEulerWeight a) d + ∑ i, (d i : ℤ) * (↑(b i - d i) : ℤ) := by
  intro d
  have he := h.count hf
  rw [finrank_moving, Finset.sum_add_distrib] at he
  rw [weight_leftEulerWeight]
  have hw := eulerForm_eq_finrank_vertexMaps_sub_finrank_arrowMaps
    (k := ℂ) (V := Vec a) (W := fun i => (Subrep.range f).carrier i)
  rw [finrank_vertexMaps] at hw
  simp only [Vec, finrank_fintype_fun_eq_card, Fintype.card_fin] at hw
  rw [hw]
  simp only [← Nat.cast_mul, ← Nat.cast_sum]
  lia

omit [∀ i j : Q, Fintype (i ⟶ j)] in
private theorem Optimal.bot_of_zero {f : homSpace A B} (h : Optimal f) (hf : f = 0) :
    homSpace A B = ⊥ := by
  refine eq_bot_iff.mpr fun g hg ↦ ?_
  have he := h.2 A ⟨g, hg⟩ rfl
  rw [hf] at he
  have hc : cost (0 : homSpace A B) = ∑ i, a i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change finrank ℂ (LinearMap.ker (0 : Vec a i →ₗ[ℂ] Vec b i)) = a i
    rw [LinearMap.ker_zero, finrank_top]
    simp [Vec]
  rw [hc] at he
  have hr (i : Q) : finrank ℂ (LinearMap.range (g i)) + finrank ℂ (LinearMap.ker (g i)) =
      a i := by simpa using (g i).finrank_range_add_finrank_ker
  have hle (i : Q) (_ : i ∈ Finset.univ) : finrank ℂ (LinearMap.ker (g i)) ≤ a i :=
    by have := hr i; lia
  have hall := (Finset.sum_eq_sum_iff_of_le hle).mp ((Finset.sum_le_sum hle).antisymm he)
  change g = 0
  funext i
  apply LinearMap.range_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  have := hall i (Finset.mem_univ _)
  have := hr i
  lia

/-- At every scale exceeding the maximal sum of Grassmannian dimensions
the given stable target admits a perpendicular source. The target stays
fixed throughout the variation. -/
theorem exists_homSpace_bot_of_stable_euler (a : Q → ℕ) (B : CoordRep ℂ Q b)
    (hB : IsDimensionStable (leftEulerWeight a) B)
    (m : ℕ) (hm : ∑ i, b i ^ 2 / 4 < m) :
    ∃ A : CoordRep ℂ Q (m • a), homSpace A B = ⊥ := by
  obtain ⟨A, f, h⟩ := exists_optimal (m • a) B
  refine ⟨A, h.bot_of_zero ?_⟩
  by_contra hf
  let R := Subrep.range f
  let d := fun i => finrank ℂ (R.carrier i)
  have hd : d ≠ 0 := fun he ↦ hf (Subtype.ext (funext fun i ↦
    LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (congrFun he i))))
  have hi := h.image_weight hf
  have hw : weight (leftEulerWeight (m • a)) d = (m : ℤ) * weight (leftEulerWeight a) d := by
    rw [weight_leftEulerWeight, weight_leftEulerWeight]
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, eulerForm_mul_left]
  change 0 < weight (leftEulerWeight (m • a)) d + ∑ i, (d i : ℤ) * ↑(b i - d i) at hi
  rw [hw] at hi
  by_cases he : d = b
  · simp [he, hB.2.1] at hi
  have hneg := hB.2.2 d hd he ⟨R, fun _ => rfl⟩
  have hbudget : ∑ i, d i * (b i - d i) ≤ ∑ i, b i ^ 2 / 4 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdi : d i ≤ b i := by simpa using (R.carrier i).finrank_le
    have hsum : d i + (b i - d i) = b i := Nat.add_sub_of_le hdi
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    nlinarith [sq_nonneg ((d i : ℤ) - ↑(b i - d i))]
  have hl : (∑ i, (d i : ℤ) * ↑(b i - d i)) < (m : ℤ) := by
    exact_mod_cast hbudget.trans_lt hm
  have hneg' : weight (leftEulerWeight a) d ≤ -1 := by lia
  nlinarith

end Quiver.RepSpace.Reduction
