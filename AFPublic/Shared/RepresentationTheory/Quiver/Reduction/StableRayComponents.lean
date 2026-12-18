/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayPoles
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Hypersurface
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayBurnside
import AFPublic.Shared.LinearAlgebra.FilteredPropagation
import AFPublic.Shared.LinearAlgebra.TransitiveRankOne
import Mathlib.Tactic

/-! # Propagation along the components of a source determinant -/

public section

namespace Quiver.RepSpace.Reduction

open MvPolynomial

variable {k Q : Type} [Field k] [IsAlgClosed k] [Quiver.{0} Q] [Fintype Q]
  [∀ i j : Q, Fintype (i ⟶ j)] [DecidableEq Q] [∀ i j : Q, DecidableEq (i ⟶ j)]
  {a b : Q → ℕ}

/-- The sum of the target vertex spaces. -/
abbrev TargetTotal (k : Type) {Q : Type} (b : Q → ℕ) := ∀ i : Q, Fin (b i) → k

local notation "V" => TargetTotal k b

omit [IsAlgClosed k] in
private theorem block_polynomial (τ : AIdx a b ≃ VIdx a b) (B : CoordRep k Q b)
    (c : VertexCopy a) (d : ArrowCopy a) (x : V) (L : V →ₗ[k] k) :
    ∃ p : MvPolynomial (RepVar a) k, ∀ U : CoordRep k Q a,
      eval (arrowCoords a a k U) p = L (adjugateBlock τ U B c d x) :=
  exists_adjugate_numerator τ B (Pi.single d (x (arrowCopyVertex d))) c
    (L.comp (LinearMap.single k (fun i => Fin (b i) → k) c.1))

omit [IsAlgClosed k] in
private theorem block_proportional (τ : AIdx a b ≃ VIdx a b) (B : CoordRep k Q b)
    (U : CoordRep k Q a) (hu : schofieldDet τ U B = 0)
    (c : VertexCopy a) (d : ArrowCopy a) (x : V) (h : adjugateBlock τ U B c d x ≠ 0)
    (c' : VertexCopy a) (d' : ArrowCopy a) (y : V) :
    ∃ t : k, adjugateBlock τ U B c' d' y = t • adjugateBlock τ U B c' d x := by
  let Y : ∀ i : ArrowCopy a, Fin (b (arrowCopyVertex i)) → k :=
    Pi.single d (x (arrowCopyVertex d))
  let Z : ∀ i : ArrowCopy a, Fin (b (arrowCopyVertex i)) → k :=
    Pi.single d' (y (arrowCopyVertex d'))
  let T (v : VertexCopy a) := (LinearMap.single k (fun i => Fin (b i) → k) v.1).comp
    (LinearMap.proj (φ := fun w : VertexCopy a => Fin (b w.1) → k) v)
  have hn : copyAdjugate τ U B Y ≠ 0 := by
    intro hz
    exact h (show T c (copyAdjugate τ U B Y) = 0 by rw [hz, map_zero])
  obtain ⟨t, ht⟩ := copyAdjugate_proportional τ U B hu Y Z hn
  exact ⟨t, (congrArg (T c') ht).trans (map_smul (T c') _ _)⟩

/-- All outputs of adjugate blocks over a chosen component. -/
@[expose] def componentOutputs (τ : AIdx a b ≃ VIdx a b) (B : CoordRep k Q b)
    (f : MvPolynomial (RepVar a) k) : Set V :=
  {z | ∃ (U : CoordRep k Q a), eval (arrowCoords a a k U) f = 0 ∧
    ∃ c d x, adjugateBlock τ U B c d x = z}

/-- If one block acts nontrivially at one point of an irreducible
component, its input generates all outputs on the component. -/
theorem componentOutputs_subset (τ : AIdx a b ≃ VIdx a b) (B : CoordRep k Q b)
    (f : MvPolynomial (RepVar a) k) (hf : Irreducible f)
    (hd : ∀ U : CoordRep k Q a, eval (arrowCoords a a k U) f = 0 → schofieldDet τ U B = 0)
    (U : CoordRep k Q a) (hu : eval (arrowCoords a a k U) f = 0)
    (c : VertexCopy a) (d : ArrowCopy a) (x : V) (h : adjugateBlock τ U B c d x ≠ 0)
    (K : Submodule k V)
    (hK : ∀ W : CoordRep k Q a, schofieldDet τ W B = 0 →
      ∀ j, adjugateBlock τ W B j d x ∈ K) :
    componentOutputs τ B f ⊆ (K : Set V) := by
  obtain ⟨L, hl, _⟩ := Submodule.exists_le_ker_of_notMem
    (show adjugateBlock τ U B c d x ∉ (⊥ : Submodule k V) from h)
  obtain ⟨p, hp⟩ := block_polynomial τ B c d x L
  rintro _ ⟨W, hw, j, l, y, rfl⟩
  by_contra hn
  obtain ⟨M, hm, hM⟩ := Submodule.exists_le_ker_of_notMem (p := K) hn
  obtain ⟨q, hq⟩ := block_polynomial τ B j l y M
  have hpq : f ∣ p * q := by
    apply dvd_of_forall_eval_eq_zero hf
    intro u
    obtain ⟨A, rfl⟩ := (arrowCoords a a k).surjective u
    intro ha
    rw [map_mul, hp A, hq A]
    by_cases hz : adjugateBlock τ A B c d x = 0
    · rw [hz, map_zero, zero_mul]
    obtain ⟨t, ht⟩ := block_proportional τ B A (hd A ha) c d x hz j l y
    have hh := LinearMap.mem_ker.mp (hM (hK A (hd A ha) j))
    rw [ht, map_smul, hh, smul_zero, mul_zero]
  rcases hf.prime.dvd_or_dvd hpq with ⟨p', hp'⟩ | ⟨q', hq'⟩
  · apply hl
    rw [← hp, hp', map_mul, hu, zero_mul]
  · apply hm
    rw [← hq, hq', map_mul, hw, zero_mul]

/-- Every twist filtration containing the arrows and degree-one adjugate
blocks fills the entire endomorphism space by twice the number of source
components plus one. We impose squarefreeness at the chosen target only. -/
theorem eq_top_of_source_components {I : Type} [Fintype I]
    (τ : AIdx a b ≃ VIdx a b) (A : CoordRep k Q a) (B : CoordRep k Q b)
    (ha : schofieldDet τ A B ≠ 0) (hB : IsDimensionStable (leftEulerWeight a) B)
    (height : Q → ℕ) (hincr : ∀ i j : Q, (i ⟶ j) → height i < height j)
    (hs : ∀ i, 0 < a i) (hsq : Squarefree (schofieldPolyLeft τ B))
    (f : I → MvPolynomial (RepVar a) k) (hf : ∀ i, Irreducible (f i))
    (hc : ∀ U : CoordRep k Q a, schofieldDet τ U B = 0 ↔
      ∃ i, eval (arrowCoords a a k U) (f i) = 0)
    (E : ℕ → Submodule k (Module.End k V)) (hm : Monotone E) (ho : 1 ∈ E 0)
    (hmul : ∀ m n, ∀ T ∈ E m, ∀ S ∈ E n, T * S ∈ E (m + n))
    (hproj : ∀ i, (LinearMap.single k _ i).comp (LinearMap.proj i) ∈ E 0)
    (harrow : ∀ i j (e : i ⟶ j),
      (LinearMap.single k _ j).comp ((B i j e).comp (LinearMap.proj i)) ∈ E 0)
    (hpole : ∀ U : CoordRep k Q a, schofieldDet τ U B = 0 →
      ∀ c d, adjugateBlock τ U B c d ∈ E 1) :
    E (2 * Fintype.card I + 1) = ⊤ := by
  classical
  have hsimple (K : Submodule k V) (hK : ∀ T ∈ E 0, ∀ x ∈ K, T x ∈ K)
      (hp : ∀ U : CoordRep k Q a, schofieldDet τ U B = 0 →
        ∀ c d x, x ∈ K → adjugateBlock τ U B c d x ∈ K) : K = ⊥ ∨ K = ⊤ :=
    eq_bot_or_eq_top_of_singular_adjugates τ A B ha hB height hincr hs hsq K
      (fun i => hK _ (hproj i)) (fun i j e => hK _ (harrow i j e)) hp
  have ht : ∀ x : V, x ≠ 0 → ∀ y : V, ∃ T ∈ E (Fintype.card I), T x = y := by
    refine Submodule.transitive_of_propagation E hm (fun i => componentOutputs τ B (f i)) ?_
    intro x hx n K hn
    have hne : K ≠ ⊥ := by
      intro he
      have hh : x ∈ K := ⟨1, hm (Nat.zero_le n) ho, rfl⟩
      exact hx (he ▸ hh : x ∈ (⊥ : Submodule k V))
    have hK : ∀ T ∈ E 0, ∀ z ∈ K, T z ∈ K := by
      rintro T hT _ ⟨R, hR, rfl⟩
      exact ⟨T * R, zero_add n ▸ hmul 0 n T hT R hR, rfl⟩
    have hbad : ¬ ∀ U : CoordRep k Q a, schofieldDet τ U B = 0 →
        ∀ c d z, z ∈ K → adjugateBlock τ U B c d z ∈ K :=
      fun h => (hsimple K hK h).elim hne hn
    push Not at hbad
    obtain ⟨U, hu, c, d, z, hz, h⟩ := hbad
    obtain ⟨i, hi⟩ := (hc U).mp hu
    refine ⟨i, fun hs' => h (hs' ⟨U, hi, c, d, z, rfl⟩), ?_⟩
    refine componentOutputs_subset τ B (f i) (hf i) (fun W hw => (hc W).mpr ⟨i, hw⟩)
      U hi c d z (fun he => h (he.symm ▸ K.zero_mem)) _ ?_
    intro W hw j
    obtain ⟨R, hR, rfl⟩ := hz
    refine ⟨adjugateBlock τ W B j d * R, ?_, rfl⟩
    rw [add_comm]
    exact hmul 1 n _ (hpole W hw j d) _ hR
  by_cases hn : ∃ (U : CoordRep k Q a), schofieldDet τ U B = 0 ∧
      ∃ c d, adjugateBlock τ U B c d ≠ 0
  · obtain ⟨U, hu, c, d, hr⟩ := hn
    refine Submodule.eq_top_of_transitive_rankOne _ _ ht _ hr
      (fun x y hx => block_proportional τ B U hu c d x hx c d y) ?_
    intro R hR T hT
    rw [show 2 * Fintype.card I + 1 = Fintype.card I + 1 + Fintype.card I by lia]
    exact hmul _ _ _ (hmul _ _ _ hR _ (hpole U hu c d)) _ hT
  · push Not at hn
    let D : Subalgebra k (Module.End k V) :=
      { (E 0) with
        mul_mem' := fun {R T} hR hT => hmul 0 0 R hR T hT
        one_mem' := ho
        algebraMap_mem' := fun r => by
          rw [Algebra.algebraMap_eq_smul_one]
          exact (E 0).smul_mem _ ho }
    obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
      by_contra! h
      exact hB.1 (funext h)
    let u : Fin (b i) := ⟨0, Nat.pos_of_ne_zero hi⟩
    have hx : (Pi.single i (Pi.single u (1 : k)) : V) ≠ 0 := by
      intro he
      simpa using congrFun (congrFun he i) u
    let _ : Nontrivial V := ⟨⟨_, _, hx⟩⟩
    have he : D = ⊤ := by
      apply Subalgebra.eq_top_of_invariant_submodules
      intro K hK
      refine hsimple K hK ?_
      intro U hu c d z _
      rw [hn U hu c d, LinearMap.zero_apply]
      exact K.zero_mem
    apply top_unique
    intro T _
    exact hm (Nat.zero_le _) (show T ∈ D from he.symm ▸ Algebra.mem_top)

end Quiver.RepSpace.Reduction
