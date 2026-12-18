/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.Tactic
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.FiberDimensionClosed
import AFPublic.Shared.RepresentationTheory.Quiver.LocalCount
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.HomCount
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GeneralRank
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.MarkedChart
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GeneralSub
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.Constructible
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Dimension counts for local quiver morphisms -/

public section

open AlgebraicGeometry MvPolynomial

namespace AlgebraicGeometry

/-- The coordinate ring of a set is a quotient of a polynomial ring over the coordinate ring
of its coordinate projection. No closedness or irreducibility hypothesis is needed. -/
theorem ringKrullDim_quotient_le_of_coordinate_projection
    {K σ ρ φ : Type*} [Field K] [Finite ρ] [Finite φ]
    (l : ρ → σ) (f : φ → σ)
    (hcover : ∀ s, (∃ r, l r = s) ∨ ∃ t, f t = s) (C : Set (σ → K)) :
    ringKrullDim (MvPolynomial σ K ⧸ vanishingIdeal K C) ≤
      ringKrullDim (MvPolynomial ρ K ⧸ vanishingIdeal K ((fun x ↦ x ∘ l) '' C)) +
        (Nat.card φ : WithBot ℕ∞) := by
  let I := vanishingIdeal K ((fun x ↦ x ∘ l) '' C)
  let J := vanishingIdeal K C
  let A := MvPolynomial ρ K ⧸ I
  let B := MvPolynomial σ K ⧸ J
  let g : A →+* B := Ideal.Quotient.lift I
    ((Ideal.Quotient.mk J).comp (rename (R := K) l).toRingHom) (by
      intro p hp
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      intro x hx
      change aeval x (rename l p) = 0
      rw [aeval_rename]
      exact hp (x ∘ l) ⟨x, hx, rfl⟩)
  have hg (p : MvPolynomial ρ K) :
      g (Ideal.Quotient.mk I p) = Ideal.Quotient.mk J (rename l p) := rfl
  let F : MvPolynomial φ A →+* B := eval₂Hom g (fun t ↦ Ideal.Quotient.mk J (X (f t)))
  have hsurj : Function.Surjective F := by
    intro b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    induction p using MvPolynomial.induction_on with
    | C a =>
      refine ⟨MvPolynomial.C (Ideal.Quotient.mk I (MvPolynomial.C a)), ?_⟩
      dsimp only [F]
      rw [eval₂Hom_C, hg, rename_C]
    | add p q hp hq =>
      obtain ⟨p', hp'⟩ := hp
      obtain ⟨q', hq'⟩ := hq
      exact ⟨p' + q', by rw [map_add, hp', hq', map_add]⟩
    | mul_X p s hp =>
      obtain ⟨p', hp'⟩ := hp
      have hs : ∃ q : MvPolynomial φ A, F q = Ideal.Quotient.mk J (X s) := by
        rcases hcover s with ⟨r, rfl⟩ | ⟨t, rfl⟩
        · refine ⟨MvPolynomial.C (Ideal.Quotient.mk I (X r)), ?_⟩
          dsimp only [F]
          rw [eval₂Hom_C, hg, rename_X]
        · exact ⟨X t, by simp only [F, eval₂Hom_X']⟩
      obtain ⟨q, hq⟩ := hs
      exact ⟨p' * q, by rw [map_mul, hp', hq, map_mul]⟩
  exact (ringKrullDim_le_of_surjective F hsurj).trans_eq
    (MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite (ι := φ) (R := A))

end AlgebraicGeometry

namespace Quiver.RepSpace

universe u v w

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
variable {e γ c : Q → ℕ}

/-- The six free blocks after specifying the kernel and cokernel representations. -/
abbrev MarkedFreeVar (e γ c : Q → ℕ) :=
  VIdx e γ ⊕ (VIdx γ c ⊕ (VIdx γ γ ⊕ (RepVar γ ⊕ (AIdx γ e ⊕ AIdx c γ))))

/-- Inclusion of the two residual arrow blocks in the eight-block chart. -/
@[expose] def markedResidualIdx : RepVar e ⊕ RepVar c → MarkedVar e γ c
  | .inl s => .inr (.inr (.inr (.inr (.inl s))))
  | .inr s => .inr (.inr (.inr (.inr (.inr (.inr (.inl s))))))

/-- Inclusion of the other six blocks. -/
@[expose] def markedFreeIdx : MarkedFreeVar e γ c → MarkedVar e γ c
  | .inl s => .inl s
  | .inr (.inl s) => .inr (.inl s)
  | .inr (.inr (.inl s)) => .inr (.inr (.inl s))
  | .inr (.inr (.inr (.inl s))) => .inr (.inr (.inr (.inl s)))
  | .inr (.inr (.inr (.inr (.inl s)))) => .inr (.inr (.inr (.inr (.inr (.inl s)))))
  | .inr (.inr (.inr (.inr (.inr s)))) =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr s))))))

/-- Forget all chart parameters except the kernel and cokernel arrow blocks. -/
@[expose] def markedResidualMap (x : MarkedVar e γ c → k) : RepVar e ⊕ RepVar c → k :=
  x ∘ markedResidualIdx

private theorem markedIdx_cover (s : MarkedVar e γ c) :
    (∃ r, markedResidualIdx r = s) ∨ ∃ t, markedFreeIdx t = s := by
  rcases s with s | (s | (s | (s | (s | (s | (s | s))))))
  · exact Or.inr ⟨.inl s, rfl⟩
  · exact Or.inr ⟨.inr (.inl s), rfl⟩
  · exact Or.inr ⟨.inr (.inr (.inl s)), rfl⟩
  · exact Or.inr ⟨.inr (.inr (.inr (.inl s))), rfl⟩
  · exact Or.inl ⟨.inl s, rfl⟩
  · exact Or.inr ⟨.inr (.inr (.inr (.inr (.inl s)))), rfl⟩
  · exact Or.inl ⟨.inr s, rfl⟩
  · exact Or.inr ⟨.inr (.inr (.inr (.inr (.inr s)))), rfl⟩

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

private theorem card_markedFreeVar_add :
    Fintype.card (MarkedFreeVar e γ c) + Fintype.card (RepVar e ⊕ RepVar c) =
      Fintype.card (MarkedVar e γ c) := by
  simp only [MarkedFreeVar, MarkedVar, Fintype.card_sum]
  lia

/-- Specifying a locus of residual kernel--cokernel pairs costs its full codimension in
any closed subfamily of the marked chart. This is the free-block assertion in paragraph 2
of the companion's `local-lemma-2`. -/
theorem ringKrullDim_marked_le_residual_add (C : Set (MarkedVar e γ c → k)) :
    ringKrullDim (MvPolynomial (MarkedVar e γ c) k ⧸ vanishingIdeal k C) ≤
      ringKrullDim (MvPolynomial (RepVar e ⊕ RepVar c) k ⧸
        vanishingIdeal k (markedResidualMap '' C)) +
          (Fintype.card (MarkedFreeVar e γ c) : WithBot ℕ∞) := by
  unfold markedResidualMap
  simpa only [Nat.card_eq_fintype_card] using
    ringKrullDim_quotient_le_of_coordinate_projection
      markedResidualIdx markedFreeIdx markedIdx_cover C

/-- The dimension-of-fibres count on a closed irreducible chart family. The image has
codimension `z`, the residual-pair image has codimension `j`, and the affine map fibre
has dimension at least `h`. Thus `h + E(e,c) + j ≤ z + E(e+γ,γ+c)`.
Projective fibres of dimension `t` are used through the affine-cone bound `h = t + 1`. -/
theorem markedMap_local_count [IsAlgClosed k]
    {C : Set (MarkedVar e γ c → k)}
    (hC : @IsClosed _ (affineZariskiTopology k (MarkedVar e γ c)) C)
    (hCi : @IsIrreducible _ (affineZariskiTopology k (MarkedVar e γ c)) C)
    (u₀ : MvPolynomial (MarkedVar e γ c) k) {d r z j h : ℕ}
    (himage : ringKrullDim (MvPolynomial (RepVar (e + γ) ⊕ RepVar (γ + c)) k ⧸
      vanishingIdeal k (markedMap '' (C ∩ {x | aeval x u₀ ≠ 0}))) =
        (d : WithBot ℕ∞))
    (hresidual : ringKrullDim (MvPolynomial (RepVar e ⊕ RepVar c) k ⧸
      vanishingIdeal k (markedResidualMap '' C)) = (r : WithBot ℕ∞))
    (hz : d + z = Fintype.card (RepVar (e + γ) ⊕ RepVar (γ + c)))
    (hj : r + j = Fintype.card (RepVar e ⊕ RepVar c))
    (hfiber : ∀ y ∈ markedMap '' (C ∩ {x | aeval x u₀ ≠ 0}),
      (h : WithBot ℕ∞) ≤ @topologicalKrullDim
        {x : MarkedVar e γ c → k // x ∈ C ∩ {x | aeval x u₀ ≠ 0} ∧ markedMap x = y}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (MarkedVar e γ c)))) :
    (h : ℤ) + eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ)) + j ≤
      z + eulerForm Q (fun i ↦ ((e + γ) i : ℤ)) (fun i ↦ ((γ + c) i : ℤ)) := by
  have heval : (fun x j ↦ aeval x (markedPoly e γ c k j)) = markedMap :=
    funext fun x ↦ funext (eval_markedPoly x)
  have hf := ringKrullDim_quotient_image_add_le_of_fiber_ge
    (markedPoly e γ c k) hC hCi (u₀ := u₀) (c := h)
  rw [heval] at hf
  have hdim := (hf hfiber).trans (ringKrullDim_marked_le_residual_add C)
  rw [himage, hresidual, ← Nat.cast_add, ← Nat.cast_add] at hdim
  have hn : d + h ≤ r + Fintype.card (MarkedFreeVar e γ c) := by exact_mod_cast hdim
  have hc' := card_markedFreeVar_add (e := e) (γ := γ) (c := c)
  have hcard := card_markedVar (e := e) (γ := γ) (c := c)
  rw [Fintype.card_sum] at hz
  lia

/-- The same count without a restriction on residual pairs. -/
theorem markedMap_codim_count [IsAlgClosed k]
    {C : Set (MarkedVar e γ c → k)}
    (hC : @IsClosed _ (affineZariskiTopology k (MarkedVar e γ c)) C)
    (hCi : @IsIrreducible _ (affineZariskiTopology k (MarkedVar e γ c)) C)
    (u₀ : MvPolynomial (MarkedVar e γ c) k) {d z h : ℕ}
    (himage : ringKrullDim (MvPolynomial (RepVar (e + γ) ⊕ RepVar (γ + c)) k ⧸
      vanishingIdeal k (markedMap '' (C ∩ {x | aeval x u₀ ≠ 0}))) =
        (d : WithBot ℕ∞))
    (hz : d + z = Fintype.card (RepVar (e + γ) ⊕ RepVar (γ + c)))
    (hfiber : ∀ y ∈ markedMap '' (C ∩ {x | aeval x u₀ ≠ 0}),
      (h : WithBot ℕ∞) ≤ @topologicalKrullDim
        {x : MarkedVar e γ c → k // x ∈ C ∩ {x | aeval x u₀ ≠ 0} ∧ markedMap x = y}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (MarkedVar e γ c)))) :
    (h : ℤ) + eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ)) ≤
      z + eulerForm Q (fun i ↦ ((e + γ) i : ℤ)) (fun i ↦ ((γ + c) i : ℤ)) := by
  have heval : (fun x j ↦ aeval x (markedPoly e γ c k j)) = markedMap :=
    funext fun x ↦ funext (eval_markedPoly x)
  have hf := ringKrullDim_quotient_image_add_le_of_fiber_ge
    (markedPoly e γ c k) hC hCi (u₀ := u₀) (c := h)
  rw [heval] at hf
  have hdim := (hf hfiber).trans (ringKrullDim_quotient_le _)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card,
    himage, ← Nat.cast_add] at hdim
  have hn : d + h ≤ Fintype.card (MarkedVar e γ c) := by exact_mod_cast hdim
  have hcard := card_markedVar (e := e) (γ := γ) (c := c)
  rw [Fintype.card_sum] at hz
  lia

/-- The nonnegative pairing used at both stages of the local count, with an actual quotient
of the semistable target rather than a separately assumed generic quotient dimension. -/
theorem eulerForm_nonneg_of_generalSub_of_quotient [IsAlgClosed k]
    {a b : Q → ℕ} (he : GeneralSub k e a) (W : CoordRep k Q b)
    (hW : ∀ L : Subrep W, 0 ≤ eulerForm Q (fun i ↦ (a i : ℤ))
      (fun i ↦ (Module.finrank k ((Fin (b i) → k) ⧸ L.carrier i) : ℤ)))
    (L : Subrep W)
    (hc : ∀ i, Module.finrank k ((Fin (b i) → k) ⧸ L.carrier i) = c i) :
    0 ≤ eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ)) := by
  have hzero := genericExt_eq_zero_of_quotient_of_forall_quotient_nonneg W hW L hc
  rw [(eulerForm_eq_genericHom_of_generalSub_of_genericExt_eq_zero he hzero).2]
  exact Int.natCast_nonneg _

/-- Simultaneous generic nonnegativity for every subdimension and every quotient of any
semistable target. It applies again to subobjects of kernels and quotients of cokernels. -/
theorem generically_forall_subdim_quotient_eulerForm_nonneg [IsAlgClosed k]
    (a b : Q → ℕ) :
    Generically k fun y : RepVar a → k ↦
      ∀ (e c : Q → ℕ), HasSubrepOfDim ((arrowCoords a a k).symm y) e →
        ∀ (W : CoordRep k Q b),
          (∀ L : Subrep W, 0 ≤ eulerForm Q (fun i ↦ (a i : ℤ))
            (fun i ↦ (Module.finrank k ((Fin (b i) → k) ⧸ L.carrier i) : ℤ))) →
          ∀ L : Subrep W,
            (∀ i, Module.finrank k ((Fin (b i) → k) ⧸ L.carrier i) = c i) →
            0 ≤ eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ)) := by
  apply (generically_forall_hasSubrepOfDim_imp_generalSub a).mono
  intro y hy e c he W hW L hc
  exact eulerForm_nonneg_of_generalSub_of_quotient (hy e he) W hW L hc

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- The Hom-space fibre bound survives restriction when the restricted family contains the
whole marked fibre. A bound for the full chart alone would not justify this conclusion. -/
theorem finrank_homSpace_le_topologicalKrullDim_fiber_markedMap_restrict [Infinite k]
    {C : Set (MarkedVar e γ c → k)} {u₀ : MvPolynomial (MarkedVar e γ c) k}
    (A : CoordRep k Q (e + γ)) (B : CoordRep k Q (γ + c))
    (hmax : ∀ f : homSpace A B, vertexRank f ≤ γ)
    (hstd : ∃ f : homSpace A B, IsStdMarked f.val)
    (hmarked : ∀ x ∈ C ∩ {x | aeval x u₀ ≠ 0}, eval x (markedDet e γ c k) ≠ 0)
    (hsaturated : ∀ x, eval x (markedDet e γ c k) ≠ 0 →
      markedMap x = coords A B → x ∈ C ∩ {x | aeval x u₀ ≠ 0}) :
    (Module.finrank k (homSpace A B) : WithBot ℕ∞) ≤ @topologicalKrullDim
      {x : MarkedVar e γ c → k //
        x ∈ C ∩ {x | aeval x u₀ ≠ 0} ∧ markedMap x = coords A B}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (MarkedVar e γ c))) := by
  have heq : {x : MarkedVar e γ c → k |
      eval x (markedDet e γ c k) ≠ 0 ∧ markedMap x = coords A B} =
      {x | x ∈ C ∩ {x | aeval x u₀ ≠ 0} ∧ markedMap x = coords A B} := by
    ext x
    exact ⟨fun hx ↦ ⟨hsaturated x hx.1 hx.2, hx.2⟩,
      fun hx ↦ ⟨hmarked x hx.1, hx.2⟩⟩
  have hb := finrank_homSpace_le_topologicalKrullDim_fiber_markedMap A B hmax hstd
  change (Module.finrank k (homSpace A B) : WithBot ℕ∞) ≤
    @topologicalKrullDim {x // x ∈ {x : MarkedVar e γ c → k |
      eval x (markedDet e γ c k) ≠ 0 ∧ markedMap x = coords A B}}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (MarkedVar e γ c))) at hb
  rwa [heq] at hb

/-- A closed irreducible family in a marked chart, with image dimension `d` and affine
fibre dimension at least `h`. This is explicit geometric data, not an assertion that an
arbitrary stratum admits such a chart. In particular its fibre bound is on this very family,
not on the unrestricted marked chart. -/
structure ClosedMarkedFamily (e γ c : Q → ℕ) (d h : ℕ) where
  /-- Closure of the parameter family in the affine chart. -/
  carrier : Set (MarkedVar e γ c → k)
  /-- The closure is closed in the affine Zariski topology. -/
  isClosed : @IsClosed _ (affineZariskiTopology k (MarkedVar e γ c)) carrier
  /-- A single irreducible component has been selected. -/
  isIrreducible : @IsIrreducible _ (affineZariskiTopology k (MarkedVar e γ c)) carrier
  /-- Further restrictions are represented by a principal open in the closure. -/
  basic : MvPolynomial (MarkedVar e γ c) k
  /-- All points under consideration are in the marked open. -/
  isMarked : ∀ x ∈ carrier ∩ {x | aeval x basic ≠ 0}, eval x (markedDet e γ c k) ≠ 0
  /-- The image has the claimed dimension, including frame variables. -/
  image_dimension : ringKrullDim
    (MvPolynomial (RepVar (e + γ) ⊕ RepVar (γ + c)) k ⧸
      vanishingIdeal k (markedMap '' (carrier ∩ {x | aeval x basic ≠ 0}))) =
        (d : WithBot ℕ∞)
  /-- Uniform lower bound on the nonempty fibres of the restricted family. -/
  fiber_dimension : ∀ y ∈ markedMap '' (carrier ∩ {x | aeval x basic ≠ 0}),
    (h : WithBot ℕ∞) ≤ @topologicalKrullDim
      {x : MarkedVar e γ c → k //
        x ∈ carrier ∩ {x | aeval x basic ≠ 0} ∧ markedMap x = y}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (MarkedVar e γ c)))

namespace ClosedMarkedFamily

/-- Construct the fibre-dimension certificate from actual Hom spaces on a saturated
irreducible family. Selecting such a family from an arbitrary constructible stratum remains
separate from this construction. -/
@[expose] def of_saturated [Infinite k]
    {C : Set (MarkedVar e γ c → k)} {u₀ : MvPolynomial (MarkedVar e γ c) k} {d h : ℕ}
    (hC : @IsClosed _ (affineZariskiTopology k (MarkedVar e γ c)) C)
    (hCi : @IsIrreducible _ (affineZariskiTopology k (MarkedVar e γ c)) C)
    (hmarked : ∀ x ∈ C ∩ {x | aeval x u₀ ≠ 0}, eval x (markedDet e γ c k) ≠ 0)
    (himage : ringKrullDim (MvPolynomial (RepVar (e + γ) ⊕ RepVar (γ + c)) k ⧸
      vanishingIdeal k (markedMap '' (C ∩ {x | aeval x u₀ ≠ 0}))) =
        (d : WithBot ℕ∞))
    (hsaturated : ∀ x, eval x (markedDet e γ c k) ≠ 0 →
      markedMap x ∈ markedMap '' (C ∩ {x | aeval x u₀ ≠ 0}) →
        x ∈ C ∩ {x | aeval x u₀ ≠ 0})
    (hmax : ∀ (A : CoordRep k Q (e + γ)) (B : CoordRep k Q (γ + c)),
      coords A B ∈ markedMap '' (C ∩ {x | aeval x u₀ ≠ 0}) →
        ∀ f : homSpace A B, vertexRank f ≤ γ)
    (hHom : ∀ (A : CoordRep k Q (e + γ)) (B : CoordRep k Q (γ + c)),
      coords A B ∈ markedMap '' (C ∩ {x | aeval x u₀ ≠ 0}) →
        h ≤ Module.finrank k (homSpace A B)) : ClosedMarkedFamily (k := k) e γ c d h where
  carrier := C
  isClosed := hC
  isIrreducible := hCi
  basic := u₀
  isMarked := hmarked
  image_dimension := himage
  fiber_dimension := by
    intro y hy
    let A := ((pairCoordsEquiv (e + γ) (γ + c) k).symm y).1
    let B := ((pairCoordsEquiv (e + γ) (γ + c) k).symm y).2
    have hcoord : coords A B = y := coords_pairCoordsEquiv_symm y
    have hmem : coords A B ∈ markedMap '' (C ∩ {x | aeval x u₀ ≠ 0}) := hcoord.symm ▸ hy
    have hstd : ∃ f : homSpace A B, IsStdMarked f.val := by
      apply (mem_image_markedMap_iff A B).mp
      obtain ⟨x, hx, hxy⟩ := hmem
      exact ⟨x, hmarked x hx, hxy⟩
    have hb := finrank_homSpace_le_topologicalKrullDim_fiber_markedMap_restrict A B
      (hmax A B hmem) hstd hmarked (fun x hx hxy ↦ hsaturated x hx (hxy ▸ hmem))
    rw [hcoord] at hb
    have hh : (h : WithBot ℕ∞) ≤ (Module.finrank k (homSpace A B) : WithBot ℕ∞) := by
      exact_mod_cast hHom A B hmem
    exact hh.trans hb

variable [IsAlgClosed k] {d h : ℕ}

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Image dimension plus fibre dimension is bounded by the dimension of this closed family. -/
theorem dimension_bound [∀ i j : Q, Finite (i ⟶ j)] (F : ClosedMarkedFamily (k := k) e γ c d h) :
    ((d + h : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (MvPolynomial (MarkedVar e γ c) k ⧸ vanishingIdeal k F.carrier) := by
  have heval : (fun x j ↦ aeval x (markedPoly e γ c k j)) = markedMap :=
    funext fun x ↦ funext (eval_markedPoly x)
  have hf := ringKrullDim_quotient_image_add_le_of_fiber_ge
    (markedPoly e γ c k) F.isClosed F.isIrreducible (u₀ := F.basic) (c := h)
  rw [heval] at hf
  have hb := hf F.fiber_dimension
  rwa [F.image_dimension, ← Nat.cast_add] at hb

/-- The weaker ambient-dimension bound for a closed marked family. -/
theorem dimension_bound_card (F : ClosedMarkedFamily (k := k) e γ c d h) :
    d + h ≤ Fintype.card (MarkedVar e γ c) := by
  have hb := F.dimension_bound.trans (ringKrullDim_quotient_le _)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card] at hb
  exact_mod_cast hb

/-- With Euler-balanced ambient dimensions and nonnegative residual pairing, a fibre
of dimension at least `h` forces image codimension at least `h`. -/
theorem balanced_bound (F : ClosedMarkedFamily (k := k) e γ c d h) {z : ℕ}
    (hz : d + z = Fintype.card (RepVar (e + γ) ⊕ RepVar (γ + c)))
    (hbalance : eulerForm Q (fun i ↦ ((e + γ) i : ℤ))
      (fun i ↦ ((γ + c) i : ℤ)) = 0)
    (hE : 0 ≤ eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ))) : h ≤ z := by
  have hb := markedMap_codim_count F.isClosed F.isIrreducible F.basic
    F.image_dimension hz F.fiber_dimension
  rw [hbalance, add_zero] at hb
  have hz' : (h : ℤ) ≤ z := le_trans (le_add_of_nonneg_right hE) hb
  exact_mod_cast hz'

end ClosedMarkedFamily

/-- The two successive marked-map counts, before dropping the nonnegative next residual
pairing. The second image must have exactly the dimension of the first residual-pair image;
this density requirement is an explicit hypothesis, not a consequence of D1 alone.
The affine fibres represent the cones over the two projective map families. -/
theorem markedMap_two_step_count [IsAlgClosed k]
    {e' δ c' : Q → ℕ} {d r h' t s z : ℕ}
    (F : ClosedMarkedFamily (k := k) e γ c d (t + 1))
    (G : ClosedMarkedFamily (k := k) e' δ c' r h')
    (he : e = e' + δ) (hc : c = δ + c')
    (hz : d + z = Fintype.card (RepVar (e + γ) ⊕ RepVar (γ + c)))
    (hresidual : ringKrullDim (MvPolynomial (RepVar e ⊕ RepVar c) k ⧸
      vanishingIdeal k (markedResidualMap '' F.carrier)) = (r : WithBot ℕ∞))
    (hHom : (h' : ℤ) =
      eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ)) + s) :
    (t : ℤ) + 1 + eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ)) + s +
        eulerForm Q (fun i ↦ (e' i : ℤ)) (fun i ↦ (c' i : ℤ)) ≤
      z + eulerForm Q (fun i ↦ ((e + γ) i : ℤ)) (fun i ↦ ((γ + c) i : ℤ)) := by
  have hb₁ := F.dimension_bound.trans (ringKrullDim_marked_le_residual_add F.carrier)
  rw [hresidual, ← Nat.cast_add] at hb₁
  have hn₁ : d + (t + 1) ≤ r + Fintype.card (MarkedFreeVar e γ c) := by
    exact_mod_cast hb₁
  have hn₂ := G.dimension_bound_card
  have hfree := card_markedFreeVar_add (e := e) (γ := γ) (c := c)
  have hcard₁ := card_markedVar (e := e) (γ := γ) (c := c)
  have hcard₂ := card_markedVar (e := e') (γ := δ) (c := c')
  rw [← he, ← hc] at hcard₂
  rw [Fintype.card_sum] at hz
  rw [Fintype.card_sum (α := RepVar e) (β := RepVar c)] at hfree
  lia

/-- Companion `local-eq-1` for two closed marked families realizing the prescribed strata.
The hypotheses expose the chart-selection input still needed for an arbitrary target stratum.
There is no characteristic-zero assumption in the dimension count itself. -/
theorem localLemma_obstructed_bound [IsAlgClosed k]
    {e' δ c' : Q → ℕ} {d r h' t s z : ℕ}
    (F : ClosedMarkedFamily (k := k) e γ c d (t + 1))
    (G : ClosedMarkedFamily (k := k) e' δ c' r h')
    (he : e = e' + δ) (hc : c = δ + c')
    (hz : d + z = Fintype.card (RepVar (e + γ) ⊕ RepVar (γ + c)))
    (hresidual : ringKrullDim (MvPolynomial (RepVar e ⊕ RepVar c) k ⧸
      vanishingIdeal k (markedResidualMap '' F.carrier)) = (r : WithBot ℕ∞))
    (hHom : (h' : ℤ) =
      eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ)) + s)
    (hbalance : eulerForm Q (fun i ↦ ((e + γ) i : ℤ))
      (fun i ↦ ((γ + c) i : ℤ)) = 0)
    (hE : 0 ≤ eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ)))
    (hE' : 0 ≤ eulerForm Q (fun i ↦ (e' i : ℤ)) (fun i ↦ (c' i : ℤ))) :
    (t : ℤ) + 1 + eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ)) + s ≤ z ∧
      0 ≤ eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ)) := by
  have hb := markedMap_two_step_count F G he hc hz hresidual hHom
  rw [hbalance, add_zero] at hb
  exact ⟨le_trans (le_add_of_nonneg_right hE') hb, hE⟩

/-- For an obstructed family in codimension at most three, the nonnegative residual Euler
pairing is zero or one, as in the final sentence of the companion's `local-lemma-2`. -/
theorem residual_eulerForm_eq_zero_or_one_of_local_bound {t s z : ℕ}
    (hbound : (t : ℤ) + 1 +
      eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ)) + s ≤ z)
    (hE : 0 ≤ eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ)))
    (hs : 0 < s) (hz : z ≤ 3) :
    eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ)) = 0 ∨
      eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ)) = 1 := by
  lia

/-- The Hom bound `h ≤ z` of the companion's `local-lemma-2`, when the stratum has been
realized by a closed marked family whose restricted fibres have dimension at least `h`.
The constructor `ClosedMarkedFamily.of_saturated` supplies that fibre bound from Hom spaces. -/
theorem localLemma_hom_bound [IsAlgClosed k]
    (A : CoordRep k Q (e + γ)) (B : CoordRep k Q (γ + c)) {d z : ℕ}
    (F : ClosedMarkedFamily (k := k) e γ c d (Module.finrank k (homSpace A B)))
    (hz : d + z = Fintype.card (RepVar (e + γ) ⊕ RepVar (γ + c)))
    (hbalance : eulerForm Q (fun i ↦ ((e + γ) i : ℤ))
      (fun i ↦ ((γ + c) i : ℤ)) = 0)
    (hE : 0 ≤ eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ))) :
    Module.finrank k (homSpace A B) ≤ z :=
  F.balanced_bound hz hbalance hE

/-- The obstructed-family bound with `s` and the second affine fibre dimension taken from
actual Ext and Hom spaces of a kernel--cokernel pair. The identity relating them follows
from the Euler identity; it is not an additional geometric input. -/
theorem localLemma_obstructed_bound_of_hom_ext [IsAlgClosed k]
    (K : CoordRep k Q e) (C : CoordRep k Q c)
    {e' δ c' : Q → ℕ} {d r t z : ℕ}
    (F : ClosedMarkedFamily (k := k) e γ c d (t + 1))
    (G : ClosedMarkedFamily (k := k) e' δ c' r (Module.finrank k (homSpace K C)))
    (he : e = e' + δ) (hc : c = δ + c')
    (hz : d + z = Fintype.card (RepVar (e + γ) ⊕ RepVar (γ + c)))
    (hresidual : ringKrullDim (MvPolynomial (RepVar e ⊕ RepVar c) k ⧸
      vanishingIdeal k (markedResidualMap '' F.carrier)) = (r : WithBot ℕ∞))
    (hbalance : eulerForm Q (fun i ↦ ((e + γ) i : ℤ))
      (fun i ↦ ((γ + c) i : ℤ)) = 0)
    (hE : 0 ≤ eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ)))
    (hE' : 0 ≤ eulerForm Q (fun i ↦ (e' i : ℤ)) (fun i ↦ (c' i : ℤ))) :
    (t : ℤ) + 1 + eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ)) +
        Module.finrank k (extSpace K C) ≤ z ∧
      0 ≤ eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ)) := by
  have hEuler := finrank_homSpace_sub_finrank_extSpace K C
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hEuler
  have hHom : (Module.finrank k (homSpace K C) : ℤ) =
      eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ)) +
        Module.finrank k (extSpace K C) := by lia
  exact localLemma_obstructed_bound F G he hc hz hresidual hHom hbalance hE hE'

/-- The precise selection input for arbitrary constructible map families. This proposition
is recorded, not proved, in this module. It asks for an irreducible closed refinement
preserving the dimension of the image and the lower bound on restricted fibre dimensions.
The closure containment also preserves upper bounds on residual-pair dimensions. -/
@[expose] def MarkedFamilySelection (e γ c : Q → ℕ) : Prop :=
  ∀ (T : Set (MarkedVar e γ c → k)) (d h : ℕ),
    @Topology.IsConstructible _ (affineZariskiTopology k (MarkedVar e γ c)) T →
    @IsIrreducible _
      (affineZariskiTopology k (RepVar (e + γ) ⊕ RepVar (γ + c))) (markedMap '' T) →
    (∀ x ∈ T, eval x (markedDet e γ c k) ≠ 0) →
    ringKrullDim (MvPolynomial (RepVar (e + γ) ⊕ RepVar (γ + c)) k ⧸
      vanishingIdeal k (markedMap '' T)) = (d : WithBot ℕ∞) →
    (∀ y ∈ markedMap '' T, (h : WithBot ℕ∞) ≤ @topologicalKrullDim
      {x : MarkedVar e γ c → k // x ∈ T ∧ markedMap x = y}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (MarkedVar e γ c)))) →
    ∃ F : ClosedMarkedFamily (k := k) e γ c d h,
      F.carrier ⊆ zariskiClosure k T ∧
      F.carrier ∩ {x | aeval x F.basic ≠ 0} ⊆ T ∧
      vanishingIdeal k (markedMap '' (F.carrier ∩ {x | aeval x F.basic ≠ 0})) =
        vanishingIdeal k (markedMap '' T)

end Quiver.RepSpace
