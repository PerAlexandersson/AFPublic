/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.FreeGraphMotion
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.MarkedChart
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.NormalizedMarked
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Tactic

/-!
# Separating the target extension variables on the marked chart

We keep the image arrows as independent variables by solving for the
auxiliary arrows of the marked chart. The source then has coordinates
in the coefficient field of the target extension family.
-/

public section

noncomputable section

namespace Quiver.RepSpace

open MvPolynomial

variable {Q k : Type} [Quiver.{0} Q] [Field k] {a b c : Q → ℕ}

/-- The source graph, image frame, kernel arrows and source extension. -/
abbrev InteriorExtra (a b : Q → ℕ) := VIdx a b ⊕ VIdx b b ⊕ RepVar a ⊕ AIdx b a

local notation "ε" => InteriorExtra a b
local notation "J" => FreeGraphVar ε b c
local notation "A" => MvPolynomial J k
local notation "F" => FractionRing A
local notation "P" => MvPolynomial (AIdx c b) F
local notation "Ω" => FractionRing P
local notation "ρ" => algebraMap P Ω
local notation "ι" => (fun i : J ↦ algebraMap A F (X i))

variable (a b c) in
private def rearrange : MarkedVar a b c ≃ AIdx c b ⊕ J where
  toFun
    | .inl s => .inr (.inl (.inl s))
    | .inr (.inl r) => .inr (.inr (.inl r))
    | .inr (.inr (.inl m)) => .inr (.inl (.inr (.inl m)))
    | .inr (.inr (.inr (.inl z))) => .inr (.inr (.inr (.inl z)))
    | .inr (.inr (.inr (.inr (.inl u)))) => .inr (.inl (.inr (.inr (.inl u))))
    | .inr (.inr (.inr (.inr (.inr (.inl x))))) => .inr (.inl (.inr (.inr (.inr x))))
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl w)))))) => .inr (.inr (.inr (.inr w)))
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr y)))))) => .inl y
  invFun
    | .inl y => .inr (.inr (.inr (.inr (.inr (.inr (.inr y))))))
    | .inr (.inl (.inl s)) => .inl s
    | .inr (.inl (.inr (.inl m))) => .inr (.inr (.inl m))
    | .inr (.inl (.inr (.inr (.inl u)))) => .inr (.inr (.inr (.inr (.inl u))))
    | .inr (.inl (.inr (.inr (.inr x)))) => .inr (.inr (.inr (.inr (.inr (.inl x)))))
    | .inr (.inr (.inl r)) => .inr (.inl r)
    | .inr (.inr (.inr (.inl z))) => .inr (.inr (.inr (.inl z)))
    | .inr (.inr (.inr (.inr w))) => .inr (.inr (.inr (.inr (.inr (.inr (.inl w))))))
  left_inv t := by rcases t with _ | (_ | (_ | (_ | (_ | (_ | (_ | _)))))) <;> rfl
  right_inv t := by rcases t with _ | ((_ | (_ | (_ | _))) | (_ | (_ | _))) <;> rfl

private theorem indep_X (k σ : Type) [Field k] :
    AlgebraicIndependent k (fun i : σ ↦ algebraMap (MvPolynomial σ k)
      (FractionRing (MvPolynomial σ k)) (X i)) := by
  exact (algebraicIndependent_X σ k).map'
    (f := IsScalarTower.toAlgHom k _ _) (IsFractionRing.injective _ _)

variable (k a b c) [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] in
/-- A generic marked pair whose target is the free graph chart and
whose source is defined before adjoining the target extension variables. -/
theorem exists_interior_coordinates :
    ∃ (x : RepVar (a + b) → F) (z : MarkedVar a b c → Ω),
      AlgebraicIndependent k z ∧ markedMap z =
        Sum.elim (fun i ↦ ρ (C (x i))) (chartMap (freeGraphPoint k ε b c)) := by
  let e := rearrange a b c
  let m := Sum.elim (fun i : AIdx c b ↦ ρ (X i)) (fun i : J ↦ ρ (C (ι i)))
  have hi : AlgebraicIndependent k (m ∘ e) := by
    have h := (indep_X k J).sumElim_comp (indep_X F (AIdx c b))
    have hm : Sum.elim (fun t : AIdx c b ↦ ρ (X t)) (algebraMap F Ω ∘ ι) = m := by
      funext t
      rcases t with t | t
      · rfl
      · exact IsScalarTower.algebraMap_apply F P Ω _
    rw [← hm]
    exact h.comp e e.injective
  let p : MarkedPt a b c F := markedPtEquiv (Sum.elim (fun _ ↦ 0) ι ∘ e)
  let φ : F →+* Ω := (ρ).comp C
  have hn : ∀ i, (p.M i).det ≠ 0 := by
    intro i h0
    have hh := det_ne_zero_of_marked_independent (markedPtEquiv (m ∘ e))
      (by rw [Equiv.symm_apply_apply]; exact hi) i
    apply hh
    change (φ.mapMatrix (p.M i)).det = 0
    rw [← RingHom.map_det, h0, map_zero]
  obtain ⟨Z, hZ⟩ := exists_normalized_of_det_ne_zero p hn
  let q := {p with Z := Z}
  let r := {q.map φ with Y := fun i j h l t ↦ ρ (X ⟨⟨i, j, h⟩, l, t⟩)}
  have hb : r.BI = fun i j h ↦ (p.Z i j h).map φ := by
    funext i j h
    change (q.map φ).BI i j h = _
    rw [← MarkedPt.BI_map, show q.BI = p.Z from hZ]
  refine ⟨flattenBlocks q.src, markedPtEquiv.symm r, algebraicIndependent_of_marked_BI r ?_, ?_⟩
  · rw [hb]
    convert hi using 1
    funext t
    rcases t with _ | (_ | (_ | (_ | (_ | (_ | (_ | _)))))) <;> rfl
  · rw [markedMap, Equiv.apply_symm_apply]
    apply congrArg₂ Sum.elim
    · funext t
      have hh := MarkedPt.src_map φ q t.1.1 t.1.2.1 t.1.2.2
      exact (congrFun (congrFun hh (finSumFinEquiv.symm t.2.1))
        (finSumFinEquiv.symm t.2.2)).symm
    · have he : r.tgtPt = chartPtEquiv (freeGraphPoint k ε b c) := by
        unfold MarkedPt.tgtPt
        rw [hb]
        rfl
      unfold MarkedPt.tgt chartMap
      rw [he]

end Quiver.RepSpace
