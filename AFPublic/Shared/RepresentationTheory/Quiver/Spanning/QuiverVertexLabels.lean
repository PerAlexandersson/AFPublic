/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.QuiverRankOne
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.VertexPolynomial
import Mathlib.Tactic
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Actual quiver half-arrows regrouped into vertex slots

## Main declarations

* `quiverVertexSlotEquiv`
* `quiverVertexVarEquiv`
* `quiverVertexMultilinearEquiv`
* `quiverVertexMultilinearEquiv_coe`

Worksheet A3, issue144-7597811277.md and issue144-7599861785.md.
Reference: Schofield--Van den Bergh, arXiv:math/9907174v1, Section 2.
Related tensor regrouping: upstream Tau Ceti d91980bd,
`TauCeti/LinearAlgebra/PiTensorProduct/Sigma.lean`. No source is vendored here.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial

universe u v w

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- Actual arrows leaving a specified vertex. -/
abbrev OutgoingArrow (i : Q) := Σ j : Q, (i ⟶ j)

/-- Actual arrows entering a specified vertex. -/
abbrev IncomingArrow (i : Q) := Σ j : Q, (j ⟶ i)

/-- Number of outgoing vector slots at a vertex. -/
def outgoingSlotCount (i : Q) : ℕ := Fintype.card (OutgoingArrow i)

/-- Number of incoming covector slots at a vertex. -/
def incomingSlotCount (i : Q) : ℕ := Fintype.card (IncomingArrow i)

/-- Enumerate outgoing arrows without identifying parallel arrows. -/
def outgoingSlotEquiv (i : Q) : OutgoingArrow i ≃ Fin (outgoingSlotCount i) :=
  Fintype.equivFin _

/-- Enumerate incoming arrows without identifying parallel arrows. -/
def incomingSlotEquiv (i : Q) : IncomingArrow i ≃ Fin (incomingSlotCount i) :=
  Fintype.equivFin _

/-- Tag each half-arrow by its vertex and its local variance and leg number. -/
def quiverVertexSlotEquiv : (ArrowIndex Q ⊕ ArrowIndex Q) ≃
    VertexMixedSlot (outgoingSlotCount (Q := Q)) (incomingSlotCount (Q := Q)) where
  toFun x := match x with
    | Sum.inl ⟨i, j, e⟩ => ⟨j, Sum.inr (incomingSlotEquiv j ⟨i, e⟩)⟩
    | Sum.inr ⟨i, j, e⟩ => ⟨i, Sum.inl (outgoingSlotEquiv i ⟨j, e⟩)⟩
  invFun x := match x with
    | ⟨i, Sum.inl s⟩ => Sum.inr ⟨i, (outgoingSlotEquiv i).symm s⟩
    | ⟨j, Sum.inr s⟩ => Sum.inl ⟨((incomingSlotEquiv j).symm s).1, j,
        ((incomingSlotEquiv j).symm s).2⟩
  left_inv x := by
    rcases x with (⟨i, j, e⟩ | ⟨i, j, e⟩)
    · exact congrArg (fun z : IncomingArrow j ↦
        (Sum.inl ⟨z.1, j, z.2⟩ : ArrowIndex Q ⊕ ArrowIndex Q))
          ((incomingSlotEquiv j).symm_apply_apply ⟨i, e⟩)
    · exact congrArg (fun z : OutgoingArrow i ↦
        (Sum.inr ⟨i, z⟩ : ArrowIndex Q ⊕ ArrowIndex Q))
          ((outgoingSlotEquiv i).symm_apply_apply ⟨j, e⟩)
  right_inv x := by
    rcases x with ⟨i, s | s⟩
    · exact congrArg (fun t ↦ (⟨i, Sum.inl t⟩ :
        VertexMixedSlot (outgoingSlotCount (Q := Q)) (incomingSlotCount (Q := Q))))
          ((outgoingSlotEquiv i).apply_symm_apply s)
    · exact congrArg (fun t ↦ (⟨i, Sum.inr t⟩ :
        VertexMixedSlot (outgoingSlotCount (Q := Q)) (incomingSlotCount (Q := Q))))
          ((incomingSlotEquiv i).apply_symm_apply s)

variable (a : Q → ℕ)

/-- The actual arrow-coordinate half-edges regroup into the vertex mixed coordinates. -/
def quiverVertexVarEquiv : QuiverRankOneVar a ≃
    VertexMixedVar a (outgoingSlotCount (Q := Q)) (incomingSlotCount (Q := Q)) :=
  Equiv.sigmaCongr (β₁ := Sum.elim (fun e : ArrowIndex Q ↦ Fin (a e.2.1))
    (fun e : ArrowIndex Q ↦ Fin (a e.1))) (β₂ := fun s ↦ Fin (a s.1))
    quiverVertexSlotEquiv (fun s ↦ Equiv.cast (by
      rcases s with (⟨i, j, e⟩ | ⟨i, j, e⟩) <;> rfl))

/-- Regrouping renames the slot grading by the actual half-arrow equivalence. -/
theorem quiverVertexVarEquiv_slot (x : QuiverRankOneVar a) :
    (quiverVertexVarEquiv a x).1 = quiverVertexSlotEquiv x.1 := rfl

/-- Squarefree degree is preserved under any finite slot bijection. -/
theorem mapDomain_squarefree {S T : Type*} [Fintype S] [Fintype T] (e : S ≃ T) :
    Finsupp.mapDomain e (squarefreeExponent S) = squarefreeExponent T := by
  ext t
  rw [Finsupp.mapDomain_equiv_apply]
  rfl

/-- The actual quiver half-arrow renaming preserves one degree in each local slot. -/
theorem quiverVertexRename_mem
    (f : weightedHomogeneousSubmodule k (sigmaBlockWeight (J := Sum.elim
      (fun e : ArrowIndex Q ↦ Fin (a e.2.1)) (fun e : ArrowIndex Q ↦ Fin (a e.1))))
        (squarefreeExponent (ArrowIndex Q ⊕ ArrowIndex Q))) :
    (rename (quiverVertexVarEquiv a)
      (f : MvPolynomial (QuiverRankOneVar a) k)).IsWeightedHomogeneous sigmaBlockWeight
      (squarefreeExponent (VertexMixedSlot (outgoingSlotCount (Q := Q))
        (incomingSlotCount (Q := Q)))) := by
  let r : (_ →₀ ℕ) →+ (_ →₀ ℕ) :=
    Finsupp.mapDomain.addMonoidHom (quiverVertexSlotEquiv (Q := Q))
  have hf : f.val.IsWeightedHomogeneous (r ∘ sigmaBlockWeight)
      (r (squarefreeExponent _)) := by
    intro d hd
    simp only [← f.property hd, Finsupp.weight_apply, map_finsuppSum,
      map_nsmul, Function.comp_apply]
  have he : (rename (quiverVertexVarEquiv a) f.val).IsWeightedHomogeneous
      sigmaBlockWeight (r (squarefreeExponent _)) := by
    rw [rename_eq_aeval]
    exact hf.aeval fun x ↦ by
      simpa only [r, Function.comp_apply, sigmaBlockWeight, Finsupp.mapDomain.addMonoidHom,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.mapDomain_single,
        quiverVertexVarEquiv_slot] using
        (isWeightedHomogeneous_X k sigmaBlockWeight ((quiverVertexVarEquiv a) x))
  simpa only [r, Finsupp.mapDomain.addMonoidHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    mapDomain_squarefree] using he

/-- The inverse variable renaming also retains the precise original half-arrow slot. -/
theorem quiverVertexVarEquiv_symm_slot
    (x : VertexMixedVar a (outgoingSlotCount (Q := Q)) (incomingSlotCount (Q := Q))) :
    ((quiverVertexVarEquiv a).symm x).1 = quiverVertexSlotEquiv.symm x.1 := by
  apply quiverVertexSlotEquiv.injective
  calc
    _ = (quiverVertexVarEquiv a ((quiverVertexVarEquiv a).symm x)).1 :=
      (quiverVertexVarEquiv_slot a _).symm
    _ = x.1 := congrArg Sigma.fst ((quiverVertexVarEquiv a).apply_symm_apply x)
    _ = _ := (quiverVertexSlotEquiv.apply_symm_apply x.1).symm

/-- The inverse vertex renaming preserves the original one-degree-per-half-arrow grading. -/
theorem quiverVertexUnrename_mem
    (f : weightedHomogeneousSubmodule k (sigmaBlockWeight (J := fun s :
      VertexMixedSlot (outgoingSlotCount (Q := Q)) (incomingSlotCount (Q := Q)) ↦ Fin (a s.1)))
      (squarefreeExponent (VertexMixedSlot (outgoingSlotCount (Q := Q))
        (incomingSlotCount (Q := Q))))) :
    (rename (quiverVertexVarEquiv a).symm f.val).IsWeightedHomogeneous sigmaBlockWeight
      (squarefreeExponent (ArrowIndex Q ⊕ ArrowIndex Q)) := by
  let r : (_ →₀ ℕ) →+ (_ →₀ ℕ) :=
    Finsupp.mapDomain.addMonoidHom (quiverVertexSlotEquiv (Q := Q)).symm
  have hf : f.val.IsWeightedHomogeneous (r ∘ sigmaBlockWeight)
      (r (squarefreeExponent _)) := by
    intro d hd
    simp only [← f.property hd, Finsupp.weight_apply, map_finsuppSum,
      map_nsmul, Function.comp_apply]
  have he : (rename (quiverVertexVarEquiv a).symm f.val).IsWeightedHomogeneous
      sigmaBlockWeight (r (squarefreeExponent _)) := by
    rw [rename_eq_aeval]
    exact hf.aeval fun x ↦ by
      simpa only [r, Function.comp_apply, sigmaBlockWeight, Finsupp.mapDomain.addMonoidHom,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.mapDomain_single,
        quiverVertexVarEquiv_symm_slot] using
        (isWeightedHomogeneous_X k sigmaBlockWeight ((quiverVertexVarEquiv a).symm x))
  simpa only [r, Finsupp.mapDomain.addMonoidHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    mapDomain_squarefree] using he

/-- Renaming half-arrow coordinates identifies the actual two multilinear submodules. -/
def quiverVertexPolynomialRenameEquiv :
    weightedHomogeneousSubmodule k (sigmaBlockWeight (J := Sum.elim
      (fun e : ArrowIndex Q ↦ Fin (a e.2.1)) (fun e : ArrowIndex Q ↦ Fin (a e.1))))
        (squarefreeExponent (ArrowIndex Q ⊕ ArrowIndex Q)) ≃ₗ[k]
      weightedHomogeneousSubmodule k (sigmaBlockWeight (J := fun s :
        VertexMixedSlot (outgoingSlotCount (Q := Q)) (incomingSlotCount (Q := Q)) ↦ Fin (a s.1)))
        (squarefreeExponent (VertexMixedSlot (outgoingSlotCount (Q := Q))
          (incomingSlotCount (Q := Q)))) where
  toFun f := ⟨rename (quiverVertexVarEquiv a) f.val, quiverVertexRename_mem a f⟩
  invFun f := ⟨rename (quiverVertexVarEquiv a).symm f.val, quiverVertexUnrename_mem a f⟩
  left_inv f := Subtype.ext (by simp only [rename_rename, Equiv.symm_comp_self, rename_id_apply])
  right_inv f := Subtype.ext (by simp only [rename_rename, Equiv.self_comp_symm, rename_id_apply])
  map_add' f g := by apply Subtype.ext; exact map_add _ _ _
  map_smul' c f := by apply Subtype.ext; exact map_smul _ _ _

/-- The actual arrow-multilinear space is the actual vertex-slot multilinear space. -/
def quiverVertexMultilinearEquiv :
    weightedHomogeneousSubmodule k (arrowWeight (a := a))
        (squarefreeExponent (ArrowIndex Q)) ≃ₗ[k]
      weightedHomogeneousSubmodule k (sigmaBlockWeight (J := fun s :
        VertexMixedSlot (outgoingSlotCount (Q := Q)) (incomingSlotCount (Q := Q)) ↦ Fin (a s.1)))
        (squarefreeExponent (VertexMixedSlot (outgoingSlotCount (Q := Q))
          (incomingSlotCount (Q := Q)))) :=
  (quiverRankOneMultilinearEquiv (k := k) a).trans (quiverVertexPolynomialRenameEquiv a)

/-- The actual quiver substitution, with the incidence tags regrouped by vertex. -/
def quiverVertexSubstitution : MvPolynomial (RepVar a) k →ₐ[k]
    MvPolynomial (VertexMixedVar a (outgoingSlotCount (Q := Q)) (incomingSlotCount (Q := Q))) k :=
  (rename (quiverVertexVarEquiv a)).comp (quiverRankOneSubstitution a)

/-- The multilinear equivalence is exactly the actual regrouped rank-one substitution. -/
theorem quiverVertexMultilinearEquiv_coe
    (f : weightedHomogeneousSubmodule k (arrowWeight (a := a))
      (squarefreeExponent (ArrowIndex Q))) :
    (quiverVertexMultilinearEquiv (k := k) a f :
      MvPolynomial (VertexMixedVar a (outgoingSlotCount (Q := Q))
        (incomingSlotCount (Q := Q))) k) = quiverVertexSubstitution a f.val := by
  change rename (quiverVertexVarEquiv a) (quiverRankOneMultilinearEquiv (k := k) a f).val = _
  rw [quiverRankOneMultilinearEquiv_coe]
  rfl

end Quiver.RepSpace.Spanning
