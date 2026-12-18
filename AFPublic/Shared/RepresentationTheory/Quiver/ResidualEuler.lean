/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import AFPublic.Shared.RepresentationTheory.Quiver.Hereditary
public import AFPublic.Shared.RepresentationTheory.Quiver.MarkedTangent
public import AFPublic.Shared.RepresentationTheory.Quiver.SchofieldDeterminant
public import AFPublic.Shared.RingTheory.MvPolynomial.Generically
import Mathlib.LinearAlgebra.Dimension.Finrank
import AFPublic.Shared.RepresentationTheory.Quiver.LocalLemma
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ExtVanishing

/-!
# Nonnegative Euler pairings for residual representations

If the Euler pairing is nonnegative for each subrepresentation of the source and each
quotient of the target, it remains so after taking the kernel and cokernel of any morphism.
The initial inequalities hold for a general source under the quotient inequalities on
the target in the companion's `local-lemma-2`.
-/

public section

namespace Quiver.RepSpace

open Module

variable {k Q : Type} [Field k] [Quiver.{0} Q] [Fintype Q]
  [∀ i j : Q, Fintype (i ⟶ j)] {V W : Q → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  {A : RepSpace k Q V} {B : RepSpace k Q W}

/-- Every source subrepresentation and target quotient have nonnegative Euler pairing. -/
@[expose] def SubquotientNonneg (A : RepSpace k Q V) (B : RepSpace k Q W) : Prop :=
  ∀ (K : Subrep A) (L : Subrep B),
    0 ≤ pairEuler k (fun i ↦ K.carrier i) (fun i ↦ W i ⧸ L.carrier i)

/-- The kernel and cokernel of a morphism have nonnegative Euler pairing. -/
theorem SubquotientNonneg.residualEuler_nonneg (h : SubquotientNonneg A B) (f : homSpace A B) :
    0 ≤ residualEuler f.val :=
  h (Subrep.ker f) (Subrep.range f)

/-- The subquotient inequalities persist after passing to the kernel and cokernel. -/
theorem SubquotientNonneg.residual (h : SubquotientNonneg A B) (f : homSpace A B) :
    SubquotientNonneg (residualPair f).1 (residualPair f).2 := by
  change SubquotientNonneg (Subrep.ker f).restrict (Subrep.range f).quotient
  intro K L
  let K' : Subrep A :=
    { carrier := fun i ↦ (K.carrier i).map ((Subrep.ker f).carrier i).subtype
      map_le := by
        intro i j e y hy
        obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hy
        exact ⟨(Subrep.ker f).restrict i j e x, K.map_le i j e ⟨x, hx, rfl⟩, rfl⟩ }
  let L' := L.comap (Subrep.range f).projection
  have hk (i : Q) : finrank k (K'.carrier i) = finrank k (K.carrier i) :=
    Submodule.finrank_map_subtype_eq _ _
  have hl (i : Q) : finrank k (W i ⧸ L'.carrier i) =
      finrank k ((W i ⧸ (Subrep.range f).carrier i) ⧸ L.carrier i) :=
    L.finrank_quotient_comap_of_surjective (Subrep.range f).projection
      (fun i ↦ ((Subrep.range f).carrier i).mkQ_surjective) i
  simpa only [pairEuler, hk, hl] using h K' L'

/-- For a general source, the target quotient inequalities imply all the subquotient
inequalities. -/
theorem generically_subquotientNonneg_of_quotient_nonneg [IsAlgClosed k] (a b : Q → ℕ) :
    MvPolynomial.Generically k fun y : RepVar a → k ↦
      ∀ B : CoordRep k Q b,
        (∀ L : Subrep B, 0 ≤ pairEuler k (fun i ↦ Fin (a i) → k)
          (fun i ↦ (Fin (b i) → k) ⧸ L.carrier i)) →
        SubquotientNonneg ((arrowCoords a a k).symm y) B := by
  apply (generically_forall_subdim_quotient_eulerForm_nonneg (k := k) a b).mono
  intro y hy B hB K L
  have hB' (L : Subrep B) :
      0 ≤ eulerForm Q (fun i ↦ (a i : ℤ))
        (fun i ↦ (finrank k ((Fin (b i) → k) ⧸ L.carrier i) : ℤ)) := by
    simpa only [pairEuler, Module.finrank_fin_fun] using hB L
  exact hy (fun i ↦ finrank k (K.carrier i))
    (fun i ↦ finrank k ((Fin (b i) → k) ⧸ L.carrier i))
    ⟨K, fun _ ↦ rfl⟩ B hB' L (fun _ ↦ rfl)

end Quiver.RepSpace
