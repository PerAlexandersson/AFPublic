/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.FreeGraphMotion

/-! # The polynomial chart before extending to its fraction field -/

public section

namespace Quiver.RepSpace

open MvPolynomial

variable {Q : Type} [Quiver.{0} Q]

variable {b c : Q → ℕ} in
/-- The chart map commutes with coefficient homomorphisms. -/
theorem chartMap_map {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (x : ChartVar b c → R) : chartMap (f ∘ x) = f ∘ chartMap x := by
  funext t
  have h := chartBlock_map f (chartPtEquiv x) t.1.1 t.1.2.1 t.1.2.2
  exact (congrFun (congrFun h (finSumFinEquiv.symm t.2.1)) (finSumFinEquiv.symm t.2.2)).symm

variable {k ε : Type} [Field k] {b c : Q → ℕ}

local notation "A" => MvPolynomial (FreeGraphVar ε b c) k
local notation "F" => FractionRing A
local notation "P" => MvPolynomial (AIdx c b) F
local notation "ι" => (fun i : FreeGraphVar ε b c ↦ algebraMap A F (X i))

variable (k ε b c) in
/-- The free graph point with its off-diagonal entries still in a polynomial ring. -/
@[expose] noncomputable def freeGraphPolynomial : ChartVar b c → P :=
  Sum.elim (fun t ↦ C (ι (.inr (.inl t))))
    (Sum.elim (fun t ↦ C (ι (.inr (.inr (.inl t)))))
      (Sum.elim (fun t ↦ C (ι (.inr (.inr (.inr t))))) X))

variable (k ε b c) in
/-- Embedding the polynomial chart into its fraction field gives the free graph point. -/
theorem freeGraphPolynomial_eq :
    algebraMap P (FractionRing P) ∘ freeGraphPolynomial k ε b c = freeGraphPoint k ε b c := by
  funext t
  rcases t with t | (t | (t | t)) <;> rfl

end Quiver.RepSpace
