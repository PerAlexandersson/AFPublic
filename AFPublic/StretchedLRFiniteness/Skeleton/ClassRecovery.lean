/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.FixedDivisor
public import AFPublic.StretchedLRFiniteness.Skeleton.FlagRecovery
import all AFPublic.StretchedLRFiniteness.Skeleton.FlagRecovery
import all AFPublic.StretchedLRFiniteness.Skeleton.ChartForms
import AFPublic.StretchedLRFiniteness.Skeleton.SplitDiagonal
import AFPublic.Shared.RingTheory.Derivation.NormalizerConstants
import Mathlib.Tactic

/-! # The fixed-divisor classes needed in `local-theorem-1` -/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver.RepSpace Derivation Module

variable {N k : Type} [Field N] [Algebra ℂ N] [Field k] [CharZero k] [Algebra k N]
  [Fact (algebraicClosure k N = ⊥)]

omit [Algebra ℂ N] in
private theorem ground_lift (v : N) (hv : ∀ X ∈ relative k N, X v = 0) :
    ∃ a : k, algebraMap k N a = v :=
  mem_base_of_relative_normalizer_constant (⊤ : IntermediateField k N) (vertical ⊤)
    (fun _ ↦ Iff.rfl) v IntermediateField.mem_top (fun X h _ ↦ hv X ((mem_relative X).mpr h))

variable {Q : FiniteAcyclicQuiver} {a b c : Q.Vertex → ℕ}
  {z : ChartVar a b → N} {w : ChartVar b c → N}

/-- The fixed outputs and the complex scalars descend to the relatively
algebraically closed field of constants of the marked cover. -/
theorem FlagDirections.lift (h : FlagDirections (relative k N) z w) :
    ∃ (_ : Algebra ℂ k) (_ : IsScalarTower ℂ k N)
      (x : RepVar (a + b) → k) (y : RepVar (b + c) → k),
      AlgebraicIndependent ℂ (Sum.elim x y) ∧
        algebraMap k N ∘ x = chartMap z ∧ algebraMap k N ∘ y = chartMap w := by
  choose f hf using fun t : ℂ ↦ ground_lift (k := k) (algebraMap ℂ N t)
    (fun X hx ↦ (mem_relative X).mp ((h.tangent X).mp hx).1 t)
  let φ : ℂ →+* k :=
    { toFun := f
      map_one' := (algebraMap k N).injective (by rw [hf, map_one, map_one])
      map_zero' := (algebraMap k N).injective (by rw [hf, map_zero, map_zero])
      map_add' := fun u v ↦ (algebraMap k N).injective (by rw [hf, map_add, map_add, hf, hf])
      map_mul' := fun u v ↦ (algebraMap k N).injective (by rw [hf, map_mul, map_mul, hf, hf]) }
  let _ : Algebra ℂ k := φ.toAlgebra
  let _ : IsScalarTower ℂ k N := IsScalarTower.of_algebraMap_eq fun t ↦ (hf t).symm
  choose x hx using fun i ↦ ground_lift (k := k) (chartMap z i)
    (fun X hX ↦ ((h.tangent X).mp hX).2.1 i)
  choose y hy using fun i ↦ ground_lift (k := k) (chartMap w i)
    (fun X hX ↦ ((h.tangent X).mp hX).2.2 i)
  refine ⟨inferInstance, inferInstance, x, y, ?_, funext hx, funext hy⟩
  apply AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℂ k N)
  have he : IsScalarTower.toAlgHom ℂ k N ∘ Sum.elim x y = Sum.elim (chartMap z) (chartMap w) := by
    funext j
    rcases j with i | i
    · exact hx i
    · exact hy i
  rw [he]
  exact h.output

/-- The outstanding comparison in `local-theorem-1`. Each independent
infinitesimal deformation with fixed determinant should yield one
independent regular closed form on the corresponding flag fiber. -/
def ClassRecovery : Prop :=
  ∀ (Q : FiniteAcyclicQuiver) (a b c : Q.Vertex → ℕ),
    let p : Pair := ⟨Q, a + b, b + c⟩
    TerminalPresentation p → p.IsReduced → 4 ≤ p.coeff → HasLRSubpairRealizations p →
    InteriorRank p a b c →
    ∀ (N k : Type) [Field N] [Algebra ℂ N] [Field k] [CharZero k] [Algebra k N]
      [Algebra ℂ k] [IsScalarTower ℂ k N]
      [Algebra.EssFiniteType k N] [Fact (algebraicClosure k N = ⊥)]
      (z : ChartVar a b → N) (w : ChartVar b c → N),
      FlagDirections (relative k N) z w →
      ∀ (x : RepVar p.source → k) (y : RepVar p.target → k)
        (τ : AIdx p.source p.target ≃ VIdx p.source p.target),
      AlgebraicIndependent ℂ (Sum.elim x y) →
      algebraMap k N ∘ x = chartMap z → algebraMap k N ∘ y = chartMap w →
      ∀ (R : Type) [Fintype R] (D : R → Derivation ℤ k k),
        (FixedDivisor x (determinantPolynomial τ) D →
          ∃ α : R → Module.Dual N (Derivation ℤ N N), ChartForms k z α) ∧
        (FixedDivisor y (rename Sum.swap (determinantPolynomial τ)) D →
          ∃ β : R → Module.Dual N (Derivation ℤ N N), ChartForms k w β)

/-- Passing from the fixed-divisor classes to the two degree estimates. -/
theorem ClassRecovery.flag (h : ClassRecovery) : FlagFormRecovery := by
  rintro ⟨Q, s, t⟩ hterm hp hk hLR a b c hr
  change Q.Vertex → ℕ at a b c
  have hs : s = a + b := hr.source
  have ht : t = b + c := hr.target
  subst s t
  intro N k _ _ _ _ _ _ _ z w hd
  obtain ⟨_, _, x, y, hi, hx, hy⟩ := hd.lift
  let τ := positivePairIndexing hp.1.1
  obtain ⟨⟨R, _, D, hD, hR⟩, ⟨S, _, E, hE, hS⟩⟩ :=
    fixed_divisor_directions _ hp hk τ x y (hi.comp Sum.inl Sum.inl_injective)
      (hi.comp Sum.inr Sum.inr_injective)
  have hc := h Q a b c hterm hp hk hLR hr N k z w hd x y τ hi hx hy
  obtain ⟨α, ha⟩ := (hc R D).1 hD
  obtain ⟨β, hb⟩ := (hc S E).2 hE
  exact ⟨⟨R, inferInstance, α, ha, hR⟩, ⟨S, inferInstance, β, hb, hS⟩⟩

end StretchedLRFiniteness.Skeleton
