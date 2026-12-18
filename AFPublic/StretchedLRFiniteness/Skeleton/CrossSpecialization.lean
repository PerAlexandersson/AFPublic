/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.BranchSwap

/-! # Cross-specialization on the critical divisor -/

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver.RepSpace

variable {Q : FiniteAcyclicQuiver} {s t : Q.Vertex → ℕ}

local notation "R₀" => MvPolynomial (ChartVar s t) ℂ

/-- A polynomial that vanishes on the crossed diagonal coordinates of two lifts
with the same critical reduction is divisible by the universal determinant. -/
public theorem cross_specialization (ι : AIdx s t ≃ VIdx s t)
    {N K : Type} [Field N] [Field K] (A : Subring N) (r : A →+* K) (p q : R₀ →+* A)
    (hr : ∀ u, r (q u) = r (p u)) (hd : ∀ u, r (p u) = 0 ↔ criticalEquation ι ∣ u)
    (f : MvPolynomial (RepVar s ⊕ RepVar t) ℂ)
    (hf : MvPolynomial.eval₂Hom (p.comp C)
      (Sum.elim (fun a ↦ p (X (.inr (.inl a)))) (fun b ↦ q (X (.inr (.inr (.inl b)))))) f = 0) :
    determinantPolynomial ι ∣ f := by
  let e : RepVar s ⊕ RepVar t → ChartVar s t := Sum.inr ∘ diagonalEntry
  let v : RepVar s ⊕ RepVar t → A :=
    (Sum.elim (fun a ↦ p (X (.inr (.inl a)))) (fun b ↦ q (X (.inr (.inr (.inl b))))))
  let ψ := MvPolynomial.eval₂Hom (p.comp C) v
  have he : r.comp ψ = (r.comp p).comp (rename e).toRingHom := by
    apply ringHom_ext
    · intro c
      change r (eval₂Hom (p.comp C) v (C c)) = r (p (rename e (C c)))
      rw [eval₂Hom_C, RingHom.comp_apply, rename_C]
    · intro j
      change r (eval₂Hom (p.comp C) v (X j)) = r (p (rename e (X j)))
      rw [eval₂Hom_X', rename_X]
      cases j with
      | inl a => rfl
      | inr b => exact hr _
  have hz : r (p (rename e f)) = 0 := by
    change ((r.comp p).comp (rename e).toRingHom) f = 0
    rw [← he, RingHom.comp_apply, show ψ f = 0 from hf, map_zero]
  have hdiv : rename e (determinantPolynomial ι) ∣ rename e f := by
    simpa only [criticalEquation, rename_rename] using (hd _).mp hz
  let z : ChartVar s t → MvPolynomial (RepVar s ⊕ RepVar t) ℂ :=
    Sum.elim (fun _ ↦ 0)
      (Sum.elim (fun a ↦ X (.inl a)) (Sum.elim (fun b ↦ X (.inr b)) (fun _ ↦ 0)))
  have hze : z ∘ e = X := by
    funext j
    cases j <;> rfl
  have hleft (u : MvPolynomial (RepVar s ⊕ RepVar t) ℂ) : aeval z (rename e u) = u := by
    rw [aeval_rename, hze, aeval_X_left_apply]
  have h := map_dvd (aeval z) hdiv
  rwa [hleft, hleft] at h

end StretchedLRFiniteness.Skeleton
