/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Algebraic constants fixed by inertia

A valuation trivial on a subfield is trivial on its relative algebraic
closure. An automorphism preserving residues cannot move those elements.
-/

public section

namespace IsGalois

/-- An automorphism preserving residues fixes the elements algebraic over a
fixed subfield contained in the valuation ring. -/
theorem inertia_fixes_algebraic {F N K : Type} [Field F] [Field N] [Algebra F N] [Field K]
    (A : Subring N) (r : A →+* K) (hv : ∀ z : N, z ∈ A ∨ z⁻¹ ∈ A) (g : Gal(N/F))
    (hg : ∀ a b : A, g (a : N) = (b : N) → r b = r a)
    (B : Subfield N) (hb : ∀ z ∈ B, z ∈ A) (hfix : ∀ z ∈ B, g z = z)
    (z : N) (hz : IsAlgebraic B z) : g z = z := by
  let V : ValuationSubring N := ⟨A, hv⟩
  let ρ : B →+* V := Subring.inclusion
    (show B.toSubring ≤ V.toSubring from fun x hx ↦ hb x hx)
  let : Algebra B V := ρ.toAlgebra
  let : IsScalarTower B V N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hmem (x : N) (hx : IsAlgebraic B x) : x ∈ A := by
    have hi : IsIntegral V x := IsIntegral.tower_top hx.isIntegral
    obtain ⟨v, hval⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
    change (v : N) = x at hval
    rw [← hval]
    exact v.property
  let gB : N →ₐ[B] N := {
    toRingHom := g.toRingHom
    commutes' := fun b ↦ hfix b b.property }
  have hgz : IsAlgebraic B (g z) := hz.algHom gB
  have hd : IsAlgebraic B (g z - z) := (hgz.isIntegral.sub hz.isIntegral).isAlgebraic
  let a : A := ⟨z, hmem z hz⟩
  let b : A := ⟨g z, hmem (g z) hgz⟩
  let v : A := ⟨(g z - z)⁻¹, hmem _ hd.inv⟩
  by_contra hn
  have hsub : r (b - a) = 0 := by rw [map_sub, hg a b rfl, sub_self]
  have hone : (b - a) * v = 1 := by
    apply Subtype.ext
    exact mul_inv_cancel₀ (sub_ne_zero.mpr hn)
  have he := congrArg r hone
  rw [map_mul, hsub, zero_mul, map_one] at he
  exact zero_ne_one he

end IsGalois
