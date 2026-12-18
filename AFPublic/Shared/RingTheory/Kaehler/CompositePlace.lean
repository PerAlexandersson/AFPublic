/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Kaehler.DifferentialPlace

/-! # Composition of differential places -/

public section

namespace DifferentialPlace

/-- The composite valuation and residue map still have compatible derivation lifts. -/
theorem comp {L M K : Type} [Field L] [Field M] [Field K] [Algebra L M] [Algebra L K]
    [Algebra M K] [IsScalarTower L M K] (p : DifferentialPlace L M) (q : DifferentialPlace M K) :
    Nonempty (DifferentialPlace L K) := by
  let r := q.e.restrictScalars L
  let S : Subalgebra L K := (p.S.comap r).map (q.S.val.restrictScalars L)
  have hS (x : K) : x ∈ S ↔ ∃ a : q.S, a.val = x ∧ q.e a ∈ p.S := by
    change (∃ a : q.S, q.e a ∈ p.S ∧ a.val = x) ↔ _
    exact exists_congr fun _ ↦ and_comm
  have hle : S ≤ q.S.restrictScalars L := by
    intro x hx
    obtain ⟨a, rfl, _⟩ := (hS x).mp hx
    exact a.property
  let g : S →ₐ[L] q.S.restrictScalars L := Subalgebra.inclusion hle
  let u := r.comp g
  let e : S →ₐ[L] L := p.e.comp (u.codRestrict p.S fun x ↦ by
    obtain ⟨a, ha, hp⟩ := (hS x.val).mp x.property
    have heq : g x = a := Subtype.ext ha.symm
    change q.e (g x) ∈ p.S
    rwa [heq])
  let point (a : q.S) (ha : q.e a ∈ p.S) : S := ⟨a.val, (hS _).mpr ⟨a, rfl, ha⟩⟩
  have he (a : q.S) (ha : q.e a ∈ p.S) : e (point a ha) = p.e ⟨q.e a, ha⟩ := by rfl
  have hv (x : K) : x ∈ S ∨ x⁻¹ ∈ S := by
    obtain ⟨B, hB, hsub⟩ := q.valuation_over p.S p.valuation
    have hBS : B ≤ S := fun y hy ↦ (hS y).mpr (hsub ⟨y, hy⟩)
    exact (hB x).imp (fun hx ↦ hBS hx) (fun hx ↦ hBS hx)
  refine ⟨⟨S, e, hv, fun x hx ↦ ?_, fun X ↦ ?_⟩⟩
  · obtain ⟨a, ha, hp⟩ := (hS x.val).mp x.property
    have hpt : point a hp = x := Subtype.ext ha
    have hxe : e x = p.e ⟨q.e a, hp⟩ := (congrArg e hpt.symm).trans (he a hp)
    have hne : p.e ⟨q.e a, hp⟩ ≠ 0 := fun hzero ↦ hx (hxe.trans hzero)
    have hn : q.e a ≠ 0 := by
      intro hzero
      exact hne ((congrArg p.e (show (⟨q.e a, hp⟩ : p.S) = 0 from Subtype.ext hzero)).trans
        (map_zero p.e))
    have ha₀ : a.val ≠ 0 := fun hzero ↦
      hn ((congrArg q.e (show a = 0 from Subtype.ext hzero)).trans (map_zero q.e))
    let b : q.S := ⟨a.val⁻¹, q.unit a hn⟩
    have hab : a * b = 1 := Subtype.ext (mul_inv_cancel₀ ha₀)
    have hb : q.e b = (q.e a)⁻¹ := by
      apply mul_left_cancel₀ hn
      rw [← map_mul, hab, map_one, mul_inv_cancel₀ hn]
    refine (hS _).mpr ⟨b, congrArg Inv.inv ha, ?_⟩
    rw [hb]
    exact p.unit ⟨q.e a, hp⟩ hne
  · obtain ⟨Z, hZL, hZS⟩ := p.lift X
    obtain ⟨Y, hYM, hYS⟩ := q.lift Z
    refine ⟨Y, ?_, ?_⟩
    · intro a
      rw [IsScalarTower.algebraMap_apply L M K, hYM, hZL, ← IsScalarTower.algebraMap_apply]
    · intro x
      obtain ⟨a, ha, hp⟩ := (hS x.val).mp x.property
      obtain ⟨b, hb, hbe⟩ := hYS a
      obtain ⟨c, hc, hce⟩ := hZS ⟨q.e a, hp⟩
      have hbc : q.e b = c.val := hbe.trans hc
      have hbS : q.e b ∈ p.S := hbc.symm ▸ c.property
      refine ⟨point b hbS, ?_, ?_⟩
      · rw [← ha, hb]
      · have hpt : point a hp = x := Subtype.ext ha
        have hxe : e x = p.e ⟨q.e a, hp⟩ := (congrArg e hpt.symm).trans (he a hp)
        calc
          e (point b hbS) = p.e c := (he b hbS).trans (congrArg p.e (Subtype.ext hbc))
          _ = X (p.e ⟨q.e a, hp⟩) := hce
          _ = X (e x) := congrArg X hxe.symm

end DifferentialPlace
