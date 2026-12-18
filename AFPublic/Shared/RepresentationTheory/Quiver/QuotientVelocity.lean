/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.TangentCount

/-!
# Velocities with the cokernel as target

Stationary marked velocities lift all cokernel directions. If all source
directions are already available, the new pair has full velocity space.
-/

public section

noncomputable section

namespace Quiver.RepSpace

variable {k Q : Type} [Field k] [Quiver.{0} Q] {V W : Q → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  {A : RepSpace k Q V} {B : RepSpace k Q W}

private def connectionOfBasis {U : Type} [AddCommGroup U] [Module k U]
    [FiniteDimensional k U] (δ : Derivation ℤ k k) : Connection δ U := by
  let e := (Module.finBasis k U).equivFun
  refine {
    toFun := fun x => e.symm (fun i => δ (e x i))
    map_zero' := ?_
    map_add' := ?_
    leibniz := ?_ }
  · apply e.injective
    ext i
    simp
  · intro x y
    apply e.injective
    ext i
    simp
  · intro t x
    apply e.injective
    ext i
    simp only [LinearEquiv.apply_symm_apply, map_smul, map_add, Pi.smul_apply, Pi.add_apply]
    simpa only [smul_eq_mul, mul_comm (e x i) (δ t), add_comm] using δ.leibniz t (e x i)

private theorem lift_coker_with_zero_source (f : VertexMaps k Q V W)
    (Y : RepSpace k Q (fun i => W i ⧸ LinearMap.range (f i))) :
    ∃ B' : RepSpace k Q W, ∃ hp : (0, B') ∈ markedPairs f,
      (kerCoker f ⟨(0, B'), hp⟩).2 = Y := by
  have hr (i : Q) := ((f i).range.mkQ).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (f i).range.mkQ_surjective)
  choose s hs using hr
  let B' : RepSpace k Q W := fun i j a =>
    (s j).comp ((Y i j a).comp (f i).range.mkQ)
  have hp : (0, B') ∈ markedPairs f := by
    apply (mem_markedPairs _ _).mpr
    intro i j a
    refine LinearMap.ext fun x ↦ ?_
    change s j (Y i j a ((f i).range.mkQ (f i x))) =
      f j ((0 : RepSpace k Q V) i j a x)
    have hz : (f i).range.mkQ (f i x) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self (f i) x)
    simp only [hz, map_zero, zero_apply, LinearMap.zero_apply]
  refine ⟨B', hp, ?_⟩
  funext i j a
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := (f i).range.mkQ_surjective y
  rw [kerCoker_coker_apply]
  change (f j).range.mkQ (s j (Y i j a ((f i).range.mkQ x))) = _
  exact LinearMap.congr_fun (hs j) _

/-- Full stationary velocities and unrestricted source velocities give all
velocities for the pair with the original source and the cokernel as target. -/
theorem pairVelocity_quotient_top [∀ i, FiniteDimensional k (W i)] (f : homSpace A B)
    (hf : ∀ p : markedPairs f.val, (p.val, 0) ∈ markedVelocity A B f.val)
    (hs : ∀ U : RepSpace k Q V, (U, 0) ∈ pairVelocity A B) :
    pairVelocity A (residualPair f).2 = ⊤ := by
  let C := (residualPair f).2
  let S := pairVelocity A C
  have hright (Y : RepSpace k Q (fun i => W i ⧸ LinearMap.range (f.val i))) :
      (0, Y) ∈ S := by
    obtain ⟨B', hp, hY⟩ := lift_coker_with_zero_source f.val Y
    obtain ⟨δ, d, e, h⟩ := (mem_markedVelocity f.val (0, B') 0).mp (hf ⟨(0, B'), hp⟩)
    have hzero (i : Q) : (d i).diff (e i) (f.val i) = 0 :=
      (congrFun (congrArg Prod.snd h) i).symm
    let e' (i : Q) := (d i).onCoker (e i) (f.val i) (hzero i)
    have hA : (0 : RepSpace k Q V) = arrowVelocity A d := congrArg Prod.fst (congrArg Prod.fst h)
    have hB : B' = arrowVelocity B e := congrArg Prod.snd (congrArg Prod.fst h)
    refine (mem_pairVelocity _).mpr ⟨δ, d, e', Prod.ext hA ?_⟩
    rw [← hY]
    funext i j a
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨x, rfl⟩ := (f.val i).range.mkQ_surjective y
    simp only [kerCoker_coker_apply, hB, arrowVelocity, Connection.diff_apply,
      e', Connection.onCoker_mkQ, C, residualPair, map_sub]
    rfl
  have hleft (U : RepSpace k Q V) : (U, 0) ∈ S := by
    obtain ⟨δ, d, e, h⟩ := (mem_pairVelocity (U, 0)).mp (hs U)
    let e' (i : Q) := connectionOfBasis (U := W i ⧸ LinearMap.range (f.val i)) δ
    have hA : U = arrowVelocity A d := congrArg Prod.fst h
    have hU : (U, arrowVelocity C e') ∈ S :=
      (mem_pairVelocity _).mpr ⟨δ, d, e', Prod.ext hA rfl⟩
    simpa only [Prod.mk_sub_mk, sub_zero, sub_self] using
      S.sub_mem hU (hright (arrowVelocity C e'))
  apply eq_top_iff.mpr
  rintro ⟨U, Y⟩ _
  simpa only [Prod.mk_add_mk, add_zero, zero_add] using S.add_mem (hleft U) (hright Y)

end Quiver.RepSpace
