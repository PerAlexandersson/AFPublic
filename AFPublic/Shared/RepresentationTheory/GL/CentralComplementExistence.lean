/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.GL.CentralCharacterHom
import TauCeti.RepresentationTheory.Rep.DirectSum.Basic
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.GL.ComplementHom
public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.SignedColumns
public import AFPublic.Shared.RepresentationTheory.GL.ArmCharacterHom
import AFPublic.Shared.RepresentationTheory.GL.DeterminantHom
import AFPublic.Shared.RepresentationTheory.GL.LittlewoodRichardsonHom
import AFPublic.Shared.RepresentationTheory.GL.WeylHom
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.LittlewoodRichardson

/-! # Nonzero central character spaces supply a nonnegative complement -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace TauCeti

open _root_.Matrix YoungDiagram

/-- The nonnegative central complement follows from positive multiplicity itself. -/
theorem exists_complement_of_pos_centralCharacterSpace (n : ℕ) (c : ℤ)
    (lam mu D : YoungDiagram) (hD : D.colLen 0 ≤ n)
    (hpos : 0 < Module.finrank ℂ (Representation.linearCharacterSpace
      (((weylRepOfShape ℂ n lam).dual.tprod (weylRepOfShape ℂ n mu).dual).tprod
        (weylRepOfShape ℂ n D).dual)
      ((GeneralLinearGroup.det : GL (Fin n) ℂ →* ℂˣ) ^ c))) :
    ∃ nu : YoungDiagram, ComplementCertificate n (-c) D nu ∧ Nonempty (LRTableau lam nu mu) := by
  classical
  let l := (weightOfShape n D).dual.shift (-c)
  let P := {p : (lam.card + mu.card).Partition // (ofPartition p).colLen 0 ≤ n}
  let _ (p : P) : Fintype (LRTableau lam (ofPartition p.val) mu) := Fintype.ofFinite _
  let _ : Fintype P := Fintype.ofFinite _
  let I := Σ p : P, LRTableau lam (ofPartition p.val) mu
  obtain ⟨E⟩ := nonempty_equiv_detPower_tprod_dual_rational n D hD (-c)
  obtain ⟨F⟩ := nonempty_equiv_tprod_weylRepOfShape_lrTableau n lam mu
  rw [finrank_centralCharacterSpace_eq_intertwining,
    finrank_intertwining_congr_left _ E, finrank_intertwining_congr_right _ F,
    (Representation.IntertwiningMap.directSumLinearEquiv _ _).finrank_eq,
    Module.finrank_pi_fintype] at hpos
  have hh (i : I) : Module.finrank ℂ ((rationalWeylRep ℂ n l).IntertwiningMap
      (weylRepOfShape ℂ n (ofPartition i.1.val))) =
        if l = weightOfShape n (ofPartition i.1.val) then 1 else 0 := by
    obtain ⟨H⟩ := nonempty_equiv_weylRepOfShape_rational n (ofPartition i.1.val) i.1.property
    rw [finrank_intertwining_congr_right _ H, finrank_intertwining_rationalWeylRep]
  change 0 < ∑ i : I, Module.finrank ℂ ((rationalWeylRep ℂ n l).IntertwiningMap
    (weylRepOfShape ℂ n (ofPartition i.1.val))) at hpos
  simp_rw [hh] at hpos
  obtain ⟨i, _, hi⟩ := Finset.sum_pos_iff.mp hpos
  have he : l = weightOfShape n (ofPartition i.1.val) := by
    by_contra hn
    simp only [hn, ite_false, Nat.lt_irrefl] at hi
  refine ⟨ofPartition i.1.val, ⟨hD, i.1.property, ?_⟩, ⟨i.2⟩⟩
  intro j hj
  let q : Fin n := ⟨j, hj⟩
  have hq := congrArg (fun w : DominantWeight n ↦ w.val q) he
  have hr : q.rev.val = n - 1 - j := by rw [Fin.val_rev]; dsimp only [q]; lia
  simp only [l, DominantWeight.shift_apply, DominantWeight.dual_apply, weightOfShape_apply]
    at hq
  rw [hr] at hq
  dsimp only [q] at hq
  lia

end TauCeti
