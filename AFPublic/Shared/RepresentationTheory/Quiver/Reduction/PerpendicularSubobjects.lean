/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalLattice
import AFPublic.Shared.RepresentationTheory.Quiver.HomologicalCores
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularProjectives
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Hereditary

/-! # Actual subobjects in the perpendicular category -/

public section

namespace Quiver.RepSpace.Reduction

set_option backward.isDefEq.respectTransparency.types false

variable {k Q : Type} [Field k] [Quiver.{0} Q]
variable {V W : Q → Type}
variable [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]

/-- Perpendicularity is extension closed, with no exceptionality or finiteness hypothesis. -/
theorem perpendicular_of_subobject_and_quotient (E : RepSpace k Q V)
    {B : RepSpace k Q W} (K : Subrep B)
    (hKH : Subsingleton (homSpace E K.restrict))
    (hKE : Subsingleton (extSpace E K.restrict))
    (hQH : Subsingleton (homSpace E K.quotient))
    (hQE : Subsingleton (extSpace E K.quotient)) :
    Subsingleton (homSpace E B) ∧ Subsingleton (extSpace E B) := by
  let _ := hKH
  let _ := hKE
  let _ := hQH
  let _ := hQE
  obtain ⟨_, h12, _, _, h45, _⟩ := covariant_six_term_exact E K
  have hHom : Function.Injective (homQuotient E K) :=
    (LinearMap.injective_iff_eq_zero_of_exact h12).mpr (Subsingleton.elim _ _)
  have hExt : Function.Injective (extQuotient E K) :=
    (LinearMap.injective_iff_eq_zero_of_exact h45).mpr (Subsingleton.elim _ _)
  exact ⟨hHom.subsingleton, hExt.subsingleton⟩

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- A subobject of Euler-perpendicular dimension automatically belongs to E-perp,
as does its quotient. Hom injects, Euler forces Ext zero, and exactness supplies the rest. -/
theorem perpendicular_subobject_of_euler_zero {e b : Q → ℕ}
    (E : CoordRep k Q e) (B : CoordRep k Q b) (K : Subrep B)
    (hH : Subsingleton (homSpace E B)) (hExt : Subsingleton (extSpace E B))
    (hEuler : eulerForm Q (fun i ↦ (e i : ℤ))
      (fun i ↦ (Module.finrank k (K.carrier i) : ℤ)) = 0) :
    (Subsingleton (homSpace E K.restrict) ∧ Subsingleton (extSpace E K.restrict)) ∧
      Subsingleton (homSpace E K.quotient) ∧ Subsingleton (extSpace E K.quotient) := by
  let _ := hH
  let _ := hExt
  obtain ⟨hInjective, _, h23, _, _, hSurjective⟩ := covariant_six_term_exact E K
  have hKH : Subsingleton (homSpace E K.restrict) := hInjective.subsingleton
  have hKE : Subsingleton (extSpace E K.restrict) := by
    apply (homSpace_eq_bot_iff_subsingleton_extSpace E K.restrict ?_).mp
      (Submodule.subsingleton_iff_eq_bot.mp hKH)
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hEuler
  let _ := hKE
  have hinj : Function.Injective (covariantConnecting E K) :=
    (LinearMap.injective_iff_eq_zero_of_exact h23).mpr (Subsingleton.elim _ _)
  exact ⟨⟨hKH, hKE⟩, hinj.subsingleton, hSurjective.subsingleton⟩

/-- Every old subobject of a dimension in the new-quiver cone is eligible for the
perpendicular equivalence. There is no hidden restriction to a selected subobject. -/
theorem perpendicular_subobject_of_dimMap {e b : Q → ℕ}
    (L : PerpendicularLatticeData k e) (E : CoordRep k Q e) (B : CoordRep k Q b)
    (K : Subrep B) (d : L.reduced.Vertex → ℕ)
    (hK : (fun i ↦ Module.finrank k (K.carrier i)) = L.dimMap d)
    (hH : Subsingleton (homSpace E B)) (hExt : Subsingleton (extSpace E B)) :
    (Subsingleton (homSpace E K.restrict) ∧ Subsingleton (extSpace E K.restrict)) ∧
      Subsingleton (homSpace E K.quotient) ∧ Subsingleton (extSpace E K.quotient) := by
  apply perpendicular_subobject_of_euler_zero E B K hH hExt
  have hdim : (fun i ↦ (Module.finrank k (K.carrier i) : ℤ)) =
      fun i ↦ (L.dimMap d i : ℤ) :=
    funext fun i ↦ congrArg (fun n : ℕ ↦ (n : ℤ)) (congrFun hK i)
  rw [hdim]
  exact (L.image_iff_euler_zero _).mp ⟨fun i ↦ (d i : ℤ), L.map_nat d⟩

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Kernels, images and cokernels of every morphism between perpendicular objects remain
perpendicular. The first isomorphism theorem is used on the actual representations. -/
theorem perpendicular_kernel_range_quotient {e a b : Q → ℕ}
    [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    (E : CoordRep k Q e) (A : CoordRep k Q a) (B : CoordRep k Q b) (f : homSpace A B)
    (hAH : Subsingleton (homSpace E A)) (hAE : Subsingleton (extSpace E A))
    (hBH : Subsingleton (homSpace E B)) (hBE : Subsingleton (extSpace E B)) :
    (Subsingleton (homSpace E (Subrep.ker f).restrict) ∧
      Subsingleton (extSpace E (Subrep.ker f).restrict)) ∧
    (Subsingleton (homSpace E (Subrep.range f).restrict) ∧
      Subsingleton (extSpace E (Subrep.range f).restrict)) ∧
    Subsingleton (homSpace E (Subrep.range f).quotient) ∧
      Subsingleton (extSpace E (Subrep.range f).quotient) := by
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ (i j : Q) : Fintype (i ⟶ j) := Fintype.ofFinite (i ⟶ j)
  let _ := hAH
  let _ := hAE
  let _ := hBH
  let _ := hBE
  let K := Subrep.ker f
  let I := Subrep.range f
  obtain ⟨hKI, _, _, h34, _, hQS⟩ := covariant_six_term_exact E K
  obtain ⟨hII, _, h23, _, _, hCS⟩ := covariant_six_term_exact E I
  have hKH : Subsingleton (homSpace E K.restrict) := hKI.subsingleton
  have hIH : Subsingleton (homSpace E I.restrict) := hII.subsingleton
  let s := Subrep.quotKerEquivRange f
  have htrans : transport s K.quotient = I.restrict := by
    refine Quiver.RepSpace.ext fun i j c ↦ LinearMap.ext fun x ↦ ?_
    change (s j) (K.quotient i j c ((s i).symm x)) = I.restrict i j c x
    rw [← Subrep.quotKerEquivRange_comm f]
    exact congrArg (I.restrict i j c) ((s i).apply_symm_apply x)
  have hQH : Subsingleton (homSpace E K.quotient) := by
    have h := homSpaceTransport (fun i ↦ LinearEquiv.refl k (Fin (e i) → k)) s E K.quotient
    change homSpace E K.quotient ≃ₗ[k] homSpace E (transport s K.quotient) at h
    rw [htrans] at h
    let _ := hIH
    exact h.injective.subsingleton
  have hQE : Subsingleton (extSpace E K.quotient) := hQS.subsingleton
  have hKE : Subsingleton (extSpace E K.restrict) := by
    let _ := hQH
    have hi : Function.Injective (extSubtypePush E K) :=
      (LinearMap.injective_iff_eq_zero_of_exact h34).mpr (Subsingleton.elim _ _)
    exact hi.subsingleton
  have hIE : Subsingleton (extSpace E I.restrict) := by
    have h := finrank_extSpace_transport
      (fun i ↦ LinearEquiv.refl k (Fin (e i) → k)) s E K.quotient
    change Module.finrank k (extSpace E K.quotient) =
      Module.finrank k (extSpace E (transport s K.quotient)) at h
    rw [htrans] at h
    let _ := hQE
    apply (Module.finrank_zero_iff (R := k)).mp
    rw [← h]
    exact Module.finrank_zero_of_subsingleton
  have hCH : Subsingleton (homSpace E I.quotient) := by
    let _ := hIE
    have hi : Function.Injective (covariantConnecting E I) :=
      (LinearMap.injective_iff_eq_zero_of_exact h23).mpr (Subsingleton.elim _ _)
    exact hi.subsingleton
  exact ⟨⟨hKH, hKE⟩, ⟨hIH, hIE⟩, hCH, hCS.subsingleton⟩

end Quiver.RepSpace.Reduction
