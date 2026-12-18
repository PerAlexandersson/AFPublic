/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Stability
import AFPublic.Shared.RepresentationTheory.Quiver.MarkedMap
public import AFPublic.Shared.RepresentationTheory.Quiver.Hereditary

/-! # Homological cores of the fixed-divisor and local normal-space arguments -/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace

universe u v w t t' t''

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
variable {V : Q → Type t} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable {W : Q → Type t'} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
variable {X : Q → Type t''} [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)]
variable {A : RepSpace k Q V} {B : RepSpace k Q W}

/-- The subrepresentation/quotient vanishing argument, independently of any marked map. -/
theorem subrep_quotient_vanishing
    [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
    [∀ i, FiniteDimensional k (V i)] [∀ i, FiniteDimensional k (W i)]
    (L : Subrep B) (hE : Subsingleton (extSpace A B))
    (hle : eulerForm Q (fun i ↦ (Module.finrank k (V i) : ℤ))
      (fun i ↦ (Module.finrank k (W i ⧸ L.carrier i) : ℤ)) ≤ 0) :
    eulerForm Q (fun i ↦ (Module.finrank k (V i) : ℤ))
        (fun i ↦ (Module.finrank k (W i ⧸ L.carrier i) : ℤ)) = 0 ∧
      homSpace A L.quotient = ⊥ ∧ Subsingleton (extSpace A L.restrict) := by
  let := hE
  let := subsingleton_extSpace_quotient hE L
  have he := finrank_homSpace_sub_finrank_extSpace A L.quotient
  rw [Module.finrank_zero_of_subsingleton (R := k) (M := extSpace A L.quotient),
    Nat.cast_zero, sub_zero] at he
  have hz : eulerForm Q (fun i ↦ (Module.finrank k (V i) : ℤ))
      (fun i ↦ (Module.finrank k (W i ⧸ L.carrier i) : ℤ)) = 0 := by lia
  have hH : homSpace A L.quotient = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    lia
  let : Subsingleton (homSpace A L.quotient) := Submodule.subsingleton_iff_eq_bot.mpr hH
  have hex : Function.Exact (covariantConnecting A L) (extSubtypePush A L) :=
    (L.covariantSequence A).exact_connecting_cokerLeft
  have hi : Function.Injective (extSubtypePush A L) :=
    (LinearMap.injective_iff_eq_zero_of_exact hex).mpr (Subsingleton.elim _ _)
  exact ⟨hz, hH, hi.subsingleton⟩

/-- Core of companion `fixed-lemma-divisor`, with `K = ker f` and `I = range f`. -/
theorem fixedDivisor_core
    [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
    [∀ i, FiniteDimensional k (V i)] [∀ i, FiniteDimensional k (W i)]
    (f : homSpace A B) (hE : Subsingleton (extSpace (Subrep.ker f).restrict B))
    (hle : eulerForm Q
      (fun i ↦ (Module.finrank k ((Subrep.ker f).carrier i) : ℤ))
      (fun i ↦ (Module.finrank k (W i ⧸ (Subrep.range f).carrier i) : ℤ)) ≤ 0) :
    eulerForm Q (fun i ↦ (Module.finrank k ((Subrep.ker f).carrier i) : ℤ))
        (fun i ↦ (Module.finrank k (W i ⧸ (Subrep.range f).carrier i) : ℤ)) = 0 ∧
      homSpace (Subrep.ker f).restrict (Subrep.range f).quotient = ⊥ ∧
      Subsingleton (extSpace (Subrep.ker f).restrict (Subrep.range f).restrict) :=
  subrep_quotient_vanishing (Subrep.range f) hE hle

/-- Precomposition of a family of vertex maps by a quiver morphism. -/
def vertexPrecomp (f : homSpace A B) :
    VertexMaps k Q W X →ₗ[k] VertexMaps k Q V X where
  toFun h i := (h i).comp (f.val i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Precomposition of the source of every arrow block by a quiver morphism. -/
def arrowPrecomp (f : homSpace A B) :
    ArrowMaps k Q W X →ₗ[k] ArrowMaps k Q V X where
  toFun z i j a := (z i j a).comp (f.val i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Precomposition commutes with the Hom differential. -/
theorem homDifferential_precomp (f : homSpace A B) (C : RepSpace k Q X)
    (h : VertexMaps k Q W X) :
    arrowPrecomp f (homDifferential B C h) =
      homDifferential A C (vertexPrecomp f h) := by
  ext i j a x
  have hf := LinearMap.congr_fun ((mem_homSpace A B f.val).mp f.property i j a) x
  change C i j a (h i (f.val i x)) - h j (B i j a (f.val i x)) =
    C i j a (h i (f.val i x)) - h j (f.val j (A i j a x))
  rw [show B i j a (f.val i x) = f.val j (A i j a x) from hf]

/-- Pullback of coordinate extension classes along a morphism. -/
def extPullback (f : homSpace A B) (C : RepSpace k Q X) :
    extSpace B C →ₗ[k] extSpace A C :=
  (LinearMap.range (homDifferential B C)).mapQ
    (LinearMap.range (homDifferential A C)) (arrowPrecomp f) <| by
      rintro _ ⟨h, rfl⟩
      exact ⟨vertexPrecomp f h, (homDifferential_precomp f C h).symm⟩

/-- On representatives, pullback precomposes each arrow map. -/
@[simp] theorem extPullback_mk (f : homSpace A B) (C : RepSpace k Q X)
    (z : ArrowMaps k Q W X) :
    extPullback f C ((LinearMap.range (homDifferential B C)).mkQ z) =
      (LinearMap.range (homDifferential A C)).mkQ (arrowPrecomp f z) := rfl

/-- The image of pullback is the kernel of restriction to the kernel of the morphism. -/
theorem exact_extPullback_extRestrict (f : homSpace A B) (C : RepSpace k Q X) :
    Function.Exact (extPullback f C) (extRestrict (Subrep.ker f) C) := by
  intro x
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ :=
      (((Subrep.ker f).contravariantSequence C).exact_cokerLeft_cokerRight x).mp hx
    obtain ⟨z, rfl⟩ := (LinearMap.range
      (homDifferential (Subrep.ker f).quotient C)).mkQ_surjective y
    have hf (i j : Q) (a : i ⟶ j) :
        LinearMap.ker (f.val i) ≤ LinearMap.ker
          ((z i j a).comp ((Subrep.ker f).carrier i).mkQ) := by
      intro v hv
      change z i j a (((Subrep.ker f).carrier i).mkQ v) = 0
      rw [show ((Subrep.ker f).carrier i).mkQ v = 0 from
        (Submodule.Quotient.mk_eq_zero _).mpr hv, map_zero]
    choose z' hz' using fun i j a ↦ exists_comp_of_ker_le (f.val i)
      ((z i j a).comp ((Subrep.ker f).carrier i).mkQ) (hf i j a)
    refine ⟨(LinearMap.range (homDifferential B C)).mkQ z', ?_⟩
    rw [extPullback_mk]
    change Submodule.Quotient.mk (arrowPrecomp f z') =
      Submodule.Quotient.mk ((Subrep.ker f).contravariantArrowRow.left z)
    congr 1
    funext i j a
    exact hz' i j a
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := (LinearMap.range (homDifferential B C)).mkQ_surjective y
    rw [extPullback_mk]
    change Submodule.Quotient.mk
      ((Subrep.ker f).contravariantArrowRow.right (arrowPrecomp f z)) = 0
    have hz : (Subrep.ker f).contravariantArrowRow.right (arrowPrecomp f z) = 0 := by
      ext i j a v
      change z i j a (f.val i v) = 0
      rw [show f.val i v = 0 from v.property, map_zero]
    rw [hz, Submodule.Quotient.mk_zero]

/-- Projection on extensions is injective when extensions to the subobject vanish. -/
theorem extQuotient_injective_of_subsingleton (C : RepSpace k Q V) (L : Subrep B)
    (hE : Subsingleton (extSpace C L.restrict)) :
    Function.Injective (extQuotient C L) := by
  let := hE
  have hex : Function.Exact (extSubtypePush C L) (extQuotient C L) :=
    (L.covariantSequence C).exact_cokerLeft_cokerRight
  exact (LinearMap.injective_iff_eq_zero_of_exact hex).mpr (Subsingleton.elim _ _)

/-- The exact-sequence part of companion `local-eq-normal`.
Only `Ext(ker f, range f) = 0` is assumed; no generic smoothness is asserted. -/
theorem coker_extPullback_equiv (f : homSpace A B)
    (hKI : Subsingleton (extSpace (Subrep.ker f).restrict (Subrep.range f).restrict)) :
    Nonempty ((extSpace A B ⧸ LinearMap.range (extPullback f B)) ≃ₗ[k]
      extSpace (Subrep.ker f).restrict (Subrep.range f).quotient) := by
  let F := (extQuotient (Subrep.ker f).restrict (Subrep.range f)).comp
    (extRestrict (Subrep.ker f) B)
  have hs : Function.Surjective F :=
    (extSpace_quotient_surjective (Subrep.ker f).restrict (Subrep.range f)).comp
      (extSpace_restrict_surjective (Subrep.ker f) B)
  have hex : Function.Exact (extPullback f B) F :=
    (extQuotient_injective_of_subsingleton _ _ hKI).comp_exact_iff_exact.mpr
      (exact_extPullback_extRestrict f B)
  exact ⟨hex.linearEquivOfSurjective hs⟩

namespace Subrep

/-- The vertexwise first isomorphism theorem for a representation morphism. -/
def quotKerEquivRange (f : homSpace A B) (i : Q) :
    (V i ⧸ (ker f).carrier i) ≃ₗ[k] (range f).carrier i :=
  (f.val i).quotKerEquivRange

/-- The first-isomorphism equivalences commute with every arrow. -/
theorem quotKerEquivRange_comm (f : homSpace A B) (i j : Q) (a : i ⟶ j)
    (x : V i ⧸ (ker f).carrier i) :
    (range f).restrict i j a (quotKerEquivRange f i x) =
      quotKerEquivRange f j ((ker f).quotient i j a x) := by
  obtain ⟨x, rfl⟩ := ((ker f).carrier i).mkQ_surjective x
  apply Subtype.ext
  change B i j a (f.val i x) = f.val j (A i j a x)
  exact LinearMap.congr_fun ((mem_homSpace A B f.val).mp f.property i j a) x

end Subrep

/-- Transport a representation along a family of vertexwise linear equivalences. -/
def repTransport (A : RepSpace k Q V) (e : ∀ i, V i ≃ₗ[k] W i) : RepSpace k Q W :=
  fun i j a ↦ (e j).toLinearMap.comp ((A i j a).comp (e i).symm.toLinearMap)

/-- Transport commutes with the chosen vertexwise identifications. -/
@[simp] theorem repTransport_apply (A : RepSpace k Q V) (e : ∀ i, V i ≃ₗ[k] W i)
    (i j : Q) (a : i ⟶ j) (x : V i) :
    repTransport A e i j a (e i x) = e j (A i j a x) := by
  simp [repTransport]

section MarkedMap

variable {d e γ c : Q → ℕ}

/-- A subrepresentation of dimension `e` in dimension `e + γ` gives a morphism
of vertex rank `γ` to a representation of dimension `γ + c`.
This is the final construction in companion `fixed-lemma-divisor`.
The pointwise rank assertion is the definition of `vertexRank`, without importing
its separate general-rank layer. -/
theorem exists_hom_vertexRank_of_subrep (A' : CoordRep k Q d) (K : Subrep A')
    (hK : ∀ i, Module.finrank k (K.carrier i) = e i)
    (hd : ∀ i, d i = e i + γ i) (C : CoordRep k Q c) :
    ∃ (B' : CoordRep k Q (fun i ↦ γ i + c i)) (f : homSpace A' B'),
      (fun i ↦ Module.finrank k (LinearMap.range (f.val i))) = γ := by
  classical
  have hq (i : Q) : Module.finrank k ((Fin (d i) → k) ⧸ K.carrier i) = γ i := by
    have hi := (K.carrier i).finrank_quotient_add_finrank
    rw [hK i, Module.finrank_pi, Fintype.card_fin] at hi
    have hd' := hd i
    lia
  let q (i : Q) : ((Fin (d i) → k) ⧸ K.carrier i) ≃ₗ[k] (Fin (γ i) → k) :=
    LinearEquiv.ofFinrankEq _ _ (by simpa using hq i)
  let t (i : Q) : ((Fin (γ i) → k) × (Fin (c i) → k)) ≃ₗ[k]
      (Fin (γ i + c i) → k) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin (γ i)) (Fin (c i)) k k).symm.trans
      (LinearEquiv.funCongrLeft k k finSumFinEquiv.symm)
  let D := repTransport K.quotient q
  let B' := repTransport (D.prod C) t
  let f' (i : Q) : (Fin (d i) → k) →ₗ[k] (Fin (γ i + c i) → k) :=
    (t i).toLinearMap.comp ((LinearMap.inl k _ _).comp
      ((q i).toLinearMap.comp (K.carrier i).mkQ))
  have hf' : f' ∈ homSpace A' B' := by
    apply (mem_homSpace _ _ _).mpr
    intro i j a
    apply LinearMap.ext
    intro x
    change repTransport (D.prod C) t i j a
      (t i (q i ((K.carrier i).mkQ x), 0)) =
        t j (q j ((K.carrier j).mkQ (A' i j a x)), 0)
    rw [repTransport_apply]
    apply congrArg (t j)
    apply Prod.ext
    · change repTransport K.quotient q i j a (q i ((K.carrier i).mkQ x)) = _
      rw [repTransport_apply]
      rfl
    · change C i j a 0 = 0
      exact map_zero _
  refine ⟨B', ⟨f', hf'⟩, funext fun i ↦ ?_⟩
  have hk : LinearMap.ker (f' i) = K.carrier i := by
    ext x
    change t i (q i ((K.carrier i).mkQ x), 0) = 0 ↔ x ∈ K.carrier i
    simp only [(t i).map_eq_zero_iff, Prod.mk_eq_zero, eq_self, and_true,
      (q i).map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero _
  have hr := (f' i).finrank_range_add_finrank_ker
  rw [hk, hK i, Module.finrank_pi, Fintype.card_fin] at hr
  change Module.finrank k (LinearMap.range (f' i)) = γ i
  have hd' := hd i
  lia

end MarkedMap

end Quiver.RepSpace
