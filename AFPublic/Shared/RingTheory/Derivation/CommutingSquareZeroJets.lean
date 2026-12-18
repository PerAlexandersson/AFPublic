/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.RingTheory.Derivation.TrivSqZeroExt
import Mathlib.Tactic

/-! # Two square-zero shifts with the mixed coefficient retained -/

public section

noncomputable section

namespace SquareZeroJet

open TrivSqZeroExt

variable {F R S : Type*} [CommRing F] [CommRing R] [CommRing S]
  [Algebra F R] [Algebra F S]

/-- Coefficientwise extension of an actual relative algebra map to dual numbers. -/
@[expose] def coefficientMap (phi : R →ₐ[F] S) : DualNumber R →ₐ[F] DualNumber S where
  toFun x := ⟨phi x.fst, phi x.snd⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · change phi (x.fst + y.fst) = phi x.fst + phi y.fst
      exact map_add phi _ _
    · change phi (x.snd + y.snd) = phi x.snd + phi y.snd
      exact map_add phi _ _
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · change phi (x.fst * y.fst) = phi x.fst * phi y.fst
      exact map_mul phi _ _
    · change phi (x.fst * y.snd + x.snd * y.fst) =
        phi x.fst * phi y.snd + phi x.snd * phi y.fst
      simp
  commutes' r := by
    apply TrivSqZeroExt.ext
    · change phi (algebraMap F R r) = algebraMap F S r
      exact phi.commutes r
    · change phi 0 = 0
      exact map_zero phi

@[simp] theorem coefficientMap_fst (phi : R →ₐ[F] S) (x : DualNumber R) :
    fst (coefficientMap phi x) = phi x.fst := rfl

@[simp] theorem coefficientMap_snd (phi : R →ₐ[F] S) (x : DualNumber R) :
    snd (coefficientMap phi x) = phi x.snd := rfl

/-- The relative derivation is the epsilon coefficient of an actual algebra map. -/
@[expose] def shift (d : Derivation F R R) : R →ₐ[F] DualNumber R :=
  (TauCeti.derivationToTrivSqZeroExtEquivLift F R R d).val

@[simp] theorem shift_fst (d : Derivation F R R) (r : R) : fst (shift d r) = r := by
  simp [shift]

@[simp] theorem shift_snd (d : Derivation F R R) (r : R) : snd (shift d r) = d r := by
  simp [shift]

/-- Naturality uses a differential F-algebra map, rather than an unrelated embedding. -/
theorem shift_natural (phi : R →ₐ[F] S) (d : Derivation F R R) (e : Derivation F S S)
    (h : ∀ r, e (phi r) = phi (d r)) :
    (coefficientMap phi).comp (shift d) = (shift e).comp phi := by
  refine AlgHom.ext fun r ↦ ?_
  apply TrivSqZeroExt.ext
  · simp
  · simpa using (h r).symm

/-- Swapping the two infinitesimal parameters preserves the full mixed term. -/
@[expose] def swap : DualNumber (DualNumber R) ≃ₐ[F] DualNumber (DualNumber R) where
  toFun x := ⟨⟨x.fst.fst, x.snd.fst⟩, ⟨x.fst.snd, x.snd.snd⟩⟩
  invFun x := ⟨⟨x.fst.fst, x.snd.fst⟩, ⟨x.fst.snd, x.snd.snd⟩⟩
  left_inv x := by ext <;> rfl
  right_inv x := by ext <;> rfl
  map_add' x y := by ext <;> rfl
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · apply TrivSqZeroExt.ext <;> rfl
    · apply TrivSqZeroExt.ext
      · rfl
      · change (x.fst.fst * y.snd.snd + x.fst.snd * y.snd.fst) +
          (x.snd.fst * y.fst.snd + x.snd.snd * y.fst.fst) =
            (x.fst.fst * y.snd.snd + x.snd.fst * y.fst.snd) +
              (x.fst.snd * y.snd.fst + x.snd.snd * y.fst.fst)
        ring
  commutes' _ := rfl

@[simp] theorem swap_fst_fst (x : DualNumber (DualNumber R)) :
    fst (fst (swap (F := F) x)) = x.fst.fst := rfl

@[simp] theorem swap_fst_snd (x : DualNumber (DualNumber R)) :
    snd (fst (swap (F := F) x)) = x.snd.fst := rfl

@[simp] theorem swap_snd_fst (x : DualNumber (DualNumber R)) :
    fst (snd (swap (F := F) x)) = x.fst.snd := rfl

@[simp] theorem swap_snd_snd (x : DualNumber (DualNumber R)) :
    snd (snd (swap (F := F) x)) = x.snd.snd := rfl

/-- Compose two actual algebra maps; the mixed coefficient is e(d(r)). -/
@[expose] def twoShift (d e : Derivation F R R) : R →ₐ[F] DualNumber (DualNumber R) :=
  (coefficientMap (shift e)).comp (shift d)

/-- Commutation is required only in the mixed coefficient. -/
theorem twoShift_commute (d e : Derivation F R R) (h : ∀ r, e (d r) = d (e r)) :
    twoShift d e = (swap (F := F)).toAlgHom.comp (twoShift e d) := by
  refine AlgHom.ext fun r ↦ ?_
  change coefficientMap (shift e) (shift d r) =
    swap (F := F) (coefficientMap (shift d) (shift e r))
  ext <;> simp only [swap_fst_fst, swap_fst_snd, swap_snd_fst, swap_snd_snd,
    coefficientMap_fst, coefficientMap_snd, shift_fst, shift_snd, h]

/-- Extract the coefficient of epsilon*eta; cancellation of a nilpotent is unnecessary. -/
theorem mixed_injective : Function.Injective
    (fun r : R ↦ (inr (inr r) : DualNumber (DualNumber R))) := by
  exact fun r s h ↦ congrArg (fun x : DualNumber (DualNumber R) ↦ x.snd.snd) h

/-- This is the exact point identity used on a commutative group functor. -/
theorem rectangle {G : Type*} [AddCommGroup G] (g00 g10 g01 g11 : G) :
    (g11 - g01) - (g10 - g00) = (g11 - g10) - (g01 - g00) := by
  abel

/-- Once first-order naturality gives the two coordinate evaluations, extract closedness.
The function q is one coordinate on the same actual group rectangle. -/
theorem closed_of_rectangle {G : Type*} [AddCommGroup G]
    (q : G → DualNumber (DualNumber R)) (g00 g10 g01 g11 : G)
    (d e : Derivation F R R) (ci cj : R)
    (hi : q ((g11 - g01) - (g10 - g00)) = inr (inr (e ci)))
    (hj : q ((g11 - g10) - (g01 - g00)) = inr (inr (d cj))) : e ci = d cj := by
  apply mixed_injective
  change inr (inr (e ci)) = (inr (inr (d cj)) : DualNumber (DualNumber R))
  rw [← hi, rectangle, hj]

end SquareZeroJet
