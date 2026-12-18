/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerProfileCovers
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.DeletedVertexDimensions
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ZeroSupportProjection
import Mathlib.Tactic

/-!
# Euler covers on full subquivers

In `models-proposition-1` we may delete a common zero. Extension by zero
also transports the covering property for every other dimension pair.
-/

public section

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Infinite k] [Fintype Q] [Quiver.{0} Q]
  [∀ i j : Q, Fintype (i ⟶ j)] [DecidableEq Q] {R : (ℕ → ℕ) → Prop} {m : ℕ}

theorem ProfileCover.deleteVertex {a : Q → ℕ} {θ : Q → ℤ}
    (h : ProfileCover k R m a θ) (v : Q) (ha : a v = 0) :
    ProfileCover k R m (fun i : DeletedVertex v => a i.val) (fun i => θ i.val) := by
  let e := MvPolynomial.renameEquiv k (deleteRepVarEquiv a v ha)
  apply h.of_map e.symm.toAlgHom
  · intro n
    ext f
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨g, hg, rfl⟩
      apply (deletePolynomial_mem_iff v ha (n • θ) _).mp
      change e (e.symm g) ∈ _
      rwa [e.apply_symm_apply]
    · intro hf
      exact ⟨e f, (deletePolynomial_mem_iff v ha (n • θ) _).mpr hf, e.symm_apply_apply _⟩
  · intro n x y hxy
    exact Subtype.ext (e.symm.injective hxy)

theorem EulerProfileCovers.deleteVertex (h : EulerProfileCovers k Q R m) (v : Q) :
    EulerProfileCovers k (DeletedVertex v) R m := by
  intro a b he
  let a₀ := zeroExtendDimension v ℕ a
  let b₀ := zeroExtendDimension v ℕ b
  have ha₀ : a₀ v = 0 := zeroExtendDimension_at v ℕ a
  have hb₀ : b₀ v = 0 := zeroExtendDimension_at v ℕ b
  have har : (fun i : DeletedVertex v => a₀ i.val) = a :=
    funext (zeroExtendDimension_subtype v ℕ a)
  have hbr : (fun i : DeletedVertex v => b₀ i.val) = b :=
    funext (zeroExtendDimension_subtype v ℕ b)
  have he₀ : eulerForm Q (fun i => (a₀ i : ℤ)) (fun i => (b₀ i : ℤ)) = 0 := by
    rw [← eulerForm_deleteVertex v _ _ (by simp [ha₀]) (by simp [hb₀])]
    simpa only [← har, ← hbr] using he
  obtain ⟨hx, hy⟩ := h a₀ b₀ he₀
  rw [← har, ← hbr, funext (eulerWeightRight_deleteVertex v hb₀),
    funext (coordLeftEulerWeight_deleteVertex a₀ v ha₀)]
  exact ⟨hx.deleteVertex v ha₀, hy.deleteVertex v hb₀⟩

end Quiver.RepSpace.Reduction
