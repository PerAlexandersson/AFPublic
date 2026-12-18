/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Connectivity
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Closed
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Generically
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Openness of the strict stability inequalities

## Main declarations

* `isOpen_setOf_isDimensionStable`: stability is Zariski open.
* `generically_isDimensionStable_of_exists`: one stable point gives generic stability.

Source: companion `models-proposition-1`, stability after universal extension; King's
subobject inequalities and Schofield's closedness of fixed-subdimension loci. Only finitely
many dimensions bounded by the ambient vector can destabilize. No moduli quotient is used.
-/

public section

namespace Quiver.RepSpace.Reduction

variable {k : Type*} [Field k] [IsAlgClosed k]
variable {Q : Type} [Fintype Q] [Quiver Q] [∀ i j : Q, Finite (i ⟶ j)]

/-- The nonzero, balanced, strict stability locus is open, including its empty cases. -/
theorem isOpen_setOf_isDimensionStable (a : Q → ℕ) (θ : Q → ℤ) :
    @IsOpen (RepVar a → k) (AlgebraicGeometry.affineZariskiTopology k (RepVar a))
      {x | IsDimensionStable θ ((arrowCoords a a k).symm x)} := by
  classical
  let _ := AlgebraicGeometry.affineZariskiTopology k (RepVar a)
  by_cases ha : a = 0
  · have he : {x : RepVar a → k | IsDimensionStable θ ((arrowCoords a a k).symm x)} =
        ∅ := by
      ext x
      simp [IsDimensionStable, ha]
    rw [he]
    exact isOpen_empty
  by_cases hw : weight θ a = 0
  · let D := ∀ v, Fin (a v + 1)
    let Bad := {d : D // (fun v ↦ (d v).val) ≠ 0 ∧
      (fun v ↦ (d v).val) ≠ a ∧ 0 ≤ weight θ (fun v ↦ (d v).val)}
    let Z (d : Bad) : Set (RepVar a → k) :=
      {x | HasSubrepOfDim ((arrowCoords a a k).symm x) (fun v ↦ (d.val v).val)}
    have hZ : IsClosed (⋃ d : Bad, Z d) :=
      isClosed_iUnion_of_finite (fun d ↦ isClosed_setOf_hasSubrepOfDim _ _)
    have he : {x : RepVar a → k | IsDimensionStable θ ((arrowCoords a a k).symm x)} =
        (⋃ d : Bad, Z d)ᶜ := by
      ext x
      constructor
      · intro hx
        simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
        intro d hd
        have hs := hx.2.2 _ d.property.1 d.property.2.1 hd
        have hn := d.property.2.2
        lia
      · intro hx
        refine ⟨ha, hw, ?_⟩
        intro d hd0 hda hd
        obtain ⟨K, hK⟩ := hd
        have hle (v : Q) : d v ≤ a v := by
          rw [← hK v]
          simpa using Submodule.finrank_le (K.carrier v)
        by_contra hn
        let bad : Bad := ⟨fun v ↦ ⟨d v, by have := hle v; lia⟩, hd0, hda, by lia⟩
        apply hx
        exact Set.mem_iUnion.mpr ⟨bad, K, hK⟩
    rw [he]
    exact hZ.isOpen_compl
  · have he : {x : RepVar a → k | IsDimensionStable θ ((arrowCoords a a k).symm x)} =
        ∅ := by
      ext x
      simp [IsDimensionStable, hw]
    rw [he]
    exact isOpen_empty

/-- No generic family construction is required after finding one stable source. -/
theorem generically_isDimensionStable_of_exists (a : Q → ℕ) (θ : Q → ℤ)
    (h : ∃ A : CoordRep k Q a, IsDimensionStable θ A) :
    MvPolynomial.Generically k fun x : RepVar a → k ↦
      IsDimensionStable θ ((arrowCoords a a k).symm x) := by
  obtain ⟨A, hA⟩ := h
  apply MvPolynomial.generically_iff_exists_isOpen_nonempty.mpr
  refine ⟨_, isOpen_setOf_isDimensionStable a θ, ?_, fun _ hx ↦ hx⟩
  refine ⟨arrowCoords a a k A, ?_⟩
  change IsDimensionStable θ ((arrowCoords a a k).symm (arrowCoords a a k A))
  exact ((arrowCoords a a k).symm_apply_apply A).symm ▸ hA

end Quiver.RepSpace.Reduction
