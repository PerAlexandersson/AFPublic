/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveSections.FrameModule
public import AFPublic.Shared.RingTheory.Derivation.ChartTensor
public import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Projectivity of a fractional line module over the coefficient algebra -/

public section

namespace Derivation.LineFrame

/-- Dual generators exhibit the frame module as a direct summand of a finite product
of the chart, which is free over the coefficient algebra. -/
theorem frame_projective {K E F : Type} [Field K] [Field E] [Field F]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    (B : Subalgebra K F) (U : Subalgebra K E) (T : IntermediateField K E)
    (hd : T.LinearDisjoint F) (hu : U ≤ T.toSubalgebra) {A : LineFrame E}
    (g : A.Compatible A (chart B U.toSubring)) :
    Module.Projective B (A.frameModule B U.toSubring) := by
  let C := chart B U.toSubring
  let : Algebra B C := chartAlgebra B U.toSubring
  obtain ⟨e⟩ := chart_tensor B U T hd hu
  let : Module.Free B C := Module.Free.of_equiv e.toLinearEquiv
  let M := A.frameModule B U.toSubring
  let coordinates : M →ₗ[B] (Fin A.n → C) :=
    { toFun := fun x j ↦ ⟨A.z j * (x : E), x.property j⟩
      map_add' := fun x y ↦ by
        funext j
        exact Subtype.ext (mul_add (A.z j) (x : E) (y : E))
      map_smul' := fun b x ↦ by
        funext j
        apply Subtype.ext
        change A.z j * (b • (x : E)) = ((b • (⟨_, x.property j⟩ : C) : C) : E)
        rw [Algebra.smul_def, Algebra.smul_def]
        exact mul_left_comm (A.z j) (algebraMap F E (b : F)) (x : E) }
  let assemble : (Fin A.n → C) →ₗ[B] M :=
    { toFun := fun v ↦ ⟨∑ j, A.w j * (v j : E), by
        apply mem_frameModule.mpr
        intro i
        rw [Finset.mul_sum]
        exact C.sum_mem fun j _ ↦ by
          rw [← mul_assoc]
          exact C.mul_mem (g.1 i j) (v j).property⟩
      map_add' := fun v w ↦ by
        apply Subtype.ext
        change (∑ j, A.w j * ((v j : E) + (w j : E))) =
          (∑ j, A.w j * (v j : E)) + ∑ j, A.w j * (w j : E)
        simp only [mul_add, Finset.sum_add_distrib]
      map_smul' := fun b v ↦ by
        apply Subtype.ext
        let c := algebraMap F E (b : F)
        change (∑ j, A.w j * ((b • v j : C) : E)) = b • ∑ j, A.w j * (v j : E)
        simp only [Algebra.smul_def]
        change (∑ j, A.w j * (c * (v j : E))) = c * ∑ j, A.w j * (v j : E)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm (A.w j) c (v j : E) }
  refine Module.Projective.of_split coordinates assemble ?_
  exact LinearMap.ext fun x ↦ Subtype.ext (A.frame_sum (x : E))

end Derivation.LineFrame
