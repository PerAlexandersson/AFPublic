/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition

/-! # The test determinant families have no fixed prime divisor -/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace

/-- A fixed prime divisor of any test would divide the full target character space. -/
theorem TestDecomposition.exists_test_not_dvd {p : Pair} (D : TestDecomposition p)
    (hp : p.IsReduced) (i : Fin D.count) {f : MvPolynomial (RepVar p.target) ℂ}
    (hf : Irreducible f) :
    ∃ U : CoordRep ℂ p.quiver.Vertex (D.dimension i),
      ¬ f ∣ targetDeterminant (D.test i).indexing U := by
  by_contra! h
  obtain ⟨s, hs, hfs⟩ := hp.2.2.2.2.2.2.2.1 f hf
  rw [← D.full_unit, ← D.spans] at hs
  apply hfs
  refine dvd_of_mem_span_of_dvd f _ (fun U ↦ ?_) hs
  exact (h (U i)).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

end StretchedLRFiniteness.Skeleton
