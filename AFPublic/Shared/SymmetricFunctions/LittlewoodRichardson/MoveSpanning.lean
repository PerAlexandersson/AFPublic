/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.MoveDefs
import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.MoveSpanningProof

/-!
# Connectedness implies move spanning

The unconditional move-spanning theorem supplies the geometric conclusion directly. We
retain the connectedness implication as a compatibility theorem for the Stage-I API.

## Main declarations

* `SkewGT.LRConnected.moveSpanning`: connectedness implies move spanning.
-/

public section

namespace SkewGT

/-- **Connectedness implies move spanning.** -/
theorem LRConnected.moveSpanning (h : LRConnected) : LRMoveSpanning := by
  exact (fun _ : LRConnected => lrMoveSpanning) h

end SkewGT
