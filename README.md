# AFPublic

Reusable Lean 4 mathematics and an [index of formalizations](Papers/README.md)
by Per Alexandersson and collaborators. The shared library uses Lean and
Mathlib 4.36.0. Its dependency revisions are in `lake-manifest.json`.

[**Stretched Littlewood–Richardson polynomials**](Papers/StretchedLRFiniteness/README.md)
includes the Lean proof of finiteness at each fixed value at one and an
[illustrated account of the proof](Papers/StretchedLRFiniteness/LRFiniteness.pdf).

We also maintain a [guide to public Lean repositories for algebraic combinatorics](Papers/LeanRepositories.md).

## Using the library

Add the following dependency to your `lakefile.toml`, replacing `<commit>`
with a full revision from the [commit history](https://github.com/PerAlexandersson/AFPublic/commits/main/).

```toml
[[require]]
name = "AFPublic"
git = "https://github.com/PerAlexandersson/AFPublic.git"
rev = "<commit>"
```

Import the module you need. For example,

```lean
import AFPublic.Shared.LatticePaths.FlaggedSkewSchur

#check LatticePath.flaggedSkewSchur_eq_det
#check LatticePath.flaggedSkewSchurFin_isHomogeneous
```

[**Lattice paths**](AFPublic/Shared/LatticePaths/) includes the flagged
Jacobi–Trudi formula and the finite-alphabet tableau enumerator.
[**Polynomials**](AFPublic/Shared/Polynomials/) includes factorial normalization
and a coefficient criterion for Lorentzianity.

For the LR result, import
`AFPublic.StretchedLRFiniteness.EhrhartPolynomials` in a separate Lean file.
The existing `AFPublic` umbrella includes the Lorentzian theory. At the pinned
revisions, RealRooted and TauCeti both define `MvPolynomial.degreeOf_pderiv_le`.
Importing both entry points in a file without a `module` header brings these
two declarations into the same environment. We build and audit the entry
points separately.

## Verification

From a clean checkout with Elan and Python 3.11 or newer installed, run

```sh
python3 scripts/check_sources.py
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lean scripts/AuditLR.lean
```

The source check verifies imports and checks that every module is reachable
from a Lake entry point. The two Lean audits check the transitive axiom
dependencies of all theorem declarations loaded from AFPublic modules.
They allow `propext`, `Classical.choice`
and `Quot.sound`.

## Source and maintenance

The initial modules come from
[FlaggedSkewSchurLorentzian at cc3150d](https://github.com/PerAlexandersson/FlaggedSkewSchurLorentzian/tree/cc3150d864e180d0928df3cb62655810404ec12c/Shared).
We updated imports and visibility for Lean 4.36 and preserved declaration names.
The code is available under [Apache 2.0](LICENSE).

Maintain these modules here. Consumers should pin a revision and import
the relevant modules. For each result, maintain one proof in AFPublic.
When several proofs are available, choose the simplest argument that
proves the full statement. A paper library can depend on the shared library.
Keep the shared library independent of paper libraries. When adding a
module, import it from the relevant entry point or one of its dependencies
and run the checks above.
