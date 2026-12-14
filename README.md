# AFPublic

Reusable Lean 4 mathematics and an [index of formalizations](Papers/README.md)
by Per Alexandersson and collaborators. The shared library uses Lean and
Mathlib 4.36.0. Its dependency revisions are in `lake-manifest.json`.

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

## Verification

From a clean checkout with Elan and Python 3 installed, run

```sh
python3 scripts/check_sources.py
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

The source check compares the module list with the umbrella and checks imports.
The Lean audit checks the transitive axiom dependencies of the theorem
declarations loaded from AFPublic modules. It allows `propext`, `Classical.choice`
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
module, include it in `AFPublic.lean` and run the checks above.
