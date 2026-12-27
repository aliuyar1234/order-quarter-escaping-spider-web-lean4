# Verification record

The clean Linux build on 27 December 2026 used Lean 4.37.0 (`8ace68f13a4e75a6379035dc8cb6366221ca8c1d`, x86_64) and [Mathlib v4.37.0](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a). The proof library consists of 101 files in `Audit/` and the root `Audit.lean`, totaling 102 modules and 13,357 lines. The 13-line `CheckStatements.lean` is a separate inspection program.

## Reproduction

From a fresh checkout with Elan, Git, Bash, grep and `sha256sum` on PATH, run

```sh
lake exe cache get
./verify.sh
lake env leanchecker Audit
```

[`verify.sh`](verify.sh) records the Lean version and Mathlib revision and runs the checks below through verbose replay. Run the targeted replay separately. The script creates the local `logs/` directory and the source manifest. Build products and logs are ignored by Git.

| Command | Recorded result |
| --- | --- |
| `lake build` | Successful clean build, 6,765 Lake jobs |
| `lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean` | Success, four axiom lists below |
| `lake env lean -DautoImplicit=false -DwarningAsError=true CheckStatements.lean` | Success, zero project constants in all four types |
| `lake env leanchecker` | Exit 0 |
| `lake env leanchecker -v` | Exit 0, 102 distinct modules replayed |
| `lake env leanchecker Audit` | Exit 0 in the separate targeted check |

The job count describes the recorded run and can vary with the cache. Both `autoImplicit = false` and `warningAsError = true` are set in [lakefile.toml](lakefile.toml).

## Axioms and public statements

The strict audit printed

```text
'orderQuarterObstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'q742b' depends on axioms: [propext, Classical.choice, Quot.sound]
'q742c' depends on axioms: [propext, Classical.choice, Quot.sound]
'nrs33' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[CheckStatements.lean](CheckStatements.lean) enumerates the distinct constants used in each elaborated theorem type, looks up the defining module and rejects any module with the prefix `Audit`. The proof bodies use the local library. The test concerns the statements exposed to readers.

```text
orderQuarterObstruction has 100 distinct constants in its type, zero from the project.
q742b has 79 distinct constants in its type, zero from the project.
q742c has 106 distinct constants in its type, zero from the project.
nrs33 has 89 distinct constants in its type, zero from the project.
```

The formalization uses the compact Hausdorff uniformity on the one-point compactification of the complex plane. Normality requires one subsequence converging uniformly on every compact subset of the open set. The order uses the extended-real limsup of the log-log maximum-modulus ratio over positive real radii tending to infinity. The definition of $Q(f)$ quantifies over all admissible positive starting radii and $0<\epsilon<1$.

## Source and replay checks

The proof source scan returned no matches (grep exit 1) across all 102 proof files. The verbose replay had 102 lines beginning with `replaying `, one per proof module.

```sh
grep -nwE "sorry|axiom|admit|native_decide|unsafe|implemented_by" Audit.lean Audit/*.lean
grep -c '^replaying ' logs/replay.log
wc -l Audit.lean Audit/*.lean
```

## SHA-256 parity

All 107 entries of the clean-build manifest matched the staged files byte for byte. They cover the 102 proof modules, the statement checker, the verification script and the three Lake/toolchain files. The MIT license was compared separately with its original, for 108 matching copies. The paper and release documentation are outside the proof manifest.

The original manifest has SHA-256 `89eb91e8f4f2a71a773cc322051eb89aad05f299c11478ae5e1c864de8cdea9e`. Shell expansion order varies by locale. Sorting the complete lines in the C locale yields a reproducible fingerprint independent of file order. Run the following in the repository root with GNU-compatible checksum tools.

```sh
sha256sum CheckStatements.lean verify.sh Audit.lean Audit/*.lean lakefile.toml lake-manifest.json lean-toolchain | LC_ALL=C sort | sha256sum
sha256sum LICENSE
```

Expected results, in order, are

```text
388a0b7ed4604344a939f320df90685c6df4ac55bb045dd89ae1a09d1422958b  -
3181fa31d90fdeeeaef2ba3659e29c7a86f8dc8f2952a02fde786e3c3ebac80c  LICENSE
```

After running the script, `sha256sum -c logs/sources.sha256` checks the current files against that run. Compare `LC_ALL=C sort logs/sources.sha256 | sha256sum` with the first expected digest above to check agreement with the verified source set.

These checks concern the Lean declarations and their dependencies. Independent human peer review is pending. No disconnection of the escaping set is claimed.
