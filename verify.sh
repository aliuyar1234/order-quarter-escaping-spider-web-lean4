#!/bin/bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=2
mkdir -p logs
lean --version | tee logs/lean-version.txt
git -C .lake/packages/mathlib rev-parse HEAD | tee logs/mathlib.txt
lake build > logs/build.log 2>&1 || { tail -65 logs/build.log; exit 1; }
tail -6 logs/build.log
lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean | tee logs/audit.log
lake env lean -DautoImplicit=false -DwarningAsError=true CheckStatements.lean | tee logs/statement-constants.log
if grep -nwE "sorry|axiom|admit|native_decide|unsafe|implemented_by" Audit.lean Audit/*.lean; then exit 1; fi
echo "No forbidden declaration or proof tokens in $(ls Audit.lean Audit/*.lean | wc -l) Lean files." | tee logs/token-scan.log
lake env leanchecker > logs/leanchecker.log 2>&1 || { tail -45 logs/leanchecker.log; exit 1; }
echo 'lake env leanchecker exited 0' | tee -a logs/leanchecker.log
lake env leanchecker -v > logs/replay.log 2>&1 || { tail -45 logs/replay.log; exit 1; }
echo "replayed $(grep -c '^replaying ' logs/replay.log) modules"
sha256sum CheckStatements.lean verify.sh Audit.lean Audit/*.lean lakefile.toml lake-manifest.json lean-toolchain > logs/sources.sha256
