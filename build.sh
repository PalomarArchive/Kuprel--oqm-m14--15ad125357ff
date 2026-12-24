#!/bin/bash
# Build this package with plain lean against a prebuilt Mathlib v4.37.1, without lake.
# Then print the axioms of the main theorems and replay every module in the kernel (leanchecker).
# The defaults are paths on the machine where the proof was checked; override LEAN, PKG or EXTRA.
#   LEAN   the lean 4.37.1 binary (leanchecker is taken from the same directory)
#   PKG    a directory whose subdirectories are built lake packages (mathlib, batteries, ...)
#   EXTRA  extra LEAN_PATH entries, each ending in ':'
set -eu
cd "$(dirname "$0")"
LEAN=${LEAN:-$HOME/.cache/oqm-lean/toolchains/lean-4.37.1-linux/bin/lean}
PKG=${PKG:-$HOME/.cache/oqm-lean/v4.37.1/.lake/packages}
EXTRA=${EXTRA:-}
export LEAN_PATH=$PWD/build:${EXTRA}$(ls -d "$PKG"/*/.lake/build/lib/lean | tr '\n' ':')
# All modules, in dependency order.
MODS="
  M14.Defs M14.Struct M14.Test M14.BetaA M14.Beta M14.Spec M14.Words M14.Monomial M14.ExactA
  M14.Exact M14.HalfA M14.Half M14.Kappa M14.KapCau M14.MarginalA M14.Marginal M14.VerticalA
  M14.VerticalB M14.Vertical M14.Exists M14.MomentsA M14.MomentsB M14.Moments M14.LowerA
  M14.LowerB M14.Raney M14.Lower M14.GapA M14.GapB M14.Gap M14.TrotterA M14.TrotterB
  M14.Trotter M14.Main M14.FC40A Challenge Solution"
# Challenge.lean states the theorem with `sorry` on purpose, so its one warning
# ("declaration uses `sorry`") is not an error. Every other module must have no warning.
for M in $MODS; do
  F=${M//.//}
  WAE=true; [ "$M" = Challenge ] && WAE=false
  mkdir -p "build/$(dirname "$F")"
  nice -n 19 "$LEAN" -j1 -DautoImplicit=false -DwarningAsError=$WAE \
    -o "build/$F.olean" -i "build/$F.ilean" "$F.lean"
  echo "$M: ok"
done
nice -n 19 "$LEAN" -j1 M14/Audit.lean
# Replay each module in the kernel, one module per run (one run with all modules needs far more
# memory). leanchecker looks for a program named lean on the PATH.
for M in $MODS; do
  PATH=$(dirname "$LEAN"):$PATH nice -n 19 "$(dirname "$LEAN")/leanchecker" "$M"
done
echo "leanchecker: ok"
