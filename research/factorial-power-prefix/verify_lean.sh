#!/bin/sh
set -eu

here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
if [ -z "${LEAN_PATH:-}" ]; then
    echo "Set LEAN_PATH to the pinned Mathlib environment, including Bertrand." >&2
    exit 2
fi
work=$(mktemp -d)
cp "$here/../../lean/targets/proposition/Target.lean" "$work/Target.lean"
cp "$here"/Necessary.lean "$here"/Prefix.lean "$here"/SmallestPair.lean "$here"/Singleton.lean "$here"/Valuation.lean "$here"/CheckAll.lean "$work/"
export LEAN_PATH="$work:$LEAN_PATH"
cd "$work"
for module in Target Necessary Prefix SmallestPair Singleton Valuation CheckAll; do
    echo "Checking $module"
    if ! elan run leanprover/lean4:v4.35.0 lean -o "$module.olean" "$module.lean"; then
        echo "Failed build retained at $work" >&2
        exit 1
    fi
done
cd "$here"
rm -r -- "$work"
