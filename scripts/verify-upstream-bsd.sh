#!/usr/bin/env bash
# Execute only in a dedicated disposable checker workspace, with the upstream
# compatibility patches reviewed and comparator/landrun/lean4export installed.
set -euo pipefail
revision=25d68c071b4859f800ddbe07a3d51f37830104d2
repo=${1:?usage: verify-upstream-bsd.sh /path/to/clean/openai-math-checkout}
cd "$repo"
test "$(git rev-parse HEAD)" = "$revision"
test -z "$(git status --porcelain --untracked-files=no)"
cd lean
for checker in lake comparator landrun lean4export; do command -v "$checker"; done
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.34.1"
# Check the checker-recommended isolation before expensive dependency materialization.
systemd-run --property=RestrictAddressFamilies=~AF_UNIX --user --wait --collect /usr/bin/true
before=$(mktemp); audit=$(mktemp --suffix=.lean); trap 'rm -f "$before" "$audit"' EXIT
cp lake-manifest.json "$before"
lake update
# Compare dependency names, origins, subdirs and commits, not JSON formatting.
python3 - "$before" lake-manifest.json <<'PY'
import sys,json
def pins(p):
    return sorted((x['name'],x.get('url') or '',x.get('subDir') or '',x.get('rev') or '')
                  for x in json.load(open(p))['packages'])
assert pins(sys.argv[1]) == pins(sys.argv[2]), 'dependency drift; audit before proceeding'
PY
lake exe cache get
# Use upstream's unmodified Comparator config; no fake-landrun or relaxed allowlist.
# Avoid compiling the solution ahead of Comparator.
systemd-run --property=RestrictAddressFamilies=~AF_UNIX --user --pty -E PATH="$PATH" --working-directory "$(pwd)" -- bash -c 'lake env comparator ComparatorChallenges/BSD.json'
# Only after Comparator: separately record the solutions' transitive axioms.
printf 'import OAI.NumberTheory.BSD.WeakBSD\n#print axioms WeierstrassCurve.Affine.Rat.weakBSD\n' > "$audit"
lake env lean "$audit"
