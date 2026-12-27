#!/usr/bin/env bash
# Run in a fresh source copy with the pinned Mathlib package cache available.
set -euo pipefail
cd "$(dirname "$0")"
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
run_check() {
  printf '\n[%s] %s\n' "$(date -u '+%F %T UTC')" "$*"
  time "$@"
  printf '[%s] exit 0\n' "$(date -u '+%F %T UTC')"
}
printf 'Directory %s\n' "$PWD"
if test -e .lake/build; then
  printf 'Existing project build detected. For a fresh replay use a clean source copy.\n'
else
  printf 'No project build directory present.\n'
fi
run_check lean --version
run_check lake --version
run_check python3 - <<'PY'
from pathlib import Path
import re
sources = sorted([*Path('EW').glob('*.lean'), *Path('.').glob('*.lean')])
denied = re.compile(r'\b(sorry|axiom|admit|native_decide|unsafe|implemented_by|partial)\b')
for p in sources:
    text = p.read_text()
    if (m := denied.search(text)):
        raise SystemExit(f'{p} contains {m[0]}')
    for setting in ('set_option autoImplicit false', 'set_option warningAsError true'):
        if setting not in text:
            raise SystemExit(f'{p} missing {setting}')
    if re.search(r'set_option\s+(?:autoImplicit\s+true|warningAsError\s+false)',text):
        raise SystemExit(f'Changed strict options in {p}')
print(f'Strict options and source checks passed on {len(sources)} Lean files.')
PY
run_check lake build
out=.lake/build/lib/lean
for name in Audit GroupAudit Inspect; do
  run_check lake env lean -DautoImplicit=false -DwarningAsError=true -o "$out/$name.olean" "$name.lean"
done
run_check python3 - <<'PY'
from pathlib import Path
sources = [*Path('EW').glob('*.lean'), *Path('.').glob('*.lean')]
expected = {p.with_suffix('.olean') for p in sources}
root = Path('.lake/build/lib/lean')
built = {p.relative_to(root) for p in root.rglob('*.olean')}
if expected != built:
    raise SystemExit(f'Object file mismatch: {expected ^ built}')
print(f'Found all {len(built)} project object files.')
PY
run_check lake env leanchecker -v EW Audit GroupAudit Inspect
run_check lake env leanchecker --fresh -v Audit
printf '\nFull replay passed at %s\n' "$(date -u '+%F %T UTC')"

