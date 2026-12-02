#!/usr/bin/env bash
# Runs the README's quick start ("Quick start" and "Unknowns and choices") against built binaries, in a scratch
# directory: usage: .github/smoke-test.sh BIN_DIR, from the repository root, where BIN_DIR holds loreproof, lpk and lpx.
# The output must contain every line of the README's output blocks, in order (`...` marks what was trimmed there).
set -euo pipefail

bin="$(cd "$1" && pwd)"
readme="$PWD/README.md"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/worlds" "$work/runs"
cp -R worlds/ondermere "$work/worlds/"
cd "$work"
export PATH="$bin:$PATH"

"$bin/loreproof" --version

# lpk and lpx start and answer.
printf 'pred p(int).\np(1).\n' > view.lore
for program in lpk lpx; do
  "$bin/$program" check view.lore | grep -x 'status consistent'
done

# The commands, without the clone and the build, and the output lines the README shows.
awk '/^## Quick start/ {on = 1} /^## How the parts fit/ {on = 0}
     on && /^```/ {fence = fence == "" ? substr($0, 4) : ""; next}
     on && fence == "sh" && !/^(git clone|cd loreproof|cargo build|export PATH)/' "$readme" > commands.sh
awk '/^## Quick start/ {on = 1} /^## How the parts fit/ {on = 0}
     on && /^```/ {fence = fence == "" ? substr($0, 4) : ""; next}
     on && fence == "text" && !/^ *(\.\.\.)? *$/' "$readme" > expected.txt
grep -q '^loreproof submit' commands.sh
test -s expected.txt

# A rejected contribution exits 1, which is part of the quick start; the output says whether it went as documented.
bash commands.sh > output.txt 2>&1 || true
if ! awk 'NR == FNR {want[++n] = $0; next}
          i < n && $0 == want[i + 1] {i++}
          END {if (i < n) {print "the quick start did not print: " want[i + 1]; exit 1}}' expected.txt output.txt; then
  cat output.txt
  exit 1
fi
echo "quick start: $(wc -l < expected.txt) documented output lines found, in order"
