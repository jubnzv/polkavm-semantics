#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
R=$(sed -n "s/^R = '\(.*\)'$/\1/p" gp/gp.py)
T=$(sed -n "s/^T = '\(.*\)'$/\1/p" gp/gp.py)
G=${GP:-.lake/graypaper}
[ -e "$G" ] || git clone -q --bare --depth 1 --branch "$T" https://github.com/gavofyork/graypaper "$G"
git -C "$G" cat-file -e "${R}^{commit}" 2>/dev/null || git -C "$G" fetch -q --depth 1 origin "+refs/tags/${T}:refs/tags/${T}"
P=$(git -C "$G" rev-parse "refs/tags/${T}^{commit}")
[ "$P" = "$R" ] || { echo "gp/build.sh: GP tag $T is $P, the anchors are pinned to $R" >&2; exit 1; }
lake build
lake env lean gp/Decls.lean > .lake/gp-decls.tsv
rm -rf gp/out
python3 -I gp/gp.py "$G" .lake/gp-decls.tsv gp/out
