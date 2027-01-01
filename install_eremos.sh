#!/usr/bin/env bash
# Build eremos and install it to ~/bin (or to the directory given).
#
# Usage: ./install_eremos.sh [DIR]   (default: ~/bin)
set -euo pipefail
case "${1:-}" in
  -*) sed -n '2,4s/^# \{0,1\}//p' "${BASH_SOURCE[0]}"; exit 2 ;;
esac

# resolve DIR before changing directory, since it may be relative
dest="${1:-$HOME/bin}"
mkdir -p "$dest"
dest="$(cd "$dest" && pwd)"
cd "$(dirname "${BASH_SOURCE[0]}")"

lake build eremos
# copy to a temporary name and rename, so a running eremos is not overwritten in place
install -m 755 .lake/build/bin/eremos "$dest/.eremos.tmp"
mv -f "$dest/.eremos.tmp" "$dest/eremos"
echo "installed $dest/eremos ($(git describe --always --dirty 2>/dev/null || echo unknown))"
