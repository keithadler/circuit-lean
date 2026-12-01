#!/bin/sh
# Large refutations are stored compressed. Unpack them before building the
# theorems that use them.
set -e
cd "$(dirname "$0")/../certs"
for f in *.xz; do
  [ -e "$f" ] || exit 0
  xz -dkf "$f"
done
