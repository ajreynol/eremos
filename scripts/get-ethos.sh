#!/usr/bin/env bash
#
# Download and build Ethos, which checks the proofs that Eremos prints, in
# .ethos/. This needs CMake, a C++ compiler and the headers of GMP. If the pinned
# revision is there already, this does nothing.

set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

# The revision that cvc5 uses at the revision from which the theory files of
# proofs/eo/ are.
revision=74756fb0c4a8be42e0867c4fb718c012172d5507

target=".ethos/${revision}"
if [ ! -x "${target}/build/src/ethos" ]; then
  rm -rf "${target}"
  mkdir -p "${target}"
  curl -sSfL "https://github.com/cvc5/ethos/archive/${revision}.tar.gz" \
    | tar -xz --strip-components=1 -C "${target}"
  cmake -S "${target}" -B "${target}/build" -DCMAKE_BUILD_TYPE=Release > /dev/null
  cmake --build "${target}/build" --parallel "$(nproc)" > /dev/null
fi
ln -sfn "${revision}/build/src/ethos" .ethos/ethos
echo "Ethos ${revision}"
