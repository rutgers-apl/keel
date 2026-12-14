#!/bin/sh
# Assembles the folder to upload to Zenodo:
#   keel-artifact-amd64.tar.gz  the Docker image (docker load -i ...)
#   keel-src.tar.gz             the repository at <rev>, including artifact/
#   README.md                   artifact/README.md
# usage: sh artifact/package.sh <out-dir> [rev]   (run from the repository root)
# Build the image first, from the same revision:
#   docker build --platform linux/amd64 -f artifact/Dockerfile -t keel-artifact .
set -eu
out=$1; rev=${2:-HEAD}
mkdir -p "$out"
git archive --format=tar.gz --prefix=keel/ -o "$out/keel-src.tar.gz" "$rev"
cp artifact/README.md "$out/README.md"
docker save keel-artifact | gzip -6 > "$out/keel-artifact-amd64.tar.gz"
( cd "$out" && shasum -a 256 keel-artifact-amd64.tar.gz keel-src.tar.gz > SHA256SUMS )
ls -la "$out"
