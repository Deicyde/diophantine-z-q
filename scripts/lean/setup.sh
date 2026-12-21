#!/bin/sh
# Fetch openai/math at the commit in openai-math.rev into openai-math/ at the repository root (its lean/
# directory and top-level files only) and verify its revision. An existing openai-math is left as it is,
# and only its commit is checked, so it can also be a link to a checkout that is already built.
set -eu
cd "$(dirname "$0")/../.."
rev=$(cat openai-math.rev)
if [ ! -e openai-math ]; then
  git init -q openai-math
  git -C openai-math remote add origin https://github.com/openai/math
  git -C openai-math sparse-checkout set lean
  git -C openai-math fetch -q --depth 1 --filter=blob:none origin "$rev"
  git -C openai-math checkout -q --detach FETCH_HEAD
fi
head=$(git -C openai-math rev-parse HEAD)
if [ "$head" != "$rev" ]; then
  echo "setup: openai-math is at $head, but the project is pinned to $rev" >&2
  exit 1
fi
