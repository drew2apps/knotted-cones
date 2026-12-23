#!/bin/sh
# The statements in rejected/ are false or unproved. This script fails if Lean accepts one of them.
cd "$(dirname "$0")" || exit 1
for file in rejected/*.lean; do
  if output=$(lake env lean "$file" 2>&1); then echo "ACCEPTED (this is wrong): $file"; exit 1; fi
  case "$output" in *"unknown module"*|*"object file"*|*"unknown package"*) echo "not built yet: run lake build first"; exit 1;; esac
  echo "rejected as expected: $file"
done
