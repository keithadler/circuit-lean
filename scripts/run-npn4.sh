#!/bin/bash
# Certify the smallest circuit for every class in data/npn4-classes.txt.
#
#   scripts/run-npn4.sh [SECONDS]
#
# Set CLASSES to a file of truth tables to run only those classes.
# SECONDS caps each solver call (default 20). Classes that hit the cap are
# recorded as "timeout" and can be retried later with a larger cap. Finished
# classes are skipped, so the script can be stopped and restarted.
#
# For each class: search with `fold`, compile the generated theorem (this is
# the check), then compress refutations over 1 MB.
set -u
cd "$(dirname "$0")/.."
LIMIT="${1:-20}"
RESULTS=data/npn4-results.tsv
[ -f "$RESULTS" ] || printf 'table\tname\tsize\tstatus\tseconds\n' > "$RESULTS"
while read -r BITS; do
  HEX=$(printf '%04x' "$((2#$BITS))")
  NAME="f$HEX"
  if awk -F'\t' -v n="$NAME" '$2 == n && $4 == "checked" { found = 1 } END { exit !found }' "$RESULTS"; then continue; fi
  START=$(date +%s)
  OUT=$(lake exe fold "$NAME" --table 4 "$BITS" --dir Npn4 --limit "$LIMIT" 2>&1)
  if [ $? -ne 0 ]; then
    rm -f certs/Npn4/"$NAME".*.lrat
    printf '%s\t%s\t\ttimeout\t%s\n' "$BITS" "$NAME" "$(( $(date +%s) - START ))" >> "$RESULTS"
    continue
  fi
  SIZE=$(printf '%s\n' "$OUT" | sed -n 's/.*Smallest size is \([0-9]*\)\..*/\1/p')
  if lake build "CircuitLean.Certified.Npn4.$NAME" >/dev/null 2>&1; then
    STATUS=checked
  else
    STATUS=check-failed
  fi
  find certs/Npn4 -name "$NAME.*.lrat" -size +1M -exec xz -9 -f {} \;
  printf '%s\t%s\t%s\t%s\t%s\n' "$BITS" "$NAME" "$SIZE" "$STATUS" "$(( $(date +%s) - START ))" >> "$RESULTS"
done < ${CLASSES:-data/npn4-classes.txt}
