#!/bin/zsh
# Cold build of this project (Mathlib cache kept), statement pins, axiom audit, source scan.
set -u; set -o pipefail
cd "${0:A:h}/.."
rm -rf .lake/build
mkdir -p logs
SECONDS=0
{ date -u; cat lean-toolchain; lean --version; lake --version; lake build; } > logs/build_cold.log 2>&1; b=$?
echo "exit $b, ${SECONDS} s" > logs/build_cold.status
lake env lean -M 3072 audit/StatementPins.lean > logs/statement_pins.log 2>&1; p=$?
echo "exit $p" >> logs/statement_pins.log
python3 audit/gen.py; g=$?
lake env lean -M 3072 audit/AxiomsAudit.lean > logs/axioms_audit.log 2>&1; a=$?
echo "exit $a" >> logs/axioms_audit.log
lake env lean -M 3072 audit/Coverage.lean > logs/coverage.log 2>&1; c=$?
echo "exit $c" >> logs/coverage.log
grep -nE '\b(sorry|admit|native_decide|axiom|unsafe|opaque|implemented_by|extern|sorryAx|ofReduceBool|skipKernelTC)\b|debug\.' FourPointLines.lean FourPointLines/*.lean audit/*.lean > logs/source_scan.log
n=$(grep -c . logs/source_scan.log)
echo "matches: $(grep -c . logs/source_scan.log)" >> logs/source_scan.log
echo "build=$b pins=$p axioms=$a coverage=$c list=$g scan=$n"
(( b == 0 && p == 0 && a == 0 && c == 0 && g == 0 && n == 0 ))
