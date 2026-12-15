#!/bin/sh
# check.sh: build, audit, gate, the list of core theorems reached, and the three-way desk. Stops at the first failure.
set -e
export PATH="$HOME/.elan/bin:$PATH"
python3 tools/casecheck.py
if python3 tools/casecheck.py --plant > /dev/null; then echo "casecheck: PLANT MISSED"; exit 1; else echo "casecheck: plant caught"; fi
python3 tools/idlint.py
python3 tools/idlint.py --plant
python3 tools/idlint_pin.py
python3 tools/idlint_pin.py --plant
printf 'The sweep is known else''where as backpropagation.\n' > /tmp/_id_plant.md
if python3 tools/idlint.py /tmp/_id_plant.md > /dev/null; then echo "idlint: PLANT MISSED"; exit 1; else echo "idlint: planted file caught"; fi
python3 tools/shlint.py
python3 tools/shlint.py --plant
lake build
lake env lean Audit.lean > /tmp/plcore_audit.raw 2>&1
grep -o "AUDIT.*" /tmp/plcore_audit.raw | sed 's/AUDIT //' > audit.txt   # status: tools/check.py reads audit.txt and requires every key theorem
lake env lean Tolls.lean > /tmp/plcore_tolls.raw 2>&1
grep -o "TOLL.*" /tmp/plcore_tolls.raw | sed 's/TOLL //' > tolls.txt   # status: tools/tolls.py checks the extraction before reading it
python3 tools/tolls.py
python3 tools/tolls.py --plant
lake env lean IffUse.lean > /tmp/plcore_iffuse.raw 2>&1
grep -o "IFF .*" /tmp/plcore_iffuse.raw | sed 's/IFF //' > iffuse.txt   # status: tools/iffuse.py refuses an empty or unread list
python3 tools/iffuse.py
python3 tools/projlint.py tools/cuts.txt README.md PLC/*.lean
python3 tools/projlint.py --plant
lake env lean Tests/Ring.lean
echo "plring tests: true identities proved, false one refused"
python3 tools/check.py | tee gate.txt   # status: the next line greps gate.txt for the verdict
grep -q "verdict PASS" gate.txt
lake env lean Leans.lean > /tmp/plcore_leans.raw 2>&1
grep -o "LEANS.*" /tmp/plcore_leans.raw | tee leans.txt   # status: display; the run above is the check
python3 bench/gen.py 300
lake env lean Desk/Cases.lean > bench/lean.txt 2>&1
cmp bench/lean.txt bench/expected.txt
echo "desk: Lean = Python"
gcc -O2 -Wall -Wextra -std=c11 -o bench/tape bench/tape.c
./bench/tape > bench/c.txt
cmp bench/c.txt bench/expected.txt
echo "desk: C = Python"
gcc -O2 -std=c11 -DPLANT -o bench/tape_plant bench/tape.c
if ./bench/tape_plant | cmp -s - bench/expected.txt; then echo "desk: PLANT MISSED"; exit 1; else echo "desk: plant caught"; fi
gcc -O1 -fsanitize=undefined -fno-sanitize-recover -std=c11 -o bench/tape_ubsan bench/tape.c
./bench/tape_ubsan > /tmp/plcore_ubsan.txt
cmp /tmp/plcore_ubsan.txt bench/expected.txt
echo "desk: C under UBSan = Python"
gcc -O2 -std=c11 -DCOUNT -o bench/tape_count bench/tape.c
./bench/tape_count > /dev/null
python3 bench/gen_div.py 300
lake env lean Desk/CasesDiv.lean > bench/lean_div.txt 2>&1
gcc -O2 -Wall -Wextra -std=c11 -o bench/tape_div bench/tape_div.c
./bench/tape_div > bench/c_div.txt
gcc -O2 -std=c11 -DREDUCE -o bench/tape_div_red bench/tape_div.c
./bench/tape_div_red > bench/c_div_red.txt
python3 bench/compare_div.py bench/c_div_red.txt
echo "div bench: Lean = C, both = textbook, reduced = textbook"
gcc -O1 -fsanitize=undefined -fno-sanitize-recover -std=c11 -o bench/tape_div_ubsan bench/tape_div.c
./bench/tape_div_ubsan > /tmp/plcore_div_ubsan.txt 2>/dev/null
cmp /tmp/plcore_div_ubsan.txt bench/c_div.txt
echo "div bench: C under UBSan identical"
gcc -O2 -std=c11 -DPLANT_DIV -o bench/tape_div_plant bench/tape_div.c
./bench/tape_div_plant > bench/c_div_plant.txt 2>/dev/null
if cmp -s bench/c_div_plant.txt bench/c_div.txt; then echo "div bench: PLANT MISSED"; exit 1; else echo "div bench: plant caught"; fi
gcc -O2 -std=c11 -DNOCHECK -o bench/tape_div_nc bench/tape_div.c
./bench/tape_div_nc > /tmp/plcore_nc.txt 2>/dev/null
if head -1 /tmp/plcore_nc.txt | grep -q "^0 ok"; then echo "div bench: without the per-node check, 1/(1/0) prints a value (hidden refusal)"; else echo "div bench: the no-check build did not show the hidden refusal"; exit 1; fi
python3 bench/conflate.py
python3 tools/ledger.py verify
echo "check.sh: all green"
