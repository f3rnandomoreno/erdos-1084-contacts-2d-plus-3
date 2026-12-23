#!/bin/bash
# Runs every check of the package and compares the output with logs/.  About 15 seconds.
# Requirements: python3 (>= 3.8, standard library only) and a C compiler (cc).  Output goes to out/.
set -u
cd "$(dirname "$0")"
NICE="nice -n 15"; mkdir -p out; fail=0
step() {   # name, command...
  local name=$1 t0=$SECONDS; shift
  if "$@" > "out/$name.log" 2>&1; then st=ok; else st="FAILED (exit status $?)"; fail=1; fi
  if cmp -s "out/$name.log" "logs/$name.log"; then cm="identical to logs/"; else cm="DIFFERS from logs/"; fail=1; fi
  echo "$name: $st, $cm ($((SECONDS-t0)) s)"
}
anneal() { cc -O2 -o out/anneal code/anneal.c -lm || return 1; for n in 17 18 19 20; do $NICE out/anneal $n 12 1 || return 1; done; }
step bounds                $NICE python3 code/bounds.py               # USED BY THE PROOF for 10 <= d <= 21
step bounds_example        $NICE python3 code/bounds.py --example
step bounds_controls       $NICE python3 code/bounds.py --controls
step construction          $NICE python3 code/construction.py 5 60
step construction_controls $NICE python3 code/construction.py --controls
step count_test            $NICE python3 code/count_test.py 1500 1
step anneal_evidence       anneal                                     # evidence only
if [ $fail = 0 ]; then echo "ALL CHECKS PASSED"; else echo "SOME CHECK FAILED"; exit 1; fi
