#!/bin/bash
# check and summarize
../../bin/loreproof check ../../world $1.lore --as ${2:-agent:renna} > $1.out 2>&1; rc=$?
echo "== $1 rc=$rc"; grep -E '^(ACCEPTED|REJECTED|PENDING|PARKED|class|  [ABC] line|  violation in|error|note: too)' $1.out | head -${3:-15}
