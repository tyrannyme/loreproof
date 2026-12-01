#!/bin/bash
../../bin/loreproof submit ../../world $1.lore --as ${2:-agent:renna} > $1.sub 2>&1; rc=$?
echo "== SUBMIT $1 rc=$rc"; grep -E '^(ACCEPTED|REJECTED|PENDING|PARKED|class|  [ABC] line|  violation in|error)' $1.sub | head -20
echo "$1 rc=$rc" >> submits.txt
