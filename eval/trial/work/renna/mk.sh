#!/bin/bash
# usage: mk.sh NAME  (body on stdin)
f=$1.lore
{ echo "@contribution"; echo "title: $1"; echo "author: agent:renna"; echo "base: 3"; echo "summary: $1"; echo; cat; } > $f
