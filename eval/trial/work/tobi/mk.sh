# usage: mk.sh NAME "title" <<body
n=$1; t=$2
{ printf '@contribution\ntitle: %s\nauthor: agent:tobi\nbase: 7\nsummary: %s\n\n' "$t" "$t"; cat; } > $n.lore
