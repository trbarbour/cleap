#!/bin/sh
# The searches of REPORT-REP33, with their frozen bounds. Usage: scripts/rep33/run.sh SEPARATE OUTPUT_DIRECTORY
set -eu
separate=$1 out=$2
mkdir -p "$out"
# a search whose output is there is not repeated
run() { [ ! -e "$out/$1.txt" ] || return 0; name=$1; shift; { echo "\$ separate $*"; "$separate" "$@"; } >"$out/$name.tmp"; mv "$out/$name.tmp" "$out/$name.txt"; }
# controls: REP27's two fields; the known needed orders; the open orders with one of the 23 left out
run two-fields power 2 2 2 2
run needed-2 power 2 3 3 2
run needed-3 power 3 3 3 2 33 300
run leave-one-2 lean 2 3 3 2
run leave-one-3 lean 3 3 3 2 33 300
# every environment, all pieces
run sweep-1-coin sweep 3 3 1 1
run sweep-2-coins sweep 3 3 2 2
run sweep-3-coins sweep 2 3 3 2
run sweep-3-coins-sample sweep 3 3 3 2 33 20000
run sweep-4-coins-sample sweep 3 "env=a00,b00,cd00d00/a00,bc0d00c00,d00/ab0c00d00,c00,d01/ab0c00d00,cd01b01,ad00b01"
run sweep-3-long-fields sweep 3 "env=ab0c00c00,c00,b00/abc000c00,b01,c01/ab0c00c01,ba00c00,cb0a01a00"
# deeper pieces: contexts around pairs that are known to differ
run deep-silent deep 40 "env=a00,b00,c00/a00,b00,c01/a00,b01,c01/a00,b00,ab00c00/a00,b00,ab00b00/a00,a00,b00/a00,a01,b00"
run deep-uneven deep 40 3 3 2 33 60
run deep-2-coins deep 40 3 2 2 33 60
# depth 4, where the classes are few enough
run sweep-depth-4 sweep 4 "env=a00,b00,c00/a00,a00,b00/a00,b00,ab00b00/a00,ab00c00,bc00c00"
# the same with a place for each coin of the environment
run places-needed places power 2 3 2 2
run places-sweep-2-coins places sweep 3 3 2 2
run places-sweep-3-coins places sweep 2 3 3 2
run places-sweep-3-coins-sample places sweep 3 3 3 2 33 5000
run places-deep places deep 40 3 3 2 33 20
echo done >"$out/done.txt"
