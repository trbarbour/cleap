b=$(basename $1 .lean)
lean -Dbackward.match.sparseCases=false $1 > out/$b.log 2>&1; echo "exit $?" >> out/$b.log
