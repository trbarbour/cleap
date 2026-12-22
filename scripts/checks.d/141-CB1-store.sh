# group: b
. scripts/checks-lib.sh

# CB1: verdict equivalence of the Lake store on a scratch package (scripts/test-lake-store.sh, about 10 s).
./scripts/test-lake-store.sh >/dev/null || fail "test-lake-store.sh failed"
