# group: c
. scripts/checks-lib.sh

# CB1: verdict equivalence of the Lake store on a scratch package (scripts/test-lake-store.sh, about 30 s).
./scripts/test-lake-store.sh >/dev/null || fail "test-lake-store.sh failed"
