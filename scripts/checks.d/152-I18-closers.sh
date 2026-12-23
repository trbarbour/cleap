# group: a
. scripts/checks-lib.sh

# Steps I18 and I20, T2 (doc/TASK-I18.md, doc/TASK-I20.md): edits of the converted files themselves, `Core` and those
# from `Linear` to the closers. A hidden body rebuilds its own module and the client that runs the code; an exposed one,
# or a law's statement, all above.
python3 scripts/module_chain.py || fail "an edit of a converted file builds other modules than expected (I18 T2, I20 T2, CH3)"
