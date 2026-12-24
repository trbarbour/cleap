# group: a
. scripts/checks-lib.sh

# Steps I18, I20 and I22 (doc/TASK-I18.md T2, doc/TASK-I20.md T2, doc/TASK-I22.md T4): edits of the converted files
# themselves, those from `Core` to `Equality` and those from `Linear` to the closers. A hidden body rebuilds its own module and the client that runs the code; an exposed one,
# or a law's statement, all above.
python3 scripts/module_chain.py || fail "an edit of a converted file builds other modules than expected (I18 T2, I20 T2, I22 T4, CH3)"
