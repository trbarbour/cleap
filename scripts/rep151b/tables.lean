import Cleap.Tests.REP152Tables

/-!
The tables of step REP152 for `scripts/rep151b/ways.py`: the bits of the tables that lack no list, then for each list those that lack it.
-/

#eval IO.println (" ".intercalate (Cleap.Tests.REP152.none₆.map toString))
#eval IO.println ("\n".intercalate (Cleap.Tests.REP152.known.map fun k =>
  " ".intercalate (k.1.map toString) ++ " | " ++ " ".intercalate (k.2.map toString)))
