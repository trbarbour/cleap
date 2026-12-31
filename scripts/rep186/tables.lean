import Cleap.Tests.REP152Tables

/-! Step REP186: step REP152's tables as numbers, for counts.py. First those that lack no list, then those that lack one, after it. -/

open Cleap.Tests.REP152

#eval do
  for n in none₆ do IO.println s!"| {n}"
  for (w, ns) in known do for n in ns do IO.println s!"{" ".intercalate (w.map toString)} | {n}"
