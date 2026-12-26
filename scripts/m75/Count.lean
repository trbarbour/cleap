import Run

/-- How often step M30's finder was called so far (`count.c`). -/
@[extern "m75_calls"] opaque calls : IO Nat

def main (args : List String) : IO Unit := M75Measure.go (some calls) args
