import Run

/-- How often `solve` was called so far (`count.c`). -/
@[extern "m84_calls"] opaque calls : IO Nat

def main (args : List String) : IO Unit := M84Measure.go (some calls) args
