#!/usr/bin/env python3
"""Step M141: a bakery's plan as a public query, for `run.sh`. It is step M121's `bakery`, with any number of days.

    plan.py DAYS [HEARTBEATS DEPTH]

prints a Lean module: the query, its graph, its reply table and a confirmation with step M121's derivation. The limits are for `#logic_graph` and `#logic_neg_table`. The query and the confirmation always have Lean's usual ones."""

import sys


def main() -> int:
    days = int(sys.argv[1])
    limits = "".join(f"set_option {name} {value} in\n" for name, value in zip(("maxHeartbeats", "maxRecDepth"), sys.argv[2:4], strict=False))
    demand = [37 + i * 17 % 29 for i in range(days)]
    time = sum(-(-d // 12) for d in demand) - 1
    # `b0` is bound last and so is the innermost unknown, number 0. Guard `i` is about unknown `i`, as in the rows of `baked`.
    free = "".join(f"  let b{i} : N := free\n" for i in reversed(range(days)))
    guards = " &>\n".join(f"  atom!({demand[i]} ≤ 12 * b{i})" for i in range(days))
    total = " + ".join(f"b{i}" for i in range(days))
    print(f"""import Cleap.Bridge.M121Long
import Cleap.Bridge.M19Confirm
import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
open Cleap.Std (N)
open Cleap.Bridge.NegTable Cleap.Bridge.M121Long
namespace M141Plan
@[logic] def plan : N :=
  let time : N := free
{free}{guards} &>
  atom!({total} ≤ time) &> b0
{limits}#logic_graph plan public time
{limits}#logic_neg_table plan rules [guardAtom, letFree, guardsClash, valueClash, freeN]
def report : RunReport plan.ctx plan.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
#logic_neg_confirm (plan.replyAny (Request.any (plan.input {time})) report) by (.guards (baked 12 {demand} {time})) as none_
end M141Plan""")
    return 0


if __name__ == "__main__":
    sys.exit(main())
