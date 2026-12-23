import NatFixtures.Clients

/-!
# Clients that need the operator to compute

The kernel must unfold the operator to accept them. This module builds on 4.36.0 and with the change. On the stock
4.37.1 it doesn't build, which `run.sh` checks: there the recursion is a choice and unfolds to nothing.
-/

namespace NatFixtures

theorem countdown_three : (countdown 3).1 = [2, 1, 0] := by decide +kernel

theorem countdown_two : (countdown 2).1 = 1 :: (countdown 1).1 := by
  exact (by decide +kernel : (countdown 2).1 = [1, 0]).trans (by decide +kernel : [1, 0] = 1 :: (countdown 1).1)

end NatFixtures
