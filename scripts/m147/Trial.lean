import Cleap.Bridge.M2Client
import Cleap.Bridge.M7Client
import Cleap.Bridge.NegFind
/-! Step M147: requests written as today, on a copy of the project with `default.patch` applied and built. `trial.txt` is what Lean then says:

    git apply scripts/m147/default.patch && lake build Cleap.Bridge.NegFind Cleap.Bridge.M2Client
    lake env lean -Dbackward.match.sparseCases=false scripts/m147/Trial.lean

Without the patch, the first four and the one with a variable fail. The last four are refused with the same words either way. -/

open Cleap.Source Cleap.Bridge.NegTable Cleap.Bridge.M2Client Cleap.Bridge.M7Client
def big : Nat := 10^30
def bigValue : Val .nat := .ofNat big
def chain : Nat → Val .nat | 0 => .nzero | n + 1 => .succ (chain n)
#logic_neg_find between.reply (Request.value (between.input 1 2) (.ofNat 10000)) full
#logic_neg_find between.reply (Request.value (between.input 1 (10^30)) (.ofNat (10^30))) full
#logic_neg_find between.reply (Request.value (between.input 1 2) bigValue) full
#logic_neg_find between.reply (Request.value (between.input 1 2) (.ofNat (5000+5000))) full
#logic_neg_find between.reply (Request.value (between.input 1 2) (.succ (.ofNat 4))) full
#logic_neg_find between.reply (Request.value (between.input 1 2) (chain 1000)) full
example (n : Nat) : Request between.body := Request.value (between.input 1 2) (.ofNat n)
#eval "refused:"
example : Request between.body := Request.value (between.input 1 2) .bot
example : Request between.body := Request.value (between.input 1 2) (.succ .bot)
example : Request between.body := Request.value (between.input 1 2) (.succ (.ofNat (10^30)))
example (v : Val .nat) : Request between.body := Request.value (between.input 1 2) v
