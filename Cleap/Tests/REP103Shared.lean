import Cleap.Bridge.REP103Programs
import Cleap.Tests.REP87Mutual

/-!
# Cleap.Tests.REP103Shared: nine tests where pieces and environment share a place (step REP103)

Brief REP103 of the work packages after #976 (#1017); results in doc/reports/REPORT-REP103.md. All tosses of the pieces
here are at the place `1`, and so is every choice of the environments. This is the case that step REP87 left open.

* **`once_decide`**: nine tests decide if `x₂` needs at most one choice, whatever the pieces are. `even_decide`: also if
  its runs with the same value leave equally many ways to read `x₁`.
* **`Left`** is what is still open, and `left_iff` says so.
* Examples: the environment of step REP87's `collision`, two shared draws, a client that runs the piece three times.
* Controls: `collision_now`, and the environment `bend` of the open case, where the count of the proof fails
  (`bend_narrow`).
-/

namespace Cleap.Tests.REP103Shared

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.Uses
open Cleap.Trace.Obs.FieldsEnv.Nine (Once₂ Even₂ Dem word once_env even_env fields empty Tr Pc Late Wide run
  past_of asks)
open Cleap.Tests.TraceCount (Bit Bits)
open Cleap.Tests.REP27Env (Piece x₁ x₂ toss thenDo waits c)
open Cleap.Tests.REP70Reruns
open Cleap.Tests.REP80Decide
open Cleap.Tests.REP87Mutual

section Decide

variable {d d' : Tm [] Bits} {e e' : Piece}

/-- **Nine tests decide every client of either kind if `x₂` needs at most one choice from the start.** There is no
condition on the pieces: they may toss at the place of that choice, and as often as they like. -/
theorem once_decide (o : Once₂ d) (h : ∀ w ∈ nine, Same d d' e e' w) : Same₂ d d' e e' :=
  have ⟨hy, hby⟩ := once_env o (in_one h)
  decide_of h hy hby

/-- **They do so too if the runs of `x₂` with the same value leave equally many ways to read `x₁`.** -/
theorem even_decide (o : Even₂ d) (h : ∀ w ∈ nine, Same d d' e e' w) : Same₂ d d' e e' :=
  have ⟨hy, hby⟩ := even_env o (in_one h)
  decide_of h hy hby

end Decide

/-! ## What is left -/

/-- **The lemma that is still open.** Besides the conditions of step REP87's `Shared`, some run of `x₂` makes two
choices or more, and two runs with the same value leave different numbers of ways to read `x₁`. -/
def Left : Prop := ∀ (d : Tm [] Bits) (e e' : Piece), ¬ Settled d e e' → ¬ Once₂ d → ¬ Even₂ d →
  (∀ ds ∈ FieldsEnv.Nine.nine, .res ∈ ds → Same d d e e' (word [false, true] ds)) →
  Same d d e e' [r] ∧ Same d d e e' [b, r]

theorem left_iff : Left ↔
    ∀ (d d' : Tm [] Bits) (e e' : Piece), (∀ w ∈ nine, Same d d' e e' w) → Same₂ d d' e e' := by
  refine Iff.trans ⟨fun l d e e' n h => ?_, fun sh d e e' n _ _ h => sh d e e' n h⟩ shared_iff
  by_cases o : Once₂ d
  · exact once_env o h
  by_cases v : Even₂ d
  · exact even_env v h
  exact l d e e' n o v h

/-! ## Examples -/

/-- The environment of step REP87's `collision`. -/
theorem oneWay_once : Once₂ oneWay := by decide +kernel

/-- The piece tosses at the place of `x₂`'s draw, before it reads and after it. -/
abbrev left₁ : Piece := .ite toss (thenDo x₂ (.ite toss x₁ (.lit true))) (thenDo x₁ toss)
abbrev right₁ : Piece := .ite toss (thenDo x₂ (.ite toss (thenDo x₁ x₁) x₂)) (thenDo x₁ (thenDo x₂ toss))

/-- **An example with a shared place**: not covered before. -/
theorem oneWay_shared : Same₂ oneWay oneWay left₁ right₁ := once_decide oneWay_once fun w hw =>
  same_iff.mp ((by decide +kernel : ∀ w ∈ nine, same oneWay oneWay left₁ right₁ w = true) w hw)

/-- **An importing client** that runs the piece three times, and reads both fields in between. -/
theorem thrice_shared : Agree (.letS oneWay (.letN left₁ thrice)) (.letS oneWay (.letN right₁ thrice)) :=
  oneWay_shared.2 thrice

/-- `x₂` waits for two shared draws and shows the second one. `x₁` waits for them and for a third one. -/
abbrev twoDraws : Tm [] Bits := .letS toss (.letS toss (.letS toss (.pair
  (thenDo (.var (.there (.there .here))) (thenDo (.var (.there .here)) (.var .here)))
  (thenDo (.var (.there (.there .here))) (.var (.there .here))))))

theorem twoDraws_even : Even₂ twoDraws ∧ ¬ Once₂ twoDraws := by decide +kernel

abbrev left₂ : Piece := .ite toss (thenDo x₂ (.ite toss x₁ x₂)) (thenDo x₁ toss)
abbrev right₂ : Piece := .ite toss (thenDo x₂ (.ite toss (thenDo x₂ x₁) (thenDo x₂ x₂))) (thenDo x₁ (thenDo x₂ toss))

theorem twoDraws_shared : Same₂ twoDraws twoDraws left₂ right₂ := even_decide twoDraws_even.1 fun w hw =>
  same_iff.mp ((by decide +kernel : ∀ w ∈ nine, same twoDraws twoDraws left₂ right₂ w = true) w hw)

/-! ## Controls -/

/-- The nine tests can still say *no* in such an environment, and only `yy` does here (step REP87). -/
theorem collision_now : Once₂ oneWay ∧ apartIn oneWay (thenDo toss (.lit false))
    (thenDo x₂ (thenDo toss (.lit false))) = [[r, s]] := ⟨oneWay_once, collision.1⟩

/-- **The smallest environment of the open case.** `x₂` waits for a draw, and for a second one if the first is `true`.
`x₁` waits for the first draw, and then for the second one or for a third one. Both show nothing. -/
abbrev bend : Tm [] Bits := .letS toss (.letS toss (.letS toss (.pair
  (.ite (.var (.there (.there .here))) (waits (.var .here)) (waits (.var (.there .here))))
  (.ite (.var (.there (.there .here))) (.lit true) (waits (.var (.there .here)))))))

theorem bend_open : ¬ Once₂ bend ∧ ¬ Even₂ bend := by decide +kernel

abbrev bendW : FieldsEnv.Nine.World FieldsEnv.Nine.State := fields bend (placeOf bend)
theorem bend_late : Late bendW empty := ⟨by decide +kernel, by decide +kernel⟩

/-- The piece `x₂`, then a toss, as a tree of `bend`, and the half of it below the first choice. -/
abbrev thenToss : Pc :=
  .ask true (.toss (some 1) (.done false) (.done false)) (.toss (some 1) (.done false) (.done false))
def half : Tr (Bool × FieldsEnv.Nine.State) → Tr (Bool × FieldsEnv.Nine.State)
  | .node _ l _ => l
  | t => t

theorem half_mem {x : Bool × FieldsEnv.Nine.State} : ∀ {t : Tr (Bool × FieldsEnv.Nine.State)}, (half t).Mem x → t.Mem x
  | .leaf _, h => h
  | .node _ _ _, h => .inl h

/-- **Here the count of the proof fails.** The two ends of that half look like the fields from the start, but `x₂` has
three runs. So a proof for `bend` needs something else. -/
theorem bend_narrow : ¬ Wide bendW empty := fun h => by
  have n := h false (half (run bendW thenToss empty))
    (fun y hy => past_of bend_late.wait (half_mem hy) (asks true _ _ empty y (half_mem hy)))
    (by decide +kernel) rfl true
  revert n; decide +kernel

/-- The nine tests are right about these two all the same. -/
theorem bend_apart : apartIn bend (thenDo toss (.lit false)) (thenDo x₂ (thenDo toss (.lit false))) = [[r, s]] := by
  decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Nine.nine_wide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Nine.nine_wide
/-- info: 'Cleap.Tests.REP103Shared.once_decide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms once_decide
/-- info: 'Cleap.Tests.REP103Shared.even_decide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms even_decide
/-- info: 'Cleap.Tests.REP103Shared.left_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms left_iff
/-- info: 'Cleap.Tests.REP103Shared.bend_narrow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bend_narrow

end Cleap.Tests.REP103Shared
