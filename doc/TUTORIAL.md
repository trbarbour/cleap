# From a constraint to a Lean theorem

Start with [the first session](GETTING-STARTED.md). Keep the same shell at the root of the checkout. You will change an input, use a theorem about **every** input, and see why a request can remain unanswered even when you can see the contradiction.

## 1. Make your own query

Imagine booking a job on a day numbered from zero. Its earliest possible day is `lo` and its deadline is `hi`. Which day `y` could you offer?

The following shell block writes a small version of [the interval example](../Cleap/Bridge/M2Client.lean) in a fresh scratch directory. It leaves the checked example untouched. If you prefer an editor, the Lean file is the part between the two `LEAN` markers.

```sh
work=$(mktemp -d scripts/PracticeXXXXXXXX)
echo "$work"
cat > "$work/FirstQuery.lean" <<'LEAN'
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen

open Cleap.Std (N)
open Cleap.Source (Val Total Derives)
open Cleap.Bridge.NegTable

namespace FirstQuery

@[logic] def between : N :=
  let lo : N := free; let hi : N := free; let y : N := free; atom!(lo ≤ y) &> atom!(y ≤ hi) &> y

#logic_graph between public lo hi
#logic_graph_sound between
#logic_graph_covers between
#logic_neg_table between rules [guardAtom, letFree, valueGuard]

def full : RunReport between.ctx between.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def at13 : AnyRequest between.negQuery.body := Request.any (between.input 1 3)
def at13v4 : Request between.negQuery.body := Request.value (between.input 1 3) (.ofNat 4)
def at31 : AnyRequest between.negQuery.body := Request.any (between.input 3 1)

#logic_neg_show between.replyAny at13 full
#logic_neg_show between.reply at13v4 full
#logic_neg_show between.replyAny at31 full

example : ∀ lo hi v : Nat, Cleap.Bridge.Graph.selGraph between.sel between.body
    (.ofNat lo, .ofNat hi, ()) (.ofNat v) ↔ lo ≤ v ∧ v ≤ hi := between.graph_iff

end FirstQuery
LEAN
lake env lean "$work/FirstQuery.lean"
```

Read the definition of `between` from left to right.

1. `N` is CLeaP's type for natural numbers in a logic definition. Each `free` introduces an unknown. Each occurrence of `y` refers to the same unknown.
2. `atom!(lo ≤ y)` and `atom!(y ≤ hi)` are guards. The expression after the last `&>` returns the chosen day.
3. `#logic_graph between public lo hi` makes the endpoints the public inputs. The day remains private. The declaration specifies a relation even though its source has no ordinary function arguments.
4. `#logic_graph_sound` and `#logic_graph_covers` request proofs about search. `#logic_neg_table` selects the root rules that can certify negative answers. Library rules may still occur inside a proof.
5. `full` describes the example run. Its name is local shorthand. The default schedule at stage 2 still has a finite budget.

### Read the answers

`replyAny` asks whether **some** day works. At (1, 3) the system supplies day 1. The timetable also admits days 2 and 3. This command need only show one witness.

`reply` asks about **one proposed day**. At (1, 3) day 4 violates the second guard. At (3, 1) there can be no day at all. The last request proves this stronger claim.

### Change the question

Before `end FirstQuery`, insert the following. Try predicting both replies before running the file again.

```lean
def at22 : AnyRequest between.negQuery.body := Request.any (between.input 2 2)
def at22v1 : Request between.negQuery.body := Request.value (between.input 2 2) (.ofNat 1)
#logic_neg_show between.replyAny at22 full
#logic_neg_show between.reply at22v1 full
```

```sh
lake env lean "$work/FirstQuery.lean"
```

You should see a witness of 2 and the exclusion of 1. Now change the two endpoints in `at22` to 4 and 3. Only the first of the two new requests should change. The name `at22` has no effect on what the request means.

## 2. Use the generated mathematics

Read the last `example` in the file. The right side of the equivalence is ordinary Lean arithmetic. The left side says that the graph admits result `v` at the supplied endpoints. The generated theorem `between.graph_iff` proves the equivalence for **all** natural numbers.

Insert these lines before `end FirstQuery`.

```lean
#check between.graph_iff
#print axioms between.coversAtRead

example : Cleap.Bridge.Graph.selGraph between.sel between.body
    (.ofNat 1, .ofNat 3, ()) (.ofNat 2) :=
  (between.graph_iff 1 3 2).mpr (by decide)
```

Run the file again. The new example proves that day 2 works even though the command displayed day 1. The reverse direction of the equivalence, `.mpr`, turns the two true inequalities into graph membership. Lean accepts a successful `example` quietly. As a negative control, change **both** occurrences of the proposed day 2 in this example to 4. The arithmetic proof should fail. Restore 2.

The axiom check for `coversAtRead` should list `propext` and `Quot.sound`, as in [the regression tests](../Cleap/Bridge/M2Tests.lean). Read the theorem type as well. A dependency list alone says nothing about its hypotheses. Coverage describes eventual representation under the stated conditions. It does not promise a printed list of every day in this run.

## 3. What if the search runs out of work?

Add this before the closing namespace and rerun the file.

```lean
def zero : RunReport between.ctx between.L :=
  ⟨0, Cleap.Bridge.ISchedule.noNodes Cleap.Bridge.defaultSchedule, 0⟩
#logic_neg_show between.replyAny at31 zero
#logic_neg_show between.replyAny at13 zero
```

The search reports a budget cut at stage 0. The contradiction at (3, 1) still has a proof, and the lower endpoint at (1, 3) still provides a witness. Read the **outcome** and **cuts** separately. A cut describes work left undone. It cannot by itself establish impossibility.

## 4. Make a proof rule matter

A job needs at least five hours across two days. The hours available on the two days are capped separately. The [second client](../Cleap/Bridge/M9Client.lean) defines `part` and `partBare` with the same arithmetic and different permitted rules. The arguments are the required hours and the two caps.

```sh
lake build Cleap.Bridge.M9Client
cat > "$work/Hours.lean" <<'LEAN'
import Cleap.Bridge.M9Client
open Cleap.Bridge.NegTable
open Cleap.Bridge.M9Client

#logic_neg_show part.replyAny (Request.any (part.input 5 1 1)) runP
#logic_neg_show part.replyAny (Request.any (part.input 5 1 4)) runP
#logic_neg_show partBare.replyAny (Request.any (partBare.input 5 1 1)) runB
LEAN
lake env lean "$work/Hours.lean"
```

| Request | Expected outcome | Explanation |
| --- | --- | --- |
| `part 5 1 1` | Certified absence | At most two hours are available. The certificate refutes all six ways of allocating the required five hours. |
| `part 5 1 4` | Witness of 5 | One hour on the first day and four on the second work. |
| `partBare 5 1 1` | Unanswered | This table omits the root rule `guardsClash`. The explanation can describe a contradiction without authorising its certification. |

All three runs report a budget cut at stage 2. [The expected messages](../Cleap/Bridge/M9Tests.lean) show the distinction in full. The notation in the table abbreviates the requests above.

### Ask the query in place of its table

`partBare` 5 1 1 is unanswered because of its table, and the hours really can't be found. Build `Cleap.Bridge.NegFind`, add `import Cleap.Bridge.NegFind` to the first lines of the scratch file, and add this at its end:

```lean
#logic_neg_find partBare.replyAny (Request.any (partBare.input 5 1 1)) runB
```

It says that there is no result, since `5 ≤ a + b`, `a ≤ 1` and `b ≤ 1` can't hold together. Both messages are right. `#logic_neg_show` tells you what the table's author allowed a program to conclude, and `#logic_neg_find` what is true of the query. The second one gives the program no certificate.

The result of `partBare` is the total of both days, so you can ask for one total. With two hours at most on the first day and four on the second, seven is too much:

```lean
#logic_neg_find partBare.reply (Request.value (partBare.input 5 2 4) (.ofNat 7)) runB
```

It says that this value is excluded, and names the two caps and the requested value `7 ≤ a + b`. Ask for 6 and you get a plan.

The command also reads queries that give a name to a sum, such as `let t : N := Cleap.Std.add a b`, and use it in several guards. [The expected messages](../Cleap/Tests/M163ATests.lean) have examples, one of them with two unknowns called `x`.

**Try your own case.** Can you change only the second day's cap to make the job possible? With a first-day cap of one, four is the smallest sufficient second cap. Try three, then four. If you need help, keep the entire output including the reason and cut.

### Ask how much is missing

Lean can find that number for you. Name one input before the request, by the name that it has after `public` in the query's `#logic_graph` line. For `partBare` these are `k`, the required hours, and the caps `g` and `h`:

```lean
#logic_neg_find (changing := h) partBare.replyAny (Request.any (partBare.input 5 1 1)) runB
```

After the guards that conflict there is one more line:

```text
h: exactly 3 more is enough (4)
```

The kernel checks both halves of it: a second cap of 4 has a plan, and 1, 2 and 3 have none. The other inputs stay as they are. Now name `k` instead: how many hours would the caps of 1 and 1 allow?

- **The line is about the one number that it names.** Here a larger cap works too, but in another query a larger number can fail again.
- **"No number helps"** means that this input can't make a result possible alone. Try another input.
- **"Undecided"** in this line means that a search stopped. As everywhere, it isn't a no.
- [A short exercise](../scripts/lu8/REPAIRS.md) has one exact repair and one that stays open. [Another one](../scripts/lu9/CHOICE.md) is about queries with a choice, and [a third](../scripts/lu10/FIX.md) about "exactly", "enough" and "needed", and about asking for one number and a change together. [A fourth](../scripts/lu11/TOGETHER.md) puts these together for queries with a choice. [The next one](../scripts/lu12/OWN.md) leads to a query of your own, and says what to do when Lean can't read it.
- You can name one input at a time. If you ask for one value, the line keeps it, and names it: `size, for the result 3: exactly 10 more is enough (18), by alternative 1 of 2`. The query may give names to sums. If it has a choice, the line also says which alternative has the number: `size: exactly 2 more is enough (10), by alternative 2 of 2`. Where the table was asked, the line says that the change isn't known.

### Ask how much the evidence excludes

Now back to the table. Its evidence can show more than the message says: perhaps every number from 7 on is excluded, and not only 7. Write `(explaining)` before the request to `#logic_neg_show`:

```lean
#logic_neg_show (explaining) part.replyAny (Request.any (part.input 5 1 1)) runP
```

The message is the one that you had for this request, and these lines come after it:

```text
how much is excluded: there is no result at all
by guards 1, 2 and 3 alone:
  guard 1: 5 ≤ a + b
  guard 2: a ≤ 1
  guard 3: b ≤ 1
in 3 cases:
  if b ≤ 3 and a ≤ 1: no result, by guard 1
  if b ≤ 3 and a ≥ 2: no result, by guard 2
  if b ≥ 4: no result, by guard 3
checked by the kernel on the query itself
```

- **For one requested value** the first line says one of three things: only this number is excluded, or every number up to it, or every number from it on. "This evidence says nothing about any other number" doesn't mean that the others are results.
- **The cases cover all numbers**, and each needs only the guards that it names. A query without a name for an unknown calls it `unknown 1`.
- **If the query has a choice**, each alternative has its own lines, and the first line says what they exclude together. Guards have the numbers of their alternative, as in the message above them, and beside them their numbers in the query: `by guard 1 (guard 2 of the query)`.
- Not all evidence can be explained like this. Then one line says why, and the answer above it stays as certain as before. The expected messages have examples: [without a choice](../Cleap/Tests/M184Tests.lean), [with one](../Cleap/Tests/M191Tests.lean), and where the result is a sum, [without](../Cleap/Tests/M214Tests.lean) and [with a choice](../Cleap/Tests/M201Tests.lean), and [where a guard is about the whole sum](../Cleap/Tests/M218Tests.lean), such as `k ≤ a + b`, or [two guards are](../Cleap/Tests/M227Tests.lean).
- The file has to import `Cleap.Bridge.NegFind`, as yours does now.

## Where to go next

- [A public pair](../Cleap/Bridge/G4Tutorial.lean) takes the same graph idea to a result with two fields.
- [Recursion](../Cleap/Bridge/V5Client.lean) builds multiples of six and asks for the generated correctness claims. Start with the short [README version](../README.md#an-example).
- [Supplied evidence](../Cleap/Bridge/M48ConfirmTests.lean) shows how `#logic_neg_confirm` checks a proposed derivation and names a theorem. Its negative tests deliberately exercise refusals. **Give each line of long evidence a line of its own in your file.** An editor then rechecks it sooner after an edit: 4.6 seconds in place of 7.4 in [the longest example measured](reports/REPORT-M216.md), a timetable with 13 exams. The reply is the same.

Keep your scratch files for later or move them out of the checkout. They are personal experiments outside the project's registered regression tests.
