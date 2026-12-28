import Cleap.Bridge.M144Stops
import Cleap.Bridge.M167Seek

/-!
# Cleap.Bridge.NegFindChange: how one named input has to change (step M167A)

doc/reports/REPORT-M167A.md; doc/trace/M167A.md. The part of `#logic_neg_find (changing := x) e` that is added to the reply. The command is in `Cleap.Bridge.NegFind`.

1. **The name** of a public input, and its position (`named`).
2. **The check of step M167 on the numbers of the request as they are written** (`answerN?`), so that the size of an input costs nothing. `answerN_ok`: it proves step M167's statement about the query's own term and input.
3. **The search of step M167**, with the command's limits, in both directions (`change`). The kernel checks each statement. A stop, also one of Lean's, is a value, so the plain reply isn't lost.
4. **The words** (`changeText`). Every number in them is in a statement that the kernel accepted.
-/

namespace Cleap.Bridge.NegFind.Change

open Lean Meta
open Cleap.Source (Ctx Ty Tm Val Env)
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round (check)
open Cleap.Bridge.M98Source (Side)
open Cleap.Bridge.M50Numbers (Nums Reads read reads_read numberAt?)
open Cleap.Bridge.M148Short (Bound inputs openSystem privates)
open Cleap.Bridge.M157Reached (put)
open Cleap.Bridge.M167Repair
open Cleap.Bridge.M167Seek (Question Outcome seek)
open Cleap.Bridge.NegShow (Asked Claim)

/-! ## The check on numbers -/

/-- The numbers of the inputs, `0` where there is none. -/
def numbers : {Γ : Ctx} → Nums Γ → List Nat
  | _, .nil => []
  | _, .cons n ns => n.getD 0 :: numbers ns

/-- The numbers with `m` for input `i`. -/
def putN : {Γ : Ctx} → Nums Γ → Nat → Nat → Nums Γ
  | _, .nil, _, _ => .nil
  | .nat :: _, .cons _ ns, 0, m => .cons (some m) ns
  | _ :: _, .cons n ns, 0, _ => .cons n ns
  | _, .cons n ns, i + 1, m => .cons n (putN ns i m)

/-- The rows of the guards and of the bounds, with input `i` open. -/
def rowsN {Γ : Ctx} (ns : Nums Γ) (e : Tm Γ .nat) (i : Nat) (bs : List Bound) : Nat × List Con :=
  (privates e + 1, (openSystem e).2.map (close (privates e) i (numbers ns)) ++ bs.map (Bound.row (privates e + 1) (privates e)))

/-- **`M167Repair.answer?`, from the numbers.** -/
def answerN? {Γ : Ctx} (ns : Nums Γ) (e : Tm Γ .nat) (i : Nat) (side : Side) (f : M167Repair.Found) : Except Withheld Answer :=
  let a := (numbers ns).getD i 0
  if isNumber Γ i then match f with
    | .never D => match check (rowsN ns e i [reach side a]).1 (rowsN ns e i [reach side a]).2 D with
      | some r => .error (.refused r)
      | none => .ok .never
    | .upTo n D plan =>
      if n ≠ a ∧ Far side a n then match check (rowsN ns e i [reach side a, short side n]).1 (rowsN ns e i [reach side a, short side n]).2 D with
        | some r => .error (.refused r)
        | none => .ok (if plan.any fun us => (numberAt? us (putN ns i n) e).isSome then .exactly n else .atLeast n)
      else .error .direction
  else .error .input

theorem numbers_eq : ∀ {Γ : Ctx} {ρ : Env Γ} {ns : Nums Γ}, Reads ρ ns → numbers ns = inputs ρ
  | _, .nil, .nil, _ => rfl
  | _, .cons _ ρ, .cons _ ns, h => by
    have hn := h .here
    exact congr (congrArg (fun m : Option Nat => List.cons (m.getD 0)) hn.symm) (numbers_eq (ρ := ρ) (ns := ns) fun x => h (.there x))

theorem reads_put : ∀ {Γ : Ctx} {ρ : Env Γ} {ns : Nums Γ}, Reads ρ ns → ∀ i m, Reads (put ρ i m) (putN ns i m)
  | [], .nil, .nil, h, _, _ => h
  | a :: _, .cons _ _, .cons _ _, h, 0, m => by
    cases a with
    | nat => exact Reads.number (fun x => h (.there x)) m
    | _ => exact h
  | a :: _, .cons _ ρ, .cons _ ns, h, i + 1, m => by
    have hn := h .here
    have ih : Reads (put ρ i m) (putN ns i m) := reads_put (fun x => h (.there x)) i m
    cases a <;> exact Reads.cons ih hn

variable {Γ : Ctx} {ρ : Env Γ} {ns : Nums Γ} {e : Tm Γ .nat} {i : Nat} {side : Side} {f : M167Repair.Found}

/-- **It is the same check**, for any environment with these numbers. -/
theorem answerN_eq (h : Reads ρ ns) : answerN? ns e i side f = answer? ρ e i side f := by
  have hp (m : Nat) : putN ns i m = read (put ρ i m) := M91Read.found_same.reads_unique (reads_put h i m) (reads_read _)
  unfold answerN? answer? rowsN ranged oneOpen
  simp only [numbers_eq h, hp]
  rfl

/-- **What the message says**, from the reading of the request that the plain reply has too. -/
theorem answerN_ok {input : NegTable.Inp Γ} {a : Answer} (h : Reading input (.any : M33First.Ask .nat) ns none) (hs : answerN? ns e i side f = .ok a) : a.Means (NegTable.Inp.env input) e i side :=
  answer_ok ((answerN_eq h.inputs).symm.trans hs)

/-! ## The name -/

/-- The public inputs' names, the last one first, as the environment has them. `none` if the query wasn't generated and brings no names. -/
def inputNames (a : Asked) : MetaM (Option (List String)) := do
  let some (.str q "negQuery") := a.query.getAppFn.constName? | return none
  unless (← getEnv).contains (q ++ `pubs) do return none
  return some ((← GraphGen.readPubs q).reverse.map (toString ·.name.eraseMacroScopes))

/-- The position of the input `x`. The error lists the names that there are. -/
def named (a : Asked) (x : Name) : MetaM Nat := do
  let some names ← inputNames a | throwError "{findCmd}: this query brings no names for its inputs, so `changing` can't name one"
  if names.isEmpty then throwError "{findCmd}: this query has no inputs that could change"
  let some i := names.idxOf? (toString x.eraseMacroScopes) | throwError "{findCmd}: `{x.eraseMacroScopes}` isn't an input of this query. Its inputs are {", ".intercalate names.reverse}."
  return i

/-! ## The search, and the kernel's check -/

/-- **What is known about one direction.** All but the reasons is in a statement that the kernel accepted. -/
inductive Way where
  /-- The nearest number with a result. -/
  | exactly (n : Nat)
  /-- Nothing nearer has a result. The search for more stopped. -/
  | atLeast (n : Nat) (why : Why)
  /-- No number has a result. -/
  | never
  | undecided (why : Why)
  deriving DecidableEq, Repr

/-- The statement, with `answerN_ok` as its proof. The kernel computes the premise. -/
def claim (t : Target) (k : Known) (i : Nat) (side : Side) (f : M167Repair.Found) (a : Answer) : MetaM Claim := do
  let got ← mkAppM ``answerN? #[k.nums, t.body, mkRawNatLit i, toExpr side, toExpr f]
  let ok ← mkAppOptM ``Except.ok #[mkConst ``Withheld, none, toExpr a]
  return { statement := ← mkAppM ``Answer.Means #[← mkAppM ``NegTable.Inp.env #[t.input], t.body, mkRawNatLit i, toExpr side, toExpr a]
           proof := ← mkAppM ``answerN_ok #[k.proof, ← mkExpectedTypeHint (← mkEqRefl ok) (← mkEq got ok)] }

/-- One direction. The plain reply was "no result", so a result at today's number would be an error in the search. -/
def way (t : Target) (k : Known) (i : Nat) (q : Question) (lim : M92Joint.Limits) : MetaM Way := do
  let accepted (f : M167Repair.Found) (then_ : Answer → Way) : MetaM Way := do
    let a := M167Seek.Answer.of f
    return match ← confirms? (← claim t k i q.side f a) with
      | none => then_ a
      | some w => .undecided w
  match (seek q lim).2 with
  | .today => return .undecided .refused
  | .stopped w none _ => return .undecided (.stopped w)
  | .stopped w (some f) _ => accepted f fun
    | .exactly n => .exactly n
    | .atLeast n => .atLeast n (.stopped w)
    | .never => .never
  | .found f => accepted f fun
    | .exactly n => .exactly n
    | .atLeast n => .atLeast n (.stopped .limit)
    | .never => .never

/-- One of Lean's limits is a reason, and the reply goes on. Every other error, and an interruption, is thrown on. -/
def orStopped (x : MetaM Way) : MetaM Way := do
  match ← (M144Stops.within (fun r => return Why.spent r) x).run with
  | .ok w => return w
  | .error w => return .undecided w

/-- What is known about one input: today's number, and both directions. -/
structure Changed where
  today : Nat
  more : Way
  less : Way

/-- **How input `i` has to change**, for a request for any result that has none. -/
def change (a : Asked) (i : Nat) (lim : M92Joint.Limits) : MetaM Changed := do
  let t ← Target.of a
  let k ← t.known
  let some xs ← read? (List Nat) (← mkAppM ``numbers #[k.nums]) | throwError "{findCmd}: the inputs couldn't be read"
  let some (n, rows) ← read? (Nat × List Con) (← mkAppM ``rowsN #[k.nums, t.body, mkRawNatLit i, mkApp (mkConst ``List.nil [0]) (mkConst ``Bound)]) | throwError "{findCmd}: the guards couldn't be read"
  let today := xs.getD i 0
  let go (side : Side) : MetaM Way := orStopped (way t k i ⟨n, rows, today, side⟩ lim)
  return ⟨today, ← go .atLeast, ← go .atMost⟩

/-! ## The words -/

def reason : Why → String
  | .spent .heartbeats => "Lean's heartbeat limit was reached"
  | .spent .depth => "Lean's recursion depth limit was reached"
  | w => w.text

/-- One direction, or nothing where no number helps. -/
def Way.text (today : Nat) (more : Bool) : Way → Option String
  | .exactly n => some s!"exactly {by_ n} is enough ({n})"
  | .atLeast n w => some s!"at least {by_ n} is needed ({n}), and whether that is enough is undecided, since {reason w}"
  | .never => none
  | .undecided w => some s!"whether {if more then "more" else "less"} helps is undecided, since {reason w}"
where by_ (n : Nat) : String := if more then s!"{n - today} more" else s!"{today - n} less"

/-- **The line about the input.** Where only one direction helps, the other isn't mentioned. -/
def Changed.text (name : String) (c : Changed) : String :=
  let each := match c.more.text c.today true, c.less.text c.today false with
    | none, none => "no number helps while the other inputs stay as they are"
    | some x, none | none, some x => x
    | some x, some y => s!"{x}; {y}"
  let said := match c.more with
    | .undecided w => if c.less = c.more then s!"whether another number helps is undecided, since {reason w}" else each
    | _ => each
  s!"{name}: {said}"

/-- The plain reply with one line more, before the words that say how it was checked. -/
def withLine (plain line : String) : String :=
  if plain.endsWith checkedText then s!"{plain.dropEnd checkedText.length}{line}\n{checkedText}" else s!"{plain}\n{line}"

/-- Whether the query is a plain list of guards. The rows with an open input are read only from such a query, while the plain reply also reads names for sums (step M163A). -/
def isPlain (a : Asked) : MetaM Bool := return (← read? Bool (← mkAppM ``AnyWitness.sumBody #[(← Target.of a).body])) == some true

/-- **The reply with the line about input `i`.** It is looked for only where the search has shown that a request for any result has none. -/
def replyText (a : Asked) (name : String) (i : Nat) (r : Reply) (lim : M92Joint.Limits) : MetaM String := do
  let line : MetaM String := match r with
    | .direct (.no _ _ none _) => do
      if ← isPlain a then return (← change a i lim).text name
      return s!"{name}: how it has to change isn't read for a query that names sums, or whose result adds more than two numbers"
    | .direct (.yes ..) => return s!"{name}: no change is needed"
    | .direct (.no _ _ (some _) _) => return s!"{name}: how it has to change is only said for a request for any result (`Request.any`)"
    | .table .. => return s!"{name}: how it has to change is only said where the fast search answers"
  return withLine r.text (← line)

end Cleap.Bridge.NegFind.Change
