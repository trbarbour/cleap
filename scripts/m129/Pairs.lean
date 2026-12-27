import Cleap.Bridge.M129Pairs

/-!
# The proof for pairs of written numbers: its size and its cost (step M129, private to this directory)

`m129_request ROUND "KEY" ANSWER` makes the command's message as it is and with each form of the proof, in an order that turns with the round. A line has the round, the key, the way, microseconds and heartbeats, whether the test was replaced, and the start of the message.
`m129_proof "KEY" ANSWER`: the equation between the answer and the settled one, by each form and, where it applies, by step M103: the size of its proof, and the kernel's heartbeats for checking it.
`m129_shape ROUND "SHAPE" N` does the same for inputs of a shape, without a query, since no generated query takes a pair of pairs: `numbers` (`N` inputs, step M103's case), `comb` (`N` pairs, each in the left part of the one around it), `twice` (`N` pairs, each
with the same part twice), `named` (the same, through a client's definition), `huge` (`comb` with 10^30 at each leaf). Lines: finding the proof, its size, and checking it; and the test, run by the kernel.

The size of a term is its number of nodes, as a tree and with equal parts counted once.
-/

open Lean Meta Elab Command
open Cleap.Source (Ty Val Env Total)
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M129Pairs

namespace M129

@[noinline] def costed {α : Type} (act : Unit → MetaM α) : MetaM (α × Nat × Nat) := do
  let b ← (IO.getNumHeartbeats : BaseIO Nat)
  let t ← (IO.monoNanosNow : BaseIO Nat)
  let x ← act ()
  let t' ← (IO.monoNanosNow : BaseIO Nat)
  return (x, (t' - t) / 1000, (← (IO.getNumHeartbeats : BaseIO Nat)) - b)

def turned {α : Type} (k : Nat) (xs : List α) : List α := let k := k % xs.length; xs.drop k ++ xs.take k

/-- The nodes of a term, as a tree and with equal parts counted once. -/
def sizes (e : Expr) : Nat × Nat := Id.run do
  let rec go : Nat → Expr → StateM (Std.HashMap Expr Nat) Nat
    | 0, _ => return 0
    | fuel + 1, e => do
      if let some n := (← get)[e]? then return n
      let parts : List Expr := match e with
        | .app f a => [f, a]
        | .lam _ t b _ | .forallE _ t b _ => [t, b]
        | .letE _ t v b _ => [t, v, b]
        | .mdata _ b | .proj _ _ b => [b]
        | _ => []
      let n := 1 + (← parts.mapM (go fuel)).sum
      modify (·.insert e n)
      return n
  let (n, seen) := (go 100000 e).run {}
  return (n, seen.size)

def forms : List (String × (NegShow.Asked → MetaM (Option (Expr × Expr)))) :=
  [("today", fun a => a.settle?), ("steps", settle? .steps), ("tree", settle? .tree)]

elab "m129_request " i:num key:str e:term : command => Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  let mut texts : Array String := #[]
  for (name, find) in turned i.getNat forms do
    let (text, line) ← liftTermElabM do
      let b0 ← (IO.getNumHeartbeats : BaseIO Nat)
      let t0 ← (IO.monoNanosNow : BaseIO Nat)
      let asked ← NegShow.ask e
      let settled ← tryCatchRuntimeEx (find asked) fun _ => return none
      let text ← tryCatchRuntimeEx (asked.text settled) fun x => return s!"FAILED {← x.toMessageData.toString}"
      let t := ((← (IO.monoNanosNow : BaseIO Nat)) - t0) / 1000
      let b := (← (IO.getNumHeartbeats : BaseIO Nat)) - b0
      return (text, s!"REQUEST\t{i.getNat}\t{key.getString}\t{name}\t{t}\t{b}\t{settled.isSome}\t{(text.takeWhile (· != '\n')).toString}")
    IO.println line
    unless text.startsWith "FAILED" do texts := texts.push text
  unless texts.all (· == texts[0]!) do throwError "{key.getString}: different messages"

elab "m129_proof " key:str e:term : command => Command.withScope (fun s => { s with opts := NegShow.options s.opts }) <| liftTermElabM do
  let asked ← NegShow.ask e
  for (name, find) in forms do
    let (found, t, b) ← costed fun _ => find asked
    let some (reply, same) := found | IO.println s!"PROOF\t{key.getString}\t{name}\tnone\t{t}\t{b}"; continue
    let (n, m) := sizes same
    let statement ← mkEq asked.answer reply
    let (ok, t', b') ← costed fun _ => return (← NegShow.confirms { statement, proof := same }) matches .ok _
    unless ok do throwError "{key.getString}: refused"
    IO.println s!"PROOF\t{key.getString}\t{name}\tfound\t{t}\t{b}\t{n}\t{m}\t{t'}\t{b'}"

/-! ## Shapes -/

def nat : Expr := mkConst ``Ty.nat
def number (n : Nat) : Expr := mkApp (mkConst ``Val.ofNat) (mkNatLit n)

def pairOf (l r : Expr × Expr) : Expr × Expr :=
  (mkApp4 (mkConst ``Val.pair) l.2 r.2 l.1 r.1, mkApp2 (mkConst ``Ty.pair) l.2 r.2)

/-- A term and its type. -/
def comb (leaf : Nat → Nat) : Nat → Expr × Expr
  | 0 => (number (leaf 0), nat)
  | n + 1 => pairOf (comb leaf n) (number (leaf (n + 1)), nat)

def twice : Nat → Expr × Expr
  | 0 => (number 3, nat)
  | n + 1 => let p := twice n; pairOf p p

def TwiceTy : Nat → Ty
  | 0 => .nat
  | n + 1 => .pair (TwiceTy n) (TwiceTy n)

/-- As a client may write it. -/
def named : (n : Nat) → Val (TwiceTy n)
  | 0 => .ofNat 3
  | n + 1 => .pair (named n) (named n)

def env (vs : List Expr) : MetaM Expr := vs.foldrM (init := mkConst ``Env.nil) fun v ρ => mkAppM ``Env.cons #[v, ρ]

def shape (name : String) (n : Nat) : MetaM Expr := match name with
  | "numbers" => env ((List.range n).map fun i => number (3 + i))
  | "comb" => env [(comb (3 + ·) n).1]
  | "twice" => env [(twice n).1]
  | "named" => env [mkApp (mkConst ``named) (mkRawNatLit n)]
  | "huge" => env [(comb (10 ^ 30 + ·) n).1]
  | _ => throwError "no such shape"

elab "m129_shape " i:num name:str n:num : command => Command.withScope (fun s => { s with opts := NegShow.options s.opts }) <| liftTermElabM do
  let ρ ← shape name.getString n.getNat
  let line (way what : String) : MetaM Unit := IO.println s!"SHAPE\t{i.getNat}\t{name.getString}\t{n.getNat}\t{way}\t{what}"
  let statement ← mkAppM ``EnvTotal #[ρ]
  let ways : List (String × MetaM (Option Expr)) :=
    [("M103", NegShow.writtenTotal? NegTableGen.readDepth ρ), ("steps", written? .steps ρ), ("tree", written? .tree ρ)]
  for (way, find) in turned i.getNat ways do
    let (found, t, b) ← costed fun _ => find
    let some proof := found | line way "none"; continue
    let (k, m) := sizes proof
    let (ok, t', b') ← costed fun _ => return (← NegShow.confirms { statement, proof }) matches .ok _
    line way s!"{if ok then "checked" else "refused"}\t{t}\t{b}\t{k}\t{m}\t{t'}\t{b'}"
  -- The kernel would count 10^30, until its memory ends.
  if name.getString == "huge" then return
  let yes := mkConst ``true
  let test ← mkEq (← mkAppM ``envIsTotal #[ρ]) yes
  let (ok, t', b') ← costed fun _ => return (← NegShow.confirms { statement := test, proof := ← mkEqRefl yes }) matches .ok _
  line "test" s!"{if ok then "checked" else "refused"}\t0\t0\t0\t0\t{t'}\t{b'}"

end M129
