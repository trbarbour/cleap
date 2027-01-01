
/-!
# Step M207: how deep the kernel's recursion goes, by what makes evidence long

`run.sh` puts this after step M176's `Runs.lean` without its last line, whose `declare` makes a query from rows. One thing grows at a time, and the rest stays small. `PROTOCOL.md` says what is measured. Nothing here is a time, so other work on the machine doesn't matter. `M207_WHAT` is one of the kinds of `asked`, with `M207_SIZES`, or `file`, with the requests in `M207_FILE`.
-/

namespace M207Runs

open M176Runs
open Cleap.Bridge.M203Fast (lengthF guardRowsF)

/-- Rows that the unknowns satisfy, each another one, and at the end `1 ≤ 0`. -/
def rowsTo (n rows : Nat) : List Row := ((List.range rows).map fun (i : Nat) => ((List.range n).map fun j => if j = i % n then -1 else 0, -(i : Int))) ++ [(List.replicate n 0, 1)]
def bad (n : Nat) : Row := (List.replicate n 0, 1)

/-- The requests. Each has the contradiction `1 ≤ 0` as its last guard, and evidence that ends in it.
* `lines`: that many lines, each of which adds up the last guard alone. `chain`: each adds up the line before it.
* `rows`: that many guards before the last.
* `sum`: one line that adds up so many rows with the multiplier 0, and then the last guard.
* `width`: a guard with so many unknowns and the one with opposite signs, added up. -/
def asked (what : String) (k : Nat) : Asked :=
  let one (s : Src) (n : Nat) : Line := ⟨.sum [(1, s)], bad n⟩
  let D (ls : List Line) : Derivation := ⟨ls, .line (ls.length - 1)⟩
  match what with
  | "lines" => ⟨s!"lines {k}", 2, rowsTo 2 1, D (List.replicate k (one (.row 1) 2))⟩
  | "chain" => ⟨s!"chain {k}", 2, rowsTo 2 1, D ((List.range k).map fun i => one (if i = 0 then .row 1 else .line (i - 1)) 2)⟩
  | "rows" => ⟨s!"rows {k}", 2, rowsTo 2 k, D [one (.row k) 2]⟩
  | "sum" => ⟨s!"sum {k}", 2, rowsTo 2 1, D [⟨.sum ((List.range k).map (fun _ => (0, .row 0)) ++ [(1, .row 1)]), bad 2⟩]⟩
  | _ => ⟨s!"width {k}", k, [(List.replicate k 1, 1), (List.replicate k (-1), 0)], D [⟨.sum [(1, .row 0), (1, .row 1)], bad k⟩]⟩

/-- Step M203's check with trees of depth `d`, whatever the request needs. -/
noncomputable def withTrees (d : Nat) {Γ : Ctx} {a : Ty} (ρ : Cleap.Source.Env Γ) (e : Cleap.Source.Tm Γ a) (D : Derivation) : Bool :=
  M203Fast.checkF d (guardRowsF ρ e).1 (guardRowsF ρ e).2 D false

/-- Whether the kernel accepts `b = true` at this depth, and its heartbeats in thousands. -/
def accepts (b : Expr) (depth : Nat) : MetaM (Bool × Nat) := do
  let decl := .thmDecl { name := `M207Runs.at_, levelParams := [], type := ← mkEq b (mkConst ``Bool.true), value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true) }
  let before ← IO.getNumHeartbeats
  let ok := (← M132Fresh.checkHere (← getEnv) 0 depth.toUSize decl none) matches .ok _
  return (ok, ((← IO.getNumHeartbeats) - before) / 1000)

/-- The least depth, by halving. 0: more than `most`. -/
def least (b : Expr) (most : Nat := 1024) : MetaM Nat := do
  let mut lo := 0
  let mut hi := most
  unless (← accepts b hi).1 do return 0
  while hi - lo > 1 do
    let m := (hi + lo) / 2
    if (← accepts b m).1 then hi := m else lo := m
  return hi

/-- The checks to measure. `few` leaves out all trees but the deepest. -/
def checksOf (D : Derivation) (few : Bool) : MetaM (Nat × List (String × Expr)) := do
  let ev ← mkAppM ``M19Cert.Evidence.guards #[mkConst `asked.D]
  let bot ← mkAppOptM ``Cleap.Source.Val.bot #[some (mkConst ``Ty.nat)]
  let of (f : Name) : MetaM Expr := mkAppM f #[mkConst ``input, mkConst `asked.body, bot, ev]
  let tree (d : Nat) : MetaM Expr := mkAppM ``withTrees #[mkRawNatLit d, mkConst ``input, mkConst `asked.body, mkConst `asked.D]
  let rows := (← rowsNow `asked.body).2.length
  let need := Nat.log2 (max 1 (max rows D.lines.length - 1)) + 1
  return (need, [("before", ← of ``M166Rows.okRows), ("one", ← of ``M203Fast.okFast)] ++ (← (if few then [need + 8] else [need, need + 1, need + 4, need + 8]).mapM fun d => return (s!"trees of {d}", ← tree d)))

def prepared (x : Asked) (act : MetaM Unit) : CommandElabM Unit := do
  let s ← get
  withScope (fun s => { s with opts := unlimited s.opts }) do
    declare x
    elabCommand (← parse s!"noncomputable def asked.D : Cleap.Bridge.M23Round.Derivation := {derivation toString x.D}")
    liftTermElabM act
  set s

elab "#m207_measured" : command => do
  let what := (← IO.getEnv "M207_WHAT").getD ""
  if what == "" then return
  let h ← IO.FS.Handle.mk (← env "M207_OUT") .write
  let xs ← if what == "file" then (← IO.FS.lines (← env "M207_FILE")).toList.mapM fun s => ofExcept (Asked.read s)
    else pure (((← env "M207_SIZES").splitOn ",").map fun size => asked what size.toNat!)
  for x in xs do
    prepared x do
      let (need, all) ← checksOf x.D (what == "file")
      for (way, b) in all do
        let depth ← least b
        let (_, beats) ← accepts b 1024
        h.putStrLn s!"{x.name}\t{need}\t{way}\t{if depth = 0 then "0" else toString depth}\t{beats}"
        h.flush

end M207Runs

open M207Runs
#m207_measured
