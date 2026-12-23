import Cleap.Bridge.V21Twin

/-!
# Cleap.Bridge.V24Supply: production's check of the supplies, on levels with parameters in front (step V24.1)

doc/TASK-V24.md T1 and T2. Test module. Each level is written by hand and handed to production's own check
(`PairGen.productionVerdict`), not to the rule for a recursion, so that no earlier refusal can answer for
it. The check reads the supply's place from the level's type (`PairGen.supplyPlace`).
-/

namespace Cleap.Bridge.V24Supply

open Lean Meta
open KicsLean (Supply NonDet Path)
open Cleap.Meta.PairGen (SupplyPlace supplyPlace productionVerdict sharedRecSupplyAt Verdict)

local notation "LL" => _root_.List.L

/-! ## The levels -/

/-- Two independent calls, each at its own site. -/
def good.G {α : Type} [NonDet α] (k : Supply → LL α → LL α) (lvl : Nat) (s : Supply) : LL α → LL α
  | .nil => .nil
  | .cons _ t => V21Twin.glue (good.G k lvl (Cleap.Supply.site 1 s) t) (good.G k lvl (Cleap.Supply.site 2 s) t)
  | .choice i ars alts => NonDet.choice i ars fun m => good.G k lvl s (alts m)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s)
  | .guard g c x => NonDet.guard g c (good.G k lvl s x)
  | .cut => NonDet.cut

/-- `good` with the calls at one site: each may choose for itself, and they'd be given one choice. -/
def same.G {α : Type} [NonDet α] (k : Supply → LL α → LL α) (lvl : Nat) (s : Supply) : LL α → LL α
  | .nil => .nil
  | .cons _ t => V21Twin.glue (same.G k lvl (Cleap.Supply.site 1 s) t) (same.G k lvl (Cleap.Supply.site 1 s) t)
  | .choice i ars alts => NonDet.choice i ars fun m => same.G k lvl s (alts m)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s)
  | .guard g c x => NonDet.guard g c (same.G k lvl s x)
  | .cut => NonDet.cut

/-- `good` with one more implicit parameter in front. -/
def goodShifted.G {γ : Type} {α : Type} [NonDet α] (k : Supply → γ → LL α → LL α) (lvl : Nat) (s : Supply)
    (g : γ) : LL α → LL α
  | .nil => .nil
  | .cons _ t => V21Twin.glue (goodShifted.G k lvl (Cleap.Supply.site 1 s) g t)
      (goodShifted.G k lvl (Cleap.Supply.site 2 s) g t)
  | .choice i ars alts => NonDet.choice i ars fun m => goodShifted.G k lvl s g (alts m)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s g)
  | .guard c d x => NonDet.guard c d (goodShifted.G k lvl s g x)
  | .cut => NonDet.cut

/-- `same` with one more implicit parameter in front. -/
def sameShifted.G {γ : Type} {α : Type} [NonDet α] (k : Supply → γ → LL α → LL α) (lvl : Nat) (s : Supply)
    (g : γ) : LL α → LL α
  | .nil => .nil
  | .cons _ t => V21Twin.glue (sameShifted.G k lvl (Cleap.Supply.site 1 s) g t)
      (sameShifted.G k lvl (Cleap.Supply.site 1 s) g t)
  | .choice i ars alts => NonDet.choice i ars fun m => sameShifted.G k lvl s g (alts m)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s g)
  | .guard c d x => NonDet.guard c d (sameShifted.G k lvl s g x)
  | .cut => NonDet.cut

/-- A call whose site is computed. -/
def computed.G {α : Type} [NonDet α] (k : Supply → LL α → LL α) (lvl : Nat) (s : Supply) : LL α → LL α
  | .nil => .nil
  | .cons _ t => computed.G k lvl (Cleap.Supply.site lvl s) t
  | .choice i ars alts => NonDet.choice i ars fun m => computed.G k lvl s (alts m)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s)
  | .guard g c x => NonDet.guard g c (computed.G k lvl s x)
  | .cut => NonDet.cut

/-- One call, bound once and read twice: one computation. -/
def readTwice.G {α : Type} [NonDet α] (k : Supply → LL α → LL α) (lvl : Nat) (s : Supply) : LL α → LL α
  | .nil => .nil
  | .cons _ t =>
    let r := readTwice.G k lvl (Cleap.Supply.site 1 s) t
    V21Twin.glue r r
  | .choice i ars alts => NonDet.choice i ars fun m => readTwice.G k lvl s (alts m)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s)
  | .guard g c x => NonDet.guard g c (readTwice.G k lvl s x)
  | .cut => NonDet.cut

/-! Levels whose supply can't be placed. Each has two calls at one site. -/

/-- Another name for a supply, which the reader doesn't know. -/
def Other := Supply

def written.G {α : Type} [NonDet α] (s : Path) : LL α → LL α
  | .cons _ t => V21Twin.glue (written.G (Cleap.Supply.site 1 s) t) (written.G (Cleap.Supply.site 1 s) t)
  | _ => NonDet.fail

def renamed.G {α : Type} [NonDet α] (s : Other) : LL α → LL α
  | .cons _ t => V21Twin.glue (renamed.G (Cleap.Supply.site 1 s) t) (renamed.G (Cleap.Supply.site 1 s) t)
  | _ => NonDet.fail

def pair.G {α : Type} [NonDet α] (s s' : Supply) : LL α → LL α
  | .cons _ t => V21Twin.glue (pair.G s (Cleap.Supply.site 1 s') t) (pair.G s (Cleap.Supply.site 1 s') t)
  | _ => NonDet.fail

/-- A level's type behind a name. -/
abbrev Hidden (α : Type) := Supply → LL α → LL α

def hidden.G {α : Type} [NonDet α] : Hidden α
  | s, .cons _ t => V21Twin.glue (hidden.G (Cleap.Supply.site 1 s) t) (hidden.G (Cleap.Supply.site 1 s) t)
  | _, _ => NonDet.fail

/-- A rigid level: no supply, and nothing that could be one. -/
def rigid.G {α : Type} [NonDet α] : LL α → LL α
  | .cons _ t => V21Twin.glue (rigid.G t) (rigid.G t)
  | _ => NonDet.fail

/-! ## Where the supply is -/

/--
info: [Cleap.Meta.PairGen.SupplyPlace.at 4,
 Cleap.Meta.PairGen.SupplyPlace.at 5,
 Cleap.Meta.PairGen.SupplyPlace.unknown "parameter 2 is a path that isn't written `Supply`",
 Cleap.Meta.PairGen.SupplyPlace.unknown "parameter 2 is a path that isn't written `Supply`",
 Cleap.Meta.PairGen.SupplyPlace.several [2, 3],
 Cleap.Meta.PairGen.SupplyPlace.unknown "its type has 4 parameters, and 2 are written",
 Cleap.Meta.PairGen.SupplyPlace.none,
 Cleap.Meta.PairGen.SupplyPlace.at 4]
-/
#guard_msgs in
#eval show MetaM _ from [``good.G, ``goodShifted.G, ``written.G, ``renamed.G, ``pair.G, ``hidden.G, ``rigid.G,
  ``List.filter.G].mapM supplyPlace

/-! ## T1: production's own check -/

def verdictText : Verdict → String
  | .accept => "accepted"
  | .refuse why => s!"refused: {why}"
  | .noRecord c => c.text

/-- The levels of T1 that production accepts, and those that it refuses. -/
def accepted : List Name := [``good.G, ``goodShifted.G, ``readTwice.G, ``rigid.G]
def refused : List Name :=
  [``same.G, ``sameShifted.G, ``computed.G, ``written.G, ``renamed.G, ``pair.G, ``hidden.G]

/--
info: Cleap.Bridge.V24Supply.good.G: accepted
---
info: Cleap.Bridge.V24Supply.goodShifted.G: accepted
---
info: Cleap.Bridge.V24Supply.readTwice.G: accepted
---
info: Cleap.Bridge.V24Supply.rigid.G: accepted
---
info: Cleap.Bridge.V24Supply.same.G: refused: two independent recursive calls at one supply `site 1 s`
---
info: Cleap.Bridge.V24Supply.sameShifted.G: refused: two independent recursive calls at one supply `site 1 s`
---
info: Cleap.Bridge.V24Supply.computed.G: refused: #logic_pairing: `Cleap.Bridge.V24Supply.computed.G` makes a recursive call at a supply whose digit or base is not a literal site of the level's supply in `Cleap.Bridge.V24Supply.computed.G.eq_def`: its identity cannot be determined before inlining, so the call is refused (step V13 G3)
---
info: Cleap.Bridge.V24Supply.written.G: refused: #logic_pairing: where `Cleap.Bridge.V24Supply.written.G` takes its supply isn't understood (parameter 2 is a path that isn't written `Supply`): two recursive calls at one supply couldn't be told (step V24.1)
---
info: Cleap.Bridge.V24Supply.renamed.G: refused: #logic_pairing: where `Cleap.Bridge.V24Supply.renamed.G` takes its supply isn't understood (parameter 2 is a path that isn't written `Supply`): two recursive calls at one supply couldn't be told (step V24.1)
---
info: Cleap.Bridge.V24Supply.pair.G: refused: #logic_pairing: `Cleap.Bridge.V24Supply.pair.G` takes supplies at positions [2,
 3]: the supply of a recursive call isn't determined, so two calls at one supply couldn't be told (step V24.1)
---
info: Cleap.Bridge.V24Supply.hidden.G: refused: #logic_pairing: where `Cleap.Bridge.V24Supply.hidden.G` takes its supply isn't understood (its type has 4 parameters, and 2 are written): two recursive calls at one supply couldn't be told (step V24.1)
-/
#guard_msgs in
#eval show MetaM _ from do
  for G in accepted ++ refused do logInfo m!"{G}: {verdictText (← productionVerdict .ordinary G)}"

/-! ## T2: a wrong place

The check with the place read otherwise. Both mutants accept calls that must be refused. -/

/-- The levels of T1 on which the check, with places read by `read`, doesn't answer as it must. -/
def wrong (read : Name → MetaM SupplyPlace) : MetaM (List Name) := do
  let ok (G : Name) : MetaM Bool := do
    try return (← sharedRecSupplyAt (pure none) (← read G) G).isNone catch _ => return false
  return (← accepted.filterM fun G => return !(← ok G)) ++ (← refused.filterM ok)

/-- A binder's type is reduced before it is compared with `Supply`. -/
def reducing (G : Name) : MetaM SupplyPlace := do
  forallTelescopeReducing (← getConstInfo G).type fun xs _ => do
    match ← xs.findIdxM? fun x => return (← whnf (← inferType x)).isConstOf ``Supply with
    | some i => return .at i
    | none => return .none

/--
info: [[],
  [`Cleap.Bridge.V24Supply.same.G, `Cleap.Bridge.V24Supply.sameShifted.G, `Cleap.Bridge.V24Supply.computed.G,
    `Cleap.Bridge.V24Supply.written.G, `Cleap.Bridge.V24Supply.renamed.G, `Cleap.Bridge.V24Supply.pair.G,
    `Cleap.Bridge.V24Supply.hidden.G],
  [`Cleap.Bridge.V24Supply.same.G, `Cleap.Bridge.V24Supply.sameShifted.G, `Cleap.Bridge.V24Supply.computed.G,
    `Cleap.Bridge.V24Supply.pair.G]]
-/
#guard_msgs in
#eval show MetaM _ from return [← wrong supplyPlace, ← wrong reducing, ← wrong fun _ => return .at 2]

end Cleap.Bridge.V24Supply
