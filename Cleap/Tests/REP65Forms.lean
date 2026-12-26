import Cleap.Bridge.REP65Rename

/-!
# Cleap.Tests.REP65Forms: forms without names, compared and renamed (step REP65)

doc/TASK-LEAN-AFTER-811.md, "REP65"; `Cleap/Bridge/REP65Classes.lean`, `Cleap/Bridge/REP65Rename.lean`. There are four unknowns: a
bit `b`, `t : none | two _ _`, a bit `c` and `u : none | two _ _`. The places in order are `b`, `t.1`, `t.2`, `c`, `u.1`, `u.2`.
-/

namespace Cleap.Tests.REP65Forms

open Cleap.REP37 (Two Kind Inputs Var)
open Cleap.REP48 Cleap.REP57 Cleap.REP65
set_option maxRecDepth 4000

abbrev Four : List Kind := [.bit, .two, .bit, .two]

def b : Pos Four := .bit .here
def t : Var Four .two := .there .here
def c : Pos Four := .bit (.there (.there .here))
def u : Var Four .two := .there (.there (.there .here))

/-- What a client sees: for each unknown of the larger type its shape, and for each place the forced bit and the other places of
its class. -/
def view {Δ : List Kind} (F : Form Δ) : List Shape × List (Pos Δ × Option Bool × List (Pos Δ)) :=
  ((wholes Δ).map F.shape, (places Δ).map fun p => (p, F.forced p, (places Δ).filter (F.joined p)))

/-- The solutions, read off the list of all inputs: the comparison that uses no form. -/
def table {Δ : List Kind} (cs : List (Con Δ)) : List Bool := (Inputs.all Δ).map fun ρ => cs.all (sat ρ)

/-- **A client that compares two forms** decides what the tables say. -/
theorem client {Δ : List Kind} (cs cs' : List (Con Δ)) : decide (form cs = form cs') = decide (table cs = table cs') :=
  decide_eq_decide.mpr ((form_iff cs cs').trans
    (List.map_inj_left.trans ⟨fun h ρ => h ρ (Inputs.mem_all ρ), fun h ρ _ => h ρ⟩).symm)

/-! ## Forms -/

def late : List (Con Four) := [.eq (.snd u) c, .eq c (.snd t)]
def late' : List (Con Four) := [.eq (.snd t) (.snd u), .eq c (.snd u), .eq (.snd t) c]

/-- **The class `t.2`, `c`, `u.2`** is the same at each of its places, and the order of the constraints doesn't show. -/
theorem late_view : (form late).map view = some ([.two, .two],
    [(b, none, [b]), (.fst t, none, [.fst t]), (.snd t, none, [.snd t, c, .snd u]), (c, none, [.snd t, c, .snd u]),
      (.fst u, none, [.fst u]), (.snd u, none, [.snd t, c, .snd u])]) := by decide
theorem late_same : normalise late ≠ normalise late' ∧ form late = form late' := by decide +kernel

/-- **A forced literal.** The class is gone, and each of its places says which bit it has. **Inactive fields** say nothing. -/
theorem forced_view : (form [.eq b (.fst t), .lit (.fst t) true, .isNone u]).map view = some ([.two, .none],
    [(b, some true, []), (.fst t, some true, []), (.snd t, none, [.snd t]), (c, none, [c]),
      (.fst u, none, []), (.snd u, none, [])]) := by decide

/-- An open unknown and one that is `none` have no places. Their shapes differ. -/
theorem open_none : form ([] : List (Con [.two])) ≠ form [.isNone .here]
    ∧ (form ([] : List (Con [.two]))).map (fun F => (view F).2) = (form [.isNone .here]).map fun F => (view F).2 := by decide

/-- **Contradictions** have no form. -/
theorem contradictions : (form [.lit b true, .eq b c, .lit c false]).isNone ∧ (form [.isNone t, .eq (.fst t) (.fst t)]).isNone
    ∧ (form [.isNone u, .isTwo u]).isNone := by decide

/-- Other solutions, other forms, also if there are as many. -/
theorem apart : form [.lit b true] ≠ form [.eq b c] ∧ form [.lit b true] ≠ form [.lit b false] ∧
    form late ≠ form (late.take 1) := by
  decide +kernel

/-- **To the ordered pattern and back**, by evaluation. -/
theorem round : (form late).map toPat = normal late ∧ ((form late).map toPat).map ofPat = form late := by decide +kernel

/-! ## Renamings -/

/-- **The two bits of the one unknown change places.** The form stays as it is, before and after. REP57's pattern has to change
its
name. -/
theorem swap : form (twins.map exchange.con) = form twins ∧ (form twins).map (rename exchange) = form twins
    ∧ (normal twins).map exchange.pat ≠ normal twins := by decide

/-- `b` and `c` change places, and so do `t` and `u`. The two bits of `t` are exchanged too. -/
def mix : Ren Four Four where
  to := fun
    | .here => .there (.there .here)
    | .there .here => .there (.there (.there .here))
    | .there (.there .here) => .here
    | .there (.there (.there .here)) => .there .here
  back := fun
    | .here => .there (.there .here)
    | .there .here => .there (.there (.there .here))
    | .there (.there .here) => .here
    | .there (.there (.there .here)) => .there .here
  back_to := fun x => by
    match x with
    | .here | .there .here | .there (.there .here) | .there (.there (.there .here)) => rfl
  to_back := fun x => by
    match x with
    | .here | .there .here | .there (.there .here) | .there (.there (.there .here)) => rfl
  flip := fun x => varIdx x == 1

/-- **The renamed form is the form of the renamed constraints**: by the theorem, and by evaluation. -/
theorem mix_form : form (late.map mix.con) = (form late).map (rename mix) := form_ren mix late
theorem mix_form' : form (late.map mix.con) = (form late).map (rename mix) := by decide +kernel
theorem mix_back : ((form late).map (rename mix)).map (rename (inv mix)) = form late := by decide +kernel
/-- `mix` is not its own inverse, since only `t` has its bits exchanged: twice `mix` exchanges the bits of both. -/
theorem mix_twice : (places Four).map (comp mix mix).pos = [b, .snd t, .fst t, c, .snd u, .fst u]
    ∧ (form late).map (rename (comp mix mix)) = ((form late).map (rename mix)).map (rename mix)
    ∧ (form late).map (rename (comp mix mix)) ≠ form late := by decide +kernel

/-- **Where the order comes back.** The ordered pattern needs its names chosen again. -/
theorem mix_pattern : ((form late).map (rename mix)).map toPat ≠ ((form late).map toPat).map mix.pat
    ∧ ((form late).map (rename mix)).map toPat = (((form late).map toPat).map mix.pat).map tidy := by decide +kernel

/-- **Broken encoding: a class as an ordered list of its places.** It has no chosen place, but the renamed list is in another
order, so it needs sorting again. -/
def listed {Δ : List Kind} (F : Form Δ) (p : Pos Δ) : List (Pos Δ) := (places Δ).filter (F.joined p)
theorem listed_fails : (form (late.map mix.con)).map (listed · (mix.pos c)) = some [b, .snd t, .fst u]
    ∧ (form late).map (fun F => (listed F c).map mix.pos) = some [.fst u, b, .snd t] := by decide +kernel

/-- **Broken renaming: a place asks its image instead of its origin.** With three bits in a cycle the class `x, y` should become
`y, z`, and this gives `x, z`. -/
def turn3 : Ren [.bit, .bit, .bit] [.bit, .bit, .bit] where
  to := fun
    | .here => .there .here
    | .there .here => .there (.there .here)
    | .there (.there .here) => .here
  back := fun
    | .here => .there (.there .here)
    | .there .here => .here
    | .there (.there .here) => .there .here
  back_to := fun x => by match x with | .here | .there .here | .there (.there .here) => rfl
  to_back := fun x => by match x with | .here | .there .here | .there (.there .here) => rfl
  flip := fun _ => false

def pair : List (Con [.bit, .bit, .bit]) := [.eq (.bit .here) (.bit (.there .here))]
theorem wrong_way : (form (pair.map turn3.con)).map (listed · (turn3.pos (.bit .here))) = some [.bit (.there .here),
    .bit (.there (.there .here))]
    ∧ (form pair).map (fun F => (places _).filter fun q => F.joined (.bit .here) (turn3.pos q))
      = some [.bit .here, .bit (.there (.there .here))] := by decide

/-! ## A finite check that doesn't use the theorems -/

/-- Every constraint on one unknown of the larger type. -/
def tests : List (Con [.two]) :=
  let ps := places [.two]
  [.isNone .here, .isTwo .here] ++ (ps.flatMap fun p => ps.map (.eq p)) ++ ps.flatMap fun p => [.lit p false, .lit p true]

/-- The lists of at most two of them. -/
def lists : List (List (Con [.two])) := [] :: tests.map (fun c => [c]) ++ tests.flatMap fun c => tests.map fun c' => [c, c']

/-- **111 lists have 13 tables and 13 forms.** The exchange of the two bits commutes with `form` for all 111, and with REP57's
`normal` for 93. -/
theorem all_small : lists.length = 111 ∧ (lists.map table).eraseDups.length = 13 ∧ (lists.map form).eraseDups.length = 13
    ∧ (lists.countP fun cs => decide (form (cs.map exchange.con) = (form cs).map (rename exchange))) = 111
    ∧ (lists.countP fun cs => decide (normal (cs.map exchange.con) = (normal cs).map exchange.pat)) = 93 := by decide +kernel

/-! ## The premise -/

/-- **Broken control: a form that isn't valid.** `y` says that it is equal to `x`, and `x` says nothing about `y`. -/
def oneway : Form [.bit, .bit] := ⟨fun {κ} => match κ with
  | .bit => fun x => .bit (.cls fun q => decide (q.idx ≤ 2 * varIdx x))
  | .two => fun _ => .open⟩
def both : Form [.bit, .bit] := ⟨fun {κ} => match κ with
  | .bit => fun _ => .bit (.cls fun _ => true)
  | .two => fun _ => .open⟩

theorem both_form : form [.eq (.bit .here) (.bit (.there .here))] = some both := by decide
theorem oneway_differs : oneway ≠ both := by decide
theorem oneway_same (ρ : Inputs [.bit, .bit]) : Holds oneway ρ ↔ Holds both ρ := by
  constructor
  · intro h κ x
    have h₁ : some (ρ.get .here) = some (ρ.get (.there .here)) := h (.there .here) (.bit .here) rfl
    match x with
    | .here => exact fun q _ => match q with
      | .bit .here => rfl
      | .bit (.there .here) => h₁.symm
    | .there .here => exact fun q _ => match q with
      | .bit .here => h₁
      | .bit (.there .here) => rfl
  · intro h κ x
    match x with
    | .here => exact fun q _ => h .here q rfl
    | .there .here => exact fun q _ => h (.there .here) q rfl
theorem oneway_invalid : ¬ Valid oneway := fun h =>
  oneway_differs (valid_unique h (form_some both_form).1 oneway_same)

/-! ## Axioms -/

/-- info: 'Cleap.REP65.eq_of_agree' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms eq_of_agree
/-- info: 'Cleap.REP65.same_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms same_iff
/-- info: 'Cleap.REP65.ofPat_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ofPat_valid
/-- info: 'Cleap.REP65.ofPat_tidy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ofPat_tidy
/-- info: 'Cleap.REP65.holds_ofPat' does not depend on any axioms -/
#guard_msgs in #print axioms holds_ofPat
/-- info: 'Cleap.REP65.toPat_solved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms toPat_solved
/-- info: 'Cleap.REP65.toPat_least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms toPat_least
/-- info: 'Cleap.REP65.ofPat_toPat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ofPat_toPat
/-- info: 'Cleap.REP65.toPat_ofPat_tidy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms toPat_ofPat_tidy
/-- info: 'Cleap.REP65.toPat_ofPat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms toPat_ofPat
/-- info: 'Cleap.REP65.valid_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms valid_unique
/-- info: 'Cleap.REP65.form_normal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms form_normal
/-- info: 'Cleap.REP65.normal_form' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms normal_form
/-- info: 'Cleap.REP65.form_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms form_some
/-- info: 'Cleap.REP65.form_none_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms form_none_iff
/-- info: 'Cleap.REP65.form_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms form_iff
/-- info: 'Cleap.REP65.rename_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rename_valid
/-- info: 'Cleap.REP65.rename_ident' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rename_ident
/-- info: 'Cleap.REP65.rename_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rename_comp
/-- info: 'Cleap.REP65.rename_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rename_inv
/-- info: 'Cleap.REP65.inv_rename' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms inv_rename
/-- info: 'Cleap.REP65.ofPat_pat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ofPat_pat
/-- info: 'Cleap.REP65.form_ren' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms form_ren
/-- info: 'Cleap.REP65.holds_rename' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms holds_rename
/-- info: 'Cleap.REP65.toPat_rename' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms toPat_rename
/-- info: 'Cleap.REP65.toPat_commutes_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms toPat_commutes_iff
/-- info: 'Cleap.Tests.REP65Forms.client' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms client
/-- info: 'Cleap.Tests.REP65Forms.late_view' does not depend on any axioms -/
#guard_msgs in #print axioms late_view
/-- info: 'Cleap.Tests.REP65Forms.late_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms late_same
/-- info: 'Cleap.Tests.REP65Forms.forced_view' does not depend on any axioms -/
#guard_msgs in #print axioms forced_view
/-- info: 'Cleap.Tests.REP65Forms.open_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms open_none
/-- info: 'Cleap.Tests.REP65Forms.contradictions' does not depend on any axioms -/
#guard_msgs in #print axioms contradictions
/-- info: 'Cleap.Tests.REP65Forms.apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms apart
/-- info: 'Cleap.Tests.REP65Forms.round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms round
/-- info: 'Cleap.Tests.REP65Forms.swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms swap
/-- info: 'Cleap.Tests.REP65Forms.mix_form' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mix_form
/-- info: 'Cleap.Tests.REP65Forms.mix_form'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mix_form'
/-- info: 'Cleap.Tests.REP65Forms.mix_back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mix_back
/-- info: 'Cleap.Tests.REP65Forms.mix_twice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mix_twice
/-- info: 'Cleap.Tests.REP65Forms.mix_pattern' does not depend on any axioms -/
#guard_msgs in #print axioms mix_pattern
/-- info: 'Cleap.Tests.REP65Forms.listed_fails' does not depend on any axioms -/
#guard_msgs in #print axioms listed_fails
/-- info: 'Cleap.Tests.REP65Forms.wrong_way' does not depend on any axioms -/
#guard_msgs in #print axioms wrong_way
/-- info: 'Cleap.Tests.REP65Forms.all_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms all_small
/-- info: 'Cleap.Tests.REP65Forms.both_form' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms both_form
/-- info: 'Cleap.Tests.REP65Forms.oneway_differs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms oneway_differs
/-- info: 'Cleap.Tests.REP65Forms.oneway_same' does not depend on any axioms -/
#guard_msgs in #print axioms oneway_same
/-- info: 'Cleap.Tests.REP65Forms.oneway_invalid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms oneway_invalid

end Cleap.Tests.REP65Forms
