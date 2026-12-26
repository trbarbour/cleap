import Cleap.Bridge.M7Any

/-!
# Cleap.Bridge.M7Member: a member on one alternative, and any result (step M7.3)

doc/TASK-M7.md X9, X11, H4. A term with choices is answered line by line (`Alts.lines`): a value is a
result when some line has a member, found and checked as for a term without choices, and it is excluded by
one certificate for each line (`ValRule.linesOk`).

* `lineMember?`: the member of one alternative: its unknowns (those bound before the choice) and its path.
* `linesMember?`: the first alternative that has one. `source`: what the generated `q.reply` passes.
* `lines_decided` (H4): where every line has a member or a certificate, so has the value.
* `anySource`: any result, from the first line whose guards have least numbers.
* `undecided?`: the first line with neither, and why.
-/

namespace Cleap.Bridge.LineMember

open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives)
open Cleap.Bridge.Alts
open Cleap.Bridge.NegTable (EnvTotal Inp Reaches Member MemberSource WitnessSource)
open Cleap.Bridge.ValueAnswer (candidate? reachOk reachOk_sound reachBin reachBin_eq reachBin_sound member? unread? Unread)
open Cleap.Bridge.ValRule (lineCert? lineCert?_sound linesCert? linesCert?_ok linesCert?_complete linesOk linesOk_excl LineCert)
open Cleap.Bridge.AnyWitness (guardWitness?)

/-! ## From a line back to the term -/

/-- The number of leading private numbers. -/
def frees : {Γ : Ctx} → {a : Ty} → Tm Γ a → Nat
  | _, _, .let_ (a := .nat) .free t => frees t + 1
  | _, _, _ => 0

/-- Inner unknowns forgotten. -/
theorem reaches_take {us : List Nat} {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} :
    ∀ (k : Nat), Reaches us ρ e v → Reaches (us.take k) ρ e v := by
  fun_induction Reaches us ρ e v with
  | case1 => intro k h; rw [List.take_nil]; exact h
  | case2 u us _ _ _ ih =>
    intro k h
    cases k with
    | zero => exact Reaches.derives (us := u :: us) h
    | succ k => exact ih k h
  | case3 => exact fun _ h => h.elim

/-- **The unknowns of a line are those of its alternative.** -/
theorem reaches_line {Γ Δ : Ctx} {a : Ty} {e : Tm Γ a} {v : Val a} :
    ∀ {us : List Nat} {s : Sb Γ Δ} {e' : Tm Δ a} {ρ : Env Γ} {σ : Env Δ}, elim s e = some e' → Agree s ρ σ →
      us.length ≤ frees e → Reaches us σ e' v → Reaches us ρ e v := by
  revert Δ
  fun_induction frees e with
  | case1 _ _ t ih =>
    intro Δ us s e' ρ σ he hs hl h
    cases us with
    | nil => exact (elim_iff he hs v).mpr h
    | cons u us =>
      obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp he
      exact ih ht (hs.lift (.ofNat u)) (Nat.le_of_succ_le_succ hl) h
  | case2 =>
    intro Δ us s e' ρ σ he hs hl h
    cases us with
    | nil => exact (elim_iff he hs v).mpr h
    | cons u us => exact absurd hl (Nat.not_succ_le_zero _)

/-- **The unknowns of an alternative that are bound before any choice are the term's.** -/
theorem reaches_alt {Γ : Ctx} {a : Ty} {e : Tm Γ a} {v : Val a} :
    ∀ {p : List Bool × Tm Γ a}, p ∈ alts e → frees e ≤ frees p.2 ∧
      ∀ {us : List Nat} {ρ : Env Γ}, us.length ≤ frees e → Reaches us ρ p.2 v → Reaches us ρ e v := by
  fun_induction frees e with
  | case1 _ _ t ih =>
    intro p hp
    obtain ⟨p₁, hp₁, hq⟩ := List.mem_flatMap.mp hp
    obtain ⟨q, hq₂, rfl⟩ := List.mem_map.mp hq
    cases hp₁ with
    | tail _ h => cases h
    | head =>
      refine ⟨Nat.succ_le_succ (ih (v := .bot) hq₂).1, ?_⟩
      intro us ρ hl h
      cases us with
      | nil => exact (alts_iff _).mpr ⟨_, hp, h⟩
      | cons u us => exact (ih hq₂).2 (Nat.le_of_succ_le_succ hl) h
  | case2 =>
    intro p hp
    refine ⟨Nat.zero_le _, ?_⟩
    intro us ρ hl h
    cases us with
    | nil => exact (alts_iff _).mpr ⟨_, hp, h⟩
    | cons u us => exact absurd hl (Nat.not_succ_le_zero _)

/-- **Numbers that reach the value on a line reach it on the alternative and in the term**, as far as they are
bound before the choice. -/
theorem reaches_of_line {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {p : List Bool × Tm Γ a}
    {us : List Nat} (hp : p ∈ alts e) (h : Reaches us ρ (line p.2) v) :
    Reaches (us.take (frees e)) ρ p.2 v ∧ Reaches (us.take (frees e)) ρ e v := by
  have hl : (us.take (frees e)).length ≤ frees e := by rw [List.length_take]; exact Nat.min_le_left _ _
  have h1 : Reaches (us.take (frees e)) ρ p.2 v := by
    have h := reaches_take (frees e) h
    unfold line at h
    cases he : elim Sb.id p.2 with
    | none => rw [he] at h; exact h
    | some e' =>
      rw [he] at h
      exact reaches_line he (fun _ _ => rfl) (Nat.le_trans hl (reaches_alt (v := v) hp).1) h
  exact ⟨h1, (reaches_alt hp).2 hl h1⟩

/-! ## Members (X11) -/

/-- **The member of one alternative**: proposed and checked on its line. -/
def lineMember? {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (p : List Bool × Tm Γ a)
    (hp : p ∈ alts e) : Option (Member ρ e v) :=
  match candidate? ρ (line p.2) v with
  | none => none
  | some us => if h : reachBin us ρ (line p.2) v = true then
      some { unknowns := us.take (frees e), reach := (reaches_of_line hp (reachBin_sound h)).2, path := p.1,
             along := .inr ⟨p, hp, rfl, (reaches_of_line hp (reachBin_sound h)).1⟩ }
    else none

/-- The first member on the alternatives of a list. -/
def firstMember? {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) :
    (ps : List (List Bool × Tm Γ a)) → (∀ p ∈ ps, p ∈ alts e) → Option (Member ρ e v)
  | [], _ => none
  | p :: ps, h =>
    match lineMember? ρ e v p (h p (.head _)) with
    | some m => some m
    | none => firstMember? ρ e v ps fun q hq => h q (.tail _ hq)

/-- **A member of a value's preimages on some alternative.** -/
def linesMember? {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Option (Member ρ e v) :=
  firstMember? ρ e v (alts e) fun _ h => h

/-- **The finder as a source of members**: for a term without choices step M6's; else by alternatives. -/
def source {Γ : Ctx} {a : Ty} (body : Tm Γ a) : MemberSource body := fun input v =>
  match member? (Inp.env input) body v with
  | some m => some m
  | none => if 1 < (alts body).length then linesMember? (Inp.env input) body v else none

/-! ## Decided (H4) -/

/-- A line with a member: the proposal checks. -/
def Has {Γ : Ctx} {a : Ty} (ρ : Env Γ) (l : Tm Γ a) (v : Val a) : Prop :=
  ∃ us, candidate? ρ l v = some us ∧ reachOk us ρ l v = true

theorem firstMember?_some {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {p : List Bool × Tm Γ a}
    (hp : Has ρ (line p.2) v) : ∀ {ps : List (List Bool × Tm Γ a)} (h : ∀ q ∈ ps, q ∈ alts e), p ∈ ps →
      ∃ m, firstMember? ρ e v ps h = some m
  | q :: ps, h, hm => by
    unfold firstMember?
    split
    · exact ⟨_, rfl⟩
    · rename_i hn
      cases hm with
      | head =>
        obtain ⟨us, h1, h2⟩ := hp
        unfold lineMember? at hn
        simp only [h1, reachBin_eq.trans h2, dite_true] at hn
        cases hn
      | tail _ hm => exact firstMember?_some hp _ hm

/-- **H4, each value decided**: where every alternative's line has a member or a certificate, the value has a
member, or one certificate for each line that excludes it. -/
theorem lines_decided {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a}
    (h : ∀ p ∈ alts e, Has ρ (line p.2) v ∨ ∃ c, lineCert? ρ (line p.2) v = some c) :
    (∃ m, linesMember? ρ e v = some m) ∨ ∃ cs, linesCert? ρ v (lines e) = some cs ∧ linesOk ρ v (lines e) cs = true := by
  have key : ∀ ps : List (List Bool × Tm Γ a), (∀ p ∈ ps, p ∈ alts e) →
      (∃ p ∈ ps, Has ρ (line p.2) v) ∨ ∀ p ∈ ps, ∃ c, lineCert? ρ (line p.2) v = some c := by
    intro ps
    induction ps with
    | nil => exact fun _ => .inr fun _ hp => nomatch hp
    | cons p ps ih =>
      intro hs
      rcases h p (hs p (.head _)) with h1 | h1
      · exact .inl ⟨p, .head _, h1⟩
      · rcases ih fun q hq => hs q (.tail _ hq) with ⟨q, hq, h2⟩ | h2
        · exact .inl ⟨q, .tail _ hq, h2⟩
        · refine .inr fun q hq => ?_
          cases hq with
          | head => exact h1
          | tail _ hq => exact h2 q hq
  rcases key (alts e) fun _ hp => hp with ⟨p, hp, h1⟩ | h1
  · exact .inl (firstMember?_some h1 _ hp)
  · obtain ⟨cs, hcs⟩ := linesCert?_complete (ρ := ρ) (v := v) (ls := lines e) fun q hq => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact h1 p hp
    exact .inr ⟨cs, hcs, linesCert?_ok hcs⟩

/-! ## Any result -/

/-- A line's result at numbers proposed from its guards, checked. -/
def anyLine? {Γ : Ctx} {a : Ty} {body : Tm Γ a} (input : Inp Γ) (p : List Bool × Tm Γ a) (hp : p ∈ alts body) :
    Option (Cleap.Bridge.NegTable.GenWitness body input) :=
  guardWitness? (line p.2) input (fun h => (reaches_of_line hp h).2.derives) (List.take (frees body))

def firstAny? {Γ : Ctx} {a : Ty} {body : Tm Γ a} (input : Inp Γ) :
    (ps : List (List Bool × Tm Γ a)) → (∀ p ∈ ps, p ∈ alts body) →
      Option (Cleap.Bridge.NegTable.GenWitness body input)
  | [], _ => none
  | p :: ps, h =>
    match anyLine? input p (h p (.head _)) with
    | some w => some w
    | none => firstAny? input ps fun q hq => h q (.tail _ hq)

/-- **The source of the generated `q.witness?`**: `AnyWitness.source`; for a term with choices, the first
alternative whose guards give numbers that check. -/
def anySource {Γ : Ctx} {a : Ty} (body : Tm Γ a) : WitnessSource body := fun input =>
  if 1 < (alts body).length then firstAny? input (alts body) fun _ h => h
  else Cleap.Bridge.AnyWitness.source body input

/-- Without choices, nothing changes. -/
theorem anySource_complete {Γ : Ctx} {a : Ty} {body : Tm Γ a} (hn : ¬ 1 < (alts body).length)
    (ha : Cleap.Bridge.WitnessLaw.applies body = true) {input : Inp Γ} (hρ : EnvTotal (Inp.env input)) :
    anySource body input = none ↔ ¬ ∃ v, Total v ∧ Derives (Inp.env input) body v := by
  unfold anySource
  rw [ite_eq_right hn]
  exact Cleap.Bridge.AnyWitness.source_complete ha hρ

/-! ## Why there is no answer -/

/-- The first line, from `i`, with neither a member nor a certificate, and why. -/
def undecidedFrom {Γ : Ctx} {a : Ty} (ρ : Env Γ) (v : Val a) :
    List (List Bool × Tm Γ a) → Nat → Option (Nat × Option Unread)
  | [], _ => none
  | p :: ps, i =>
    if ((candidate? ρ p.2 v).any fun us => reachBin us ρ p.2 v) || (lineCert? ρ p.2 v).isSome then undecidedFrom ρ v ps (i + 1)
    else some (i, unread? ρ p.2 v)

/-- **Why a value of a term with choices has no answer**: the first alternative left open, numbered from 1. -/
def undecided? {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Option (Nat × Option Unread) :=
  if 1 < (alts e).length then undecidedFrom ρ v (lines e) 1 else none

/-- Why a request for any result of a term with choices has no answer: the first alternative whose guards don't
clash, numbered from 1, and why; or the first, where they all do. -/
def anyWhy? {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) : Option (Nat × Cleap.Bridge.AnyWitness.Why) :=
  if 1 < (alts e).length then
    let ws := (lines e).zipIdx.filterMap fun (p, i) => (Cleap.Bridge.AnyWitness.why? ρ p.2).map (i + 1, ·)
    (ws.find? fun w => !w.2.refuted).or ws.head?
  else none

/-- The edges of the cycle that certifies "no result" for a term without choices; none where the certificate is
another one (`ValRule.guardsCert?`, which the search of every table uses). -/
def cycleOn {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) : List Cleap.Bridge.Diff.Edge :=
  match Cleap.Bridge.ValRule.guardsCert? ρ e with
  | some (.guardsCycle _ is) => Cleap.Bridge.Diff.walkEdges (Cleap.Bridge.Diff.guardEdges ρ e) is
  | _ => []

/-! ## What the show command reads -/

section Outcome
open Cleap.Bridge.NegTable (OutcomeG Explained AnyExplained Request AnyRequest NegQuery Table RuleLib TableChecker)
open Cleap.Bridge.ValRule (Reason reason)

variable {Γ : Ctx} {a : Ty} {L : RuleLib} {ck : TableChecker L} {q : NegQuery Γ a} {tbl : Table L.Root}

/-- The path of the member that `source` finds: its alternative's number from 1, how many there are, the path. -/
def outcomePath {req : Request q.body} (_ : OutcomeG q req.input (Explained ck q tbl req)) :
    Option (Nat × Nat × List Bool) :=
  if 1 < (alts q.body).length then
    (source q.body req.input req.v).map fun m =>
      (((alts q.body).map (·.1)).idxOf m.path + 1, (alts q.body).length, m.path)
  else none

/-- For each alternative: its path, how many private numbers it binds itself, and the reason that its line
excludes the value; and the cycle among its guards, where that is its certificate. -/
def outcomeLines {req : Request q.body} (_ : OutcomeG q req.input (Explained ck q tbl req)) :
    List (List Bool × Nat × Option Reason × List Cleap.Bridge.Diff.Edge) :=
  (lines q.body).map fun p =>
    (p.1, frees p.2 - frees q.body, reason (Inp.env req.input) p.2 req.v, cycleOn (Inp.env req.input) p.2)

/-- For each alternative of a request for any result: its path, how many private numbers it binds itself, and the
cycle among its guards, where that is its certificate. -/
def outcomeCycles {input : Inp Γ} {E : KicsLean.Valuation → Type} (_ : OutcomeG q input E) :
    List (List Bool × Nat × List Cleap.Bridge.Diff.Edge) :=
  (lines q.body).map fun p => (p.1, frees p.2 - frees q.body, cycleOn (Inp.env input) p.2)

/-- The cycle among the guards of a term without choices. -/
def outcomeCycle {input : Inp Γ} {E : KicsLean.Valuation → Type} (_ : OutcomeG q input E) : List Cleap.Bridge.Diff.Edge :=
  cycleOn (Inp.env input) q.body

/-- How many nodes of a tree a message shows. -/
def shownRows : Nat := 12

open Cleap.Bridge.LeastPoint in
/-- The first nodes of the tree that refutes the guards of a term without choices (step M9.2). -/
def outcomeTree {input : Inp Γ} {E : KicsLean.Valuation → Type} (_ : OutcomeG q input E) : List Row :=
  let s := system (Cleap.Bridge.SumFibre.numIx (Inp.env input)) 0 q.body
  ((tree? (Inp.env input) q.body).map fun ss => (rows s.2 ss [(0, List.replicate s.1 0)]).take shownRows).getD []

open Cleap.Bridge.LeastPoint in
/-- The first nodes of the tree that refutes the guards with the requested value's equation (step M9.3). -/
def outcomeValueTree {req : Request q.body} (_ : OutcomeG q req.input (Explained ck q tbl req)) : List Row :=
  let s := valueSystem (Inp.env req.input) q.body req.v
  ((valueTree? (Inp.env req.input) q.body req.v).map fun ss =>
    (rows s.2 ss [(0, List.replicate s.1 0)]).take shownRows).getD []

/-- The alternative left open, and why (`undecided?`). -/
def outcomeUndecided {req : Request q.body} (_ : OutcomeG q req.input (Explained ck q tbl req)) :
    Option (Nat × Option Unread) :=
  undecided? (Inp.env req.input) q.body req.v

/-- Why a request for any result has no answer (`anyWhy?`). -/
def outcomeAnyWhy {req : AnyRequest q.body} (_ : OutcomeG q req.input (AnyExplained ck q tbl req)) :
    Option (Nat × Cleap.Bridge.AnyWitness.Why) :=
  anyWhy? (Inp.env req.input) q.body

end Outcome

/-- A path in words. -/
def pathText (p : List Bool) : String := ", ".intercalate (p.map fun b => if b then "right" else "left")

end Cleap.Bridge.LineMember
