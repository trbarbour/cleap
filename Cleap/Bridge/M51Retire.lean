import Cleap.Bridge.M41Pair

/-!
# Cleap.Bridge.M51Retire: search facts that are retired, and the archive that keeps their evidence (step M51, an experiment)

doc/TASK-LEAN-AFTER-654.md M51; doc/reports/REPORT-M51.md. Step M41's finder stops when it has as many facts as its limit allows. Here a fact can leave the
search again. **The facts that the search uses (`State.facts`) and the lines that prove them (`State.lines`, the archive) are apart**: a fact that leaves is
taken out of the first list only, so every line that was derived from it still has its evidence.

* **Dominance**: a new fact pushes out the facts that follow from it alone. This changes no solution of the facts (`dominated_iff`).
* **Eviction**: at the limit the derived fact leaves that no bound has named for the longest time. The guards stay. **This can lose what the search
  would find** (`evicted_weaker` is all that holds), and a stop after an eviction never says `closed`.
* `rounds_good`: at every point of the search step M23's check accepts the whole archive, and each active fact is the row that its source has there.
* `rounds_live`, `rounds_archive`: the two lists have limits of their own, and a stop at the archive's has its own name (`Found.archive`).
* `find_off`: with both ways off this is step M41's finder, reply for reply. `find_keeps`: step M30's answers stay in every case.

The evidence is step M23's, and `M30Bound.accept` is the only way to an exclusion. **Nothing here is trusted**, and no rule, table or command reads this module.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M51Retire

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound hiding Limits State State.add find rounds bounds seek seekValue seek_excl seekValue_excl seek_result
open Cleap.Bridge.M41Pair (Direction directions objective common)

structure Limits where
  /-- For step M30's finder, and again for the rounds here. -/
  rounds : Nat := 8
  /-- Steps of the simplex method, for both together. -/
  pivots : Nat := 2000
  /-- Active facts, the guards among them. -/
  facts : Nat := 60
  /-- Lines of the archive. -/
  archive : Nat := 1000
  /-- Whether a new fact pushes out those that follow from it. -/
  dominance : Bool := true
  /-- Whether an idle fact makes room at the limit. -/
  evict : Bool := true

/-- An active fact. Its evidence is in the archive, under its source. -/
structure Fact where
  src : Src
  row : Row
  /-- When a bound named it last, or when it came. -/
  used : Nat
  deriving DecidableEq, Repr

def Fact.pair (f : Fact) : Src × Row := (f.src, f.row)

structure State where
  /-- **The archive.** It only grows. -/
  lines : List Line
  /-- **The active facts**, which the simplex method and the divisions use. -/
  facts : List Fact
  /-- Counts the bounds and the new facts. -/
  clock : Nat := 0
  added : Nat := 0
  dominated : Nat := 0
  evicted : Nat := 0
  /-- The most active facts so far. -/
  peak : Nat
  /-- Whether a fact was left out at the limit of facts, or evicted. -/
  full : Bool := false
  /-- Whether a fact was left out at the limit of the archive. -/
  spent : Bool := false
  deriving DecidableEq, Repr

/-! ## Retiring -/

def derived : Src → Bool
  | .row _ => false
  | _ => true

/-- The derived fact that was named the longest time ago, the first of several. -/
def idlest (facts : List Fact) : Option Fact := facts.foldl (init := none) fun best f =>
  if derived f.src then match best with
    | some b => if f.used < b.used then some f else best
    | none => some f
  else best

/-- The list without this fact, if it is there. -/
def without (f : Fact) : List Fact → Option (List Fact)
  | [] => none
  | g :: fs => if g = f then some fs else (without f fs).map (g :: ·)

/-- The facts without the idlest one, if there is a derived fact at all. -/
def evict (facts : List Fact) : Option (List Fact) := (idlest facts).bind (without · facts)

/-- The facts that don't follow from the row alone. -/
def undominated (r : Row) (facts : List Fact) : List Fact := facts.filter fun f => !implied f.row r

/-- A list of facts with room for one more, and how many were evicted for it. -/
def room (lim : Limits) (facts : List Fact) : Option (List Fact × Nat) :=
  if facts.length < lim.facts then some (facts, 0)
  else if lim.evict && facts.length == lim.facts then (evict facts).map (·, 1) else none

/-- What step M30 would add: the archive with the new lines, the source of the new fact, and its row. -/
def propose (n : Nat) (gs : List Con) (lines : List Line) (parts : List (Int × Src)) (divisor : Row → Nat) : Option (List Line × Src × Row) :=
  let summed := match parts with
    | [(1, s)] => match M23Round.find n gs lines lines.length s with
      | .ok r => some (lines, s, r)
      | .error _ => none
    | _ => push n gs lines (.sum parts)
  summed.bind fun (lines, s, r) => if divisor r ≤ 1 then some (lines, s, r) else push n gs lines (.div (divisor r) s)

/-- A new fact, unless an active one implies it. -/
def State.add (lim : Limits) (n : Nat) (gs : List Con) (st : State) (parts : List (Int × Src)) (divisor : Row → Nat) : State :=
  match propose n gs st.lines parts divisor with
  | none => st
  | some (lines, s, r) =>
    if st.facts.any (implied r ·.row) then st else
    let kept := if lim.dominance then undominated r st.facts else st.facts
    match room lim kept with
    | none => { st with full := true }
    | some (left, out) =>
      if lim.archive < lines.length then { st with spent := true } else
      { lines, facts := left ++ [⟨s, r, st.clock⟩], clock := st.clock + 1, added := st.added + 1,
        dominated := st.dominated + (st.facts.length - kept.length), evicted := st.evicted + out, peak := max st.peak (left.length + 1),
        full := st.full || out != 0, spent := st.spent }

/-- A bound names these facts. -/
def State.touch (st : State) (parts : List (Int × Src)) : State :=
  { st with clock := st.clock + 1, facts := st.facts.map fun f => if parts.any (·.2 == f.src) then { f with used := st.clock } else f }

/-! ## The finder -/

section Finder

variable (lim : Limits) (n : Nat) (gs : List Con)

/-- The bounds of the unknowns, one after another, or a reply on the way. With the simplex steps that are left. -/
def bounds : List Nat → Nat → Tab → State → Option (Reply n gs) × Nat × State
  | [], fuel, _, st => (none, fuel, st)
  | j :: js, fuel, t, st =>
    let next := fun (t : Tab) (st : State) (fuel : Nat) => match (t.corner n).bind (tryPoint n gs) with
      | some r => (some r, fuel, st)
      | none => bounds js fuel t st
    match t.bound j fuel with
    | (.spent, fuel) => (some (.stopped .pivots), fuel, st)
    | (.unbounded t, fuel) => next t st fuel
    | (.bounded t r, fuel) => next t ((st.touch (t.parts r)).add lim n gs (lowest (t.parts r)) fun row => (row.1.getD j 0).toNat) fuel

/-- The bounds of the sums, as in step M41. -/
def sums : List Direction → Nat → Tab → State → Option (Reply n gs) × Nat × State
  | [], fuel, _, st => (none, fuel, st)
  | dir :: dirs, fuel, t, st =>
    let next := fun (t : Tab) (st : State) (fuel : Nat) =>
      let t := { t with eqns := t.eqns.filter (·.owner != .unknown n) }
      match (t.corner n).bind (tryPoint n gs) with
      | some r => (some r, fuel, st)
      | none => sums dirs fuel t st
    match ({ t with eqns := t.eqns ++ [objective n t dir] } : Tab).bound n fuel with
    | (.spent, fuel) => (some (.stopped .pivots), fuel, st)
    | (.unbounded t, fuel) => next t st fuel
    | (.bounded t r, fuel) => next t ((st.touch (t.parts r)).add lim n gs (lowest (t.parts r)) common) fuel

/-- **A reply**, or the limit of the archive. -/
inductive Found where
  | replied (r : Reply n gs)
  /-- A round found new facts, and the archive had no room for any. -/
  | archive

/-- The end of the rounds: the reply, what is left of the rounds and of the simplex steps, and the state. -/
structure Done where
  found : Found n gs
  rounds : Nat
  pivots : Nat
  last : State

/-- Why a round without a new fact ends the search. -/
def quiet (st : State) : Found n gs :=
  if st.spent then .archive else .replied (.stopped (if st.full then .facts else .closed))

/-- Step M41's rounds. -/
def rounds : Nat → Nat → State → Done n gs
  | 0, fuel, st => ⟨.replied (.stopped .rounds), 0, fuel, st⟩
  | k + 1, fuel, st =>
    match (start n (st.facts.map Fact.pair)).settle fuel with
    | (.spent, fuel) => ⟨.replied (.stopped .pivots), k + 1, fuel, st⟩
    | (.clash t r, fuel) =>
      let reply := match push n gs st.lines (.sum (lowest ((t.den, r.owner) :: t.parts r))) with
        | some (lines, s, _) => accept n gs (pruned ⟨lines, s⟩)
        | none => .stopped (.refused none)
      ⟨.replied reply, k + 1, fuel, st⟩
    | (.reached t, fuel) => match (t.corner n).bind (tryPoint n gs) with
      | some r => ⟨.replied r, k + 1, fuel, st⟩
      | none => match bounds lim n gs (List.range n) fuel t st with
        | (some r, fuel, st') => ⟨.replied r, k + 1, fuel, st'⟩
        | (none, fuel, st') => match sums lim n gs (directions {} n) fuel t st' with
          | (some r, fuel, st') => ⟨.replied r, k + 1, fuel, st'⟩
          | (none, fuel, st') =>
            let st' := (cuts (st.facts.map Fact.pair)).foldl (fun st (parts, d) => st.add lim n gs parts fun _ => d) st'
            if st'.added = st.added then ⟨quiet n gs st', k + 1, fuel, st'⟩ else rounds k fuel st'

/-- The guards are active, and the archive is empty. -/
def initial : State := { lines := [], facts := gs.zipIdx.map fun (c, i) => ⟨.row i, (c.cs, c.k), 0⟩, peak := gs.length }

/-- What step M30's finder does first, with the same limits. -/
def first : Reply n gs × Work := M30Bound.find { rounds := lim.rounds, pivots := lim.pivots, facts := lim.facts } n gs

/-- The rounds after step M30's stop. -/
def after : Done n gs := rounds lim n gs lim.rounds (lim.pivots - (first lim n gs).2.pivots) (initial gs)

/-- **The finder**: step M30's, and the rounds with retiring where that stops. The state is there if the rounds ran. -/
def find : Found n gs × Work × Option State :=
  match (first lim n gs).1 with
  | .stopped _ =>
    let d := after lim n gs
    (d.found, ⟨(first lim n gs).2.rounds + (lim.rounds - d.rounds), lim.pivots - d.pivots, d.last.facts.length⟩, some d.last)
  | r => (.replied r, (first lim n gs).2, none)

end Finder

/-! ## What holds of every state that the search reaches -/

section Invariants

variable {lim : Limits} {n : Nat} {gs : List Con} {P : State → Prop}

/-- What `add` and `touch` keep. -/
structure Kept (lim : Limits) (n : Nat) (gs : List Con) (P : State → Prop) : Prop where
  touch : ∀ st ps, P st → P (st.touch ps)
  add : ∀ st ps d, P st → P (st.add lim n gs ps d)

theorem bounds_keeps (H : Kept lim n gs P) : ∀ (js : List Nat) (fuel : Nat) (t : Tab) (st : State), P st → P (bounds lim n gs js fuel t st).2.2
  | [], _, _, _, h => h
  | j :: js, fuel, t, st, h => by
    unfold bounds
    dsimp only
    split
    · exact h
    · split
      · exact h
      · exact bounds_keeps H js _ _ _ h
    · have h := H.add _ (lowest (Tab.parts ‹_› ‹_›)) (fun row => (row.1.getD j 0).toNat) (H.touch _ (Tab.parts ‹_› ‹_›) h)
      split
      · exact h
      · exact bounds_keeps H js _ _ _ h

theorem sums_keeps (H : Kept lim n gs P) : ∀ (ds : List Direction) (fuel : Nat) (t : Tab) (st : State), P st → P (sums lim n gs ds fuel t st).2.2
  | [], _, _, _, h => h
  | _ :: ds, fuel, t, st, h => by
    unfold sums
    dsimp only
    split
    · exact h
    · split
      · exact h
      · exact sums_keeps H ds _ _ _ h
    · have h := H.add _ (lowest (Tab.parts ‹_› ‹_›)) common (H.touch _ (Tab.parts ‹_› ‹_›) h)
      split
      · exact h
      · exact sums_keeps H ds _ _ _ h

theorem cuts_keeps (H : Kept lim n gs P) : ∀ (cs : List (List (Int × Src) × Nat)) (st : State), P st →
    P (cs.foldl (fun st (parts, d) => st.add lim n gs parts fun _ => d) st)
  | [], _, h => h
  | _ :: cs, _, h => cuts_keeps H cs _ (H.add _ _ _ h)

/-- **What holds of the first state and is kept, holds of the last one**, whatever the reply. -/
theorem rounds_keeps (H : Kept lim n gs P) : ∀ (k fuel : Nat) (st : State), P st → P (rounds lim n gs k fuel st).last
  | 0, _, _, h => h
  | k + 1, fuel, st, h => by
    unfold rounds
    split
    · exact h
    · exact h
    · split
      · exact h
      · split
        · rename_i e; exact (congrArg (fun x => P x.2.2) e).mp (bounds_keeps H _ _ _ _ h)
        · rename_i e
          have h1 := (congrArg (fun x => P x.2.2) e).mp (bounds_keeps H _ _ _ _ h)
          split
          · rename_i e; exact (congrArg (fun x => P x.2.2) e).mp (sums_keeps H _ _ _ _ h1)
          · rename_i e
            have h2 := (congrArg (fun x => P x.2.2) e).mp (sums_keeps H _ _ _ _ h1)
            have h3 := cuts_keeps H (cuts (st.facts.map Fact.pair)) _ h2
            dsimp only
            split
            · exact h3
            · exact rounds_keeps H k _ _ h3

end Invariants

/-! ## Retired facts keep their evidence -/

section Evidence

variable {lim : Limits} {n : Nat} {gs : List Con}

/-- **More lines change nothing for a source that was there.** -/
theorem find_grown {ls more : List Line} {b c : Nat} {s : Src} {r : Row} (hb : b ≤ c)
    (h : M23Round.find n gs ls b s = .ok r) : M23Round.find n gs (ls ++ more) c s = .ok r := by
  cases s with
  | row _ => exact h
  | unknown _ => exact h
  | line i =>
    dsimp only [M23Round.find] at h ⊢
    split at h
    · rename_i l hl
      split at h
      · rename_i hi
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hl).1, hl]
        dsimp only
        rw [ite_eq_left (Nat.lt_of_lt_of_le hi hb)]
        exact h
      · cases h
    · cases h

theorem total_grown {f g : Src → Except Why Row} (h : ∀ s r, f s = .ok r → g s = .ok r) :
    ∀ {ps : List (Int × Src)} {r : Row}, total n f ps = .ok r → total n g ps = .ok r
  | [], _, e => e
  | (m, s) :: ps, r, e => by
    dsimp only [total] at e ⊢
    split at e
    · cases e
    · rename_i hm
      rw [ite_eq_right hm]
      split at e
      · rename_i hs ht
        rw [h _ _ hs, total_grown h ht]
        exact e
      · cases e
      · cases e

theorem derive_grown {f g : Src → Except Why Row} (h : ∀ s r, f s = .ok r → g s = .ok r) {R : Rule} {r : Row}
    (e : derive n f R = .ok r) : derive n g R = .ok r := by
  cases R with
  | sum _ => exact total_grown h e
  | div d s =>
    dsimp only [derive] at e ⊢
    split at e
    · cases e
    · rename_i hd
      rw [ite_eq_right hd]
      split at e
      · cases e
      · rename_i hs
        rw [h _ _ hs]
        exact e

theorem wrong_of_derive {f : Src → Except Why Row} {l : Line} (h : derive n f l.how = .ok l.says) : wrong n f l = none := by
  unfold wrong
  rw [h]
  dsimp only
  rw [ite_eq_left rfl]

/-- The archive up to a line, and what comes after. -/
theorem firstWrong_append {all : List Line} : ∀ {ls more : List Line} {i : Nat}, firstWrong n gs all i ls = none →
    firstWrong n gs all (i + ls.length) more = none → firstWrong n gs all i (ls ++ more) = none
  | [], _, _, _, h => h
  | l :: ls, more, i, h, h' => by
    show firstWrong n gs all i (l :: (ls ++ more)) = none
    unfold firstWrong at h ⊢
    split at h
    · cases h
    · rename_i hl
      refine firstWrong_append h ?_
      rw [Nat.add_assoc, Nat.add_comm 1]
      exact h'

theorem firstWrong_grown {all more : List Line} : ∀ {ls : List Line} {i : Nat}, firstWrong n gs all i ls = none →
    firstWrong n gs (all ++ more) i ls = none
  | [], _, _ => rfl
  | l :: ls, i, h => by
    unfold firstWrong at h ⊢
    split at h
    · cases h
    · rename_i hl
      rw [wrong_of_derive (derive_grown (fun s r => find_grown (Nat.le_refl i)) (wrong_none hl))]
      exact firstWrong_grown h

/-- Step M23's check accepts every line of the archive. -/
def Checked (n : Nat) (gs : List Con) (lines : List Line) : Prop := firstWrong n gs lines 0 lines = none

/-- **One more line keeps the archive in order**, and has its row there. -/
theorem push_checked {ls ls' : List Line} {how : Rule} {s : Src} {r : Row} (h : Checked n gs ls)
    (e : push n gs ls how = some (ls', s, r)) :
    Checked n gs ls' ∧ M23Round.find n gs ls' ls'.length s = .ok r ∧ (∃ more, ls' = ls ++ more) ∧ ls'.length = ls.length + 1 := by
  unfold push at e
  split at e
  · rename_i r' hr
    cases e
    refine ⟨firstWrong_append (firstWrong_grown h) ?_, ?_, ⟨_, rfl⟩, List.length_append⟩
    · unfold firstWrong
      rw [wrong_of_derive (derive_grown (fun s r => find_grown (by omega)) hr)]
      rfl
    · dsimp only [M23Round.find]
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.length_append]
      show (if ls.length < ls.length + 1 then _ else _) = _
      rw [ite_eq_left (Nat.lt_succ_self _)]
  · cases e

theorem propose_checked {ls ls' : List Line} {ps : List (Int × Src)} {d : Row → Nat} {s : Src} {r : Row} (h : Checked n gs ls)
    (e : propose n gs ls ps d = some (ls', s, r)) :
    Checked n gs ls' ∧ M23Round.find n gs ls' ls'.length s = .ok r ∧ (∃ more, ls' = ls ++ more) ∧ ls'.length ≤ ls.length + 2 := by
  unfold propose at e
  dsimp only at e
  obtain ⟨⟨l1, s1, r1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp e
  have h1 : Checked n gs l1 ∧ M23Round.find n gs l1 l1.length s1 = .ok r1 ∧ (∃ more, l1 = ls ++ more) ∧ l1.length ≤ ls.length + 1 := by
    split at h1
    · split at h1
      · rename_i hf; cases h1; exact ⟨h, hf, ⟨[], (List.append_nil _).symm⟩, Nat.le_succ _⟩
      · cases h1
    · have := push_checked h h1
      exact ⟨this.1, this.2.1, this.2.2.1, Nat.le_of_eq this.2.2.2⟩
  obtain ⟨c1, f1, ⟨m1, e1⟩, len1⟩ := h1
  dsimp only at h2
  split at h2
  · cases h2; exact ⟨c1, f1, ⟨m1, e1⟩, Nat.le_succ_of_le len1⟩
  · obtain ⟨c2, f2, ⟨m2, e2⟩, len2⟩ := push_checked c1 h2
    exact ⟨c2, f2, ⟨m1 ++ m2, by rw [e2, e1, List.append_assoc]⟩, by omega⟩

/-! ### What retiring takes -/

theorem without_spec {f : Fact} : ∀ {fs out : List Fact}, without f fs = some out → (∀ g ∈ out, g ∈ fs) ∧ out.length + 1 = fs.length
  | [], _, h => nomatch h
  | g :: fs, out, h => by
    unfold without at h
    split at h
    · cases h; exact ⟨fun _ => List.mem_cons_of_mem _, rfl⟩
    · obtain ⟨l, hl, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      obtain ⟨h1, h2⟩ := without_spec hl
      refine ⟨fun x hx => ?_, congrArg (· + 1) h2⟩
      cases hx with
      | head => exact .head _
      | tail _ hx => exact .tail _ (h1 x hx)

theorem evict_spec {fs out : List Fact} (h : evict fs = some out) : (∀ f ∈ out, f ∈ fs) ∧ out.length + 1 = fs.length :=
  let ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  without_spec h

theorem room_spec {fs left : List Fact} {out : Nat} (h : room lim fs = some (left, out)) :
    (∀ f ∈ left, f ∈ fs) ∧ left.length < lim.facts := by
  unfold room at h
  split at h
  · rename_i hl; cases h; exact ⟨fun _ h => h, hl⟩
  · split at h
    · rename_i he
      obtain ⟨l, hl, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      have := evict_spec hl
      have := eq_of_beq (Bool.and_eq_true_iff.mp he).2
      exact ⟨(evict_spec hl).1, by omega⟩
    · cases h

/-- The facts that stay are facts from before. -/
theorem kept_mem {b : Bool} {r : Row} {fs : List Fact} : ∀ f ∈ (if b then undominated r fs else fs), f ∈ fs := by
  cases b with
  | false => exact fun _ h => h
  | true => exact fun _ h => (List.mem_filter.mp h).1

/-- **What `add` can do**: nothing to the facts and lines, or one new fact with its evidence, and the others are facts from before. -/
theorem add_cases (st : State) (ps : List (Int × Src)) (d : Row → Nat) :
    ((st.add lim n gs ps d).lines = st.lines ∧ (st.add lim n gs ps d).facts = st.facts ∧ (st.add lim n gs ps d).peak = st.peak) ∨
    ∃ lines s r left, propose n gs st.lines ps d = some (lines, s, r) ∧ (∀ f ∈ left, f ∈ st.facts) ∧ left.length < lim.facts ∧
      lines.length ≤ lim.archive ∧ (st.add lim n gs ps d).lines = lines ∧ (st.add lim n gs ps d).facts = left ++ [⟨s, r, st.clock⟩] ∧
      (st.add lim n gs ps d).peak = max st.peak (left.length + 1) := by
  unfold State.add
  split
  · exact .inl ⟨rfl, rfl, rfl⟩
  · rename_i lines s r hp
    split
    · exact .inl ⟨rfl, rfl, rfl⟩
    · dsimp only
      split
      · exact .inl ⟨rfl, rfl, rfl⟩
      · rename_i left out hr
        split
        · exact .inl ⟨rfl, rfl, rfl⟩
        · rename_i ha
          have := room_spec hr
          exact .inr ⟨lines, s, r, left, hp, fun f hf => kept_mem f (this.1 f hf), this.2, Nat.le_of_not_lt ha, rfl, rfl, rfl⟩

/-- **The archive is accepted, and each active fact is the row of its source there.** -/
structure Good (n : Nat) (gs : List Con) (st : State) : Prop where
  checked : Checked n gs st.lines
  live : ∀ f ∈ st.facts, M23Round.find n gs st.lines st.lines.length f.src = .ok f.row

theorem good_kept : Kept lim n gs (Good n gs) where
  touch st ps h := ⟨h.checked, fun f hf => by
    obtain ⟨g, hg, e⟩ := List.mem_map.mp hf
    have := h.live g hg
    split at e <;> (cases e; exact this)⟩
  add st ps d h := by
    rcases add_cases (lim := lim) (n := n) (gs := gs) st ps d with ⟨e1, e2, _⟩ | ⟨lines, s, r, left, hp, hl, _, _, e1, e2, _⟩
    · exact ⟨by rw [e1]; exact h.checked, by rw [e1, e2]; exact h.live⟩
    · obtain ⟨c, f, ⟨more, e⟩, _⟩ := propose_checked h.checked hp
      refine ⟨by rw [e1]; exact c, ?_⟩
      rw [e1, e2]
      intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · rw [e]; exact find_grown (by rw [List.length_append]; exact Nat.le_add_right _ _) (h.live g (hl g hg))
      · cases List.mem_singleton.mp hg; exact f

theorem initial_good (hw : ∀ c ∈ gs, c.cs.length = n) : Good n gs (initial gs) := ⟨rfl, fun f hf => by
  obtain ⟨⟨c, i⟩, hc, e⟩ := List.mem_map.mp hf
  cases e
  have hc := List.mk_mem_zipIdx_iff_getElem?.mp hc
  dsimp only [M23Round.find]
  rw [hc]
  dsimp only
  rw [ite_eq_left (hw c (List.mem_of_getElem? hc))]⟩

/-- **Whatever was retired, the evidence is whole**: step M23's check accepts the archive at the end, and finds each active fact there. -/
theorem rounds_good {k fuel : Nat} {st : State} (h : Good n gs st) : Good n gs (rounds lim n gs k fuel st).last :=
  rounds_keeps good_kept k fuel st h

/-- **The archive only grows**: what was a line stays that line, with its number. -/
theorem rounds_grows {k fuel : Nat} {st : State} (h : Good n gs st) : ∃ more, (rounds lim n gs k fuel st).last.lines = st.lines ++ more :=
  (rounds_keeps (P := fun s => Good n gs s ∧ ∃ more, s.lines = st.lines ++ more)
    ⟨fun s ps h => ⟨good_kept.touch (lim := lim) s ps h.1, h.2⟩, fun s ps d h => ⟨good_kept.add s ps d h.1, by
      obtain ⟨hg, m, e⟩ := h
      rcases add_cases (lim := lim) (n := n) (gs := gs) s ps d with ⟨e1, _, _⟩ | ⟨lines, _, _, _, hp, _, _, _, e1, _, _⟩
      · exact ⟨m, by rw [e1, e]⟩
      · obtain ⟨_, _, ⟨more, e'⟩, _⟩ := propose_checked hg.checked hp
        exact ⟨m ++ more, by rw [e1, e', e, List.append_assoc]⟩⟩⟩ k fuel st ⟨h, [], (List.append_nil _).symm⟩).2

/-- **An active fact holds at every solution of the rows.** So does every line of the archive, retired or not. -/
theorem Good.holds {st : State} (h : Good n gs st) {y : List Nat} (hy : Sol gs y) :
    (∀ f ∈ st.facts, Holds n y f.row) ∧ ∀ l ∈ st.lines, Holds n y l.says := by
  have hl := lines_sound hy h.checked st.lines.length
  refine ⟨fun f hf => find_sound hy hl f.src f.row (h.live f hf), fun l m => ?_⟩
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp m
  exact hl i l hi (by rw [List.getElem?_eq_getElem hi, e])

/-! ### The two limits -/

/-- **The limit of the active facts holds at every moment**: `peak` is the most there ever were. More guards than the limit are the only exception. -/
theorem rounds_live {k fuel : Nat} {st : State} {b : Nat} (hb : lim.facts ≤ b) (h : st.facts.length ≤ st.peak ∧ st.peak ≤ b) :
    (rounds lim n gs k fuel st).last.facts.length ≤ (rounds lim n gs k fuel st).last.peak ∧ (rounds lim n gs k fuel st).last.peak ≤ b :=
  rounds_keeps (P := fun s => s.facts.length ≤ s.peak ∧ s.peak ≤ b)
    ⟨fun s ps h => ⟨by show (s.facts.map _).length ≤ _; rw [List.length_map]; exact h.1, h.2⟩, fun s ps d h => by
      rcases add_cases (lim := lim) (n := n) (gs := gs) s ps d with ⟨_, e2, e3⟩ | ⟨_, _, _, left, _, _, hl, _, _, e2, e3⟩
      · rw [e2, e3]; exact h
      · rw [e2, e3, List.length_append]
        exact ⟨Nat.le_max_right _ _, Nat.max_le.mpr ⟨h.2, Nat.le_trans hl hb⟩⟩⟩ k fuel st h

/-- **The archive has a limit of its own.** -/
theorem rounds_archive {k fuel : Nat} {st : State} (h : st.lines.length ≤ lim.archive) :
    (rounds lim n gs k fuel st).last.lines.length ≤ lim.archive :=
  rounds_keeps (P := fun s => s.lines.length ≤ lim.archive) ⟨fun _ _ h => h, fun s ps d h => by
    rcases add_cases (lim := lim) (n := n) (gs := gs) s ps d with ⟨e1, _, _⟩ | ⟨_, _, _, _, _, _, _, ha, e1, _, _⟩
    · rw [e1]; exact h
    · rw [e1]; exact ha⟩ k fuel st h

/-! ### What the two ways do to the solutions of the active facts -/

theorem dot_le : ∀ {cs ds : List Int} {y : List Nat}, cs.length = ds.length → ((cs.zip ds).all fun (a, b) => a ≤ b) = true → dot cs y ≤ dot ds y
  | [], [], _, _, _ => Int.le_refl _
  | _ :: _, _ :: _, [], _, _ => Int.le_refl _
  | c :: cs, d :: ds, x :: xs, hl, h => by
    have h := Bool.and_eq_true_iff.mp h
    have := dot_le (y := xs) (Nat.succ.inj hl) h.2
    have := Int.mul_le_mul_of_nonneg_right (of_decide_eq_true h.1) (Int.natCast_nonneg x)
    show c * (x : Int) + dot cs xs ≤ d * (x : Int) + dot ds xs
    omega

theorem implied_holds {r t : Row} {y : List Nat} (h : implied r t = true) (hl : r.1.length = n) (ht : Holds n y t) : Holds n y r := by
  have h := Bool.and_eq_true_iff.mp h
  have := dot_le (y := y) (hl.trans ht.1.symm) h.2
  have := of_decide_eq_true h.1
  have := ht.2
  exact ⟨hl, by omega⟩

/-- **Dominance loses no information**: with the new row, the facts that stay have the same solutions as all of them. -/
theorem dominated_iff {r : Row} {fs : List Fact} {y : List Nat} (hw : ∀ f ∈ fs, f.row.1.length = n) (hr : Holds n y r) :
    (∀ f ∈ undominated r fs, Holds n y f.row) ↔ ∀ f ∈ fs, Holds n y f.row :=
  ⟨fun h f hf => (Bool.eq_false_or_eq_true (implied f.row r)).elim (fun e => implied_holds e (hw f hf) hr)
    fun e => h f (List.mem_filter.mpr ⟨hf, by rw [e]; rfl⟩), fun h f hf => h f (List.mem_filter.mp hf).1⟩

/-- **An eviction only weakens the facts.** The other direction fails (`M51Tests.weaker`). -/
theorem evicted_weaker {fs out : List Fact} {y : List Nat} (e : evict fs = some out) (h : ∀ f ∈ fs, Holds n y f.row) :
    ∀ f ∈ out, Holds n y f.row := fun f hf => h f ((evict_spec e).1 f hf)

end Evidence

/-! ## Agreement with the steps before -/

section Agreement

variable {lim : Limits} {n : Nat} {gs : List Con}

/-- The state as step M41's finder has it. -/
def State.old (st : State) : M30Bound.State := ⟨st.lines, st.facts.map Fact.pair, st.full⟩

/-- Nothing was retired, and there is room in the archive for all facts that there is room for. -/
structure Plain (lim : Limits) (gs : List Con) (st : State) : Prop where
  lines : st.lines.length ≤ 2 * st.added
  facts : st.facts.length = gs.length + st.added
  spent : st.spent = false

theorem push_length {ls ls' : List Line} {how : Rule} {s : Src} {r : Row} (e : push n gs ls how = some (ls', s, r)) : ls'.length = ls.length + 1 := by
  unfold push at e
  split at e
  · cases e; exact List.length_append
  · cases e

theorem propose_length {ls ls' : List Line} {ps : List (Int × Src)} {d : Row → Nat} {s : Src} {r : Row}
    (e : propose n gs ls ps d = some (ls', s, r)) : ls'.length ≤ ls.length + 2 := by
  unfold propose at e
  dsimp only at e
  obtain ⟨⟨l1, s1, r1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp e
  have h1 : l1.length ≤ ls.length + 1 := by
    split at h1
    · split at h1
      · cases h1; exact Nat.le_succ _
      · cases h1
    · exact Nat.le_of_eq (push_length h1)
  dsimp only at h2
  split at h2
  · cases h2; omega
  · have := push_length h2; omega

theorem add_old {st : State} (hd : lim.dominance = false) (he : lim.evict = false) (ha : 2 * lim.facts ≤ lim.archive) (h : Plain lim gs st)
    (ps : List (Int × Src)) (d : Row → Nat) :
    (st.add lim n gs ps d).old = st.old.add n gs lim.facts ps d ∧ Plain lim gs (st.add lim n gs ps d) := by
  have e : st.old.add n gs lim.facts ps d = match propose n gs st.lines ps d with
      | none => st.old
      | some (lines, s, r) => if (st.facts.map Fact.pair).any (implied r ·.2) then st.old
        else if lim.facts ≤ (st.facts.map Fact.pair).length then { st.old with full := true }
        else { st.old with lines, facts := st.facts.map Fact.pair ++ [(s, r)] } := rfl
  rw [e]
  unfold State.add
  generalize hp : propose n gs st.lines ps d = p
  cases p with
  | none => exact ⟨rfl, h⟩
  | some p =>
    obtain ⟨lines, s, r⟩ := p
    have hl := propose_length hp
    dsimp only
    rw [List.any_map, List.length_map]
    show State.old (if st.facts.any (implied r ·.row) then _ else _) = (if st.facts.any (implied r ·.row) then _ else _) ∧ _
    split
    · exact ⟨rfl, h⟩
    · rw [hd]
      unfold room
      rw [he]
      by_cases hf : st.facts.length < lim.facts
      · rw [ite_eq_right (Nat.not_le.mpr hf)]
        rw [ite_eq_right Bool.false_ne_true, ite_eq_left hf]
        dsimp only
        have h1 := h.lines
        have h2 := h.facts
        rw [ite_eq_right (by omega)]
        refine ⟨?_, ⟨?_, ?_, h.spent⟩⟩
        · unfold State.old
          dsimp only
          rw [List.map_append]
          show M30Bound.State.mk lines _ (st.full || false) = _
          rw [Bool.or_false]; rfl
        · show lines.length ≤ 2 * (st.added + 1); omega
        · show (st.facts ++ [_]).length = _; rw [List.length_append]; show st.facts.length + 1 = gs.length + (st.added + 1); omega
      · rw [ite_eq_left (Nat.le_of_not_lt hf)]
        rw [ite_eq_right Bool.false_ne_true, ite_eq_right hf, Bool.false_and, ite_eq_right Bool.false_ne_true]
        exact ⟨rfl, ⟨h.lines, h.facts, h.spent⟩⟩

theorem touch_old (st : State) (ps : List (Int × Src)) : (st.touch ps).old = st.old := by
  unfold State.old State.touch
  dsimp only
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun f _ => ?_
  show Fact.pair (if _ then _ else _) = _
  split <;> rfl

theorem touch_plain {st : State} (h : Plain lim gs st) (ps : List (Int × Src)) : Plain lim gs (st.touch ps) :=
  ⟨h.lines, by show (st.facts.map _).length = _; rw [List.length_map]; exact h.facts, h.spent⟩

/-- A reply or a state, as step M30 returns them, and the same with the new state. -/
def Same (lim : Limits) (gs : List Con) (x : Option (Reply n gs) × Nat × State) (y : (Reply n gs ⊕ M30Bound.State) × Nat) : Prop :=
  x.2.1 = y.2 ∧ Plain lim gs x.2.2 ∧ match x.1 with
    | some r => y.1 = .inl r
    | none => y.1 = .inr x.2.2.old

theorem same_next {t : Tab} {st : State} {fuel : Nat} (h : Plain lim gs st) {f : Option (Reply n gs) × Nat × State} {g : (Reply n gs ⊕ M30Bound.State) × Nat}
    (hs : Same lim gs f g) : Same lim gs
      (match (t.corner n).bind (tryPoint n gs) with | some r => (some r, fuel, st) | none => f)
      (match (t.corner n).bind (tryPoint n gs) with | some r => (.inl r, fuel) | none => g) := by
  split
  · exact ⟨rfl, h, rfl⟩
  · exact hs

theorem bounds_old (hd : lim.dominance = false) (he : lim.evict = false) (ha : 2 * lim.facts ≤ lim.archive) :
    ∀ (js : List Nat) (fuel : Nat) (t : Tab) (st : State), Plain lim gs st →
      Same lim gs (bounds lim n gs js fuel t st) (M30Bound.bounds n gs lim.facts js fuel t st.old)
  | [], _, _, _, h => ⟨rfl, h, rfl⟩
  | j :: js, fuel, t, st, h => by
    unfold bounds M30Bound.bounds
    generalize t.bound j fuel = b
    obtain ⟨b, fuel⟩ := b
    cases b with
    | spent => exact ⟨rfl, h, rfl⟩
    | unbounded t => exact same_next h (bounds_old hd he ha js _ _ _ h)
    | bounded t r =>
      dsimp only
      have := add_old (n := n) hd he ha (touch_plain h (t.parts r)) (lowest (t.parts r)) fun row => (row.1.getD j 0).toNat
      rw [touch_old] at this
      rw [← this.1]
      exact same_next this.2 (bounds_old hd he ha js _ _ _ this.2)

theorem sums_old (hd : lim.dominance = false) (he : lim.evict = false) (ha : 2 * lim.facts ≤ lim.archive) :
    ∀ (ds : List Direction) (fuel : Nat) (t : Tab) (st : State), Plain lim gs st →
      Same lim gs (sums lim n gs ds fuel t st) (M41Pair.sums n gs lim.facts ds fuel t st.old)
  | [], _, _, _, h => ⟨rfl, h, rfl⟩
  | _ :: ds, fuel, t, st, h => by
    unfold sums M41Pair.sums
    generalize Tab.bound n fuel _ = b
    obtain ⟨b, fuel⟩ := b
    cases b with
    | spent => exact ⟨rfl, h, rfl⟩
    | unbounded t => exact same_next h (sums_old hd he ha ds _ _ _ h)
    | bounded t r =>
      dsimp only
      have := add_old (n := n) hd he ha (touch_plain h (t.parts r)) (lowest (t.parts r)) common
      rw [touch_old] at this
      rw [← this.1]
      exact same_next this.2 (sums_old hd he ha ds _ _ _ this.2)

theorem cuts_old (hd : lim.dominance = false) (he : lim.evict = false) (ha : 2 * lim.facts ≤ lim.archive) :
    ∀ (cs : List (List (Int × Src) × Nat)) (st : State), Plain lim gs st →
      (cs.foldl (fun st (parts, d) => st.add lim n gs parts fun _ => d) st).old =
        cs.foldl (fun st (parts, d) => st.add n gs lim.facts parts fun _ => d) st.old ∧
      Plain lim gs (cs.foldl (fun st (parts, d) => st.add lim n gs parts fun _ => d) st)
  | [], _, h => ⟨rfl, h⟩
  | (ps, d) :: cs, st, h => by
    have h1 := add_old (n := n) hd he ha h ps fun _ => d
    have h2 := cuts_old hd he ha cs _ h1.2
    rw [h1.1] at h2
    exact h2

/-- Step M41's limits, for the same rounds. -/
def Limits.old (lim : Limits) : M41Pair.Limits := { rounds := lim.rounds, pivots := lim.pivots, facts := lim.facts }

theorem rounds_old (hd : lim.dominance = false) (he : lim.evict = false) (ha : 2 * lim.facts ≤ lim.archive) :
    ∀ (k fuel : Nat) (st : State), Plain lim gs st →
      ∃ r facts, (rounds lim n gs k fuel st).found = .replied r ∧ M41Pair.rounds lim.old n gs k fuel st.old =
        (r, (rounds lim n gs k fuel st).rounds, (rounds lim n gs k fuel st).pivots, facts)
  | 0, _, _, _ => ⟨_, _, rfl, rfl⟩
  | k + 1, fuel, st, h => by
    have hf : st.old.facts.length = st.facts.length := List.length_map ..
    have ho : st.old.facts = st.facts.map Fact.pair := rfl
    unfold rounds M41Pair.rounds
    rw [hf, ho]
    generalize (start n (st.facts.map Fact.pair)).settle fuel = c
    obtain ⟨c, fuel⟩ := c
    cases c with
    | spent => exact ⟨_, _, rfl, rfl⟩
    | clash t r => exact ⟨_, _, rfl, rfl⟩
    | reached t =>
      dsimp only
      generalize (t.corner n).bind (tryPoint n gs) = p
      cases p with
      | some r => exact ⟨_, _, rfl, rfl⟩
      | none =>
        dsimp only
        have hb : Same lim gs _ (M30Bound.bounds n gs lim.old.facts _ _ _ _) := bounds_old (n := n) hd he ha (List.range n) fuel t st h
        generalize bounds lim n gs (List.range n) fuel t st = x at hb ⊢
        generalize M30Bound.bounds n gs lim.old.facts (List.range n) fuel t st.old = y at hb ⊢
        obtain ⟨o, f, s⟩ := x
        obtain ⟨z, f'⟩ := y
        obtain ⟨rfl, hp, hz⟩ := hb
        dsimp only at hz hp
        cases o with
        | some r => cases hz; exact ⟨_, _, rfl, rfl⟩
        | none =>
          cases hz
          dsimp only
          have hs : Same lim gs _ (M41Pair.sums n gs lim.old.facts _ _ _ _) := sums_old (n := n) hd he ha (directions {} n) f t s hp
          have hq : directions lim.old n = directions {} n := rfl
          rw [hq]
          generalize sums lim n gs (directions {} n) f t s = x at hs ⊢
          generalize M41Pair.sums n gs lim.old.facts (directions {} n) f t s.old = y at hs ⊢
          obtain ⟨o, f, s⟩ := x
          obtain ⟨z, f'⟩ := y
          obtain ⟨rfl, hp, hz⟩ := hs
          dsimp only at hz hp
          cases o with
          | some r => cases hz; exact ⟨_, _, rfl, rfl⟩
          | none =>
            cases hz
            dsimp only
            obtain ⟨e, hc⟩ := cuts_old (n := n) hd he ha (cuts (st.facts.map Fact.pair)) s hp
            have e : _ = (cuts (st.facts.map Fact.pair)).foldl (fun (st : M30Bound.State) (parts, d) => st.add n gs lim.old.facts parts fun _ => d) s.old := e
            generalize (cuts (st.facts.map Fact.pair)).foldl (fun st (parts, d) => st.add lim n gs parts fun _ => d) s = s at e hc ⊢
            generalize (cuts (st.facts.map Fact.pair)).foldl (fun (st : M30Bound.State) (parts, d) => st.add n gs lim.old.facts parts fun _ => d) _ = o at e ⊢
            subst e
            have hl : s.old.facts.length = s.facts.length := List.length_map ..
            rw [hl]
            by_cases h' : s.added = st.added
            · rw [ite_eq_left h', ite_eq_left (by rw [hc.facts, h.facts, h'])]
              refine ⟨_, _, ?_, rfl⟩
              dsimp only [quiet]
              rw [hc.spent]; rfl
            · rw [ite_eq_right h', ite_eq_right (by have := hc.facts; have := h.facts; omega)]
              exact rounds_old hd he ha k f s hc

theorem initial_plain : Plain lim gs (initial gs) := ⟨Nat.le_refl _, by show (List.map _ _).length = _; rw [List.length_map, List.length_zipIdx]; rfl, rfl⟩

theorem initial_old : (initial gs).old = ⟨[], gs.zipIdx.map fun (c, i) => (.row i, (c.cs, c.k)), false⟩ := by
  unfold State.old initial
  dsimp only
  rw [List.map_map]; rfl

/-- **With both ways off this is step M41's finder**, for every request: the same reply, evidence and work. Step M41 counts the facts at the
beginning of the last round, and here they are counted at its end. -/
theorem find_off (hd : lim.dominance = false) (he : lim.evict = false) (ha : 2 * lim.facts ≤ lim.archive) :
    (find lim n gs).1 = .replied (M41Pair.find lim.old n gs).1 ∧ (find lim n gs).2.1.rounds = (M41Pair.find lim.old n gs).2.rounds ∧
      (find lim n gs).2.1.pivots = (M41Pair.find lim.old n gs).2.pivots := by
  have hw : M41Pair.find lim.old n gs = match first lim n gs with
      | (.stopped _, w) =>
        let (r, k, fuel, facts) := M41Pair.rounds lim.old n gs lim.rounds (lim.pivots - w.pivots) (initial gs).old
        (r, ⟨w.rounds + (lim.rounds - k), lim.pivots - fuel, facts⟩)
      | r => r := by rw [initial_old]; rfl
  rw [hw]
  unfold find after
  generalize first lim n gs = f
  obtain ⟨r, w⟩ := f
  cases r with
  | excluded | point => exact ⟨rfl, rfl, rfl⟩
  | stopped =>
    dsimp only
    obtain ⟨r, _, h1, h2⟩ := rounds_old (n := n) hd he ha lim.rounds (lim.pivots - w.pivots) (initial gs) initial_plain
    rw [h1, h2]
    exact ⟨rfl, rfl, rfl⟩

/-- **Step M30's answers stay**, with their evidence and their work, whatever is retired later. -/
theorem find_keeps (h : (first lim n gs).1.excludes = true ∨ (first lim n gs).1.solves = true) :
    find lim n gs = (.replied (first lim n gs).1, (first lim n gs).2, none) := by
  unfold find
  generalize first lim n gs = r at h ⊢
  obtain ⟨r, w⟩ := r
  cases r with
  | excluded | point => rfl
  | stopped => cases h with | inl h => cases h | inr h => cases h

end Agreement

/-! ## What a reply says -/

section Request

variable {n : Nat} {gs : List Con}

def Found.excludes : Found n gs → Bool
  | .replied r => r.excludes
  | .archive => false

def Found.solves : Found n gs → Bool
  | .replied r => r.solves
  | .archive => false

theorem Found.unsolvable {f : Found n gs} (h : f.excludes = true) (y : List Nat) : ¬ Sol gs y := match f, h with
  | .replied _, h => Reply.unsolvable h y

theorem Found.solvable {f : Found n gs} (h : f.solves = true) : ∃ y : List Nat, y.length = n ∧ Sol gs y := match f, h with
  | .replied _, h => Reply.solvable h

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {lim : Limits}

/-- The finder on the guards of a request, for any value. -/
def seek (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) : Found (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 × Work × Option State := find lim _ _

/-- The finder on the rows of one requested value. -/
def seekValue (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Found (valueSystem ρ e v).1 (valueSystem ρ e v).2 × Work × Option State := find lim _ _

/-- **An exclusion is one of the original term**, whatever was retired on the way. -/
theorem seek_excl (h : (seek lim ρ e).1.excludes = true) : Cleap.Bridge.AbsRules.Excl ρ e := fun _ hv hd =>
  let ⟨y, _, hy⟩ := system_sol (Under.zero ρ) hv hd
  Found.unsolvable h y hy

theorem seekValue_excl (h : (seekValue lim ρ e v).1.excludes = true) (hv : Total v) : ¬ Derives ρ e v := fun hd =>
  let ⟨y, _, hy⟩ := valueSystem_sol hv hd
  Found.unsolvable h y hy

/-- **A point is a result**, in the grammar of step M26. -/
theorem seek_result (hg : Cleap.Bridge.M26Answer.Evaluable ρ e = true) (h : (seek lim ρ e).1.solves = true) : ∃ v, Total v ∧ Derives ρ e v :=
  (Cleap.Bridge.M26Answer.result_iff_rows hg).mpr (Found.solvable h)

end Request

end Cleap.Bridge.M51Retire
