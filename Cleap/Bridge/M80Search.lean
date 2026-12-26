import Cleap.Bridge.M80Support

/-!
# Cleap.Bridge.M80Search: step M51's finder, where a fact may also retire because of several others (step M80, an experiment)

doc/TASK-LEAN-AFTER-754.md M80; doc/reports/REPORT-M80.md. The rounds are those of step M51 with dominance. After each round the facts are looked at once more: can the simplex method
derive one from the others that are active? If so, it retires, with the certificate that comes out. **The search isn't trusted**: `Cert.make?` checks each certificate, and an
exclusion still comes from `M30Bound.accept` alone. No rule, table or command reads this module.

* `Policy`: `pairs` is step M51's finder (`loop_pairs`). `joint` looks at all active facts after a round. `later` leaves the facts that came in this round alone, since the next
  round divides each fact, and what follows from a fact may no longer follow from its division.
* `Run`: a state of the search. **Its type holds that step M23's check accepts the archive, that every fact that was ever active is saved there, and that a trail leads from each to the
  active ones.**
* `plain`: step M51's finder without repeated work, the baseline for times (`plain_same`).
* `round`: a round of step M51 that also lists the facts that come (`round_same`), so that none is missing on the trail, even if it goes again within the round. For each that goes, one
  fact at the end implies it (`Logged.over`). So these retirements get their certificates without a search.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M80Search

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (implied Tab start Reply Work Src.key lowest cuts tryPoint)
open Cleap.Bridge.M41Pair (Direction directions objective common)
open Cleap.Bridge.M51Retire hiding Limits find Done seek seekValue seek_excl seekValue_excl seek_result
open Cleap.Bridge.M80Support

inductive Policy where
  /-- Only what one new fact implies, as in step M51. -/
  | pairs
  /-- After each round, every fact that the others imply. -/
  | joint
  /-- The same, for facts that were there when the round began. -/
  | later
  deriving DecidableEq, Repr

structure Limits where
  rounds : Nat := 8
  /-- Steps of the simplex method in the rounds. -/
  pivots : Nat := 2000
  /-- Active facts, the guards among them. -/
  facts : Nat := 60
  /-- Lines of the archive. -/
  archive : Nat := 1000
  /-- Steps of the simplex method for the search for certificates, the vain ones included. -/
  probes : Nat := 2000
  policy : Policy := .joint

/-- For step M51's rounds. -/
def Limits.old (lim : Limits) : M51Retire.Limits :=
  { rounds := lim.rounds, pivots := lim.pivots, facts := lim.facts, archive := lim.archive, dominance := true, evict := false }

/-! ## What a round leaves of the earlier facts -/

section Over

variable {lim : M51Retire.Limits} {n : Nat} {gs : List Con}

def names (st : State) : List Named := st.facts.map Fact.pair

theorem Good.saved {st : State} (h : Good n gs st) : ∀ a ∈ names st, Saved n gs st.lines a := fun a ha => by
  obtain ⟨f, hf, e⟩ := List.mem_map.mp ha; cases e; exact h.live f hf

theorem Good.wide {st : State} (h : Good n gs st) : ∀ a ∈ names st, Wide n a := fun a ha => (Good.saved h a ha).wide h.checked

theorem implied_self (r : Row) : implied r r = true := (implied_iff rfl).mpr fun _ => Int.le_refl _

theorem implied_trans {a b c : Named} (ha : Wide n a) (hb : Wide n b) (hc : Wide n c) (h1 : implied a.2 b.2 = true) (h2 : implied b.2 c.2 = true) :
    implied a.2 c.2 = true :=
  (implied_iff (ha.trans hc.symm)).mpr fun o => Int.le_trans ((implied_iff (ha.trans hb.symm)).mp h1 o) ((implied_iff (hb.trans hc.symm)).mp h2 o)

/-- Each of these facts is there, or another one implies it. -/
def Over (before now : List Named) : Prop := ∀ a ∈ before, ∃ b ∈ now, implied a.2 b.2 = true

theorem room_off (he : lim.evict = false) {fs left : List Fact} {out : Nat} (h : M51Retire.room lim fs = some (left, out)) : left = fs := by
  unfold M51Retire.room at h
  rw [he] at h
  split at h
  · cases h; rfl
  · cases h

theorem add_over (he : lim.evict = false) (st : State) (ps : List (Int × Src)) (d : Row → Nat) : Over (names st) (names (st.add lim n gs ps d)) := by
  have same : Over (names st) (names st) := fun a ha => ⟨a, ha, implied_self _⟩
  unfold State.add
  split
  · exact same
  · rename_i lines s r _
    split
    · exact same
    · dsimp only
      split
      · exact same
      · rename_i left out hr
        split
        · exact same
        · have hl : left = if lim.dominance then undominated r st.facts else st.facts := room_off he hr
          intro a ha
          obtain ⟨f, hf, e⟩ := List.mem_map.mp ha
          cases e
          unfold names
          dsimp only
          rw [List.map_append]
          by_cases hi : implied f.row r = true
          · exact ⟨_, List.mem_append_right _ (.head _), hi⟩
          · refine ⟨f.pair, List.mem_append_left _ (List.mem_map.mpr ⟨f, ?_, rfl⟩), implied_self _⟩
            rw [hl]
            split
            · exact List.mem_filter.mpr ⟨hf, by rw [Bool.eq_false_iff.mpr hi]; rfl⟩
            · exact hf

theorem touch_names (st : State) (ps : List (Int × Src)) : names (st.touch ps) = names st := by
  unfold names State.touch
  dsimp only
  rw [List.map_map]
  refine List.map_congr_left fun f _ => ?_
  show Fact.pair (if _ then _ else _) = _
  split <;> rfl

/-- **What `add` does to the facts**: nothing, or one more, after some of those from before. Then the count goes up by one. -/
theorem add_one (st : State) (ps : List (Int × Src)) (d : Row → Nat) :
    ((st.add lim n gs ps d).added = st.added ∧ names (st.add lim n gs ps d) = names st) ∨
    ∃ a left, (st.add lim n gs ps d).added = st.added + 1 ∧ (st.add lim n gs ps d).facts.getLast?.map Fact.pair = some a ∧
      names (st.add lim n gs ps d) = left ++ [a] ∧ ∀ b ∈ left, b ∈ names st := by
  unfold State.add
  split
  · exact .inl ⟨rfl, rfl⟩
  · split
    · exact .inl ⟨rfl, rfl⟩
    · dsimp only
      split
      · exact .inl ⟨rfl, rfl⟩
      · rename_i left out hr
        split
        · exact .inl ⟨rfl, rfl⟩
        · refine .inr ⟨_, left.map Fact.pair, rfl, by rw [List.getLast?_concat]; rfl, List.map_append, fun b hb => ?_⟩
          obtain ⟨f, hf, e⟩ := List.mem_map.mp hb
          exact List.mem_map.mpr ⟨f, kept_mem f ((room_spec hr).1 f hf), e⟩

/-! ### A round that keeps a list of the facts that come

The state at the end of a round doesn't say which facts came, since one can go again within the round. The lines don't say it either: the fact `0 ≤ y` has none. -/

/-- **A state within a round, and the facts that came since its start**, also those that are gone again. The type holds that none is left out (`all`, `count`), that a fact there
implies each of them, and that each is saved. -/
structure Logged (n : Nat) (gs : List Con) (st₀ : State) where
  st : State
  log : List Named
  good : Good n gs st
  grows : ∃ more, st.lines = st₀.lines ++ more
  count : st.added = st₀.added + log.length
  all : ∀ a ∈ names st, a ∈ names st₀ ∨ a ∈ log
  over : Over (names st₀ ++ log) (names st)
  saved : ∀ a ∈ log, Saved n gs st.lines a

theorem add_lines {st : State} (h : Good n gs st) (ps : List (Int × Src)) (d : Row → Nat) : ∃ more, (st.add lim n gs ps d).lines = st.lines ++ more := by
  rcases add_cases (lim := lim) (n := n) (gs := gs) st ps d with ⟨e, _, _⟩ | ⟨_, _, _, _, hp, _, _, _, e, _⟩
  · exact ⟨[], e.trans (List.append_nil _).symm⟩
  · obtain ⟨more, e'⟩ := (propose_checked h.checked hp).2.2.1
    exact ⟨more, e.trans e'⟩

theorem saved_grown {ls ls' : List Line} (h : ∃ more, ls' = ls ++ more) {a : Named} (ha : Saved n gs ls a) : Saved n gs ls' a := by
  obtain ⟨more, e⟩ := h
  show M23Round.find n gs ls' ls'.length a.1 = _
  rw [e]
  exact find_grown (by rw [List.length_append]; exact Nat.le_add_right _ _) ha

theorem over_trans {xs ys zs : List Named} (hx : ∀ a ∈ xs, Wide n a) (hy : ∀ a ∈ ys, Wide n a) (hz : ∀ a ∈ zs, Wide n a) (h1 : Over xs ys) (h2 : Over ys zs) :
    Over xs zs := fun a ha =>
  let ⟨b, hb, h1⟩ := h1 a ha
  let ⟨c, hc, h2⟩ := h2 b hb
  ⟨c, hc, implied_trans (hx a ha) (hy b hb) (hz c hc) h1 h2⟩

namespace Logged

variable {st₀ : State}

def start (h : Good n gs st₀) : Logged n gs st₀ :=
  ⟨st₀, [], h, ⟨[], (List.append_nil _).symm⟩, rfl, fun _ => .inl, fun a ha => ⟨a, (List.mem_append.mp ha).resolve_right List.not_mem_nil, implied_self _⟩, nofun⟩

theorem wide (s : Logged n gs st₀) (h : Good n gs st₀) : ∀ a ∈ names st₀ ++ s.log, Wide n a := fun a ha =>
  (List.mem_append.mp ha).elim (Good.wide h a) fun ha => (s.saved a ha).wide s.good.checked

def touch (s : Logged n gs st₀) (ps : List (Int × Src)) : Logged n gs st₀ :=
  ⟨s.st.touch ps, s.log, (good_kept (lim := {})).touch s.st ps s.good, s.grows, s.count, touch_names s.st ps ▸ s.all, touch_names s.st ps ▸ s.over, s.saved⟩

def add (s : Logged n gs st₀) (h : Good n gs st₀) (he : lim.evict = false) (ps : List (Int × Src)) (d : Row → Nat) : Logged n gs st₀ :=
  let st := s.st.add lim n gs ps d
  have good : Good n gs st := good_kept.add s.st ps d s.good
  have lines : ∃ more, st.lines = s.st.lines ++ more := add_lines s.good ps d
  have grows : ∃ more, st.lines = st₀.lines ++ more := by
    obtain ⟨m1, e1⟩ := s.grows; obtain ⟨m2, e2⟩ := lines
    exact ⟨m1 ++ m2, by rw [e2, e1, List.append_assoc]⟩
  have over : Over (names st₀ ++ s.log) (names st) := over_trans (s.wide h) (Good.wide s.good) (Good.wide good) s.over (add_over he s.st ps d)
  if hn : st.added = s.st.added then
    have same : names st = names s.st := (add_one s.st ps d).elim And.right fun ⟨_, _, h, _⟩ => absurd (h.symm.trans hn) (Nat.succ_ne_self _)
    ⟨st, s.log, good, grows, hn.trans s.count, same ▸ s.all, over, fun a ha => saved_grown lines (s.saved a ha)⟩
  else
    let new := (st.facts.getLast?.map Fact.pair).toList
    have one : ∃ a left, st.added = s.st.added + 1 ∧ new = [a] ∧ names st = left ++ [a] ∧ ∀ b ∈ left, b ∈ names s.st :=
      (add_one s.st ps d).elim (fun h => absurd h.1 hn) fun ⟨a, left, h1, h2, h3, h4⟩ => ⟨a, left, h1, congrArg Option.toList h2, h3, h4⟩
    ⟨st, new ++ s.log, good, grows, by
      obtain ⟨a, left, h1, h2, -, -⟩ := one
      rw [h1, h2, s.count]; rfl, by
      obtain ⟨a, left, -, h2, h3, h4⟩ := one
      intro b hb
      rw [h2]
      rw [h3] at hb
      rcases List.mem_append.mp hb with hb | hb
      · exact (s.all b (h4 b hb)).imp id (List.mem_cons_of_mem _)
      · exact .inr (List.mem_singleton.mp hb ▸ .head _), by
      obtain ⟨a, left, -, h2, h3, -⟩ := one
      intro b hb
      rw [h2] at hb
      rcases List.mem_append.mp hb with hb | hb
      · exact over b (List.mem_append_left _ hb)
      · cases hb with
        | head => exact ⟨_, h3 ▸ List.mem_append_right _ (.head _), implied_self _⟩
        | tail _ hb => exact over b (List.mem_append_right _ hb), by
      obtain ⟨a, left, -, h2, h3, -⟩ := one
      intro b hb
      rw [h2] at hb
      cases hb with
      | head => exact Good.saved good _ (h3 ▸ List.mem_append_right _ (.head _))
      | tail _ hb => exact saved_grown lines (s.saved b hb)⟩

theorem add_st (s : Logged n gs st₀) (h : Good n gs st₀) (he : lim.evict = false) (ps : List (Int × Src)) (d : Row → Nat) :
    (s.add h he ps d).st = s.st.add lim n gs ps d := by
  unfold add
  dsimp only
  split <;> rfl

variable (h : Good n gs st₀) (he : lim.evict = false)

/-- `M51Retire.bounds` with the list. -/
def bounds : List Nat → Nat → Tab → Logged n gs st₀ → Option (Reply n gs) × Nat × Logged n gs st₀
  | [], fuel, _, s => (none, fuel, s)
  | j :: js, fuel, t, s =>
    let next := fun (t : Tab) (s : Logged n gs st₀) (fuel : Nat) => match (t.corner n).bind (tryPoint n gs) with
      | some r => (some r, fuel, s)
      | none => bounds js fuel t s
    match t.bound j fuel with
    | (.spent, fuel) => (some (.stopped .pivots), fuel, s)
    | (.unbounded t, fuel) => next t s fuel
    | (.bounded t r, fuel) => next t ((s.touch (t.parts r)).add h he (lowest (t.parts r)) fun row => (row.1.getD j 0).toNat) fuel

/-- `M51Retire.sums` with the list. -/
def sums : List Direction → Nat → Tab → Logged n gs st₀ → Option (Reply n gs) × Nat × Logged n gs st₀
  | [], fuel, _, s => (none, fuel, s)
  | dir :: dirs, fuel, t, s =>
    let next := fun (t : Tab) (s : Logged n gs st₀) (fuel : Nat) =>
      let t := { t with eqns := t.eqns.filter (·.owner != .unknown n) }
      match (t.corner n).bind (tryPoint n gs) with
      | some r => (some r, fuel, s)
      | none => sums dirs fuel t s
    match ({ t with eqns := t.eqns ++ [objective n t dir] } : Tab).bound n fuel with
    | (.spent, fuel) => (some (.stopped .pivots), fuel, s)
    | (.unbounded t, fuel) => next t s fuel
    | (.bounded t r, fuel) => next t ((s.touch (t.parts r)).add h he (lowest (t.parts r)) common) fuel

def divide (cs : List (List (Int × Src) × Nat)) (s : Logged n gs st₀) : Logged n gs st₀ := cs.foldl (fun s (parts, d) => s.add h he parts fun _ => d) s

/-- Without the list. -/
def plain (r : Option (Reply n gs) × Nat × Logged n gs st₀) : Option (Reply n gs) × Nat × State := (r.1, r.2.1, r.2.2.st)

theorem bounds_same : ∀ (js : List Nat) (fuel : Nat) (t : Tab) (s : Logged n gs st₀), plain (bounds h he js fuel t s) = M51Retire.bounds lim n gs js fuel t s.st
  | [], _, _, _ => rfl
  | j :: js, fuel, t, s => by
    unfold bounds M51Retire.bounds
    dsimp only
    generalize t.bound j fuel = b
    obtain ⟨b, fuel⟩ := b
    cases b with
    | spent => rfl
    | unbounded t' =>
      dsimp only
      generalize (t'.corner n).bind (tryPoint n gs) = p
      cases p with
      | some r => rfl
      | none => exact bounds_same js _ _ _
    | bounded t' r =>
      dsimp only
      generalize (t'.corner n).bind (tryPoint n gs) = p
      cases p with
      | some r => exact congrArg (fun st => (some _, fuel, st)) (add_st _ h he _ _)
      | none => exact (bounds_same js ..).trans (congrArg (M51Retire.bounds lim n gs js fuel _) (add_st _ h he _ _))

theorem sums_same : ∀ (ds : List Direction) (fuel : Nat) (t : Tab) (s : Logged n gs st₀), plain (sums h he ds fuel t s) = M51Retire.sums lim n gs ds fuel t s.st
  | [], _, _, _ => rfl
  | dir :: ds, fuel, t, s => by
    unfold sums M51Retire.sums
    dsimp only
    generalize ({ t with eqns := t.eqns ++ [objective n t dir] } : Tab).bound n fuel = b
    obtain ⟨b, fuel⟩ := b
    cases b with
    | spent => rfl
    | unbounded t' =>
      dsimp only
      generalize (({ t' with eqns := t'.eqns.filter (·.owner != .unknown n) } : Tab).corner n).bind (tryPoint n gs) = p
      cases p with
      | some r => rfl
      | none => exact sums_same ds _ _ _
    | bounded t' r =>
      dsimp only
      generalize (({ t' with eqns := t'.eqns.filter (·.owner != .unknown n) } : Tab).corner n).bind (tryPoint n gs) = p
      cases p with
      | some r => exact congrArg (fun st => (some _, fuel, st)) (add_st _ h he _ _)
      | none => exact (sums_same ds ..).trans (congrArg (M51Retire.sums lim n gs ds fuel _) (add_st _ h he _ _))

theorem divide_same : ∀ (cs : List (List (Int × Src) × Nat)) (s : Logged n gs st₀),
    (divide h he cs s).st = cs.foldl (fun st (parts, d) => st.add lim n gs parts fun _ => d) s.st
  | [], _ => rfl
  | (ps, d) :: cs, s => (divide_same cs (s.add h he ps fun _ => d)).trans (by rw [add_st]; rfl)

end Logged

/-- The end of one round, with the facts that came. -/
structure Round (n : Nat) (gs : List Con) (st₀ : State) where
  found : Found n gs
  rounds : Nat
  pivots : Nat
  last : Logged n gs st₀

/-- **One round of step M51**, with the list of the facts that came (`round_same`). -/
def round (lim : M51Retire.Limits) (he : lim.evict = false) (fuel : Nat) (st : State) (h : Good n gs st) : Round n gs st :=
  let s := Logged.start h
  match (start n (st.facts.map Fact.pair)).settle fuel with
  | (.spent, fuel) => ⟨.replied (.stopped .pivots), 1, fuel, s⟩
  | (.clash t r, fuel) =>
    let reply := match M30Bound.push n gs st.lines (.sum (lowest ((t.den, r.owner) :: t.parts r))) with
      | some (lines, s, _) => M30Bound.accept n gs (M30Bound.pruned ⟨lines, s⟩)
      | none => .stopped (.refused none)
    ⟨.replied reply, 1, fuel, s⟩
  | (.reached t, fuel) => match (t.corner n).bind (tryPoint n gs) with
    | some r => ⟨.replied r, 1, fuel, s⟩
    | none => match Logged.bounds h he (List.range n) fuel t s with
      | (some r, fuel, s) => ⟨.replied r, 1, fuel, s⟩
      | (none, fuel, s) => match Logged.sums h he (directions {} n) fuel t s with
        | (some r, fuel, s) => ⟨.replied r, 1, fuel, s⟩
        | (none, fuel, s) =>
          let s := Logged.divide h he (cuts (st.facts.map Fact.pair)) s
          if s.st.added = st.added then ⟨quiet n gs s.st, 1, fuel, s⟩ else ⟨.replied (.stopped .rounds), 0, fuel, s⟩

/-- **The list changes nothing.** -/
theorem round_same (he : lim.evict = false) (fuel : Nat) (st : State) (h : Good n gs st) :
    let r := round lim he fuel st h
    M51Retire.rounds lim n gs 1 fuel st = ⟨r.found, r.rounds, r.pivots, r.last.st⟩ := by
  unfold round
  rw [M51Retire.rounds]
  dsimp only
  generalize (start n (st.facts.map Fact.pair)).settle fuel = c
  obtain ⟨c, fuel'⟩ := c
  cases c with
  | spent => rfl
  | clash t r => rfl
  | reached t =>
    dsimp only
    generalize (t.corner n).bind (tryPoint n gs) = p
    cases p with
    | some r => rfl
    | none =>
      have hb := Logged.bounds_same h he (List.range n) fuel' t (Logged.start h)
      rw [show (Logged.start h).st = st from rfl] at hb
      rw [← hb]
      generalize Logged.bounds h he (List.range n) fuel' t (Logged.start h) = b
      obtain ⟨b1, b2, b3⟩ := b
      cases b1 with
      | some r => rfl
      | none =>
        dsimp only [Logged.plain]
        have hs := Logged.sums_same h he (directions {} n) b2 t b3
        rw [← hs]
        generalize Logged.sums h he (directions {} n) b2 t b3 = c
        obtain ⟨c1, c2, c3⟩ := c
        cases c1 with
        | some r => rfl
        | none =>
          dsimp only [Logged.plain]
          rw [← Logged.divide_same h he]
          split <;> rfl

/-- The first fact that implies this one. -/
def first_over (a : Named) : (bs : List Named) → (∃ b ∈ bs, implied a.2 b.2 = true) → { b : Named // b ∈ bs ∧ implied a.2 b.2 = true }
  | [], h => absurd h fun ⟨_, hb, _⟩ => List.not_mem_nil hb
  | b :: bs, h => if e : implied a.2 b.2 = true then ⟨b, .head _, e⟩ else
    let ⟨c, hc, h⟩ := first_over a bs <| let ⟨c, hc, h⟩ := h; (List.mem_cons.mp hc).elim (fun e' => absurd (e' ▸ h) e) fun hc => ⟨c, hc, h⟩
    ⟨c, .tail _ hc, h⟩

end Over

/-! ## States of the search -/

/-- **A state of step M51's search with its trail.** -/
structure Run (n : Nat) (gs : List Con) where
  st : State
  good : Good n gs st
  trail : Trail n (names st)
  saved : ∀ a ∈ trail.ever, Saved n gs st.lines a

namespace Run

variable {n : Nat} {gs : List Con}

def store (r : Run n gs) : Store n gs := ⟨r.st.lines, r.good.checked, names r.st, r.trail, r.saved⟩

def initial (gs : List Con) (hw : ∀ c ∈ gs, c.cs.length = n) : Run n gs :=
  have h := initial_good hw
  ⟨M51Retire.initial gs, h, .start _ (Good.wide h), Good.saved h⟩

/-- After a round of step M51. The facts that one new fact implies go, each with that one as its certificate, and those that came and went within the round are recorded with them. -/
def after (r : Run n gs) (s : Logged n gs r.st) : Run n gs :=
  let now := names s.st
  let left := (names r.st ++ s.log).filter (· ∉ now)
  have over : ∀ a ∈ left, Wide n a ∧ ∃ b ∈ now, implied a.2 b.2 = true := fun a h =>
    have h := (List.mem_filter.mp h).1
    ⟨s.wide r.good a h, s.over a h⟩
  let gone : List (Gone n now) := left.attach.map fun ⟨a, h⟩ =>
    let ⟨_, hb, hi⟩ := first_over a now (over a h).2
    ⟨a, Cert.single hi (over a h).1 (Good.wide s.good _ hb) hb⟩
  have goneLeft : gone.map (·.fact) = left := by
    show List.map _ (List.map _ _) = _
    rw [List.map_map]; exact List.attach_map_subtype_val left
  have old : ∀ a ∈ r.trail.ever, Saved n gs s.st.lines a := fun a ha => saved_grown s.grows (r.saved a ha)
  ⟨s.st, s.good, .step r.trail (Good.wide s.good) gone fun a ha => if h : a ∈ now then .inl h else .inr <| by
      rw [goneLeft]; exact List.mem_filter.mpr ⟨List.mem_append_left _ ha, decide_eq_true h⟩,
    fun a ha => (Trail.mem_step.mp ha).elim (Good.saved s.good a) fun ha => ha.elim (fun ha =>
      (List.mem_append.mp (List.mem_filter.mp (goneLeft ▸ ha)).1).elim (fun ha => old a (r.trail.active_ever a ha)) (s.saved a)) (old a)⟩

/-- **The trail names each fact that came in the round**, also one that is gone at its end. -/
theorem after_all (r : Run n gs) (s : Logged n gs r.st) : ∀ a ∈ s.log, a ∈ (r.after s).trail.ever := fun a ha => by
  refine Trail.mem_step.mpr ?_
  by_cases h : a ∈ names s.st
  · exact .inl h
  · refine .inr (.inl ?_)
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨⟨a, List.mem_filter.mpr ⟨List.mem_append_right _ ha, decide_eq_true h⟩⟩, List.mem_attach .., rfl⟩, rfl⟩

/-- The state without these facts of the search. -/
def drop (st : State) (f : Named) : State := { st with facts := st.facts.filter (·.pair ≠ f) }

theorem mem_drop {st : State} {f a : Named} : a ∈ names (drop st f) ↔ a ∈ names st ∧ a ≠ f := by
  constructor
  · intro h
    obtain ⟨g, hg, e⟩ := List.mem_map.mp h
    cases e
    exact ⟨List.mem_map.mpr ⟨g, (List.mem_filter.mp hg).1, rfl⟩, of_decide_eq_true (List.mem_filter.mp hg).2⟩
  · rintro ⟨h, hn⟩
    obtain ⟨g, hg, e⟩ := List.mem_map.mp h
    cases e
    exact List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hg, decide_eq_true hn⟩, rfl⟩

/-- One fact retires, with a certificate over the others. Its line stays. -/
def retire (r : Run n gs) (f : Named) (h : Saved n gs r.st.lines f) (c : Cert n f (names (drop r.st f))) : Run n gs where
  st := drop r.st f
  good := ⟨r.good.checked, fun g hg => r.good.live g (List.mem_filter.mp hg).1⟩
  trail := .step r.trail (fun a ha => Good.wide r.good a (mem_drop.mp ha).1) [⟨f, c⟩] fun a ha =>
    if e : a = f then .inr (e ▸ .head _) else .inl (mem_drop.mpr ⟨ha, e⟩)
  saved a ha := (Trail.mem_step.mp ha).elim (fun ha => Good.saved r.good a (mem_drop.mp ha).1) fun ha =>
    ha.elim (fun ha => by cases List.mem_singleton.mp ha; exact h) (r.saved a)

end Run

/-! ## The search for certificates -/

section Search

variable {n : Nat} {gs : List Con}

/-- A table at a corner of the other facts. Where the fact's slack isn't zero at the corner, its equation can be left out. Otherwise the others start anew. -/
def otherwise (n : Nat) (t : Tab) (others : List Named) (f : Named) (fuel : Nat) : Option Tab × Nat :=
  if t.eqns.any (·.owner == f.1) then (some { t with eqns := t.eqns.filter (·.owner != f.1) }, fuel) else
  match (start n others).settle fuel with
  | (.reached t, fuel) => (some t, fuel)
  | (_, fuel) => (none, fuel)

/-- **The most that the row can be where the others hold.** The equation there has the multipliers. Nothing is claimed for them. -/
def multipliers (n : Nat) (t : Tab) (others : List Named) (f : Named) (fuel : Nat) : Option (Nat × Parts) × Nat :=
  let row : Direction := f.2.1.zipIdx.filter (·.1 ≠ 0)
  match ({ t with eqns := t.eqns ++ [objective n t row] } : Tab).bound n fuel with
  | (.bounded t r, fuel) => (some (t.den.toNat, (t.parts r).filterMap fun (m, s) => (others.find? (·.1 == s)).map (m.toNat, ·)), fuel)
  | (_, fuel) => (none, fuel)

/-- **These facts, one after another**: each retires if the active others imply it. The table is at a corner of the active facts. With the steps that are left. -/
def thin (r : Run n gs) (t : Tab) (fuel : Nat) : List Named → Run n gs × Nat
  | [] => (r, fuel)
  | f :: fs =>
    if hf : f ∉ names r.st then thin r t fuel fs else
    have saved := Good.saved r.good f (Decidable.not_not.mp hf)
    let others := names (Run.drop r.st f)
    match otherwise n t others f fuel with
    | (none, fuel) => thin r t fuel fs
    | (some t', fuel) => match multipliers n t' others f fuel with
      | (none, fuel) => thin r t fuel fs
      | (some (times, parts), fuel) => match Cert.make? n f others times parts with
        | none => thin r t fuel fs
        | some c => thin (r.retire f saved c) t' fuel fs

/-- The facts that are looked at after a round. -/
def Policy.looks (p : Policy) (before now : List Named) : List Named := match p with
  | .pairs => []
  | .joint => now
  | .later => now.filter (· ∈ before)

/-- If the active facts contradict each other, the next round finds it, and nothing retires. -/
def Run.thinned (r : Run n gs) (looks : List Named) (fuel : Nat) : Run n gs × Nat := match (start n (names r.st)).settle fuel with
  | (.reached t, fuel) => thin r t fuel looks
  | (_, fuel) => (r, fuel)

structure Done (n : Nat) (gs : List Con) where
  found : Found n gs
  rounds : Nat
  pivots : Nat
  probes : Nat
  last : Run n gs

/-- Whether the limit of facts stopped a round. -/
def crowded : Found n gs → Bool
  | .replied (.stopped .facts) => true
  | _ => false

/-- **Step M51's rounds, one at a time, and what the policy does between them.** The search ends when a round and its retirements leave no row that wasn't there before. -/
def loop (lim : Limits) : Nat → Nat → Nat → Run n gs → Done n gs
  | 0, fuel, probes, r => ⟨.replied (.stopped .rounds), 0, fuel, probes, r⟩
  | k + 1, fuel, probes, r =>
    let d := round lim.old rfl fuel r.st r.good
    let next := r.after d.last
    if lim.policy = .pairs then
      if d.rounds = 0 then loop lim k d.pivots probes next else ⟨d.found, k + d.rounds, d.pivots, probes, next⟩
    else if d.rounds = 0 || crowded d.found then
      let t := next.thinned (lim.policy.looks (names r.st) (names next.st)) probes
      let old := r.trail.ever.map Prod.snd
      if (names t.1.st).any (fun a => !old.contains a.2) || (crowded d.found && t.1.st.facts.length < next.st.facts.length) then loop lim k d.pivots t.2 t.1
      else ⟨.replied (.stopped (if t.1.st.full then .facts else .closed)), k + 1, d.pivots, t.2, t.1⟩
    else ⟨d.found, k + 1, d.pivots, probes, next⟩

/-- What a search did. -/
structure Report (n : Nat) (gs : List Con) where
  found : Found n gs
  work : Work
  /-- Steps of the search for certificates. -/
  probes : Nat := 0
  /-- The state at the end, if step M30's finder had no answer. -/
  last : Option (Run n gs) := none

/-- **The finder**: step M30's, and the rounds with retiring where that stops. -/
def find (lim : Limits) (n : Nat) (gs : List Con) : Report n gs := match M51Retire.first lim.old n gs with
  | (.stopped w, work) =>
    if h : ∀ c ∈ gs, c.cs.length = n then
      let d := loop lim lim.rounds (lim.pivots - work.pivots) lim.probes (Run.initial gs h)
      { found := d.found, work := ⟨work.rounds + (lim.rounds - d.rounds), lim.pivots - d.pivots, d.last.st.facts.length⟩, probes := lim.probes - d.probes, last := some d.last }
    else { found := .replied (.stopped w), work }
  | (r, work) => { found := .replied r, work }

/-! ## Agreement with step M51 -/

/-- **One round, and then the others.** A round that goes on leaves none of its one round, and a reply leaves it. -/
theorem rounds_step (lim : M51Retire.Limits) (k fuel : Nat) (st : State) :
    M51Retire.rounds lim n gs (k + 1) fuel st =
      if (M51Retire.rounds lim n gs 1 fuel st).rounds = 0 then M51Retire.rounds lim n gs k (M51Retire.rounds lim n gs 1 fuel st).pivots (M51Retire.rounds lim n gs 1 fuel st).last
      else { M51Retire.rounds lim n gs 1 fuel st with rounds := k + (M51Retire.rounds lim n gs 1 fuel st).rounds } := by
  rw [M51Retire.rounds, M51Retire.rounds]
  split
  · rfl
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · dsimp only
          split
          · rfl
          · rfl

/-- **With the policy `pairs` this is step M51's finder with dominance**, for every state: the same reply, work and last state. -/
theorem loop_pairs {lim : Limits} (h : lim.policy = .pairs) : ∀ (k fuel probes : Nat) (r : Run n gs),
    let d := loop lim k fuel probes r
    M51Retire.rounds lim.old n gs k fuel r.st = ⟨d.found, d.rounds, d.pivots, d.last.st⟩ ∧ d.probes = probes
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | k + 1, fuel, probes, r => by
    dsimp only
    rw [rounds_step, round_same rfl fuel r.st r.good]
    unfold loop
    dsimp only
    rw [ite_eq_left h]
    split
    · exact loop_pairs h k _ probes (r.after _)
    · exact ⟨rfl, rfl⟩

/-- Step M51's finder, with step M30's search run once. `M51Retire.find` names that search several times, and the compiled code runs it again for some of them. So this one is the baseline for times. -/
def plain (lim : M51Retire.Limits) (n : Nat) (gs : List Con) : Found n gs × Work × Option State := match M51Retire.first lim n gs with
  | (.stopped _, w) =>
    let d := M51Retire.rounds lim n gs lim.rounds (lim.pivots - w.pivots) (M51Retire.initial gs)
    (d.found, ⟨w.rounds + (lim.rounds - d.rounds), lim.pivots - d.pivots, d.last.facts.length⟩, some d.last)
  | (r, w) => (.replied r, w, none)

theorem plain_same (lim : M51Retire.Limits) : plain lim n gs = M51Retire.find lim n gs := by
  unfold plain M51Retire.find M51Retire.after
  generalize M51Retire.first lim n gs = f
  obtain ⟨r, w⟩ := f
  cases r with
  | excluded | point | stopped => rfl

/-- **Step M30's answers stay**, with every policy. -/
theorem find_keeps {lim : Limits} (h : (M51Retire.first lim.old n gs).1.excludes = true ∨ (M51Retire.first lim.old n gs).1.solves = true) :
    find lim n gs = { found := .replied (M51Retire.first lim.old n gs).1, work := (M51Retire.first lim.old n gs).2 } := by
  unfold find
  generalize M51Retire.first lim.old n gs = r at h ⊢
  obtain ⟨r, w⟩ := r
  cases r with
  | excluded | point => rfl
  | stopped => cases h with | inl h => cases h | inr h => cases h

end Search

/-! ## What a reply says -/

section Requests

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {lim : Limits}

/-- The finder on the guards of a request, for any value. -/
def seek (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) : Report (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 := find lim _ _

/-- The finder on the rows of one requested value. -/
def seekValue (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Report (valueSystem ρ e v).1 (valueSystem ρ e v).2 := find lim _ _

/-- **An exclusion is one of the original term**, whatever retired on the way. -/
theorem seek_excl (h : (seek lim ρ e).found.excludes = true) : Cleap.Bridge.AbsRules.Excl ρ e := fun _ hv hd =>
  let ⟨y, _, hy⟩ := system_sol (Under.zero ρ) hv hd
  Found.unsolvable h y hy

theorem seekValue_excl (h : (seekValue lim ρ e v).found.excludes = true) (hv : Total v) : ¬ Derives ρ e v := fun hd =>
  let ⟨y, _, hy⟩ := valueSystem_sol hv hd
  Found.unsolvable h y hy

/-- **A point is a result**, in the grammar of step M26. -/
theorem seek_result (hg : Cleap.Bridge.M26Answer.Evaluable ρ e = true) (h : (seek lim ρ e).found.solves = true) : ∃ v, Total v ∧ Derives ρ e v :=
  (Cleap.Bridge.M26Answer.result_iff_rows hg).mpr (Found.solvable h)

end Requests

end Cleap.Bridge.M80Search
