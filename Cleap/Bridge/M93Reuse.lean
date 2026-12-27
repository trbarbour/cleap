import Cleap.Bridge.M93Store

/-!
# Cleap.Bridge.M93Reuse: step M83's finder with reuse of refused and completed sums (step M93, an experiment)

doc/TASK-LEAN-AFTER-811.md M93; doc/reports/REPORT-M93.md. Step M83 found that the second half of its search mostly meets the last sum that the first one refused.

* `Keep`: what a store holds: nothing, the refused sums, or all sums.
* `stocked`: step M83's search with a store. `stocked_follows`: **it goes the same way**, whatever the store holds.
* `repeats`: the first half ended at a contradiction in its **first round**, with at most half of the simplex steps. `later_repeats`: then the second half would meet the
  same table and the same last sum. So it isn't run.
* `find_same`: **the reply is step M83's**, for each way, all rows and all limits. `find_first`, `find_second`: so are the halves that were run.
* `skipped_work`: what step M83 reports as the work of a half that isn't run here.
* `seek_excl`, `seekValue_excl`, `seek_result`: what the answers say of the original term.

**A refusal alone isn't enough to stop.** In a later round the halves have other facts, and the second one can answer (`M93Tests`).
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M93Reuse

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (Tab start push pruned Corner)
open Cleap.Bridge.M66Find (needSum need)
open Cleap.Bridge.M83Sums
open Cleap.Bridge.M93Store

/-! ## A sum that is handed over -/

section Handed

variable (n : Nat) (gs : List Con)

/-- The sum before its division. One fact that is taken once isn't added up. -/
def summed (ls : List Line) (ps : List (Int × Src)) : Option (List Line × Src × Row) := match ps with
  | [(1, s)] => match M23Round.find n gs ls ls.length s with
    | .ok r => some (ls, s, r)
    | .error _ => none
  | _ => push n gs ls (.sum ps)

def divided (x : Option (List Line × Src × Row)) (d : Row → Nat) : Option (List Line × Src × Row) :=
  x.bind fun (ls, s, r) => if d r ≤ 1 then some (ls, s, r) else push n gs ls (.div (d r) s)

/-- A half that can be given its sums. `law`: given the right one it does what it does by itself. -/
structure Half (σ : Type) where
  engine : Engine σ
  put : σ → Place → List (Int × Src) → Option (List Line × Src × Row) → (Row → Nat) → σ
  law : ∀ a p ps d, engine.add a p ps d = put a p ps (summed n gs (engine.lines a) ps) d

def first (limit : Nat) (early : M63Joined.Early) : Half n gs M30Bound.State where
  engine := firstHalf n gs limit early
  put st _ _ x d := match divided n gs x d with
    | none => st
    | some (lines, s, r) =>
      if st.facts.any (M30Bound.implied r ·.2) then st
      else if limit ≤ st.facts.length then { st with full := true }
      else { st with lines, facts := st.facts ++ [(s, r)] }
  law _ _ _ _ := rfl

def second (lim : M51Retire.Limits) (early : M63Joined.Early) : Half n gs M51Retire.State where
  engine := secondHalf n gs lim early
  put st p ps x d :=
    let st := match p with | .cut _ => st | _ => st.touch ps
    match divided n gs x d with
    | none => st
    | some (lines, s, r) =>
      if st.facts.any (M30Bound.implied r ·.row) then st else
      let kept := if lim.dominance then M51Retire.undominated r st.facts else st.facts
      match M51Retire.room lim kept with
      | none => { st with full := true }
      | some (left, out) =>
        if lim.archive < lines.length then { st with spent := true } else
        { lines, facts := left ++ [⟨s, r, st.clock⟩], clock := st.clock + 1, added := st.added + 1,
          dominated := st.dominated + (st.facts.length - kept.length), evicted := st.evicted + out, peak := max st.peak (left.length + 1),
          full := st.full || out != 0, spent := st.spent }
  law _ p _ _ := by cases p <;> rfl

end Handed

/-! ## The search with a store -/

/-- What is kept for later. -/
inductive Keep where
  | nothing
  /-- Sums that were refused, in the rounds or at the end. Cuts are estimated from their fact, so they have nothing to gain. -/
  | refusals
  /-- All sums that were made, too. -/
  | sums
  deriving DecidableEq, Repr

def Keep.asks : Keep → Place → Bool
  | .nothing, _ | .refusals, .cut _ => false
  | _, _ => true

/-- How often the store was asked, and what it knew. Nothing depends on it. -/
structure Hits where
  asked : Nat := 0
  bits : Nat := 0
  rows : Nat := 0
  deriving DecidableEq, Repr

structure Stocked (σ : Type) (n : Nat) where
  held : Held σ
  store : Store n
  hits : Hits := {}

/-- What the store knows of a key, or nothing yet. -/
def known {n : Nat} (s : Store n) (k : Key) (i : Nat) : { e : Entry n // e.key = k } := (s.find? k i).getD ⟨Entry.empty n k, rfl⟩

section Search

variable {σ : Type} (n : Nat) (gs : List Con) (H : Half n gs σ) (keep : Keep) (limit : Option Nat)

/-- A sum is made from its key or taken from the store. **Its line in the archive names this half's own sources**, whoever made the sum. -/
def Stocked.make (a : Stocked σ n) (i : Nat) (e : Entry n) (p : Place) (ps : List (Int × Src)) (d : Row → Nat) : Stocked σ n :=
  let ⟨h, store, hits⟩ := a
  let ls := H.engine.lines h.st
  let r := e.says
  let held := { h with st := H.put h.st p ps (some (ls ++ [⟨.sum ps, r.1⟩], .line ls.length, r.1)) d }
  if e.row.isSome then ⟨held, store, { hits with rows := hits.rows + 1 }⟩
  else ⟨held, if keep = .sums then store.put i (e.withRow r) else store, hits⟩

def Stocked.add (a : Stocked σ n) (p : Place) (ps : List (Int × Src)) (d : Row → Nat) : Stocked σ n :=
  let plain := fun (_ : Unit) => { a with held := (gated H.engine n gs limit).add a.held p ps d }
  if keep.asks p = false then plain () else
  match ps with
  | [(1, _)] => plain ()
  | _ => match keyOf n gs (H.engine.lines a.held.st) ps with
    | none => plain ()
    | some k =>
      let i := a.store.place k
      let e := (known a.store k i).1
      let a := { a with hits := { a.hits with asked := a.hits.asked + 1 } }
      match limit, p with
      | none, _ => a.make n gs H keep i e p ps d
      | some limit, .cut c =>
        let w := estimate n gs (H.engine.lines a.held.st) (.cut c) ps
        if w ≤ limit then a.make n gs H keep i e p ps d
        else { a with held := { a.held with wide := a.held.wide <|> some ⟨p, w⟩, refused := a.held.refused + 1 } }
      | some limit, _ =>
        let w := e.need
        let a := { a with hits := { a.hits with bits := a.hits.bits + if e.bits.isSome then 1 else 0 } }
        if w.1 ≤ limit then a.make n gs H keep i (if keep = .sums then e.withBits w else e) p ps d
        else
          let ⟨h, store, hits⟩ := a
          ⟨{ h with wide := h.wide <|> some ⟨p, w.1⟩, refused := h.refused + 1 }, if e.bits.isSome then store else store.put i (e.withBits w), hits⟩

/-- Step M83's search of a half, with the store beside its state. -/
def stocked : Engine (Stocked σ n) where
  lines a := H.engine.lines a.held.st
  facts a := H.engine.facts a.held.st
  add a p ps d := a.add n gs H keep limit p ps d
  dirs := H.engine.dirs
  idle a := H.engine.idle a.held.st
  same a b := H.engine.same a.held.st b.held.st
  quiet a := H.engine.quiet a.held.st

end Search

section Same

variable {σ : Type} {n : Nat} {gs : List Con} {H : Half n gs σ} {keep : Keep} {limit : Option Nat}

theorem known_key {s : Store n} {k : Key} {i : Nat} : (known s k i).1.key = k := (known s k i).2

theorem make_held {a : Stocked σ n} {i : Nat} {e : Entry n} {p : Place} {ps : List (Int × Src)} {d : Row → Nat} {k : Key} (he : e.key = k)
    (hk : keyOf n gs (H.engine.lines a.held.st) ps = some k) (hs : ∀ s, ps ≠ [(1, s)]) :
    (a.make n gs H keep i e p ps d).held = { a.held with st := H.engine.add a.held.st p ps d } := by
  have h1 : summed n gs (H.engine.lines a.held.st) ps =
      some (H.engine.lines a.held.st ++ [⟨.sum ps, e.says.1⟩], .line (H.engine.lines a.held.st).length, e.says.1) := by
    have h2 : push n gs (H.engine.lines a.held.st) (.sum ps) =
        some (H.engine.lines a.held.st ++ [⟨.sum ps, e.says.1⟩], .line (H.engine.lines a.held.st).length, e.says.1) := by
      unfold push derive
      dsimp only
      rw [(keyOf_says hk).1, e.says.2, he]
    unfold summed
    split
    · exact absurd rfl (hs _)
    · exact h2
  rw [H.law, h1]
  unfold Stocked.make
  dsimp only
  split <;> rfl

theorem need_plain {ls : List Line} {ps : List (Int × Src)} {k : Key} (hk : keyOf n gs ls ps = some k) (hs : ∀ s, ps ≠ [(1, s)]) :
    need n gs ls ps = (k.loads n).bits ∧ needSum n gs ls ps = (k.loads n).bits := by
  have h : needSum n gs ls ps = (k.loads n).bits := by unfold needSum; rw [(keyOf_says hk).2]
  refine ⟨?_, h⟩
  unfold need
  split
  · exact absurd rfl (hs _)
  · exact h

/-- **One sum with the store is step M83's**, made or refused, for every store. -/
theorem add_held (a : Stocked σ n) (p : Place) (ps : List (Int × Src)) (d : Row → Nat) :
    (a.add n gs H keep limit p ps d).held = (gated H.engine n gs limit).add a.held p ps d := by
  unfold Stocked.add
  dsimp only
  split
  · rfl
  · split
    · rfl
    · rename_i hs
      have hs : ∀ s, ps ≠ [(1, s)] := fun s e => hs s e
      split
      · rfl
      · rename_i k hk
        unfold gated
        dsimp only
        split
        · exact make_held known_key hk hs
        · dsimp only
          split
          · exact make_held known_key hk hs
          · rfl
        · rename_i limit hp
          have hw : estimate n gs (H.engine.lines a.held.st) p ps = (known a.store k (a.store.place k)).1.need.1 := by
            rw [(known a.store k (a.store.place k)).1.need.2, known_key, ← (need_plain hk hs).1]
            unfold estimate
            split
            · exact absurd rfl (hp _)
            · rfl
          dsimp only
          rw [hw]
          split
          · exact make_held (by split <;> exact known_key) hk hs
          · rfl

theorem stocked_follows : Follows (stocked n gs H keep limit) (gated H.engine n gs limit) Stocked.held fun _ => True where
  add a p ps d _ := ⟨trivial, add_held a p ps d⟩
  facts _ := rfl
  dirs := rfl
  idle _ := rfl
  same _ _ := rfl
  quiet _ := rfl

/-- **The rounds with a store are step M83's**: the same end, the same work, the same refused sums. -/
theorem rounds_same (k fuel allow : Nat) (left : Option M63Joined.Left) (a : Stocked σ n) :
    ((stocked n gs H keep limit).rounds n gs k fuel allow left a).map Stocked.held = (gated H.engine n gs limit).rounds n gs k fuel allow left a.held :=
  (rounds_follows stocked_follows k fuel allow left a trivial).2.symm

end Same

/-! ## The last sum -/

section Last

variable {n : Nat} {gs : List Con}

/-- Step M83's end of a half. The store can know that its last sum needs too much. -/
def finishStocked (keep : Keep) (bits final : Option Nat) (ls : List Line) (s : Store n) (h : Hits) (m : Met n gs) : Closed n gs × Store n × Hits :=
  match keep, final, m with
  | .nothing, _, _ | _, none, _ => (finish bits final ls m, s, h)
  | _, some limit, .clash ps => match keyOf n gs ls ps with
    | none => (finish bits final ls m, s, h)
    | some k =>
      let i := s.place k
      let e := (known s k i).1
      let w := e.need
      let h := { h with asked := h.asked + 1, bits := h.bits + if e.bits.isSome then 1 else 0 }
      if w.1 ≤ limit then (match push n gs ls (.sum ps) with
        | some (ls, s, _) => replay n gs (both bits final) (pruned ⟨ls, s⟩)
        | none => .said (.replied (.stopped (.refused none))), s, h)
      else (.wide (.final w.1), if e.bits.isSome then s else s.put i (e.withBits w), h)
  | _, _, m => (finish bits final ls m, s, h)

theorem finish_same (keep : Keep) (bits final : Option Nat) (ls : List Line) (s : Store n) (h : Hits) (m : Met n gs) :
    (finishStocked keep bits final ls s h m).1 = finish bits final ls m := by
  unfold finishStocked
  split
  · rfl
  · rfl
  · split
    · rfl
    · rename_i ps _ _ k hk
      have hw : needSum n gs ls ps = (known s k (s.place k)).1.need.1 := by
        rw [(known s k (s.place k)).1.need.2, known_key]
        unfold needSum; rw [(keyOf_says hk).2]
      unfold finish
      dsimp only
      rw [hw]
      split <;> rfl
  · rfl

end Last

/-! ## A contradiction in the first round -/

section Repeat

variable {n : Nat} {gs : List Con}

/-- With an allowance that covers what was used, the simplex method ends in the same way. -/
theorem settle_spend : ∀ {f l : Nat} {t : Tab} {c : Corner}, t.settle f = (c, l) → (c = .spent → False) →
    l ≤ f ∧ ∀ g, f ≤ g + l → t.settle g = (c, g + l - f) := by
  intro f
  induction f with
  | zero =>
    intro l t c h hc
    unfold Tab.settle at h
    dsimp only at h
    split at h
    · rename_i h1
      cases h
      refine ⟨Nat.le_refl _, fun g _ => ?_⟩
      unfold Tab.settle; dsimp only; rw [h1]; rfl
    · rename_i h1
      split at h
      · rename_i h2
        cases h
        refine ⟨Nat.le_refl _, fun g _ => ?_⟩
        unfold Tab.settle; dsimp only; rw [h1]; dsimp only; rw [h2]; rfl
      · cases h; exact (hc rfl).elim
  | succ f ih =>
    intro l t c h hc
    unfold Tab.settle at h
    dsimp only at h
    split at h
    · rename_i h1
      cases h
      refine ⟨Nat.le_refl _, fun g _ => ?_⟩
      unfold Tab.settle; dsimp only; rw [h1]; dsimp only; rw [Nat.add_sub_cancel]
    · rename_i h1
      split at h
      · rename_i h2
        cases h
        refine ⟨Nat.le_refl _, fun g _ => ?_⟩
        unfold Tab.settle; dsimp only; rw [h1]; dsimp only; rw [h2]; dsimp only; rw [Nat.add_sub_cancel]
      · rename_i q h2
        obtain ⟨i1, i2⟩ := ih h hc
        refine ⟨Nat.le_succ_of_le i1, fun g hg => ?_⟩
        obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
        unfold Tab.settle; dsimp only; rw [h1]; dsimp only; rw [h2]; dsimp only
        rw [i2 g (by omega), show g + 1 + l - (f + 1) = g + l - f by omega]

theorem rounds_le {σ : Type} (E : Engine σ) : ∀ (k fuel allow : Nat) (left : Option M63Joined.Left) (a : σ), (E.rounds n gs k fuel allow left a).rounds ≤ k
  | 0, _, _, _, _ => Nat.le_refl _
  | k + 1, fuel, allow, left, a => by
    unfold Engine.rounds
    split
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · split
      · exact Nat.le_refl _
      · split
        · exact Nat.le_refl _
        · split
          · exact Nat.le_refl _
          · dsimp only
            split
            · exact Nat.le_refl _
            · exact Nat.le_succ_of_le (rounds_le E k _ _ _ _)

/-- **A contradiction with all rounds left was met in the first round**, in the table of the given facts. -/
theorem rounds_first {σ : Type} {E : Engine σ} {k fuel allow : Nat} {left : Option M63Joined.Left} {a : σ} {ps : List (Int × Src)}
    (h : (E.rounds n gs k fuel allow left a).met = .clash ps) (hr : (E.rounds n gs k fuel allow left a).rounds = k) :
    ∃ t r l k', k = k' + 1 ∧ (start n (E.facts a)).settle fuel = (.clash t r, l) ∧ ps = M30Bound.lowest ((t.den, r.owner) :: t.parts r) ∧
      E.rounds n gs k fuel allow left a = ⟨.clash ps, k, l, allow, left, a, a⟩ := by
  cases k with
  | zero => cases h
  | succ k =>
    unfold Engine.rounds at h hr ⊢
    generalize e : (start n (E.facts a)).settle fuel = c at h hr ⊢
    obtain ⟨c, l⟩ := c
    cases c with
    | spent => cases h
    | clash t r => cases h; exact ⟨t, r, l, k, rfl, rfl, rfl, rfl⟩
    | reached t =>
      exfalso
      dsimp only at h hr
      split at h
      · cases h
      · rename_i h1
        rw [h1] at hr
        dsimp only at h hr
        split at h
        · cases h
        · rename_i h2
          rw [h2] at hr
          dsimp only at h hr
          split at h
          · cases h
          · rename_i h3
            rw [h3] at hr
            dsimp only at h hr
            split at h
            · dsimp only at h
              cases q : E.quiet _ with
              | none => rw [q] at h; cases h
              | some => rw [q] at h; cases h
            · rename_i h4
              rw [ite_eq_right h4] at hr
              have := rounds_le (n := n) (gs := gs) E k
              exact absurd (hr ▸ this ..) (Nat.not_succ_le_self _)

/-- **Where the second half isn't run**: the first one met a contradiction in its first round, and there are as many steps left as it took. -/
def repeats (lim : Limits) (a : Part n gs M30Bound.State) : Bool := match a.ending.met with
  | .clash _ => a.ending.rounds = lim.rounds && lim.pivots - a.ending.pivots ≤ a.ending.pivots
  | _ => false

/-- **Then it would be the same again**: the same table, the same last sum, and the same end, made or refused. -/
theorem later_repeats {lim : Limits} (h : repeats lim (firstPart n gs lim) = true) :
    laterPart n gs lim (firstPart n gs lim) = ⟨(firstPart n gs lim).told, (firstPart n gs lim).ending.met, lim.rounds,
      (firstPart n gs lim).ending.pivots - (lim.pivots - (firstPart n gs lim).ending.pivots), lim.second.getD (firstPart n gs lim).ending.divisors, none,
      { st := M51Retire.initial gs }, { st := M51Retire.initial gs }⟩ ∧ (firstPart n gs lim).ending.last.wide = none := by
  unfold repeats at h
  split at h
  · rename_i ps hm
    have h := Bool.and_eq_true_iff.mp h
    have hr : (firstPart n gs lim).ending.rounds = lim.rounds := of_decide_eq_true h.1
    have hp : lim.pivots - (firstPart n gs lim).ending.pivots ≤ (firstPart n gs lim).ending.pivots := of_decide_eq_true h.2
    obtain ⟨t, r, l, k, hk, hs, hps, e⟩ := rounds_first (E := gated (firstHalf n gs lim.facts lim.early) n gs lim.bits) (a := { st := M46Allow.initial gs })
      (fuel := lim.pivots) (allow := lim.divisors) (left := none) (k := lim.rounds) hm hr
    have e1 : (firstPart n gs lim).ending = ⟨.clash ps, lim.rounds, l, lim.divisors, none, { st := M46Allow.initial gs }, { st := M46Allow.initial gs }⟩ := e
    have e2 : (firstPart n gs lim).told = finish lim.bits lim.final [] (.clash ps) := by
      show finish lim.bits lim.final (firstPart n gs lim).ending.enter.st.lines (firstPart n gs lim).ending.met = _
      rw [e1]; rfl
    rw [e1] at hp
    dsimp only at hp
    obtain ⟨h1, h2⟩ := settle_spend hs nofun
    refine ⟨?_, by rw [e1]⟩
    unfold laterPart laterRounds
    rw [e1, e2]
    dsimp only
    have e3 : lim.pivots - (lim.pivots - l) = l := by omega
    have hf : (gated (secondHalf n gs lim.joined.toLimits lim.early) n gs lim.bits).facts { st := M51Retire.initial gs } =
        (gated (firstHalf n gs lim.facts lim.early) n gs lim.bits).facts { st := M46Allow.initial gs } := by
      show (gs.zipIdx.map _).map _ = gs.zipIdx.map _
      rw [List.map_map]; rfl
    have h3 := h2 l (by omega)
    rw [show l + l - lim.pivots = l - (lim.pivots - l) by omega] at h3
    rw [e3, hk]
    unfold Engine.rounds
    rw [hf, h3, hps]
    rfl
  · cases h

end Repeat

/-! ## The finder -/

/-- A way: what the store keeps, how many buckets it has, and whether a repeated first round is left out. -/
structure Way where
  keep : Keep := .sums
  buckets : Nat := 256
  leave : Bool := true
  deriving DecidableEq, Repr

structure Result (n : Nat) (gs : List Con) where
  found : Found n gs
  first : Part n gs M30Bound.State
  second : Option (Part n gs M51Retire.State)
  hits : Hits

section Finder

variable (n : Nat) (gs : List Con) (way : Way) (lim : Limits)

/-- A half with its store. -/
def half {σ : Type} (H : Half n gs σ) (pivots divisors : Nat) (a : Stocked σ n) : Part n gs σ × Store n × Hits :=
  let e := (stocked n gs H way.keep lim.bits).rounds n gs lim.rounds pivots divisors none a
  let x := finishStocked way.keep lim.bits lim.final (H.engine.lines e.enter.held.st) e.last.store e.last.hits e.met
  (⟨x.1, e.map Stocked.held⟩, x.2)

def opening : Part n gs M30Bound.State × Store n × Hits :=
  half n gs way lim (first n gs lim.facts lim.early) lim.pivots lim.divisors ⟨{ st := M46Allow.initial gs }, .empty n (if way.keep = .nothing then 0 else way.buckets), {}⟩

/-- The second half has the steps and divisors that the first one left, and its store. -/
def later (a : Part n gs M30Bound.State) (s : Store n) (h : Hits) : Part n gs M51Retire.State × Store n × Hits :=
  half n gs way lim (second n gs lim.toLimits lim.early) (lim.pivots - (lim.pivots - a.ending.pivots)) (lim.second.getD a.ending.divisors)
    ⟨{ st := M51Retire.initial gs }, s, h⟩

/-- **The finder.** -/
def find : Result n gs :=
  let (a, s, h) := opening n gs way lim
  if a.told.answers then ⟨conclude a.ending.last.wide none a.ending.left a.told, a, none, h⟩
  else if way.leave && repeats lim a then ⟨conclude none none none a.told, a, none, h⟩
  else
    let (b, _, h) := later n gs way lim a s h
    ⟨conclude a.ending.last.wide b.ending.last.wide b.ending.left b.told, a, some b, h⟩

end Finder

section Agreement

variable {n : Nat} {gs : List Con} {way : Way} {lim : Limits}

theorem half_same {σ : Type} {H : Half n gs σ} {pivots divisors : Nat} {a : Stocked σ n} :
    (half n gs way lim H pivots divisors a).1 =
      let e := (gated H.engine n gs lim.bits).rounds n gs lim.rounds pivots divisors none a.held
      ⟨finish lim.bits lim.final (H.engine.lines e.enter.st) e.met, e⟩ := by
  unfold half
  dsimp only
  rw [finish_same, ← rounds_same (keep := way.keep)]
  rfl

theorem opening_same : (opening n gs way lim).1 = firstPart n gs lim := half_same

theorem later_same (a : Part n gs M30Bound.State) (s : Store n) (h : Hits) : (later n gs way lim a s h).1 = laterPart n gs lim a := half_same

/-- **The reply is step M83's**, for every way, every request and all limits: with a store or without, and with the second half left out or not. -/
theorem find_same : (find n gs way lim).found = (M83Sums.find n gs lim).found := by
  unfold find M83Sums.find
  dsimp only
  rw [opening_same]
  split
  · rfl
  · split
    · rename_i h
      obtain ⟨h1, h2⟩ := later_repeats (Bool.and_eq_true_iff.mp h).2
      dsimp only
      rw [h1, h2]
    · dsimp only
      rw [later_same]

theorem find_first : (find n gs way lim).first = (M83Sums.find n gs lim).first := by
  unfold find M83Sums.find
  dsimp only
  rw [opening_same]
  split
  · rfl
  · split <;> rfl

/-- A half that is run is step M83's, with the same work and the same refused sums. -/
theorem find_second {b : Part n gs M51Retire.State} (h : (find n gs way lim).second = some b) : (M83Sums.find n gs lim).second = some b := by
  unfold find at h
  unfold M83Sums.find
  dsimp only at h ⊢
  rw [opening_same] at h
  split at h
  · cases h
  · rename_i ha
    rw [ite_eq_right ha]
    split at h
    · cases h
    · dsimp only at h
      rw [later_same] at h
      exact h

/-- **The work that isn't done.** Where the second half is left out, step M83 reports one more round for it, as many simplex steps as the first half took, and no
divisor. A client that charges by step M83's report adds these. -/
theorem skipped_work (h : repeats lim (firstPart n gs lim) = true) :
    (laterPart n gs lim (firstPart n gs lim)).ending.rounds = lim.rounds ∧
    (laterPart n gs lim (firstPart n gs lim)).ending.pivots + (lim.pivots - (firstPart n gs lim).ending.pivots) = (firstPart n gs lim).ending.pivots ∧
    (laterPart n gs lim (firstPart n gs lim)).ending.divisors = lim.second.getD (firstPart n gs lim).ending.divisors := by
  have hp : lim.pivots - (firstPart n gs lim).ending.pivots ≤ (firstPart n gs lim).ending.pivots := by
    unfold repeats at h
    split at h
    · exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
    · cases h
  rw [(later_repeats h).1]
  exact ⟨rfl, Nat.sub_add_cancel hp, rfl⟩

end Agreement

/-! ## What a reply says -/

section Request

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {way : Way} {lim : Limits}

def seek (way : Way) (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) := find (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 way lim

def seekValue (way : Way) (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) := find (valueSystem ρ e v).1 (valueSystem ρ e v).2 way lim

theorem seek_excl (h : (seek way lim ρ e).found.excludes = true) : Cleap.Bridge.AbsRules.Excl ρ e :=
  M83Sums.seek_excl (lim := lim) ((congrArg Found.excludes find_same).symm.trans h)

theorem seekValue_excl (h : (seekValue way lim ρ e v).found.excludes = true) (hv : Total v) : ¬ Derives ρ e v :=
  M83Sums.seekValue_excl (lim := lim) ((congrArg Found.excludes find_same).symm.trans h) hv

theorem seek_result (hg : Cleap.Bridge.M26Answer.Evaluable ρ e = true) (h : (seek way lim ρ e).found.solves = true) : ∃ v, Total v ∧ Derives ρ e v :=
  M83Sums.seek_result (lim := lim) hg ((congrArg Found.solves find_same).symm.trans h)

end Request

end Cleap.Bridge.M93Reuse
