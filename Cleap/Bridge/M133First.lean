import Cleap.Bridge.M119Retry

/-!
# Cleap.Bridge.M133First: is a divided row new, asked before or after its line of the archive is made (step M133, an experiment)

doc/TASK-LEAN-AFTER-1017.md M133; doc/reports/REPORT-M133.md. Step M51's finder divides every active fact by each number from 2 to its largest coefficient. It writes the lines of the
archive for the divided row, and only then asks if an active fact implies the row already. If so, the lines are thrown away. **No rule of the library and no table reads this module.**

* `Order`: the same work in another order. `line` makes the lines first, as step M51 does. `look` asks first. `twice` asks first and then calls step M51's `State.add`, which asks again.
* `place`: what happens to a new row. All orders have it in common, and so the room, the evictions and the limit of the archive too.
* `vain`: what `line` does for nothing: a copy of the whole archive with one or two lines more.
* **`rounds_same`: the reply, the evidence, the work of the simplex method, the archive and the facts are step M51's**, in each order. Nothing is remembered between two divisions.
* `resume_same`, `leave_same`: so it is after an edit of the guards, and after an active fact was left out.
-/

namespace Cleap.Bridge.M133First

open Cleap.Bridge.LeastPoint hiding Row room
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (implied push cuts tryPoint accept pruned lowest start)
open Cleap.Bridge.M41Pair (directions)
open Cleap.Bridge.M46Allow (cut cutsFrom largest cuts_cons)
open Cleap.Bridge.M51Retire hiding rounds
open Cleap.Bridge.M80Support (Wide Saved)
open Cleap.Bridge.M80Search (saved_grown)
open Cleap.Bridge.M119Retry (Edit edited edit_good leave leave_good cut_gives idle step Since since_refl since_kept)

variable {lim : Limits} {n : Nat} {gs : List Con}

/-! ## One division -/

/-- **When the question is asked.** -/
inductive Order where
  /-- After the lines are made. -/
  | line
  /-- Before. -/
  | look
  /-- Before, and again after. -/
  | twice
  deriving DecidableEq, Repr

/-- An active fact says as much. -/
def old (st : State) (r : Row) : Bool := st.facts.any (implied r ·.row)

/-- **A new row gets its place**, if there is room for it and for its lines. -/
def place (lim : Limits) (st : State) (lines : List Line) (s : Src) (r : Row) : State :=
  let kept := if lim.dominance then undominated r st.facts else st.facts
  match M51Retire.room lim kept with
  | none => { st with full := true }
  | some (left, out) =>
    if lim.archive < lines.length then { st with spent := true } else
    { lines, facts := left ++ [⟨s, r, st.clock⟩], clock := st.clock + 1, added := st.added + 1,
      dominated := st.dominated + (st.facts.length - kept.length), evicted := st.evicted + out, peak := max st.peak (left.length + 1),
      full := st.full || out != 0, spent := st.spent }

/-- Step M51's `State.add` is the question between the lines and the place. -/
theorem add_eq (st : State) (ps : List (Int × Src)) (d : Row → Nat) : st.add lim n gs ps d = match propose n gs st.lines ps d with
    | none => st
    | some (lines, s, r) => if old st r then st else place lim st lines s r := rfl

/-- **One division.** `line` and `look` do the same things in another order. The row that `look` asks about is worked out from the fact, without the archive. -/
def divideBy (o : Order) (lim : Limits) (n : Nat) (gs : List Con) (s : Src) (r : Row) (d : Nat) (st : State) : State := match o with
  | .line => match propose n gs st.lines (cut s r d).1 fun _ => d with
    | none => st
    | some (lines, s', q) => if old st q then st else place lim st lines s' q
  | .look => if old st (divide d r) then st else match propose n gs st.lines (cut s r d).1 fun _ => d with
    | none => st
    | some (lines, s', q) => place lim st lines s' q
  | .twice => if old st (divide d r) then st else st.add lim n gs (cut s r d).1 fun _ => d

/-- **The order changes nothing**: each gives what step M51 gives. -/
theorem divideBy_same {o : Order} {st : State} {s : Src} {r : Row} {d : Nat} (hs : Saved n gs st.lines (s, r)) (hw : Wide n (s, r)) (hd : 2 ≤ d) :
    divideBy o lim n gs s r d st = step lim n gs st (cut s r d) := by
  have he : ∀ h : old st (divide d r) = true, st = step lim n gs st (cut s r d) := fun h => (idle hs hw hd (List.any_eq_true.mp h)).symm
  cases o with
  | line => rfl
  | twice =>
    unfold divideBy; dsimp only
    split
    · rename_i h; exact he h
    · rfl
  | look =>
    unfold divideBy; dsimp only
    split
    · rename_i h; exact he h
    · rename_i h
      obtain ⟨_, _, e⟩ := cut_gives hs hw hd
      show _ = st.add lim n gs (cut s r d).1 fun _ => d
      rw [add_eq, e]
      exact (ite_eq_right h).symm

theorem push_more {ls ls' : List Line} {how : Rule} {s : Src} {r : Row} (e : push n gs ls how = some (ls', s, r)) : ∃ l, ls' = ls ++ [l] := by
  unfold push at e
  split at e
  · cases e; exact ⟨_, rfl⟩
  · cases e

/-- **What is made for nothing** when the row isn't new and the lines come first: the whole archive once more, with one line or two. -/
theorem vain {st : State} {s : Src} {r : Row} {d : Nat} (hs : Saved n gs st.lines (s, r)) (hw : Wide n (s, r)) (hd : 2 ≤ d) (h : old st (divide d r) = true) :
    divideBy .line lim n gs s r d st = st ∧
      ∃ more s', propose n gs st.lines (cut s r d).1 (fun _ => d) = some (st.lines ++ more, s', divide d r) ∧ (more.length = 1 ∨ more.length = 2) := by
  refine ⟨(divideBy_same hs hw hd).trans (idle hs hw hd (List.any_eq_true.mp h)), ?_⟩
  obtain ⟨ls, s', e⟩ := cut_gives hs hw hd
  rw [e]
  unfold propose at e
  dsimp only at e
  obtain ⟨⟨ls1, s1, t⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp e
  dsimp only at h2
  rw [ite_eq_right (by omega : ¬ d ≤ 1)] at h2
  obtain ⟨l2, rfl⟩ := push_more h2
  split at h1
  · split at h1
    · cases h1; exact ⟨[l2], s', rfl, .inl rfl⟩
    · cases h1
  · obtain ⟨l1, rfl⟩ := push_more h1
    exact ⟨[l1, l2], s', by rw [List.append_assoc]; rfl, .inr rfl⟩

/-! ## All divisions of a round -/

/-- The divisors of one fact, `todo` of them from `d` on. -/
def divisors (o : Order) (lim : Limits) (n : Nat) (gs : List Con) (s : Src) (r : Row) : (todo d : Nat) → State → State
  | 0, _, st => st
  | todo + 1, d, st => divisors o lim n gs s r todo (d + 1) (divideBy o lim n gs s r d st)

/-- Step M30's cuts of these facts. -/
def pass (o : Order) (lim : Limits) (n : Nat) (gs : List Con) : List (Src × Row) → State → State
  | [], st => st
  | (s, r) :: facts, st => pass o lim n gs facts (divisors o lim n gs s r (largest r - 1) 2 st)

theorem divisors_spec {o : Order} {st₀ : State} (h₀ : Good n gs st₀) {s : Src} {r : Row} (hs : Saved n gs st₀.lines (s, r)) (hw : Wide n (s, r)) :
    ∀ (todo d : Nat) (st : State), 2 ≤ d → Since n gs st₀ st →
      divisors o lim n gs s r todo d st = (cutsFrom s r d todo).foldl (step lim n gs) st ∧ Since n gs st₀ (divisors o lim n gs s r todo d st)
  | 0, _, _, _, hg => ⟨rfl, hg⟩
  | todo + 1, d, st, hd, hg => by
    have e : cutsFrom s r d (todo + 1) = cut s r d :: cutsFrom s r (d + 1) todo := by unfold cutsFrom; rw [List.range'_succ, List.map_cons]
    have h1 : divideBy o lim n gs s r d st = step lim n gs st (cut s r d) := divideBy_same (saved_grown hg.2.1 hs) hw hd
    unfold divisors
    rw [e, List.foldl_cons, h1]
    exact divisors_spec h₀ hs hw todo (d + 1) _ (by omega) ((since_kept h₀).add st _ _ hg)

/-- **The divisions of a round, in each order, give the state of step M51.** -/
theorem pass_spec {o : Order} {st₀ : State} (h₀ : Good n gs st₀) : ∀ (facts : List (Src × Row)) (st : State), (∀ a ∈ facts, Saved n gs st₀.lines a) → Since n gs st₀ st →
    pass o lim n gs facts st = (cuts facts).foldl (step lim n gs) st ∧ Since n gs st₀ (pass o lim n gs facts st)
  | [], _, _, hg => ⟨rfl, hg⟩
  | (s, r) :: facts, st, hs, hg => by
    have hsr := hs _ (.head _)
    obtain ⟨e, hg'⟩ := divisors_spec (lim := lim) (o := o) h₀ hsr (hsr.wide h₀.checked) (largest r - 1) 2 st (Nat.le_refl _) hg
    unfold pass
    rw [cuts_cons, List.foldl_append, ← e]
    exact pass_spec h₀ facts _ (fun a ha => hs a (.tail _ ha)) hg'

/-! ## The rounds -/

/-- The divisions of one round: the facts to divide, and the state before. -/
structure Turn where
  facts : List (Src × Row)
  st : State

/-- The end of the rounds as step M51 has it, and the divisions, the last ones first, so that they can be counted and timed by themselves. -/
structure Done (n : Nat) (gs : List Con) where
  done : M51Retire.Done n gs
  turns : List Turn

/-- **Step M51's rounds, with the question in this order.** -/
def rounds (o : Order) (lim : Limits) (n : Nat) (gs : List Con) : Nat → Nat → List Turn → State → Done n gs
  | 0, fuel, turns, st => ⟨⟨.replied (.stopped .rounds), 0, fuel, st⟩, turns⟩
  | k + 1, fuel, turns, st =>
    match (start n (st.facts.map Fact.pair)).settle fuel with
    | (.spent, fuel) => ⟨⟨.replied (.stopped .pivots), k + 1, fuel, st⟩, turns⟩
    | (.clash t r, fuel) =>
      let reply := match push n gs st.lines (.sum (lowest ((t.den, r.owner) :: t.parts r))) with
        | some (lines, s, _) => accept n gs (pruned ⟨lines, s⟩)
        | none => .stopped (.refused none)
      ⟨⟨.replied reply, k + 1, fuel, st⟩, turns⟩
    | (.reached t, fuel) => match (t.corner n).bind (tryPoint n gs) with
      | some r => ⟨⟨.replied r, k + 1, fuel, st⟩, turns⟩
      | none => match bounds lim n gs (List.range n) fuel t st with
        | (some r, fuel, st') => ⟨⟨.replied r, k + 1, fuel, st'⟩, turns⟩
        | (none, fuel, st') => match sums lim n gs (directions {} n) fuel t st' with
          | (some r, fuel, st') => ⟨⟨.replied r, k + 1, fuel, st'⟩, turns⟩
          | (none, fuel, st') =>
            let turn : Turn := ⟨st.facts.map Fact.pair, st'⟩
            let st' := pass o lim n gs turn.facts st'
            if st'.added = st.added then ⟨⟨quiet n gs st', k + 1, fuel, st'⟩, turn :: turns⟩ else rounds o lim n gs k fuel (turn :: turns) st'

/-- **The reply, the evidence, the work of the simplex method and the state are step M51's**, in each order. -/
theorem rounds_same {o : Order} : ∀ (k fuel : Nat) (turns : List Turn) (st : State), Good n gs st → (rounds o lim n gs k fuel turns st).done = M51Retire.rounds lim n gs k fuel st
  | 0, _, _, _, _ => rfl
  | k + 1, fuel, turns, st, hg => by
    unfold rounds M51Retire.rounds
    dsimp only
    generalize (start n (st.facts.map Fact.pair)).settle fuel = c
    obtain ⟨c, fuel⟩ := c
    cases c with
    | spent => rfl
    | clash t r => rfl
    | reached t =>
      dsimp only
      generalize (t.corner n).bind (tryPoint n gs) = p
      cases p with
      | some r => rfl
      | none =>
        have h1 : Since n gs st (bounds lim n gs (List.range n) fuel t st).2.2 := bounds_keeps (since_kept hg) _ _ _ _ (since_refl hg)
        dsimp only
        generalize bounds lim n gs (List.range n) fuel t st = b at h1 ⊢
        obtain ⟨b, fuel, st'⟩ := b
        cases b with
        | some r => rfl
        | none =>
          have h2 : Since n gs st (sums lim n gs (directions {} n) fuel t st').2.2 := sums_keeps (since_kept hg) _ _ _ _ h1
          dsimp only
          generalize sums lim n gs (directions {} n) fuel t st' = b at h2 ⊢
          obtain ⟨b, fuel, st'⟩ := b
          cases b with
          | some r => rfl
          | none =>
            obtain ⟨e, hs⟩ := pass_spec (lim := lim) (o := o) hg (st.facts.map Fact.pair) st' (M80Search.Good.saved hg) h2
            dsimp only at e hs ⊢
            rw [show (cuts (st.facts.map Fact.pair)).foldl (fun st (x : List (Int × Src) × Nat) => st.add lim n gs x.1 fun _ => x.2) st' = _ from e.symm]
            split
            · rfl
            · exact rounds_same k _ _ _ hs.1

/-- **So any two orders end alike**: the same reply with the same evidence, the same rounds and simplex steps left, the same archive, facts, counters and evictions. -/
theorem orders_same {o o' : Order} {k fuel : Nat} {st : State} (h : Good n gs st) : (rounds o lim n gs k fuel [] st).done = (rounds o' lim n gs k fuel [] st).done :=
  (rounds_same _ _ _ _ h).trans (rounds_same _ _ _ _ h).symm

/-- **After an edit of the guards**, from step M119's edited state. -/
theorem resume_same {o : Order} {st : State} {e : Edit} {k fuel : Nat} (h : Good n gs st) (hw : ∀ c ∈ e.on gs, c.cs.length = n) :
    (rounds o lim n (e.on gs) k fuel [] (edited e n gs st)).done = M51Retire.rounds lim n (e.on gs) k fuel (edited e n gs st) := rounds_same _ _ _ _ (edit_good h hw)

/-- **After an active fact was left out.** -/
theorem leave_same {o : Order} {st : State} {i k fuel : Nat} (h : Good n gs st) :
    (rounds o lim n gs k fuel [] (leave i st)).done = M51Retire.rounds lim n gs k fuel (leave i st) := rounds_same _ _ _ _ (leave_good h)

end Cleap.Bridge.M133First
