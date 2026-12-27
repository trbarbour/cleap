import Cleap.Bridge.M46Allow
import Cleap.Bridge.M80Search

/-!
# Cleap.Bridge.M119Retry: which divisions needn't be tried again after something was deleted (step M119, an experiment)

doc/TASK-LEAN-AFTER-976.md M119; doc/reports/REPORT-M119.md. In each round step M51's finder divides every active fact by each number from 2 to its largest coefficient. Most of these
rows are nothing new: an active fact implies them. **No rule of the library and no table reads this module.**

* `cut_gives`: the row of a division depends only on what the fact says and on the divisor, not on where the fact stands.
* `Attempt`, `Table`: a division that was tried, under the contents of the fact, with the row that made it superfluous. `Stands`: that is still so.
* **What a deletion does to it.** Dropping the divided fact does nothing (`stands_premise`). Dominance does nothing (`stands_over`). Dropping a fact can hurt only the attempts that it
  made superfluous (`stands_without`), so these are the ones to look at.
* `Rule`: what is kept after a deletion: nothing, the attempts whose row is still there, or all that still stand. `settle_stands`: each is right.
* `rounds`: step M51's rounds without the divisions in the table. **`rounds_same`: the reply and the state are step M51's**, for every rule and every table that stands.
* `Edit`: a guard goes or is replaced. `replay`: the archive is worked out again for the other guards, line by line. `replay_lost`: a line is lost only with a source of it.
  `resume_same`: the finder that goes on from there with the settled table does what step M51 would do.
-/

namespace Cleap.Bridge.M119Retry

open Cleap.Bridge.LeastPoint hiding Row room
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (implied push cuts tryPoint accept pruned lowest start Tab Reply)
open Cleap.Bridge.AbsCases (unit lin2)
open Cleap.Bridge.M41Pair (directions)
open Cleap.Bridge.M46Allow (cut cutsFrom largest cuts_cons)
open Cleap.Bridge.M51Retire hiding rounds
open Cleap.Bridge.M80Support (Wide Saved)
open Cleap.Bridge.M80Search (names Over implied_self implied_trans touch_names add_lines saved_grown over_trans)

variable {lim : Limits} {n : Nat} {gs : List Con}

/-! ## What a division gives -/

theorem lin2_unit (m : Int) (rest : List Int) : ∀ j : Nat, lin2 m (unit (j + (rest.length + 1)) j (-1)) 1 (List.replicate (j + 1) 0 ++ rest) = List.replicate j 0 ++ -m :: rest
  | 0 => by
    have zeros : ∀ xs : List Int, List.zipWith (fun a b => m * a + 1 * b) (List.replicate xs.length 0) xs = xs := fun xs => by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        show (m * 0 + 1 * x) :: _ = _
        rw [ih]; congr 1; omega
    rw [Nat.zero_add]
    show (m * -1 + 1 * 0) :: List.zipWith _ (List.replicate rest.length 0) rest = -m :: rest
    rw [zeros]; congr 1; omega
  | j + 1 => by
    rw [Nat.succ_add]
    show (m * 0 + 1 * 0) :: lin2 m (unit (j + (rest.length + 1)) j (-1)) 1 (List.replicate (j + 1) 0 ++ rest) = 0 :: (List.replicate j 0 ++ -m :: rest)
    rw [lin2_unit]; congr 1; omega

/-- The remainders, as multiples of `0 ≤ y`. -/
theorem total_units {look : Src → Except Why Row} (h : ∀ j, j < n → look (.unknown j) = .ok (unit n j (-1), 0)) {d : Nat} (hd : 0 < d) :
    ∀ (cs : List Int) (j : Nat), j + cs.length = n →
      total n look ((cs.zipIdx j).filterMap fun (c, j) => if c % (d : Int) = 0 then none else some (c % (d : Int), .unknown j)) =
        .ok (List.replicate j 0 ++ cs.map fun c => -(c % (d : Int)), 0)
  | [], j, e => by
    rw [show j = n from e]
    show Except.ok (List.replicate n 0, 0) = _
    rw [List.map_nil, List.append_nil]
  | c :: cs, j, e => by
    have e' : j + 1 + cs.length = n := by rw [List.length_cons] at e; omega
    have ih := total_units h hd cs (j + 1) e'
    rw [List.zipIdx_cons, List.filterMap_cons]
    dsimp only
    split
    · rename_i hc
      split at hc
      · rename_i h0
        rw [ih, List.map_cons, h0, List.replicate_succ', List.append_assoc]; rfl
      · cases hc
    · rename_i p hc
      split at hc
      · cases hc
      · cases hc
        have h0 : (0 : Int) ≤ c % (d : Int) := Int.emod_nonneg _ (by omega)
        show total n look ((c % (d : Int), .unknown j) :: _) = _
        unfold total
        rw [ite_eq_right (Int.not_lt.mpr h0), h j (by omega), ih]
        have hl := lin2_unit (c % (d : Int)) (cs.map fun c => -(c % (d : Int))) j
        rw [List.length_map, show j + (cs.length + 1) = n by omega] at hl
        show Except.ok (lin2 _ _ 1 _, _ * 0 + 0) = _
        rw [hl, Int.mul_zero]; rfl

theorem push_ok {ls : List Line} {how : M23Round.Rule} {r : Row} (h : derive n (M23Round.find n gs ls ls.length) how = .ok r) :
    push n gs ls how = some (ls ++ [⟨how, r⟩], .line ls.length, r) := by unfold push; rw [h]

theorem find_last {ls : List Line} {l : Line} : M23Round.find n gs (ls ++ [l]) (ls ++ [l]).length (.line ls.length) = .ok l.says := by
  dsimp only [M23Round.find]
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  exact ite_eq_left (by rw [List.length_append]; exact Nat.lt_succ_self _)

theorem firstLeft_ok {d : Nat} : ∀ {cs : List Int} {i : Nat}, (∀ c ∈ cs, c % (d : Int) = 0) → firstLeft d cs i = none
  | [], _, _ => rfl
  | c :: cs, i, h => by
    unfold firstLeft
    rw [ite_eq_left (h c (.head _))]
    exact firstLeft_ok fun c hc => h c (.tail _ hc)

/-- **The row that comes out is the fact, divided and rounded**, wherever the fact stands. -/
theorem cut_gives {ls : List Line} {s : Src} {r : Row} {d : Nat} (hs : Saved n gs ls (s, r)) (hw : Wide n (s, r)) (hd : 2 ≤ d) :
    ∃ ls' s', propose n gs ls (cut s r d).1 (fun _ => d) = some (ls', s', divide d r) := by
  have hs : M23Round.find n gs ls ls.length s = .ok r := hs
  have hw : r.1.length = n := hw
  have finish : ∀ {ls1 : List Line} {s1 : Src} {t : Row}, M23Round.find n gs ls1 ls1.length s1 = .ok t → (∀ c ∈ t.1, c % (d : Int) = 0) → divide d t = divide d r →
      ∃ ls' s', (if d ≤ 1 then some (ls1, s1, t) else push n gs ls1 (.div d s1)) = some (ls', s', divide d r) := fun {ls1 s1 t} h1 h2 h3 => by
    rw [ite_eq_right (by omega : ¬ d ≤ 1)]
    refine ⟨_, _, push_ok (r := divide d r) ?_⟩
    dsimp only [derive]
    rw [ite_eq_right (by omega : ¬ d = 0), h1]
    dsimp only
    rw [firstLeft_ok h2, h3]
  have hu := total_units (look := M23Round.find n gs ls ls.length) (n := n) (fun j hj => ite_eq_left hj) (by omega : 0 < d) r.1 0 (by omega)
  unfold propose cut
  dsimp only
  generalize hp : (r.1.zipIdx.filterMap fun (c, j) => if c % (d : Int) = 0 then none else some (c % (d : Int), Src.unknown j)) = ps at hu
  split
  · rename_i e
    cases ps with
    | cons _ _ => cases e
    | nil =>
      cases e
      rw [hs]
      refine finish hs (fun c hc => ?_) rfl
      obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp hc
      refine Decidable.byContradiction fun h0 => ?_
      have : (c % (d : Int), Src.unknown j) ∈ ([] : List (Int × Src)) := by
        rw [← hp]
        refine List.mem_filterMap.mpr ⟨(c, j), List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem hj, e]), ?_⟩
        exact ite_eq_right h0
      cases this
  · have ht : total n (M23Round.find n gs ls ls.length) ((1, s) :: ps) = .ok (r.1.map fun c => c - c % (d : Int), r.2) := by
      unfold total
      rw [ite_eq_right (by decide : ¬ (1 : Int) < 0), hs, hu]
      have : ∀ cs : List Int, List.zipWith (fun a b => 1 * a + 1 * b) cs (cs.map fun c => -(c % (d : Int))) = cs.map fun c => c - c % (d : Int) := fun cs => by
        induction cs with
        | nil => rfl
        | cons c cs ih => rw [List.map_cons, List.zipWith_cons_cons, ih, List.map_cons]; congr 1; omega
      show Except.ok (List.zipWith _ _ _, 1 * r.2 + 0) = _
      rw [List.replicate_zero, List.nil_append, this, Int.one_mul, Int.add_zero]
    rw [push_ok (how := .sum ((1, s) :: ps)) ht, Option.bind_some]
    refine finish find_last (fun c hc => ?_) ?_
    · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hc
      exact Int.emod_eq_zero_of_dvd (Int.dvd_self_sub_emod)
    · unfold divide
      dsimp only
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun c _ => ?_
      show (c - c % (d : Int)) / (d : Int) = c / (d : Int)
      have h1 := Int.mul_ediv_add_emod c d
      rw [show c - c % (d : Int) = (d : Int) * (c / (d : Int)) by omega, Int.mul_ediv_cancel_left _ (by omega)]

/-- **A division whose row is implied changes nothing.** -/
theorem idle {st : State} {s : Src} {r : Row} {d : Nat} (hs : Saved n gs st.lines (s, r)) (hw : Wide n (s, r)) (hd : 2 ≤ d) (h : ∃ f ∈ st.facts, implied (divide d r) f.row = true) :
    st.add lim n gs (cut s r d).1 (fun _ => d) = st := by
  obtain ⟨ls', s', e⟩ := cut_gives hs hw hd
  unfold State.add
  rw [e]
  dsimp only
  exact ite_eq_left (List.any_eq_true.mpr h)

/-! ## Attempts, and what a deletion does to them -/

/-- **A division of this row that was tried**, and the row that makes it superfluous. The type holds that it does, so an attempt can't be filed under another fact. -/
structure Attempt (r : Row) where
  divisor : Nat
  by_ : Row
  ok : implied (divide divisor r) by_ = true

/-- An active fact says as much as the division would. -/
def Attempt.Stands {r : Row} (facts : List Fact) (a : Attempt r) : Prop := ∃ f ∈ facts, implied (divide a.divisor r) f.row = true

/-- What was tried with one row. -/
structure Group where
  row : Row
  tried : List (Attempt row)

/-- **The table**, under the contents of the facts. No source is in it, since a source can name another fact later. -/
abbrev Table := List Group

def Table.Stands (n : Nat) (facts : List Fact) (t : Table) : Prop := ∀ g ∈ t, g.row.1.length = n ∧ ∀ a ∈ g.tried, a.Stands facts

/-- **Whether the divided fact is still there doesn't matter.** What counts is that the ones that imply its divisions are. -/
theorem stands_premise {r : Row} {facts facts' : List Fact} {a : Attempt r} (h : a.Stands facts)
    (hk : ∀ f ∈ facts, implied (divide a.divisor r) f.row = true → f ∈ facts') : a.Stands facts' :=
  let ⟨f, hf, hi⟩ := h; ⟨f, hk f hf hi, hi⟩

/-- **An attempt falls with a fact only if that fact made it superfluous**, and nothing else does. -/
theorem stands_without {r : Row} {facts facts' : List Fact} {a : Attempt r} (g : Fact) (h : a.Stands facts) (hk : ∀ f ∈ facts, f ≠ g → f ∈ facts') :
    a.Stands facts' ∨ implied (divide a.divisor r) g.row = true :=
  let ⟨f, hf, hi⟩ := h
  if e : f = g then .inr (e ▸ hi) else .inl ⟨f, hk f hf e, hi⟩

/-- **Dominance hurts none**: where each fact that goes is implied by one that is there, the divisions are too. -/
theorem stands_over {facts facts' : List Fact} {t : Table} (h : t.Stands n facts) (hw : ∀ f ∈ facts, f.row.1.length = n) (hw' : ∀ f ∈ facts', f.row.1.length = n)
    (ho : Over (facts.map Fact.pair) (facts'.map Fact.pair)) : t.Stands n facts' := fun g hg => ⟨(h g hg).1, fun a ha => by
  obtain ⟨f, hf, hi⟩ := (h g hg).2 a ha
  obtain ⟨b, hb, hi'⟩ := ho f.pair (List.mem_map.mpr ⟨f, hf, rfl⟩)
  obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hb
  refine ⟨f', hf', implied_trans (n := n) (a := (.unknown 0, divide a.divisor g.row)) (b := f.pair) (c := f'.pair) ?_ (hw f hf) (hw' f' hf') hi hi'⟩
  show (g.row.1.map _).length = n
  rw [List.length_map]; exact (h g hg).1⟩

/-- **What is kept after a deletion.** -/
inductive Rule where
  /-- Nothing. -/
  | clear
  /-- The attempts whose row is still an active fact. One comparison for each. -/
  | named
  /-- All that stand: another fact may say as much. -/
  | exact
  deriving DecidableEq, Repr

def Rule.keeps {r : Row} (rule : Rule) (facts : List Fact) (a : Attempt r) : Bool := match rule with
  | .clear => false
  | .named => facts.any fun f => decide (f.row = a.by_)
  | .exact => facts.any fun f => implied (divide a.divisor r) f.row

theorem keeps_stands {r : Row} {rule : Rule} {facts : List Fact} {a : Attempt r} (h : rule.keeps facts a = true) : a.Stands facts := by
  cases rule with
  | clear => cases h
  | named =>
    obtain ⟨f, hf, e⟩ := List.any_eq_true.mp h
    exact ⟨f, hf, (of_decide_eq_true e).symm ▸ a.ok⟩
  | exact => exact List.any_eq_true.mp h

/-- **The last rule keeps every attempt that stands.** -/
theorem exact_iff {r : Row} {facts : List Fact} {a : Attempt r} : Rule.exact.keeps facts a = true ↔ a.Stands facts := List.any_eq_true

def settle (rule : Rule) (facts : List Fact) (t : Table) : Table := match rule with
  | .clear => []
  | rule => t.map fun g => ⟨g.row, g.tried.filter (rule.keeps facts)⟩

theorem settle_stands {rule : Rule} {facts : List Fact} {t : Table} (h : ∀ g ∈ t, g.row.1.length = n) : (settle rule facts t).Stands n facts := by
  have : Table.Stands n facts (t.map fun g => ⟨g.row, g.tried.filter (rule.keeps facts)⟩) := fun g hg => by
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    exact ⟨h g' hg', fun a ha => keeps_stands (List.mem_filter.mp ha).2⟩
  cases rule with
  | clear => exact nofun
  | named => exact this
  | exact => exact this

/-! ## One division -/

/-- **A division, looked at before it is made.** If an active fact implies the row, there is nothing to do. The attempt is noted if it was superfluous, or if it gave a new fact. It is
not noted if there was no room for the fact. -/
def try_ (lim : Limits) (n : Nat) (gs : List Con) (s : Src) (r : Row) (d : Nat) (st : State) : State × Option (Attempt r) :=
  match h : st.facts.find? fun f => implied (divide d r) f.row with
  | some f => (st, some ⟨d, f.row, List.find?_some (p := fun f : Fact => implied (divide d r) f.row) h⟩)
  | none =>
    let st' := st.add lim n gs (cut s r d).1 fun _ => d
    (st', if st'.added = st.added then none else some ⟨d, divide d r, implied_self _⟩)

theorem add_new {st : State} {ps : List (Int × Src)} {d : Row → Nat} (h : (st.add lim n gs ps d).added ≠ st.added) {ls : List Line} {s : Src} {q : Row}
    (e : propose n gs st.lines ps d = some (ls, s, q)) : ∃ f ∈ (st.add lim n gs ps d).facts, f.row = q := by
  revert h
  unfold State.add
  rw [e]
  dsimp only
  split
  · exact fun h => absurd rfl h
  · split
    · exact fun h => absurd rfl h
    · split
      · exact fun h => absurd rfl h
      · exact fun _ => ⟨_, List.mem_append_right _ (.head _), rfl⟩

theorem try_spec {st : State} {s : Src} {r : Row} {d : Nat} (hs : Saved n gs st.lines (s, r)) (hw : Wide n (s, r)) (hd : 2 ≤ d) :
    (try_ lim n gs s r d st).1 = st.add lim n gs (cut s r d).1 (fun _ => d) ∧ ∀ a, (try_ lim n gs s r d st).2 = some a → a.Stands (try_ lim n gs s r d st).1.facts := by
  unfold try_
  split
  · rename_i f h
    have := List.find?_some (p := fun f : Fact => implied (divide d r) f.row) h
    exact ⟨(idle hs hw hd ⟨f, List.mem_of_find?_eq_some h, this⟩).symm, fun a e => by cases e; exact ⟨f, List.mem_of_find?_eq_some h, this⟩⟩
  · refine ⟨rfl, fun a e => ?_⟩
    dsimp only at e ⊢
    split at e
    · cases e
    · rename_i hn
      cases e
      obtain ⟨_, _, hp⟩ := cut_gives hs hw hd
      obtain ⟨f, hf, e⟩ := add_new hn hp
      exact ⟨f, hf, by rw [e]; exact implied_self _⟩

/-! ## What a stretch of the search does to the table -/

theorem Good.widths {st : State} (h : Good n gs st) : ∀ f ∈ st.facts, f.row.1.length = n := fun f hf => M80Search.Good.wide h f.pair (List.mem_map.mpr ⟨f, hf, rfl⟩)

/-- Without an eviction, what goes is implied by what comes. -/
theorem add_over {st : State} {ps : List (Int × Src)} {d : Row → Nat} :
    st.evicted ≤ (st.add lim n gs ps d).evicted ∧ ((st.add lim n gs ps d).evicted = st.evicted → Over (names st) (names (st.add lim n gs ps d))) := by
  have same : st.evicted ≤ st.evicted ∧ (st.evicted = st.evicted → Over (names st) (names st)) := ⟨Nat.le_refl _, fun _ a ha => ⟨a, ha, implied_self _⟩⟩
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
        · refine ⟨Nat.le_add_right _ _, fun ho => ?_⟩
          dsimp only at ho
          have hl : left = if lim.dominance then undominated r st.facts else st.facts := by
            generalize (if lim.dominance then undominated r st.facts else st.facts) = kept at hr
            unfold room at hr
            split at hr
            · cases hr; rfl
            · split at hr
              · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp hr
                cases e; omega
              · cases hr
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

/-- What holds between the start of a stretch and any later moment of it. -/
def Since (n : Nat) (gs : List Con) (st₀ st : State) : Prop :=
  Good n gs st ∧ (∃ more, st.lines = st₀.lines ++ more) ∧ st₀.evicted ≤ st.evicted ∧ (st.evicted = st₀.evicted → Over (names st₀) (names st))

theorem since_refl {st : State} (h : Good n gs st) : Since n gs st st := ⟨h, ⟨[], (List.append_nil _).symm⟩, Nat.le_refl _, fun _ a ha => ⟨a, ha, implied_self _⟩⟩

theorem since_kept {st₀ : State} (h₀ : Good n gs st₀) : Kept lim n gs (Since n gs st₀) where
  touch st ps h := ⟨(good_kept (lim := lim)).touch st ps h.1, h.2.1, h.2.2.1, fun e => (touch_names st ps).symm ▸ h.2.2.2 e⟩
  add st ps d h := by
    obtain ⟨hg, ⟨m1, e1⟩, he, ho⟩ := h
    have hg' := (good_kept (lim := lim)).add st ps d hg
    obtain ⟨m2, e2⟩ := add_lines (lim := lim) hg ps d
    have hv := add_over (lim := lim) (n := n) (gs := gs) (st := st) (ps := ps) (d := d)
    exact ⟨hg', ⟨m1 ++ m2, by rw [e2, e1, List.append_assoc]⟩, Nat.le_trans he hv.1, fun e =>
      have h1 : st.evicted = st₀.evicted := Nat.le_antisymm (e ▸ hv.1) he
      over_trans (M80Search.Good.wide h₀) (M80Search.Good.wide hg) (M80Search.Good.wide hg') (ho h1) (hv.2 (e.trans h1.symm))⟩

/-- The table after a stretch of the search: only an eviction can hurt it. -/
def renew (rule : Rule) (st₀ st : State) (t : Table) : Table := if st.evicted = st₀.evicted then t else settle rule st.facts t

theorem renew_stands {rule : Rule} {st₀ st : State} {t : Table} (h₀ : Good n gs st₀) (h : Since n gs st₀ st) (ht : t.Stands n st₀.facts) :
    (renew rule st₀ st t).Stands n st.facts := by
  unfold renew
  split
  · rename_i e; exact stands_over ht (Good.widths h₀) (Good.widths h.1) (h.2.2.2 e)
  · exact settle_stands fun g hg => (ht g hg).1

/-! ## All divisions of a round -/

/-- The state, the table, and what was done: divisions looked at, divisions left out because of the table, and attempts that an eviction took from it. -/
structure Work where
  st : State
  table : Table
  looked : Nat := 0
  skipped : Nat := 0
  lost : Nat := 0

def Table.size (t : Table) : Nat := (t.map (·.tried.length)).sum

/-- The divisors of one fact, `todo` of them from `d` on. `mine` is what the table has for its row, and `w.table` has the other rows. -/
def divisors (rule : Rule) (lim : Limits) (n : Nat) (gs : List Con) (s : Src) (r : Row) : (todo d : Nat) → List (Attempt r) → Work → Work
  | 0, _, mine, w => { w with table := ⟨r, mine⟩ :: w.table }
  | todo + 1, d, mine, w =>
    if mine.any (·.divisor == d) then divisors rule lim n gs s r todo (d + 1) mine { w with skipped := w.skipped + 1 } else
    let (st, new) := try_ lim n gs s r d w.st
    if st.evicted = w.st.evicted then divisors rule lim n gs s r todo (d + 1) (new.toList ++ mine) { w with st, looked := w.looked + 1 }
    else
      let table := settle rule st.facts w.table
      let left := match rule with | .clear => [] | rule => mine.filter (rule.keeps st.facts)
      divisors rule lim n gs s r todo (d + 1) (new.toList ++ left)
        { w with st, table, looked := w.looked + 1, lost := w.lost + (w.table.size - table.size) + (mine.length - left.length) }

/-- What the table has for a row, and the other rows. -/
def Table.split (r : Row) : Table → List (Attempt r) × Table
  | [] => ([], [])
  | g :: t => if h : g.row = r then (h ▸ g.tried, t) else let (mine, t) := Table.split r t; (mine, g :: t)

/-- Step M30's cuts of these facts, but for those in the table. -/
def divideAll (rule : Rule) (lim : Limits) (n : Nat) (gs : List Con) : List (Src × Row) → Work → Work
  | [], w => w
  | (s, r) :: facts, w =>
    let (mine, table) := w.table.split r
    divideAll rule lim n gs facts (divisors rule lim n gs s r (largest r - 1) 2 mine { w with table })

theorem split_stands {r : Row} {facts : List Fact} : ∀ {t : Table}, t.Stands n facts → (∀ a ∈ (t.split r).1, a.Stands facts) ∧ (t.split r).2.Stands n facts
  | [], h => ⟨nofun, h⟩
  | g :: t, h => by
    obtain ⟨h1, h2⟩ := split_stands (r := r) (t := t) fun g hg => h g (.tail _ hg)
    unfold Table.split
    split
    · rename_i e; cases e
      exact ⟨(h g (.head _)).2, fun g hg => h g (.tail _ hg)⟩
    · refine ⟨h1, fun g' hg' => ?_⟩
      cases hg' with
      | head => exact h g (.head _)
      | tail _ hg' => exact h2 g' hg'

/-- One step of step M51's fold. -/
def step (lim : Limits) (n : Nat) (gs : List Con) (st : State) (c : List (Int × Src) × Nat) : State := st.add lim n gs c.1 fun _ => c.2

theorem divisors_spec {rule : Rule} {st₀ : State} (h₀ : Good n gs st₀) {s : Src} {r : Row} (hs : Saved n gs st₀.lines (s, r)) (hw : Wide n (s, r)) :
    ∀ (todo d : Nat) (mine : List (Attempt r)) (w : Work), 2 ≤ d → Since n gs st₀ w.st → w.table.Stands n w.st.facts → (∀ a ∈ mine, a.Stands w.st.facts) →
      let w' := divisors rule lim n gs s r todo d mine w
      w'.st = (cutsFrom s r d todo).foldl (step lim n gs) w.st ∧ Since n gs st₀ w'.st ∧ w'.table.Stands n w'.st.facts
  | 0, d, mine, w, _, hg, ht, hm => ⟨rfl, hg, fun g hg => by
      cases hg with
      | head => exact ⟨hw, hm⟩
      | tail _ hg => exact ht g hg⟩
  | todo + 1, d, mine, w, hd, hg, ht, hm => by
    have hs' : Saved n gs w.st.lines (s, r) := saved_grown hg.2.1 hs
    have e : cutsFrom s r d (todo + 1) = cut s r d :: cutsFrom s r (d + 1) todo := by unfold cutsFrom; rw [List.range'_succ, List.map_cons]
    unfold divisors
    rw [e, List.foldl_cons]
    dsimp only
    split
    · rename_i hk
      obtain ⟨a, ha, hk⟩ := List.any_eq_true.mp hk
      have : step lim n gs w.st (cut s r d) = w.st := idle hs' hw hd (eq_of_beq hk ▸ hm a ha)
      rw [this]
      exact divisors_spec h₀ hs hw todo (d + 1) mine _ (by omega) hg ht hm
    · obtain ⟨h1, h2⟩ := try_spec (lim := lim) hs' hw hd
      generalize try_ lim n gs s r d w.st = p at h1 h2 ⊢
      obtain ⟨st, new⟩ := p
      dsimp only at h1 h2 ⊢
      have hstep : step lim n gs w.st (cut s r d) = st := h1.symm
      have hg' : Since n gs st₀ st := h1 ▸ (since_kept h₀).add w.st _ _ hg
      have h1' : Since n gs w.st st := h1 ▸ (since_kept hg.1).add w.st _ _ (since_refl hg.1)
      rw [hstep]
      have both : ∀ {left : List (Attempt r)}, (∀ a ∈ left, a.Stands st.facts) → ∀ a ∈ new.toList ++ left, a.Stands st.facts := fun hl a ha =>
        (List.mem_append.mp ha).elim (fun ha => h2 a (Option.mem_toList.mp ha)) (hl a)
      split
      · rename_i he
        have hall : Table.Stands n st.facts (⟨r, mine⟩ :: w.table) := stands_over (facts := w.st.facts) (fun g hg => by
          cases hg with
          | head => exact ⟨hw, hm⟩
          | tail _ hg => exact ht g hg) (Good.widths hg.1) (Good.widths hg'.1) (h1'.2.2.2 he)
        exact divisors_spec h₀ hs hw todo (d + 1) _ _ (by omega) hg' (fun g hg => hall g (.tail _ hg)) (both (hall _ (.head _)).2)
      · refine divisors_spec h₀ hs hw todo (d + 1) _ _ (by omega) hg' (settle_stands fun g hg => (ht g hg).1) (both ?_)
        cases rule with
        | clear => exact nofun
        | named => exact fun a ha => keeps_stands (List.mem_filter.mp ha).2
        | exact => exact fun a ha => keeps_stands (List.mem_filter.mp ha).2

/-- **The divisions of a round, with those in the table left out, give the state of step M51**, and the table stands afterwards. -/
theorem divideAll_spec {rule : Rule} {st₀ : State} (h₀ : Good n gs st₀) : ∀ (facts : List (Src × Row)) (w : Work), (∀ a ∈ facts, Saved n gs st₀.lines a) →
    Since n gs st₀ w.st → w.table.Stands n w.st.facts →
      let w' := divideAll rule lim n gs facts w
      w'.st = (cuts facts).foldl (step lim n gs) w.st ∧ Since n gs st₀ w'.st ∧ w'.table.Stands n w'.st.facts
  | [], w, _, hg, ht => ⟨rfl, hg, ht⟩
  | (s, r) :: facts, w, hs, hg, ht => by
    have hsr := hs _ (.head _)
    obtain ⟨h1, h2⟩ := split_stands (r := r) ht
    unfold divideAll
    dsimp only
    obtain ⟨e, hg', ht'⟩ := divisors_spec (lim := lim) (rule := rule) h₀ hsr (hsr.wide h₀.checked) (largest r - 1) 2 (w.table.split r).1 { w with table := (w.table.split r).2 }
      (Nat.le_refl _) hg h2 h1
    have ih := divideAll_spec (rule := rule) h₀ facts _ (fun a ha => hs a (.tail _ ha)) hg' ht'
    dsimp only at ih e ⊢
    rw [cuts_cons, List.foldl_append, ← e]
    exact ih

/-! ## The rounds -/

/-- The end of the rounds as step M51 has it, the table, and the work. -/
structure Done (n : Nat) (gs : List Con) where
  done : M51Retire.Done n gs
  table : Table
  looked : Nat
  skipped : Nat
  lost : Nat

/-- **Step M51's rounds with a table.** -/
def rounds (rule : Rule) (lim : Limits) (n : Nat) (gs : List Con) : Nat → Nat → Work → Done n gs
  | 0, fuel, w => ⟨⟨.replied (.stopped .rounds), 0, fuel, w.st⟩, w.table, w.looked, w.skipped, w.lost⟩
  | k + 1, fuel, w =>
    let end_ (r : Found n gs) (fuel : Nat) (st : State) : Done n gs :=
      let table := renew rule w.st st w.table
      ⟨⟨r, k + 1, fuel, st⟩, table, w.looked, w.skipped, w.lost + (w.table.size - table.size)⟩
    match (start n (w.st.facts.map Fact.pair)).settle fuel with
    | (.spent, fuel) => end_ (.replied (.stopped .pivots)) fuel w.st
    | (.clash t r, fuel) =>
      let reply := match push n gs w.st.lines (.sum (lowest ((t.den, r.owner) :: t.parts r))) with
        | some (lines, s, _) => accept n gs (pruned ⟨lines, s⟩)
        | none => .stopped (.refused none)
      end_ (.replied reply) fuel w.st
    | (.reached t, fuel) => match (t.corner n).bind (tryPoint n gs) with
      | some r => end_ (.replied r) fuel w.st
      | none => match bounds lim n gs (List.range n) fuel t w.st with
        | (some r, fuel, st') => end_ (.replied r) fuel st'
        | (none, fuel, st') => match sums lim n gs (directions {} n) fuel t st' with
          | (some r, fuel, st') => end_ (.replied r) fuel st'
          | (none, fuel, st') =>
            let table := renew rule w.st st' w.table
            let w' := divideAll rule lim n gs (w.st.facts.map Fact.pair) { w with st := st', table, lost := w.lost + (w.table.size - table.size) }
            if w'.st.added = w.st.added then ⟨⟨quiet n gs w'.st, k + 1, fuel, w'.st⟩, w'.table, w'.looked, w'.skipped, w'.lost⟩ else rounds rule lim n gs k fuel w'

/-- **The reply, the evidence, the work of the simplex method and the state are step M51's**, for each rule and for every table that stands. The table at the end stands too. -/
theorem rounds_same {rule : Rule} : ∀ (k fuel : Nat) (w : Work), Good n gs w.st → w.table.Stands n w.st.facts →
    let d := rounds rule lim n gs k fuel w
    d.done = M51Retire.rounds lim n gs k fuel w.st ∧ d.table.Stands n d.done.last.facts
  | 0, _, _, _, ht => ⟨rfl, ht⟩
  | k + 1, fuel, w, hg, ht => by
    have r0 := renew_stands (rule := rule) hg (since_refl hg) ht
    unfold rounds M51Retire.rounds
    dsimp only
    generalize (start n (w.st.facts.map Fact.pair)).settle fuel = c
    obtain ⟨c, fuel⟩ := c
    cases c with
    | spent => exact ⟨rfl, r0⟩
    | clash t r => exact ⟨rfl, r0⟩
    | reached t =>
      dsimp only
      generalize (t.corner n).bind (tryPoint n gs) = p
      cases p with
      | some r => exact ⟨rfl, r0⟩
      | none =>
        have h1 : Since n gs w.st (bounds lim n gs (List.range n) fuel t w.st).2.2 := bounds_keeps (since_kept hg) _ _ _ _ (since_refl hg)
        dsimp only
        generalize bounds lim n gs (List.range n) fuel t w.st = b at h1 ⊢
        obtain ⟨b, fuel, st'⟩ := b
        cases b with
        | some r => exact ⟨rfl, renew_stands hg h1 ht⟩
        | none =>
          have h2 : Since n gs w.st (sums lim n gs (directions {} n) fuel t st').2.2 := sums_keeps (since_kept hg) _ _ _ _ h1
          dsimp only
          generalize sums lim n gs (directions {} n) fuel t st' = b at h2 ⊢
          obtain ⟨b, fuel, st'⟩ := b
          cases b with
          | some r => exact ⟨rfl, renew_stands hg h2 ht⟩
          | none =>
            obtain ⟨e', hs, ht'⟩ := divideAll_spec (lim := lim) (rule := rule) hg (w.st.facts.map Fact.pair)
              { w with st := st', table := renew rule w.st st' w.table, lost := w.lost + (w.table.size - (renew rule w.st st' w.table).size) } (M80Search.Good.saved hg) h2 (renew_stands hg h2 ht)
            dsimp only at e' hs ht' ⊢
            rw [show (cuts (w.st.facts.map Fact.pair)).foldl (fun st (x : List (Int × Src) × Nat) => st.add lim n gs x.1 fun _ => x.2) st' = _ from e'.symm]
            split
            · exact ⟨rfl, ht'⟩
            · exact rounds_same k _ _ hs.1 ht'

/-! ## An edit of the guards -/

/-- One guard goes, and the ones after it move up, or one is replaced in its place. -/
inductive Edit where
  | drop (i : Nat)
  | put (i : Nat) (c : Con)
  deriving DecidableEq, Repr

def Edit.on : Edit → List Con → List Con
  | .drop i, gs => gs.eraseIdx i
  | .put i c, gs => gs.set i c

/-- **Where a guard is afterwards**, if it is there unchanged. -/
def Edit.slot : Edit → Nat → Option Nat
  | .drop i, j => if j < i then some j else if j = i then none else some (j - 1)
  | .put i _, j => if j = i then none else some j

/-- As the library's lemma, without the axiom of choice. -/
theorem erase_at {α : Type} : ∀ (xs : List α) (i j : Nat), (xs.eraseIdx i)[j]? = if j < i then xs[j]? else xs[j + 1]?
  | [], _, _ => by show none = _; split <;> rfl
  | _ :: _, 0, _ => (ite_eq_right (Nat.not_lt_zero _)).symm
  | x :: xs, i + 1, 0 => (ite_eq_left (Nat.succ_pos _)).symm
  | x :: xs, i + 1, j + 1 => by
    show (xs.eraseIdx i)[j]? = if j + 1 < i + 1 then xs[j]? else xs[j + 1]?
    rw [erase_at xs i j]
    by_cases h : j < i
    · rw [ite_eq_left h, ite_eq_left (Nat.succ_lt_succ h)]
    · rw [ite_eq_right h, ite_eq_right fun e => h (Nat.lt_of_succ_lt_succ e)]

theorem slot_same {e : Edit} {j k : Nat} (h : e.slot j = some k) : (e.on gs)[k]? = gs[j]? := by
  cases e with
  | drop i =>
    dsimp only [Edit.slot, Edit.on] at h ⊢
    rw [erase_at]
    split at h
    · rename_i hj; cases h; exact ite_eq_left hj
    · split at h
      · cases h
      · cases h
        rw [ite_eq_right (by omega), show j - 1 + 1 = j by omega]
  | put i c =>
    dsimp only [Edit.slot, Edit.on] at h ⊢
    split at h
    · cases h
    · rename_i hj; cases h
      exact List.getElem?_set_ne (Ne.symm hj)

/-- Where a source is afterwards. `done` says it for the lines so far. -/
def moveSrc (e : Edit) (done : List (Option Src)) : Src → Option Src
  | .row j => (e.slot j).map .row
  | .line i => (done[i]?).bind id
  | .unknown j => some (.unknown j)

def moveParts (e : Edit) (done : List (Option Src)) : List (Int × Src) → Option (List (Int × Src))
  | [] => some []
  | (m, s) :: ps => (moveSrc e done s).bind fun s => (moveParts e done ps).map ((m, s) :: ·)

def moveRule (e : Edit) (done : List (Option Src)) : M23Round.Rule → Option M23Round.Rule
  | .sum ps => (moveParts e done ps).map .sum
  | .div d s => (moveSrc e done s).map (.div d)

/-- **The archive for the other guards.** Each line is worked out again from its moved sources, and it is kept only if it says the same. -/
def replay (e : Edit) (n : Nat) (gs' : List Con) : List Line → List Line → List (Option Src) → List Line × List (Option Src)
  | [], new, done => (new, done)
  | l :: ls, new, done => match (moveRule e done l.how).bind (push n gs' new) with
    | some (new', s, r) => if r = l.says then replay e n gs' ls new' (done ++ [some s]) else replay e n gs' ls new (done ++ [none])
    | none => replay e n gs' ls new (done ++ [none])

/-- The moved lines say what the old ones said, and step M23's check accepts them. -/
structure Replayed (n : Nat) (gs' : List Con) (old new : List Line) (done : List (Option Src)) : Prop where
  checked : Checked n gs' new
  length : done.length = old.length
  says : ∀ (i : Nat) (s : Src), done[i]? = some (some s) → ∃ l, old[i]? = some l ∧ M23Round.find n gs' new new.length s = .ok l.says

theorem Replayed.none {gs' : List Con} {old new : List Line} {done : List (Option Src)} (h : Replayed n gs' old new done) (l : Line) :
    Replayed n gs' (old ++ [l]) new (done ++ [none]) where
  checked := h.checked
  length := by rw [List.length_append, List.length_append, h.length]; rfl
  says i s e := by
    by_cases hi : i < done.length
    · rw [List.getElem?_append_left hi] at e
      obtain ⟨l', hl, hf⟩ := h.says i s e
      exact ⟨l', by rw [List.getElem?_append_left (h.length ▸ hi)]; exact hl, hf⟩
    · rw [List.getElem?_append_right (Nat.not_lt.mp hi)] at e
      cases hj : i - done.length with
      | zero => rw [hj] at e; cases e
      | succ j => rw [hj] at e; cases e

theorem Replayed.some {gs' : List Con} {old new new' : List Line} {done : List (Option Src)} (h : Replayed n gs' old new done) {how : M23Round.Rule} {s : Src} {l : Line}
    (e : push n gs' new how = some (new', s, l.says)) : Replayed n gs' (old ++ [l]) new' (done ++ [.some s]) := by
  obtain ⟨hc, hf, ⟨more, em⟩, -⟩ := push_checked h.checked e
  refine ⟨hc, by rw [List.length_append, List.length_append, h.length]; rfl, fun i s' e' => ?_⟩
  by_cases hi : i < done.length
  · rw [List.getElem?_append_left hi] at e'
    obtain ⟨l', hl, hf'⟩ := h.says i s' e'
    refine ⟨l', by rw [List.getElem?_append_left (h.length ▸ hi)]; exact hl, ?_⟩
    rw [em]; exact find_grown (by rw [List.length_append]; exact Nat.le_add_right _ _) hf'
  · rw [List.getElem?_append_right (Nat.not_lt.mp hi)] at e'
    cases hj : i - done.length with
    | zero =>
      rw [hj] at e'; cases e'
      have : i = old.length := by have := h.length; omega
      exact ⟨l, by rw [this, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl, hf⟩
    | succ j => rw [hj] at e'; cases e'

theorem replay_ok {e : Edit} {gs' : List Con} : ∀ {ls old new : List Line} {done : List (Option Src)}, Replayed n gs' old new done →
    Replayed n gs' (old ++ ls) (replay e n gs' ls new done).1 (replay e n gs' ls new done).2
  | [], old, _, _, h => by rw [List.append_nil]; exact h
  | l :: ls, old, new, done, h => by
    rw [show old ++ l :: ls = old ++ [l] ++ ls by rw [List.append_assoc]; rfl]
    unfold replay
    split
    · rename_i e
      split
      · rename_i hr
        obtain ⟨how, -, e⟩ := Option.bind_eq_some_iff.mp e
        exact replay_ok (h.some (hr ▸ e))
      · exact replay_ok (h.none l)
    · exact replay_ok (h.none l)

/-- **A moved source names the same row.** -/
theorem moveSrc_find {e : Edit} {old rest new : List Line} {done : List (Option Src)} (h : Replayed n (e.on gs) old new done) {b : Nat} {s s' : Src} {r : Row}
    (hm : moveSrc e done s = some s') (hf : M23Round.find n gs (old ++ rest) b s = .ok r) : M23Round.find n (e.on gs) new new.length s' = .ok r := by
  cases s with
  | row j =>
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hm
    dsimp only [M23Round.find] at hf ⊢
    rw [slot_same hk]
    split at hf
    · split at hf
      · rename_i h; cases hf; exact ite_eq_left h
      · cases hf
    · cases hf
  | unknown j => cases hm; exact hf
  | line i =>
    obtain ⟨o, ho, hm⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨l, hl, hf'⟩ := h.says i s' (by rw [ho]; exact congrArg _ hm)
    dsimp only [M23Round.find] at hf
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hl).1, hl] at hf
    dsimp only at hf
    split at hf
    · cases hf; exact hf'
    · cases hf

/-- **A line is lost only with one of its sources**: if they can all be moved, so can the line, and it says the same. -/
theorem replay_keeps {e : Edit} {old rest new : List Line} {done : List (Option Src)} (h : Replayed n (e.on gs) old new done) {b : Nat} {l : Line}
    (hl : derive n (M23Round.find n gs (old ++ rest) b) l.how = .ok l.says) {how : M23Round.Rule} (hm : moveRule e done l.how = some how) :
    ∃ new' s, push n (e.on gs) new how = some (new', s, l.says) := by
  refine ⟨_, _, push_ok ?_⟩
  revert hl hm
  cases l.how with
  | sum ps =>
    intro hl hm
    obtain ⟨ps', hp, rfl⟩ := Option.map_eq_some_iff.mp hm
    have : ∀ (ps ps' : List (Int × Src)) (r : Row), moveParts e done ps = some ps' → total n (M23Round.find n gs (old ++ rest) b) ps = .ok r →
        total n (M23Round.find n (e.on gs) new new.length) ps' = .ok r := fun ps => by
      induction ps with
      | nil => intro ps' r hp ht; cases hp; exact ht
      | cons p ps ih =>
        obtain ⟨m, s⟩ := p
        intro ps' r hp ht
        obtain ⟨s', hs, hp⟩ := Option.bind_eq_some_iff.mp hp
        obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
        dsimp only [total] at ht ⊢
        split at ht
        · cases ht
        · rename_i hm
          rw [ite_eq_right hm]
          split at ht
          · rename_i h1 h2
            rw [moveSrc_find h hs h1, ih _ _ hq h2]; exact ht
          · cases ht
          · cases ht
    exact this ps ps' _ hp hl
  | div d s =>
    intro hl hm
    obtain ⟨s', hs, rfl⟩ := Option.map_eq_some_iff.mp hm
    dsimp only [derive] at hl ⊢
    split at hl
    · cases hl
    · rename_i hd
      rw [ite_eq_right hd]
      split at hl
      · cases hl
      · rename_i hf
        rw [moveSrc_find h hs hf]; exact hl

/-- **Nothing else is lost**: for a line of an archive that the check accepts and that has no new place, a source has none. The lines before it say where the sources are. -/
theorem replay_lost {e : Edit} : ∀ {ls old new : List Line} {done : List (Option Src)}, Replayed n (e.on gs) old new done → firstWrong n gs (old ++ ls) old.length ls = none →
    (∀ (i : Nat) (l : Line), old[i]? = some l → done[i]? = some none → moveRule e (done.take i) l.how = none) →
    ∀ (i : Nat) (l : Line), (old ++ ls)[i]? = some l → (replay e n (e.on gs) ls new done).2[i]? = some none →
      moveRule e ((replay e n (e.on gs) ls new done).2.take i) l.how = none
  | [], old, _, _, _, _, hp => by rw [List.append_nil]; exact hp
  | l :: ls, old, new, done, h, hw, hp => by
    have split_ : old ++ l :: ls = old ++ [l] ++ ls := by rw [List.append_assoc]; rfl
    unfold firstWrong at hw
    split at hw
    · cases hw
    · rename_i hl
      have hl := wrong_none hl
      have hw' : firstWrong n gs (old ++ [l] ++ ls) (old ++ [l]).length ls = none := by rw [← split_, List.length_append]; exact hw
      -- the new entry, and the ones before it
      have next : ∀ o : Option Src, (o = none → moveRule e done l.how = none) →
          ∀ (i : Nat) (l' : Line), (old ++ [l])[i]? = some l' → (done ++ [o])[i]? = some none → moveRule e ((done ++ [o]).take i) l'.how = none := fun o ho i l' h1 h2 => by
        by_cases hi : i < old.length
        · rw [List.getElem?_append_left hi] at h1
          rw [List.getElem?_append_left (h.length ▸ hi)] at h2
          rw [List.take_append_of_le_length (by have := h.length; omega)]
          exact hp i l' h1 h2
        · have hi' := (List.getElem?_eq_some_iff.mp h1).1
          rw [List.length_append] at hi'
          have hi' : i = old.length := Nat.le_antisymm (Nat.le_of_lt_succ hi') (Nat.not_lt.mp hi)
          subst hi'
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at h1
          rw [List.getElem?_append_right (Nat.le_of_eq h.length), h.length, Nat.sub_self] at h2
          cases h1
          rw [← h.length, List.take_left]
          exact ho (Option.some.inj h2)
      rw [split_]
      unfold replay
      split
      · rename_i e'
        split
        · rename_i hr
          obtain ⟨how, -, e'⟩ := Option.bind_eq_some_iff.mp e'
          exact replay_lost (h.some (hr ▸ e')) hw' (next _ nofun)
        · rename_i hr
          refine replay_lost (h.none l) hw' (next _ fun _ => ?_)
          cases hm : moveRule e done l.how with
          | none => rfl
          | some how =>
            obtain ⟨_, _, hk⟩ := replay_keeps h hl hm
            rw [hm, Option.bind_some, hk] at e'
            cases e'; exact absurd rfl hr
      · rename_i e'
        refine replay_lost (h.none l) hw' (next _ fun _ => ?_)
        cases hm : moveRule e done l.how with
        | none => rfl
        | some how =>
          obtain ⟨_, _, hk⟩ := replay_keeps h hl hm
          rw [hm, Option.bind_some, hk] at e'
          cases e'

/-! ## The state after an edit -/

/-- The guards that no fact implies. A guard can have been pushed out by a fact that has gone. -/
def missing (gs : List Con) (facts : List Fact) : List Fact := (initial gs).facts.filter fun g => !facts.any fun f => implied g.row f.row

/-- **The state for the other guards**: the archive again, the active facts that still have evidence, and the guards that none of them implies. The counts start again. -/
def edited (e : Edit) (n : Nat) (gs : List Con) (st : State) : State :=
  let (lines, done) := replay e n (e.on gs) st.lines [] []
  let kept := st.facts.filterMap fun f => (moveSrc e done f.src).map fun s => { f with src := s }
  let facts := kept ++ missing (e.on gs) kept
  { lines, facts, clock := st.clock, peak := facts.length }

/-- **What is retained is true of the edited system**: step M23's check accepts the archive, and each active fact is there. -/
theorem edit_good {st : State} {e : Edit} (h : Good n gs st) (hw : ∀ c ∈ e.on gs, c.cs.length = n) : Good n (e.on gs) (edited e n gs st) := by
  have hr := replay_ok (n := n) (e := e) (gs' := e.on gs) (ls := st.lines) (old := []) (new := []) (done := []) ⟨rfl, rfl, fun _ _ h => nomatch h⟩
  rw [List.nil_append] at hr
  refine ⟨hr.checked, fun f hf => ?_⟩
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨g, hg, hf⟩ := List.mem_filterMap.mp hf
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hf
    exact moveSrc_find (rest := []) hr hs (by rw [List.append_nil]; exact h.live g hg)
  · have hg := (initial_good hw).live f (List.mem_filter.mp hf).1
    have := find_grown (more := (edited e n gs st).lines) (Nat.zero_le (edited e n gs st).lines.length) hg
    exact this

/-- The table, settled for the facts after the edit. -/
def resume (rule : Rule) (lim : Limits) (n : Nat) (gs : List Con) (e : Edit) (st : State) (t : Table) (fuel : Nat) : Done n (e.on gs) :=
  let st := edited e n gs st
  rounds rule lim n (e.on gs) lim.rounds fuel ⟨st, settle rule st.facts t, 0, 0, 0⟩

/-- **After an edit, the settled table changes nothing**: the reply, its evidence and the state are what step M51's rounds give from the edited state without any table. -/
theorem resume_same {rule : Rule} {st : State} {t : Table} {e : Edit} {fuel : Nat} (h : Good n gs st) (ht : t.Stands n st.facts) (hw : ∀ c ∈ e.on gs, c.cs.length = n) :
    (resume rule lim n gs e st t fuel).done = M51Retire.rounds lim n (e.on gs) lim.rounds fuel (edited e n gs st) :=
  (rounds_same _ _ _ (edit_good h hw) (settle_stands fun g hg => (ht g hg).1)).1

/-- One active fact is left out. -/
def leave (k : Nat) (st : State) : State := { st with facts := st.facts.eraseIdx k }

theorem leave_good {st : State} {k : Nat} (h : Good n gs st) : Good n gs (leave k st) := ⟨h.checked, fun f hf => h.live f (List.mem_of_mem_eraseIdx hf)⟩

/-- **After an active fact was left out**, too. -/
theorem leave_same {rule : Rule} {st : State} {t : Table} {k fuel : Nat} (h : Good n gs st) (ht : t.Stands n st.facts) :
    (rounds rule lim n gs lim.rounds fuel ⟨leave k st, settle rule (leave k st).facts t, 0, 0, 0⟩).done = M51Retire.rounds lim n gs lim.rounds fuel (leave k st) :=
  (rounds_same _ _ _ (leave_good h) (settle_stands fun g hg => (ht g hg).1)).1

end Cleap.Bridge.M119Retry
