import Cleap.Bridge.M46Allow
import Cleap.Bridge.M56Scale

/-!
# Cleap.Bridge.M106Order: one large divisor before the scan of all divisors (step M106, an experiment)

doc/TASK-LEAN-AFTER-928.md M106; doc/reports/REPORT-M106.md. Step M46's finder divides each fact by 2, 3, 4 and so on, and pays for each divisor from one allowance.
A row such as `d t - d a - d b - (d - 1) ≤ 0` needs the divisor `d`, which the scan reaches last or not at all. Here the greatest common divisor of a row's
coefficients can be tried first. The order is a parameter that comes with a proof that it tries the same divisors as step M46, each of them once.

* `Span`, `sweep`: a run of divisors of one fact, and the walk through several runs, paid for as in step M46.
* `Order`: what is tried first and what afterwards. `Order.all`: together these are step M30's cuts. `scan`, `row`, `front`, `wait`: the four orders.
* `find`: the finder with an order. **A divisor of a fact is tried in one round only**, since a second time it changes nothing (`Tried.same`).
* `find_scan`: with the order `scan` this is step M46's finder with a larger allowance: it has the reply and the evidence, and leaves out the repetitions.
* `findPrimitive`: the finder on rows that step M56 divided before.
* `seek_excl`, `seekValue_excl`, `seek_result`: what the answers say of the original term, for each order and allowance.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M106Order

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound hiding find rounds seek seekValue seek_excl seekValue_excl seek_result Limits Work
open Cleap.Bridge.M46Allow hiding find rounds seek seekValue seek_excl seekValue_excl seek_result
open Cleap.Bridge.M56Scale (common common_dvd)

/-! ## Runs of divisors -/

/-- The divisors `d`, `d + 1`, …, `todo` of them, of one fact. -/
structure Span where
  fact : Src
  row : Row
  d : Nat
  todo : Nat

def Span.cuts (p : Span) : List Cut := cutsFrom p.fact p.row p.d p.todo

section Sweep

variable {σ : Type} (f : σ → Cut → σ)

/-- All runs, as `M46Allow.walk`: with the result, what is left of the allowance, and the first divisor that it didn't reach. -/
def sweep : List Span → Nat → σ → σ × Nat × Option Missed
  | [], allow, st => (st, allow, none)
  | p :: ps, allow, st => match divisors f p.fact p.row allow p.todo p.d st with
    | (st, left, none) => sweep ps left st
    | (st, left, some m) => (st, left, some m)

end Sweep

/-- The cuts of several runs. A specification: nobody makes this list. -/
def expand (ps : List Span) : List Cut := ps.flatMap Span.cuts

theorem expand_cons (p : Span) (ps : List Span) : expand (p :: ps) = p.cuts ++ expand ps := rfl

theorem expand_append (ps qs : List Span) : expand (ps ++ qs) = expand ps ++ expand qs := List.flatMap_append

/-- **What a sweep does**: the first cuts of the list, as many as the allowance has. A divisor is reported missing exactly if one is. -/
theorem sweep_spec {σ : Type} {f : σ → Cut → σ} (ps : List Span) (allow : Nat) (st : σ) :
    (sweep f ps allow st).1 = ((expand ps).take allow).foldl f st ∧
    (sweep f ps allow st).2.1 = allow - (expand ps).length ∧
    ((sweep f ps allow st).2.2 = none ↔ (expand ps).length ≤ allow) := by
  induction ps generalizing allow st with
  | nil => simp [sweep, expand]
  | cons p ps ih =>
    obtain ⟨h1, h2, h3⟩ := divisors_eq (f := f) p.fact p.row allow p.todo p.d st
    rw [sweep, expand_cons, List.take_append, List.foldl_append, List.length_append, Span.cuts, cutsFrom_length, ← h1]
    generalize divisors f p.fact p.row allow p.todo p.d st = e at h1 h2 h3 ⊢
    obtain ⟨st', left, m⟩ := e
    cases m with
    | none =>
      have h := ih left st'
      dsimp only at h2 ⊢
      rw [h2] at h
      have := h3.mp rfl
      clear h3
      obtain ⟨g1, g2, g3⟩ := h
      rw [h2]
      exact ⟨g1, by clear g3; omega, g3.trans ⟨fun _ => by clear g3; omega, fun _ => by clear g3; omega⟩⟩
    | some m =>
      have : ¬ p.todo ≤ allow := fun h => nomatch h3.mpr h
      clear h3
      dsimp only at h2 ⊢
      refine ⟨?_, by omega, nofun, fun _ => by omega⟩
      rw [show allow - p.todo = 0 by omega]; rfl

/-! ## The orders -/

/-- **An order of the divisors.** For the facts that are new it has the runs that come first and those that come afterwards. Together they are the cuts of
step M30, each of them once, so an order can't leave one out or try one twice. -/
structure Order where
  first : List (Src × Row) → List Span
  rest : List (Src × Row) → List Span
  /-- Whether the second part waits for a later round where the first one gave a new fact. -/
  waits : Bool
  all : ∀ facts, (expand (first facts) ++ expand (rest facts)).Perm (cuts facts)

/-- All divisors of a fact, as step M30 has them. -/
def whole : Src × Row → Span
  | (s, r) => ⟨s, r, 2, largest r - 1⟩

/-- The greatest common divisor of the coefficients, where it is above 1. -/
def top : Src × Row → List Span
  | (s, r) => if 2 ≤ common r.1 then [⟨s, r, common r.1, 1⟩] else []

/-- The other divisors: those below it and those above. -/
def others : Src × Row → List Span
  | (s, r) => if 2 ≤ common r.1 then [⟨s, r, 2, common r.1 - 2⟩, ⟨s, r, common r.1 + 1, largest r - common r.1⟩] else [whole (s, r)]

theorem expand_whole (facts : List (Src × Row)) : expand (facts.map whole) = cuts facts := by
  induction facts with
  | nil => rfl
  | cons x facts ih => rw [List.map_cons, expand_cons, ih, cuts_cons]; rfl

theorem le_largest {r : Row} {c : Int} (h : c ∈ r.1) : c.natAbs ≤ largest r := by
  have grow : ∀ (cs : List Int) (m : Nat), m ≤ cs.foldl (fun m c => max m c.natAbs) m := fun cs => by
    induction cs with
    | nil => exact fun m => Nat.le_refl m
    | cons a cs ih => exact fun m => Nat.le_trans (Nat.le_max_left ..) (ih _)
  have : ∀ (cs : List Int) (m : Nat), c ∈ cs → c.natAbs ≤ cs.foldl (fun m c => max m c.natAbs) m := fun cs => by
    induction cs with
    | nil => exact fun _ h => nomatch h
    | cons a cs ih =>
      intro m h
      cases h with
      | head => exact Nat.le_trans (Nat.le_max_right ..) (grow cs _)
      | tail _ h => exact ih _ h
  exact this r.1 0 h

/-- The common divisor is one of the divisors that step M30 tries. -/
theorem common_le (r : Row) : common r.1 ≤ largest r := by
  by_cases h : ∃ c ∈ r.1, c.natAbs ≠ 0
  · obtain ⟨c, hc, h0⟩ := h
    exact Nat.le_trans (Nat.le_of_dvd (by omega) (common_dvd c hc)) (le_largest hc)
  · have : ∀ cs : List Int, (∀ c ∈ cs, c.natAbs = 0) → common cs = 0 := fun cs => by
      induction cs with
      | nil => exact fun _ => rfl
      | cons c cs ih => exact fun h => by rw [common, h c (.head _), ih fun c hc => h c (.tail _ hc)]; rfl
    rw [this r.1 fun c hc => Decidable.byContradiction fun h0 => h ⟨c, hc, h0⟩]
    exact Nat.zero_le _

theorem cutsFrom_append (s : Src) (r : Row) (d a b : Nat) : cutsFrom s r d (a + b) = cutsFrom s r d a ++ cutsFrom s r (d + a) b := by
  rw [cutsFrom, cutsFrom, cutsFrom, ← List.map_append, List.range'_append_1]

/-- **One fact**: its common divisor and the others are all of its divisors, each of them once. -/
theorem top_others (x : Src × Row) : (expand (top x) ++ expand (others x)).Perm (whole x).cuts := by
  obtain ⟨s, r⟩ := x
  by_cases h : 2 ≤ common r.1
  · have hl := common_le r
    rw [show top (s, r) = _ from ite_eq_left h, show others (s, r) = _ from ite_eq_left h]
    have e : (whole (s, r)).cuts = cutsFrom s r 2 (common r.1 - 2) ++ (cutsFrom s r (common r.1) 1 ++ cutsFrom s r (common r.1 + 1) (largest r - common r.1)) := by
      show cutsFrom s r 2 (largest r - 1) = _
      have h1 := cutsFrom_append s r 2 (common r.1 - 2) (1 + (largest r - common r.1))
      rw [show common r.1 - 2 + (1 + (largest r - common r.1)) = largest r - 1 by omega, show 2 + (common r.1 - 2) = common r.1 by omega,
        cutsFrom_append s r (common r.1)] at h1
      exact h1
    rw [e]
    simp only [expand, List.flatMap_cons, List.flatMap_nil, List.append_nil, Span.cuts]
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  · rw [show top (s, r) = _ from ite_eq_right h, show others (s, r) = _ from ite_eq_right h]
    show (expand [whole (s, r)]).Perm _
    rw [expand_cons]; exact .of_eq (List.append_nil _)

/-- Step M46's order. -/
def scan : Order where
  first _ := []
  rest facts := facts.map whole
  waits := false
  all facts := by rw [expand_whole]; exact .refl _

/-- Fact by fact, the common divisor first. -/
def row : Order where
  first _ := []
  rest facts := facts.flatMap fun x => top x ++ others x
  waits := false
  all facts := by
    show (expand (facts.flatMap fun x => top x ++ others x)).Perm (cuts facts)
    rw [← expand_whole]
    induction facts with
    | nil => exact .refl _
    | cons x facts ih =>
      rw [List.flatMap_cons, List.map_cons, expand_cons, expand_append, expand_append]
      exact (top_others x).append ih

theorem front_all (facts : List (Src × Row)) : (expand (facts.flatMap top) ++ expand (facts.flatMap others)).Perm (cuts facts) := by
  rw [← expand_whole]
  induction facts with
  | nil => exact .refl _
  | cons x facts ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.map_cons, expand_cons, expand_append, expand_append, List.append_assoc]
    refine .trans ?_ ((top_others x).append ih)
    rw [List.append_assoc]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

/-- The common divisors of all facts, and then the scan of all facts. -/
def front : Order := ⟨fun facts => facts.flatMap top, fun facts => facts.flatMap others, false, front_all⟩

/-- As `front`, but the scan waits as long as common divisors give new facts. -/
def wait : Order := { front with waits := true }

/-- **For each fact, the number of divisors is that of step M30**, whatever the order is. -/
theorem Order.length (o : Order) (facts : List (Src × Row)) : (expand (o.first facts)).length + (expand (o.rest facts)).length = (cuts facts).length := by
  rw [← List.length_append]; exact (o.all facts).length_eq

/-! ## The finder -/

variable {n : Nat} {gs : List Con}

/-- The rounds. `ahead` and `behind`: how many facts were through the first and through the second part of the order. Facts are only appended, so the ones that
follow are new. -/
def rounds (o : Order) (n : Nat) (gs : List Con) (limit : Nat) : (k fuel allow : Nat) → Option Missed → (ahead behind : Nat) → State → Rest n gs
  | 0, fuel, allow, missed, _, _, st => ⟨.stopped .rounds, 0, fuel, allow, st.facts.length, missed⟩
  | k + 1, fuel, allow, missed, ahead, behind, st => match before n gs limit fuel st with
    | .done r fuel => ⟨r, k + 1, fuel, allow, st.facts.length, missed⟩
    | .go st' fuel =>
      let (st1, allow, m1) := sweep (keep n gs limit) (o.first (st.facts.drop ahead)) allow st'
      if o.waits && st'.facts.length < st1.facts.length then rounds o n gs limit k fuel allow (missed <|> m1) st.facts.length behind st1
      else
        let (st2, allow, m2) := sweep (keep n gs limit) (o.rest (st.facts.drop behind)) allow st1
        let missed := missed <|> m1 <|> m2
        if st2.facts.length = st.facts.length then ⟨.stopped (if st2.full then .facts else .closed), k + 1, fuel, allow, st.facts.length, missed⟩
        else rounds o n gs limit k fuel allow missed st.facts.length st.facts.length st2

/-- **The finder**, for `n` unknowns and the rows `gs`. -/
def find (o : Order) (lim : Limits) (n : Nat) (gs : List Con) : Found n gs × Work :=
  let e := rounds o n gs lim.facts lim.rounds lim.pivots lim.divisors none 0 0 (initial gs)
  (conclude e.reply e.missed, ⟨⟨lim.rounds - e.rounds, lim.pivots - e.fuel, e.facts⟩, lim.divisors - e.allow⟩)

/-! ## A divisor that was tried changes nothing -/

/-- The source is there, once there are `m` lines. -/
def within (m : Nat) : Src → Prop
  | .line i => i < m
  | _ => True

/-- Later in the same search: lines and facts are only appended. -/
structure Later (st st' : State) : Prop where
  lines : ∃ more, st'.lines = st.lines ++ more
  facts : ∃ more, st'.facts = st.facts ++ more
  full : st.full = true → st'.full = true

theorem Later.refl (st : State) : Later st st := ⟨⟨[], (List.append_nil _).symm⟩, ⟨[], (List.append_nil _).symm⟩, id⟩

theorem Later.trans {a b c : State} (h : Later a b) (g : Later b c) : Later a c :=
  let ⟨x, hx⟩ := h.lines; let ⟨y, hy⟩ := g.lines; let ⟨u, hu⟩ := h.facts; let ⟨v, hv⟩ := g.facts
  ⟨⟨x ++ y, by rw [hy, hx, List.append_assoc]⟩, ⟨u ++ v, by rw [hv, hu, List.append_assoc]⟩, g.full ∘ h.full⟩

/-- Every fact is a row of the request or a line that is there. -/
def Good (st : State) : Prop := ∀ x ∈ st.facts, within st.lines.length x.1

def look (n : Nat) (gs : List Con) (st : State) : Src → Except Why Row := M23Round.find n gs st.lines st.lines.length

/-- The row that a sum gives, before a division. -/
def summed (n : Nat) (see : Src → Except Why Row) : List (Int × Src) → Option Row
  | [(1, s)] => (see s).toOption
  | ps => (total n see ps).toOption

/-- The row that a cut gives. -/
def gives (n : Nat) (see : Src → Except Why Row) (c : List (Int × Src)) (divisor : Row → Nat) : Option Row :=
  (summed n see c).bind fun r => if divisor r ≤ 1 then some r else (derive n (fun _ => .ok r) (.div (divisor r) (.row 0))).toOption

theorem find_line {ls : List Line} {l : Line} : M23Round.find n gs (ls ++ [l]) (ls ++ [l]).length (.line ls.length) = .ok l.says := by
  dsimp only [M23Round.find]
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  exact ite_eq_left (by rw [List.length_append]; exact Nat.lt_succ_self _)

/-- The first half of `State.add`: the sum as a line, or the one fact that it consists of. -/
def summing (n : Nat) (gs : List Con) (lines : List Line) (parts : List (Int × Src)) : Option (List Line × Src × Row) :=
  match parts with
  | [(1, s)] => match M23Round.find n gs lines lines.length s with
    | .ok r => some (lines, s, r)
    | .error _ => none
  | _ => push n gs lines (.sum parts)

theorem push_spec (lines : List Line) (how : Rule) :
    ((derive n (M23Round.find n gs lines lines.length) how).toOption = none ∧ push n gs lines how = none) ∨
    ∃ r, (derive n (M23Round.find n gs lines lines.length) how).toOption = some r ∧ push n gs lines how = some (lines ++ [⟨how, r⟩], .line lines.length, r) := by
  unfold push
  cases derive n (M23Round.find n gs lines lines.length) how with
  | error w => exact .inl ⟨rfl, rfl⟩
  | ok r => exact .inr ⟨r, rfl, rfl⟩

theorem within_of_find {ls : List Line} {s : Src} {r : Row} (h : M23Round.find n gs ls ls.length s = .ok r) : within ls.length s := by
  cases s with
  | row | unknown => trivial
  | line i =>
    dsimp only [M23Round.find] at h
    split at h
    · split at h
      · assumption
      · cases h
    · cases h

theorem summing_spec (lines : List Line) (parts : List (Int × Src)) :
    (summed n (M23Round.find n gs lines lines.length) parts = none ∧ summing n gs lines parts = none) ∨
    ∃ r more s, summed n (M23Round.find n gs lines lines.length) parts = some r ∧ summing n gs lines parts = some (lines ++ more, s, r) ∧
      M23Round.find n gs (lines ++ more) (lines ++ more).length s = .ok r := by
  unfold summed summing
  split
  · rename_i s
    cases h : M23Round.find n gs lines lines.length s with
    | error w => exact .inl ⟨rfl, rfl⟩
    | ok r => exact .inr ⟨r, [], s, rfl, by rw [List.append_nil], by rw [List.append_nil]; exact h⟩
  · rcases push_spec (n := n) (gs := gs) lines (.sum parts) with ⟨h, g⟩ | ⟨r, h, g⟩
    · exact .inl ⟨h, g⟩
    · exact .inr ⟨r, _, _, h, g, find_line (l := ⟨_, r⟩)⟩

/-- **What `State.add` does.** Nothing, where the rule gives no row or one fact implies it. Else the row is a new fact, or it is noted that the facts are full. -/
theorem add_cases (limit : Nat) (st : State) (parts : List (Int × Src)) (d : Row → Nat) :
    (gives n (look n gs st) parts d = none ∧ st.add n gs limit parts d = st) ∨
    ∃ r, gives n (look n gs st) parts d = some r ∧
      ((st.facts.any (implied r ·.2) = true ∧ st.add n gs limit parts d = st) ∨
       (st.facts.any (implied r ·.2) = false ∧ limit ≤ st.facts.length ∧ st.add n gs limit parts d = { st with full := true }) ∨
       st.facts.any (implied r ·.2) = false ∧ st.facts.length < limit ∧ ∃ more s, within (st.lines ++ more).length s ∧ st.add n gs limit parts d = ⟨st.lines ++ more, st.facts ++ [(s, r)], st.full⟩) := by
  have e : st.add n gs limit parts d = match (summing n gs st.lines parts).bind (fun (lines, s, r) =>
      if d r ≤ 1 then some (lines, s, r) else push n gs lines (.div (d r) s)) with
    | none => st
    | some (lines, s, r) => if st.facts.any (implied r ·.2) then st else if limit ≤ st.facts.length then { st with full := true }
        else { st with lines, facts := st.facts ++ [(s, r)] } := rfl
  have finish : ∀ (more : List Line) (s : Src) (r : Row), within (st.lines ++ more).length s →
      let after := if st.facts.any (implied r ·.2) then st else if limit ≤ st.facts.length then { st with full := true }
        else { st with lines := st.lines ++ more, facts := st.facts ++ [(s, r)] }
      ((st.facts.any (implied r ·.2) = true ∧ after = st) ∨
        (st.facts.any (implied r ·.2) = false ∧ limit ≤ st.facts.length ∧ after = { st with full := true }) ∨
        st.facts.any (implied r ·.2) = false ∧ st.facts.length < limit ∧ ∃ more s, within (st.lines ++ more).length s ∧ after = ⟨st.lines ++ more, st.facts ++ [(s, r)], st.full⟩) := fun more s r hs => by
    dsimp only
    split
    · rename_i h; exact .inl ⟨h, rfl⟩
    · rename_i ha
      have ha := Bool.eq_false_iff.mpr ha
      split
      · rename_i h; exact .inr (.inl ⟨ha, h, rfl⟩)
      · rename_i h; exact .inr (.inr ⟨ha, Nat.lt_of_not_le h, more, s, hs, rfl⟩)
  unfold gives look
  rw [e]
  rcases summing_spec (n := n) (gs := gs) st.lines parts with ⟨h, g⟩ | ⟨r, more, s, h, g, hf⟩
  · rw [h, g]; exact .inl ⟨rfl, rfl⟩
  · rw [h, g, Option.bind_some, Option.bind_some]
    dsimp only
    split
    · exact .inr ⟨r, rfl, finish more s r (within_of_find hf)⟩
    · have hd : derive n (M23Round.find n gs (st.lines ++ more) (st.lines ++ more).length) (.div (d r) s) = derive n (fun _ => .ok r) (.div (d r) (.row 0)) := by
        dsimp only [derive]; rw [hf]
      rcases push_spec (n := n) (gs := gs) (st.lines ++ more) (.div (d r) s) with ⟨h, g⟩ | ⟨r', h, g⟩
      · rw [g, ← hd, h]; exact .inl ⟨rfl, rfl⟩
      · rw [g, ← hd, h]
        refine .inr ⟨r', rfl, ?_⟩
        have := finish (more ++ [⟨.div (d r) s, r'⟩]) (.line (st.lines ++ more).length) r' (by
          rw [← List.append_assoc, List.length_append (bs := [_])]; exact Nat.lt_succ_self _)
        rw [← List.append_assoc] at this
        exact this

theorem add_later (limit : Nat) (st : State) (parts : List (Int × Src)) (d : Row → Nat) : Later st (st.add n gs limit parts d) := by
  rcases add_cases (n := n) (gs := gs) limit st parts d with ⟨-, h⟩ | ⟨r, -, ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, more, s, -, h⟩⟩ <;> rw [h]
  · exact .refl _
  · exact .refl _
  · exact ⟨⟨[], (List.append_nil _).symm⟩, ⟨[], (List.append_nil _).symm⟩, fun _ => rfl⟩
  · exact ⟨⟨more, rfl⟩, ⟨_, rfl⟩, id⟩

theorem within_mono {a b : Nat} (h : a ≤ b) {s : Src} : within a s → within b s := by
  cases s with
  | row | unknown => exact id
  | line i => exact fun hi => Nat.lt_of_lt_of_le hi h

theorem Later.length {st st' : State} (h : Later st st') : st.lines.length ≤ st'.lines.length := by
  obtain ⟨more, hm⟩ := h.lines; rw [hm, List.length_append]; exact Nat.le_add_right _ _

theorem add_good {limit : Nat} {st : State} (hg : Good st) (parts : List (Int × Src)) (d : Row → Nat) : Good (st.add n gs limit parts d) := by
  rcases add_cases (n := n) (gs := gs) limit st parts d with ⟨-, h⟩ | ⟨r, -, ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, more, s, hs, h⟩⟩ <;> rw [h]
  · exact hg
  · exact hg
  · exact hg
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact within_mono (by rw [List.length_append]; exact Nat.le_add_right _ _) (hg x hx)
    · rw [List.mem_singleton.mp hx]; exact hs

/-- **The cut has been dealt with**: its row is implied by a fact, or it was left out and the facts are full. -/
def Tried (n : Nat) (gs : List Con) (limit : Nat) (st : State) (c : Cut) : Prop :=
  ∀ r, gives n (look n gs st) c.1 (fun _ => c.2) = some r → st.facts.any (implied r ·.2) = true ∨ (limit ≤ st.facts.length ∧ st.full = true)

/-- **To try it again changes nothing.** -/
theorem Tried.same {limit : Nat} {st : State} {c : Cut} (h : Tried n gs limit st c) : keep n gs limit st c = st := by
  rcases add_cases (n := n) (gs := gs) limit st c.1 (fun _ => c.2) with ⟨-, g⟩ | ⟨r, hr, ⟨-, g⟩ | ⟨ha, hl, g⟩ | ⟨ha, hl, -⟩⟩
  · exact g
  · exact g
  · rcases h r hr with h | ⟨-, h⟩
    · rw [ha] at h; cases h
    · refine Eq.trans g ?_
      rw [← h]
  · rcases h r hr with h | ⟨h, -⟩
    · rw [ha] at h; cases h
    · exact absurd h (Nat.not_le_of_lt hl)

theorem implied_refl (r : Row) : implied r r = true := by
  have : ∀ cs : List Int, ((cs.zip cs).all fun (a, b) => decide (a ≤ b)) = true := fun cs => by
    induction cs with
    | nil => rfl
    | cons c cs ih => rw [List.zip_cons_cons, List.all_cons, ih, Bool.and_true]; exact decide_eq_true (Int.le_refl c)
  unfold implied
  rw [this, Bool.and_true]; exact decide_eq_true (Int.le_refl _)

/-- The sources of the cut are there. -/
def Named (m : Nat) (c : Cut) : Prop := ∀ p ∈ c.1, within m p.2

theorem find_later {st st' : State} (h : Later st st') {s : Src} (hs : within st.lines.length s) : look n gs st' s = look n gs st s := by
  obtain ⟨more, hm⟩ := h.lines
  cases s with
  | row | unknown => rfl
  | line i =>
    have hs : i < st.lines.length := hs
    dsimp only [look, M23Round.find]
    rw [hm, List.getElem?_append_left hs, List.getElem?_eq_getElem hs]
    dsimp only
    rw [ite_eq_left hs, ite_eq_left (by rw [List.length_append]; omega)]

theorem total_same {see see' : Src → Except Why Row} : ∀ {ps : List (Int × Src)}, (∀ p ∈ ps, see' p.2 = see p.2) → total n see' ps = total n see ps
  | [], _ => rfl
  | (m, s) :: ps, h => by
    unfold total
    rw [h _ (.head _), total_same fun p hp => h p (.tail _ hp)]

theorem gives_same {see see' : Src → Except Why Row} {ps : List (Int × Src)} (h : ∀ p ∈ ps, see' p.2 = see p.2) (d : Row → Nat) :
    gives n see' ps d = gives n see ps d := by
  have : summed n see' ps = summed n see ps := by
    unfold summed
    split
    · rw [h _ (.head _)]
    · rw [total_same h]
  unfold gives; rw [this]

/-- **What was tried stays tried.** -/
theorem Tried.later {limit : Nat} {st st' : State} {c : Cut} (hn : Named st.lines.length c) (h : Later st st') (ht : Tried n gs limit st c) :
    Tried n gs limit st' c := by
  intro r hr
  rw [gives_same (see := look n gs st) fun p hp => find_later h (hn p hp)] at hr
  obtain ⟨more, hm⟩ := h.facts
  rcases ht r hr with ha | ⟨hl, hf⟩
  · exact .inl (by rw [hm, List.any_append, ha]; rfl)
  · exact .inr ⟨by rw [hm, List.length_append]; omega, h.full hf⟩

/-- **After it is made, a cut has been dealt with.** -/
theorem keep_tried (limit : Nat) {st : State} {c : Cut} (hn : Named st.lines.length c) : Tried n gs limit (keep n gs limit st c) c := by
  have hl : Later st (keep n gs limit st c) := add_later ..
  intro r hr
  rw [gives_same (see := look n gs st) fun p hp => find_later hl (hn p hp)] at hr
  rcases add_cases (n := n) (gs := gs) limit st c.1 (fun _ => c.2) with ⟨g, -⟩ | ⟨r', hr', h⟩
  · rw [g] at hr; cases hr
  · cases hr'.symm.trans hr
    rcases h with ⟨ha, g⟩ | ⟨-, hl, g⟩ | ⟨-, -, more, s, -, g⟩
    · exact .inl (by rw [show keep n gs limit st c = st from g]; exact ha)
    · exact .inr (by rw [show keep n gs limit st c = _ from g]; exact ⟨hl, rfl⟩)
    · refine .inl ?_
      rw [show keep n gs limit st c = _ from g]
      dsimp only
      rw [List.any_append, List.any_cons, implied_refl, Bool.true_or, Bool.or_true]

/-! ## Several cuts -/

theorem fold_later (limit : Nat) : ∀ (cs : List Cut) (st : State), Later st (cs.foldl (keep n gs limit) st)
  | [], st => .refl st
  | _ :: cs, _ => (add_later ..).trans (fold_later limit cs _)

theorem fold_good {limit : Nat} : ∀ (cs : List Cut) {st : State}, Good st → Good (cs.foldl (keep n gs limit) st)
  | [], _, h => h
  | _ :: cs, _, h => fold_good cs (add_good (limit := limit) h _ _)

theorem fold_same {limit : Nat} {st : State} : ∀ {cs : List Cut}, (∀ c ∈ cs, Tried n gs limit st c) → cs.foldl (keep n gs limit) st = st
  | [], _ => rfl
  | c :: cs, h => by
    rw [List.foldl_cons, (h c (.head _)).same]
    exact fold_same fun c hc => h c (.tail _ hc)

theorem Named.mono {a b : Nat} (h : a ≤ b) {c : Cut} (hn : Named a c) : Named b c := fun p hp => within_mono h (hn p hp)

theorem fold_tried {limit : Nat} : ∀ {cs : List Cut} {st : State}, (∀ c ∈ cs, Named st.lines.length c) →
    ∀ c ∈ cs, Tried n gs limit (cs.foldl (keep n gs limit) st) c
  | c :: cs, _, h, _, .head _ => (keep_tried limit (h c (.head _))).later ((h c (.head _)).mono (add_later ..).length) (fold_later limit cs _)
  | _ :: _, _, h, c', .tail _ hc => fold_tried (fun c hc => (h c (.tail _ hc)).mono (add_later ..).length) c' hc

theorem cuts_named {m : Nat} : ∀ {facts : List (Src × Row)}, (∀ x ∈ facts, within m x.1) → ∀ c ∈ cuts facts, Named m c
  | [], _, _, h => nomatch h
  | (s, r) :: facts, h, c, hc => by
    rw [cuts_cons] at hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨d, -, rfl⟩ := List.mem_map.mp hc
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h _ (.head _)
      · obtain ⟨⟨a, j⟩, -, hq⟩ := List.mem_filterMap.mp hp
        dsimp only at hq
        split at hq
        · cases hq
        · cases hq; trivial
    · exact cuts_named (fun x hx => h x (.tail _ hx)) c hc

/-- A round only appends. -/
theorem bounds_later {limit : Nat} : ∀ {js : List Nat} {fuel fuel' : Nat} {t : Tab} {st st' : State},
    bounds n gs limit js fuel t st = (.inr st', fuel') → Good st → Later st st' ∧ Good st'
  | [], _, _, _, _, _, h, hg => by cases h; exact ⟨.refl _, hg⟩
  | _ :: _, _, _, _, _, _, h, hg => by
    unfold bounds at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · exact bounds_later h hg
    · split at h
      · cases h
      · have := bounds_later h (add_good hg _ _)
        exact ⟨(add_later ..).trans this.1, this.2⟩

theorem before_later {limit fuel fuel' : Nat} {st st' : State} (h : before n gs limit fuel st = .go st' fuel') (hg : Good st) : Later st st' ∧ Good st' := by
  unfold before at h
  split at h
  · cases h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i hb; cases h; exact bounds_later hb hg

/-! ## Step M46's order without the repetitions -/

theorem sweep_whole {σ : Type} (f : σ → Cut → σ) : ∀ (facts : List (Src × Row)) (allow : Nat) (st : σ), sweep f (facts.map whole) allow st = walk f facts allow st
  | [], _, _ => rfl
  | (s, r) :: facts, allow, st => by
    rw [List.map_cons]
    unfold sweep walk whole
    dsimp only
    split <;> rename_i h <;> rw [h]
    exact sweep_whole f facts _ _

theorem walk_append {σ : Type} (f : σ → Cut → σ) : ∀ (xs ys : List (Src × Row)) (allow : Nat) (st : σ),
    walk f (xs ++ ys) (allow + (cuts xs).length) st = walk f ys allow ((cuts xs).foldl f st)
  | [], _, _, _ => rfl
  | (s, r) :: xs, ys, allow, st => by
    obtain ⟨h1, h2, h3⟩ := divisors_eq (f := f) s r (allow + (cuts ((s, r) :: xs)).length) (largest r - 1) 2 st
    have hc : (cuts ((s, r) :: xs)).length = largest r - 1 + (cuts xs).length := by rw [cuts_cons, List.length_append, cutsFrom_length]
    rw [List.cons_append, walk, cuts_cons, List.foldl_append, ← walk_append f xs ys]
    rw [← cuts_cons]
    rw [List.take_of_length_le (by rw [cutsFrom_length, hc]; omega)] at h1
    generalize divisors f s r (allow + (cuts ((s, r) :: xs)).length) (largest r - 1) 2 st = e at h1 h2 h3 ⊢
    obtain ⟨st', left, m⟩ := e
    dsimp only at h1 h2 h3
    cases h3.mpr (by rw [hc]; omega)
    dsimp only
    rw [h1, h2, hc]
    congr 1; omega

theorem cuts_append (xs ys : List (Src × Row)) : cuts (xs ++ ys) = cuts xs ++ cuts ys := List.flatMap_append

/-- One round with the order `scan`. -/
theorem scan_succ (limit k fuel allow a b : Nat) (missed : Option Missed) (st : State) :
    rounds scan n gs limit (k + 1) fuel allow missed a b st = match before n gs limit fuel st with
      | .done r fuel => ⟨r, k + 1, fuel, allow, st.facts.length, missed⟩
      | .go st' fuel =>
        let (st2, allow, m) := walk (keep n gs limit) (st.facts.drop b) allow st'
        if st2.facts.length = st.facts.length then ⟨.stopped (if st2.full then .facts else .closed), k + 1, fuel, allow, st.facts.length, missed <|> m⟩
        else rounds scan n gs limit k fuel allow (missed <|> m) st.facts.length st.facts.length st2 := by
  rw [rounds]
  cases before n gs limit fuel st with
  | done r fuel => rfl
  | go st' fuel =>
    dsimp only
    rw [show scan.rest (st.facts.drop b) = (st.facts.drop b).map whole from rfl, ← sweep_whole]
    show (if (false && _) = true then _ else _) = _
    rw [Bool.false_and, ite_eq_right Bool.false_ne_true]
    rfl

theorem rounds_zero (limit k fuel : Nat) (m : Missed) (a b : Nat) (st : State) :
    M46Allow.rounds n gs limit k fuel 0 (some m) st = rounds scan n gs limit k fuel 0 (some m) a b st := by
  have zero : ∀ (facts : List (Src × Row)) (st : State), ∃ m, walk (keep n gs limit) facts 0 st = (st, 0, m) := fun facts st =>
    ⟨_, Prod.ext (walk_eq facts 0 st) (Prod.ext ((walk_left facts 0 st).trans (Nat.zero_sub _)) rfl)⟩
  induction k generalizing fuel a b st with
  | zero => rfl
  | succ k ih =>
    rw [M46Allow.rounds, scan_succ]
    cases before n gs limit fuel st with
    | done r fuel => rfl
    | go st' fuel =>
      obtain ⟨m1, h1⟩ := zero st.facts st'
      obtain ⟨m2, h2⟩ := zero (st.facts.drop b) st'
      dsimp only
      rw [h1, h2]
      dsimp only
      split
      · rfl
      · exact ih ..

/-- **The rounds agree**, if step M46's finder has what the repetitions cost in addition. -/
theorem rounds_scan (limit k fuel allow a b : Nat) (missed : Option Missed) (st : State) (hg : Good st)
    (ht : ∀ c ∈ cuts (st.facts.take b), Tried n gs limit st c) :
    ∃ extra, M46Allow.rounds n gs limit k fuel (allow + extra) missed st = rounds scan n gs limit k fuel allow missed a b st := by
  induction k generalizing fuel allow a b missed st with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    simp only [M46Allow.rounds, scan_succ]
    cases hc : before n gs limit fuel st with
    | done r fuel => exact ⟨0, rfl⟩
    | go st' fuel =>
      obtain ⟨hl, hg'⟩ := before_later hc hg
      have hold : ∀ c ∈ cuts (st.facts.take b), Tried n gs limit st' c := fun c hc =>
        (ht c hc).later (cuts_named (fun x hx => hg x (List.mem_of_mem_take hx)) c hc) hl
      have hw : ∀ x, walk (keep n gs limit) st.facts (allow + (x + (cuts (st.facts.take b)).length)) st' =
          walk (keep n gs limit) (st.facts.drop b) (allow + x) st' := fun x => by
        have := walk_append (keep n gs limit) (st.facts.take b) (st.facts.drop b) (allow + x) st'
        rwa [List.take_append_drop, fold_same hold, Nat.add_assoc] at this
      by_cases hn : (cuts (st.facts.drop b)).length ≤ allow
      · have spec : ∀ x, walk (keep n gs limit) (st.facts.drop b) (allow + x) st' =
            ((cuts (st.facts.drop b)).foldl (keep n gs limit) st', allow - (cuts (st.facts.drop b)).length + x, none) := fun x => by
          obtain ⟨h1, h2, h3⟩ := walk_spec (f := keep n gs limit) (st.facts.drop b) (allow + x) st'
          rw [List.take_of_length_le (by clear h3; omega)] at h1
          exact Prod.ext h1 (Prod.ext (h2.trans (show _ = allow - (cuts (st.facts.drop b)).length + x by clear h3; omega)) (h3.mpr (by clear h3; omega)))
        have hnew : Later st' ((cuts (st.facts.drop b)).foldl (keep n gs limit) st') := fold_later ..
        have htake : ((cuts (st.facts.drop b)).foldl (keep n gs limit) st').facts.take st.facts.length = st.facts := by
          obtain ⟨more, hm⟩ := (hl.trans hnew).facts
          rw [hm, List.take_left]
        obtain ⟨extra, he⟩ := ih fuel (allow - (cuts (st.facts.drop b)).length) st.facts.length st.facts.length (missed <|> none)
          ((cuts (st.facts.drop b)).foldl (keep n gs limit) st') (fold_good _ hg') (by
            rw [htake]
            intro c hc
            rw [← List.take_append_drop b st.facts, cuts_append] at hc
            rcases List.mem_append.mp hc with hc | hc
            · exact (hold c hc).later (cuts_named (fun x hx => within_mono hl.length (hg x (List.mem_of_mem_take hx))) c hc) hnew
            · exact fold_tried (cuts_named fun x hx => within_mono hl.length (hg x (List.mem_of_mem_drop hx))) c hc)
        have s0 := spec 0
        rw [Nat.add_zero, Nat.add_zero] at s0
        by_cases hs : ((cuts (st.facts.drop b)).foldl (keep n gs limit) st').facts.length = st.facts.length
        · have h0 := hw 0
          rw [Nat.zero_add, Nat.add_zero, s0] at h0
          refine ⟨(cuts (st.facts.take b)).length, ?_⟩
          dsimp only
          rw [h0, s0]
          dsimp only
          rw [ite_eq_left hs, ite_eq_left hs]
        · refine ⟨extra + (cuts (st.facts.take b)).length, ?_⟩
          dsimp only
          rw [hw, spec, s0]
          dsimp only
          rw [ite_eq_right hs, ite_eq_right hs]
          exact he
      · refine ⟨(cuts (st.facts.take b)).length, ?_⟩
        have h0 := hw 0
        rw [Nat.zero_add, Nat.add_zero] at h0
        dsimp only
        rw [h0]
        obtain ⟨-, h2, h3⟩ := walk_spec (f := keep n gs limit) (st.facts.drop b) allow st'
        generalize walk (keep n gs limit) (st.facts.drop b) allow st' = e at h2 h3 ⊢
        obtain ⟨st'', left, m⟩ := e
        dsimp only at h2 h3 ⊢
        split
        · rfl
        · cases m with
          | none => exact absurd (h3.mp rfl) hn
          | some m =>
            obtain rfl : left = 0 := h2.trans (by clear h3; omega)
            cases missed with
            | none => exact rounds_zero ..
            | some _ => exact rounds_zero ..

/-- **With step M46's order this is step M46's finder with a larger allowance**, as much larger as the repetitions cost there: the same reply, evidence, rounds, simplex steps
and facts. So leaving out the repetitions loses nothing, for each allowance. -/
theorem find_scan (lim : Limits) (n : Nat) (gs : List Con) : ∃ extra,
    let e := M46Allow.find { lim with divisors := lim.divisors + extra } n gs
    (find scan lim n gs).1 = e.1 ∧ (find scan lim n gs).2.toWork = e.2.toWork := by
  obtain ⟨extra, h⟩ := rounds_scan (n := n) (gs := gs) lim.facts lim.rounds lim.pivots lim.divisors 0 0 none (initial gs) (fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; trivial) (fun _ h => nomatch h)
  refine ⟨extra, ?_⟩
  dsimp only [find, M46Allow.find]
  rw [h]
  exact ⟨rfl, rfl⟩

/-! ## What an answer says -/

/-- **The finder on rows that were divided before** (step M56), each by the common divisor of its coefficients. These divisions are paid for like the others, and where the
allowance doesn't have them the rows stay as they are. The reply is about the rows `gs`. -/
def findPrimitive (o : Order) (lim : Limits) (n : Nat) (gs : List Con) : Found n gs × Work :=
  let paid := M56Scale.changes n gs
  if lim.divisors < paid then find o lim n gs else
  let e := find o { lim with divisors := lim.divisors - paid } n (M56Scale.scaled n gs)
  (match e.1 with
    | .replied r => .replied (M56Scale.tidy ((M56Scale.translation n gs).back r))
    | .short m why => .short m why, { e.2 with divisors := e.2.divisors + paid })

section Request

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {o : Order} {lim : Limits}

/-- The finder on the guards of a request, for any value. -/
def seek (o : Order) (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) : Found (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 × Work := find o lim _ _

/-- The finder on the rows of one requested value. -/
def seekValue (o : Order) (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Found (valueSystem ρ e v).1 (valueSystem ρ e v).2 × Work := find o lim _ _

/-- **An exclusion is one of the original term**, for each order and allowance. -/
theorem seek_excl (h : (seek o lim ρ e).1.excludes = true) : Cleap.Bridge.AbsRules.Excl ρ e := fun _ hv hd =>
  let ⟨y, _, hy⟩ := system_sol (Under.zero ρ) hv hd
  Found.unsolvable h y hy

theorem seekValue_excl (h : (seekValue o lim ρ e v).1.excludes = true) (hv : Total v) : ¬ Derives ρ e v := fun hd =>
  let ⟨y, _, hy⟩ := valueSystem_sol hv hd
  Found.unsolvable h y hy

/-- **A point is a result**, in the grammar of step M26. -/
theorem seek_result (hg : Cleap.Bridge.M26Answer.Evaluable ρ e = true) (h : (seek o lim ρ e).1.solves = true) : ∃ v, Total v ∧ Derives ρ e v :=
  (Cleap.Bridge.M26Answer.result_iff_rows hg).mpr (Found.solvable h)

end Request

end Cleap.Bridge.M106Order
