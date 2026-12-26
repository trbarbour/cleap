import Cleap.Bridge.M87Exact

/-!
# Cleap.Bridge.M87Run: a finder that stops at a remainder, and never does (step M87)

doc/TASK-LEAN-AFTER-811.md M87; doc/reports/REPORT-M87.md. The functions here are those of steps M30 and M41 with one difference. A pivot first looks whether
each of its divisions leaves no remainder, and whether its entry is not 0. If not, the whole search is `none`.

* `pivot_exact`, `settle_exact`, `bound_exact`: from a good table (`M87Exact.Good`) this never happens, and the results are step M30's.
* `Even`: each fact has one coefficient for each unknown, also after a restart with new facts.
* `first_exact`, `find_exact`: **the finders of steps M30 and M41 divide without a remainder**, in every round, if each guard has one coefficient for
  each unknown. `seek_exact`, `seekValue_exact`: for a request that always holds.

Without that hypothesis a remainder can be lost (`M87Tests.ragged`). **Nothing here is trusted**, and no rule, table or command reads this module.
-/

open Cleap.Source (Ctx Ty Tm Val Env)

namespace Cleap.Bridge.M87Run

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound
open Cleap.Bridge.M57Bits (others foldl_some enters_ok leaves_pos)
open Cleap.Bridge.M87Exact

/-! ## The simplex method -/

/-- Whether each division of the pivot has no remainder. -/
def exact (t : Tab) (p : Eqn) (q : Nat) : Bool :=
  (others t p).all fun r => ((r.const, p.const) :: r.entries.zip p.entries).all fun (x, y) => (x * p.entries.getD q 0 - r.entries.getD q 0 * y) % t.den == 0

/-- **A pivot that refuses remainders**, and the entry 0. -/
def pivot? (t : Tab) (p : Eqn) (q : Nat) : Option Tab :=
  if p.entries.getD q 0 = 0 then none else if exact t p q then some (t.pivot p q) else none

/-- `Tab.settle`. -/
def settle? : Nat → Tab → Option (Corner × Nat)
  | fuel, t =>
    let bad := t.eqns.foldl (init := (none : Option Eqn)) fun best r =>
      if 0 ≤ r.const then best else match best with
      | some b => if Src.before r.owner b.owner then some r else best
      | none => some r
    match bad with
    | none => some (.reached t, fuel)
    | some r => match t.enters r (· < 0) with
      | none => some (.clash t r, fuel)
      | some q => match fuel with
        | 0 => some (.spent, 0)
        | fuel + 1 => (pivot? t r q).bind (settle? fuel)

/-- `Tab.bound`. -/
def bound? (j : Nat) : Nat → Tab → Option (Best × Nat)
  | fuel, t =>
    let owned : Option Eqn := t.eqns.find? (·.owner == .unknown j)
    let enters : Option Nat := match owned with
      | some r => t.enters r (· < 0)
      | none => t.columns.findIdx? (· == Src.unknown j)
    match enters, owned with
    | none, some r => some (.bounded t r, fuel)
    | none, none => some (.unbounded t, fuel)
    | some q, _ =>
      let leaves := t.eqns.foldl (init := (none : Option Eqn)) fun best r =>
        let x := r.entries.getD q 0
        if x ≤ 0 then best else match best with
        | none => some r
        | some b =>
          let y := b.entries.getD q 0
          if r.const * y < b.const * x || (r.const * y == b.const * x && Src.before r.owner b.owner) then some r else best
      match leaves, fuel with
      | none, _ => some (.unbounded t, fuel)
      | some _, 0 => some (.spent, 0)
      | some p, fuel + 1 => (pivot? t p q).bind (bound? j fuel)

theorem exact_good {t : Tab} (h : Good t) {p : Eqn} (hp : p ∈ t.eqns) (q : Nat) : exact t p q = true := by
  refine List.all_eq_true.mpr fun r hr => List.all_eq_true.mpr fun xy hxy => beq_iff_eq.mpr ?_
  exact Int.emod_eq_zero_of_dvd (h.exact hp (List.mem_filter.mp hr).1 q xy hxy)

/-- **No division of a pivot leaves a remainder**, and the next table is as good. -/
theorem pivot_exact {t : Tab} (h : Good t) {p : Eqn} (hp : p ∈ t.eqns) {q : Nat} (ha : p.entries.getD q 0 ≠ 0) :
    pivot? t p q = some (t.pivot p q) ∧ Good (t.pivot p q) :=
  ⟨by unfold pivot?; rw [ite_eq_right ha, ite_eq_left (exact_good h hp q)], h.pivot hp ha⟩

/-- The table of a corner, if there is one, is good. -/
def _root_.Cleap.Bridge.M30Bound.Corner.Good : Corner → Prop
  | .clash t _ | .reached t => M87Exact.Good t
  | .spent => True

def _root_.Cleap.Bridge.M30Bound.Best.Good : Best → Prop
  | .bounded t _ | .unbounded t => M87Exact.Good t
  | .spent => True

theorem picked {t : Tab} {f : Option Eqn → Eqn → Option Eqn} (hf : ∀ b r a, f b r = some a → b = some a ∨ r = a) {p : Eqn}
    (h : t.eqns.foldl f none = some p) : p ∈ t.eqns :=
  foldl_some (P := (· ∈ t.eqns)) (fun b r hr hb a ha => (hf b r a ha).elim (hb a) fun e => e ▸ hr) (b := none) (fun _ h => nomatch h) p h

theorem settle_exact : ∀ (fuel : Nat) {t : Tab}, Good t → settle? fuel t = some (t.settle fuel) ∧ (t.settle fuel).1.Good := by
  intro fuel
  induction fuel with
  | zero =>
    intro t h
    unfold settle? Tab.settle
    dsimp only
    generalize t.eqns.foldl _ _ = bad
    cases bad with
    | none => exact ⟨rfl, h⟩
    | some r => dsimp only; cases t.enters r (· < 0) with
      | none => exact ⟨rfl, h⟩
      | some q => exact ⟨rfl, trivial⟩
  | succ fuel ih =>
    intro t h
    unfold settle? Tab.settle
    dsimp only
    generalize e : t.eqns.foldl _ _ = bad
    cases bad with
    | none => exact ⟨rfl, h⟩
    | some r =>
      have hr : r ∈ t.eqns := by
        refine picked (fun b r a h => ?_) e
        split at h
        · exact .inl h
        · split at h
          · split at h
            · cases h; exact .inr rfl
            · exact .inl h
          · cases h; exact .inr rfl
      dsimp only
      cases e : t.enters r (· < 0) with
      | none => exact ⟨rfl, h⟩
      | some q =>
        have nz : r.entries.getD q 0 ≠ 0 := by have := of_decide_eq_true (enters_ok e); omega
        obtain ⟨h1, h2⟩ := pivot_exact h hr nz
        dsimp only
        rw [h1]; exact ih h2

theorem bound_exact (j : Nat) : ∀ (fuel : Nat) {t : Tab}, Good t → bound? j fuel t = some (t.bound j fuel) ∧ (t.bound j fuel).1.Good := by
  intro fuel
  induction fuel with
  | zero =>
    intro t h
    unfold bound? Tab.bound
    dsimp only
    generalize t.eqns.find? _ = owned
    cases owned <;> dsimp only
    case' none => generalize t.columns.findIdx? _ = enters
    case' some => generalize t.enters _ _ = enters
    all_goals
      cases enters with
      | none => exact ⟨rfl, h⟩
      | some q =>
        dsimp only
        generalize t.eqns.foldl _ _ = leaves
        cases leaves with
        | none => exact ⟨rfl, h⟩
        | some p => exact ⟨rfl, trivial⟩
  | succ fuel ih =>
    intro t h
    unfold bound? Tab.bound
    dsimp only
    generalize t.eqns.find? _ = owned
    cases owned <;> dsimp only
    case' none => generalize t.columns.findIdx? _ = enters
    case' some => generalize t.enters _ _ = enters
    all_goals
      cases enters with
      | none => exact ⟨rfl, h⟩
      | some q =>
        dsimp only
        generalize e : t.eqns.foldl _ _ = leaves
        cases leaves with
        | none => exact ⟨rfl, h⟩
        | some p =>
          have nz := leaves_pos (q := q) (fun b r => by cases b <;> rfl) e
          have hp : p ∈ t.eqns := by
            refine picked (fun b r a h => ?_) e
            split at h
            · exact .inl h
            · split at h
              · cases h; exact .inr rfl
              · split at h
                · cases h; exact .inr rfl
                · exact .inl h
          obtain ⟨h1, h2⟩ := pivot_exact h hp nz
          dsimp only
          rw [h1]; exact ih h2

/-! ## Facts have one coefficient for each unknown -/

/-- What the restarts need of the facts, and of the lines that new facts come from. -/
structure Even (n : Nat) (st : State) : Prop where
  lines : ∀ l ∈ st.lines, l.says.1.length = n
  facts : ∀ f ∈ st.facts, f.2.1.length = n

theorem find_even {n : Nat} {gs : List Con} {ls : List Line} {k : Nat} (h : ∀ l ∈ ls, l.says.1.length = n) {s : Src} {r : Row}
    (e : M23Round.find n gs ls k s = .ok r) : r.1.length = n := by
  cases s with
  | row i =>
    dsimp only [M23Round.find] at e
    split at e
    · split at e
      · next c => cases e; exact c
      · cases e
    · cases e
  | line i =>
    dsimp only [M23Round.find] at e
    split at e
    · next l hl =>
      split at e
      · cases e; exact h l (List.mem_of_getElem? hl)
      · cases e
    · cases e
  | unknown j =>
    dsimp only [M23Round.find] at e
    split at e
    · cases e; exact unit_length ..
    · cases e

theorem total_even {n : Nat} {look : Src → Except Why Row} (h : ∀ s r, look s = .ok r → r.1.length = n) :
    ∀ {ps : List (Int × Src)} {r : Row}, total n look ps = .ok r → r.1.length = n
  | [], r, e => by cases e; exact List.length_replicate
  | (m, s) :: ps, r, e => by
    unfold total at e
    split at e
    · cases e
    · split at e
      · next h1 h2 => cases e; exact plus_length (h _ _ h1) (total_even h h2)
      · cases e
      · cases e

theorem derive_even {n : Nat} {look : Src → Except Why Row} (h : ∀ s r, look s = .ok r → r.1.length = n) {how : Rule} {r : Row}
    (e : derive n look how = .ok r) : r.1.length = n := by
  cases how with
  | sum ps => exact total_even h e
  | div d s =>
    dsimp only [derive] at e
    split at e
    · cases e
    · split at e
      · cases e
      · next h1 =>
        split at e
        · cases e
        · cases e
          show (List.map _ _).length = n
          rw [List.length_map]; exact h _ _ h1

theorem push_even {n : Nat} {gs : List Con} {ls ls' : List Line} {how : Rule} {s : Src} {r : Row} (h : ∀ l ∈ ls, l.says.1.length = n)
    (e : push n gs ls how = some (ls', s, r)) : (∀ l ∈ ls', l.says.1.length = n) ∧ r.1.length = n := by
  unfold push at e
  split at e
  · next r' h1 =>
    have hr := derive_even (fun _ _ => find_even h) h1
    cases e
    refine ⟨fun l hl => ?_, hr⟩
    rcases List.mem_append.mp hl with hl | hl
    · exact h l hl
    · rw [List.mem_singleton.mp hl]; exact hr
  · cases e

theorem Even.add {n : Nat} {gs : List Con} {st : State} (h : Even n st) (limit : Nat) (parts : List (Int × Src)) (d : Row → Nat) :
    Even n (st.add n gs limit parts d) := by
  let P : Option (List Line × Src × Row) → Prop := fun o => ∀ ls s r, o = some (ls, s, r) → (∀ l ∈ ls, l.says.1.length = n) ∧ r.1.length = n
  have hp : ∀ ls how, (∀ l ∈ ls, l.says.1.length = n) → P (push n gs ls how) := fun _ _ hl _ _ _ e => push_even hl e
  unfold State.add
  dsimp only
  have h1 : P (match parts with
    | [(1, s)] => match M23Round.find n gs st.lines st.lines.length s with
      | .ok r => some (st.lines, s, r)
      | .error _ => none
    | _ => push n gs st.lines (.sum parts)) := by
    split
    · split
      · next h2 => intro _ _ _ e; cases e; exact ⟨h.lines, find_even h.lines h2⟩
      · exact fun _ _ _ e => nomatch e
    · exact hp _ _ h.lines
  suffices ∀ summed, P summed → Even n (match summed.bind fun (lines, s, r) => if d r ≤ 1 then some (lines, s, r) else push n gs lines (.div (d r) s) with
      | none => st
      | some (lines, s, r) =>
        if st.facts.any (implied r ·.2) then st
        else if limit ≤ st.facts.length then { st with full := true }
        else { st with lines, facts := st.facts ++ [(s, r)] }) from this _ h1
  clear h1
  intro summed h1
  have h2 : P (summed.bind fun (lines, s, r) => if d r ≤ 1 then some (lines, s, r) else push n gs lines (.div (d r) s)) := by
    cases summed with
    | none => exact fun _ _ _ e => nomatch e
    | some x =>
      obtain ⟨ls, s, r⟩ := x
      show P (if d r ≤ 1 then _ else _)
      split
      · exact h1
      · exact hp _ _ (h1 ls s r rfl).1
  revert h2
  generalize summed.bind _ = fact
  intro h2
  cases fact with
  | none => exact h
  | some x =>
    obtain ⟨ls, s, r⟩ := x
    obtain ⟨h3, h4⟩ := h2 ls s r rfl
    dsimp only
    split
    · exact h
    · split
      · exact ⟨h.lines, h.facts⟩
      · refine ⟨h3, fun f hf => ?_⟩
        rcases List.mem_append.mp hf with hf | hf
        · exact h.facts f hf
        · rw [List.mem_singleton.mp hf]; exact h4

/-! ## The finder -/

variable {n : Nat} {gs : List Con}

/-- `M30Bound.bounds`. -/
def bounds? (n : Nat) (gs : List Con) (limit : Nat) : List Nat → Nat → Tab → State → Option ((Reply n gs ⊕ State) × Nat)
  | [], fuel, _, st => some (.inr st, fuel)
  | j :: js, fuel, t, st =>
    let next := fun (t : Tab) (st : State) (fuel : Nat) => match (t.corner n).bind (tryPoint n gs) with
      | some r => some (.inl r, fuel)
      | none => bounds? n gs limit js fuel t st
    match bound? j fuel t with
    | none => none
    | some (.spent, fuel) => some (.inl (.stopped .pivots), fuel)
    | some (.unbounded t, fuel) => next t st fuel
    | some (.bounded t r, fuel) => next t (st.add n gs limit (lowest (t.parts r)) fun row => (row.1.getD j 0).toNat) fuel

/-- `M41Pair.sums`. -/
def sums? (n : Nat) (gs : List Con) (limit : Nat) : List M41Pair.Direction → Nat → Tab → State → Option ((Reply n gs ⊕ State) × Nat)
  | [], fuel, _, st => some (.inr st, fuel)
  | dir :: dirs, fuel, t, st =>
    let next := fun (t : Tab) (st : State) (fuel : Nat) =>
      let t := { t with eqns := t.eqns.filter (·.owner != .unknown n) }
      match (t.corner n).bind (tryPoint n gs) with
      | some r => some (.inl r, fuel)
      | none => sums? n gs limit dirs fuel t st
    match bound? n fuel { t with eqns := t.eqns ++ [M41Pair.objective n t dir] } with
    | none => none
    | some (.spent, fuel) => some (.inl (.stopped .pivots), fuel)
    | some (.unbounded t, fuel) => next t st fuel
    | some (.bounded t r, fuel) => next t (st.add n gs limit (lowest (t.parts r)) M41Pair.common) fuel

/-- The rounds, with the sums `dirs` in each. Step M30's have none, and step M41's have `directions`. -/
def rounds? (dirs : List M41Pair.Direction) (n : Nat) (gs : List Con) (limit : Nat) : Nat → Nat → State → Option (Reply n gs × Nat × Nat × Nat)
  | 0, fuel, st => some (.stopped .rounds, 0, fuel, st.facts.length)
  | k + 1, fuel, st =>
    match settle? fuel (start n st.facts) with
    | none => none
    | some (.spent, fuel) => some (.stopped .pivots, k + 1, fuel, st.facts.length)
    | some (.clash t r, fuel) =>
      let reply := match push n gs st.lines (.sum (lowest ((t.den, r.owner) :: t.parts r))) with
        | some (lines, s, _) => accept n gs (pruned ⟨lines, s⟩)
        | none => .stopped (.refused none)
      some (reply, k + 1, fuel, st.facts.length)
    | some (.reached t, fuel) => match (t.corner n).bind (tryPoint n gs) with
      | some r => some (r, k + 1, fuel, st.facts.length)
      | none => match bounds? n gs limit (List.range n) fuel t st with
        | none => none
        | some (.inl r, fuel) => some (r, k + 1, fuel, st.facts.length)
        | some (.inr st', fuel) => match sums? n gs limit dirs fuel t st' with
          | none => none
          | some (.inl r, fuel) => some (r, k + 1, fuel, st.facts.length)
          | some (.inr st', fuel) =>
            let st' := (cuts st.facts).foldl (fun st (parts, d) => st.add n gs limit parts fun _ => d) st'
            if st'.facts.length = st.facts.length then some (.stopped (if st'.full then .facts else .closed), k + 1, fuel, st.facts.length)
            else rounds? dirs n gs limit k fuel st'

/-- The guards as facts. -/
def initial (gs : List Con) : State := ⟨[], gs.zipIdx.map fun (c, i) => (.row i, (c.cs, c.k)), false⟩

/-- `M30Bound.find`. -/
def first? (lim : M30Bound.Limits) (n : Nat) (gs : List Con) : Option (Reply n gs × Work) :=
  (rounds? [] n gs lim.facts lim.rounds lim.pivots (initial gs)).map fun (r, k, fuel, facts) => (r, ⟨lim.rounds - k, lim.pivots - fuel, facts⟩)

/-- `M41Pair.find`: the finder with the sums, and `none` at the first remainder. -/
def find? (lim : M41Pair.Limits) (n : Nat) (gs : List Con) : Option (Reply n gs × Work) :=
  match first? { rounds := lim.rounds, pivots := lim.pivots, facts := lim.facts } n gs with
  | none => none
  | some (.stopped _, w) => (rounds? (M41Pair.directions lim n) n gs lim.facts lim.rounds (lim.pivots - w.pivots) (initial gs)).map fun (r, k, fuel, facts) =>
    (r, ⟨w.rounds + (lim.rounds - k), lim.pivots - fuel, facts⟩)
  | r => r

/-! ## It never stops at a remainder -/

/-- The facts of a state, where there is one. -/
def evenly (n : Nat) (r : (Reply n gs ⊕ State) × Nat) : Prop := ∀ st, r.1 = .inr st → Even n st

theorem bounds_exact (limit : Nat) : ∀ (js : List Nat) (fuel : Nat) {t : Tab} {st : State}, Good t → Even n st →
    bounds? n gs limit js fuel t st = some (bounds n gs limit js fuel t st) ∧ evenly n (bounds n gs limit js fuel t st) := by
  intro js
  induction js with
  | nil => intro fuel t st _ hs; exact ⟨rfl, fun _ e => by cases e; exact hs⟩
  | cons j js ih =>
    intro fuel t st h hs
    unfold bounds? bounds
    dsimp only
    obtain ⟨h1, h2⟩ := bound_exact j fuel h
    rw [h1]
    generalize t.bound j fuel = b at h2 ⊢
    obtain ⟨b, left⟩ := b
    cases b with
    | spent => exact ⟨rfl, fun _ e => nomatch e⟩
    | unbounded t =>
      dsimp only
      cases (t.corner n).bind (tryPoint n gs) with
      | some r => exact ⟨rfl, fun _ e => nomatch e⟩
      | none => exact ih _ h2 hs
    | bounded t r =>
      dsimp only
      cases (t.corner n).bind (tryPoint n gs) with
      | some r => exact ⟨rfl, fun _ e => nomatch e⟩
      | none => exact ih _ h2 (hs.add ..)

theorem sums_exact (limit : Nat) : ∀ (dirs : List M41Pair.Direction) (fuel : Nat) {t : Tab} {st : State}, Good t → Even n st →
    sums? n gs limit dirs fuel t st = some (M41Pair.sums n gs limit dirs fuel t st) ∧ evenly n (M41Pair.sums n gs limit dirs fuel t st) := by
  intro dirs
  induction dirs with
  | nil => intro fuel t st _ hs; exact ⟨rfl, fun _ e => by cases e; exact hs⟩
  | cons dir dirs ih =>
    intro fuel t st h hs
    unfold sums? M41Pair.sums
    dsimp only
    obtain ⟨h1, h2⟩ := bound_exact n fuel (h.objective n dir)
    rw [h1]
    generalize Tab.bound n fuel _ = b at h2 ⊢
    obtain ⟨b, left⟩ := b
    have drop : ∀ {t : Tab}, Good t → Good { t with eqns := t.eqns.filter (·.owner != .unknown n) } := fun h => h.sub rfl rfl fun _ hr => (List.mem_filter.mp hr).1
    cases b with
    | spent => exact ⟨rfl, fun _ e => nomatch e⟩
    | unbounded t =>
      dsimp only
      cases (Tab.corner _ n).bind (tryPoint n gs) with
      | some r => exact ⟨rfl, fun _ e => nomatch e⟩
      | none => exact ih _ (drop h2) hs
    | bounded t r =>
      dsimp only
      cases (Tab.corner _ n).bind (tryPoint n gs) with
      | some r => exact ⟨rfl, fun _ e => nomatch e⟩
      | none => exact ih _ (drop h2) (hs.add ..)

theorem cuts_even (limit : Nat) : ∀ (cs : List (List (Int × Src) × Nat)) {st : State}, Even n st →
    Even n (cs.foldl (fun st (parts, d) => st.add n gs limit parts fun _ => d) st)
  | [], _, h => h
  | _ :: cs, _, h => cuts_even limit cs (h.add ..)

/-- One proof for the rounds of both finders. -/
theorem rounds_exact (lim : M41Pair.Limits) : ∀ (k fuel : Nat) {st : State}, Even n st →
    rounds? [] n gs lim.facts k fuel st = some (M30Bound.rounds n gs lim.facts k fuel st) ∧
    rounds? (M41Pair.directions lim n) n gs lim.facts k fuel st = some (M41Pair.rounds lim n gs k fuel st) := by
  intro k
  induction k with
  | zero => intro fuel st _; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro fuel st hs
    unfold rounds? M30Bound.rounds M41Pair.rounds
    obtain ⟨h1, h2⟩ := settle_exact fuel (start_good (n := n) hs.facts)
    rw [h1]
    generalize (start n st.facts).settle fuel = c at h2 ⊢
    obtain ⟨c, left⟩ := c
    cases c with
    | spent => exact ⟨rfl, rfl⟩
    | clash t r => exact ⟨rfl, rfl⟩
    | reached t =>
      dsimp only
      cases (t.corner n).bind (tryPoint n gs) with
      | some r => exact ⟨rfl, rfl⟩
      | none =>
        dsimp only
        obtain ⟨h3, h4⟩ := bounds_exact (gs := gs) lim.facts (List.range n) left h2 hs
        rw [h3]
        generalize bounds n gs lim.facts (List.range n) left t st = b at h4 ⊢
        obtain ⟨b, left⟩ := b
        cases b with
        | inl r => exact ⟨rfl, rfl⟩
        | inr st' =>
          dsimp only
          have h4 := h4 st' rfl
          constructor
          · unfold sums?
            dsimp only
            have h5 := cuts_even (gs := gs) lim.facts (cuts st.facts) h4
            generalize (cuts st.facts).foldl _ st' = st'' at h5 ⊢
            by_cases c : st''.facts.length = st.facts.length
            · rw [ite_eq_left c, ite_eq_left c]
            · rw [ite_eq_right c, ite_eq_right c]; exact (ih left h5).1
          · obtain ⟨h5, h6⟩ := sums_exact (gs := gs) lim.facts (M41Pair.directions lim n) left h2 h4
            rw [h5]
            generalize M41Pair.sums n gs lim.facts (M41Pair.directions lim n) left t st' = b at h6 ⊢
            obtain ⟨b, left⟩ := b
            cases b with
            | inl r => rfl
            | inr st' =>
              dsimp only
              have h5 := cuts_even (gs := gs) lim.facts (cuts st.facts) (h6 st' rfl)
              generalize (cuts st.facts).foldl _ st' = st'' at h5 ⊢
              by_cases c : st''.facts.length = st.facts.length
              · rw [ite_eq_left c, ite_eq_left c]
              · rw [ite_eq_right c, ite_eq_right c]; exact (ih left h5).2

theorem initial_even (h : ∀ g ∈ gs, g.cs.length = n) : Even n (initial gs) := by
  refine ⟨nofun, fun f hf => ?_⟩
  obtain ⟨⟨c, i⟩, hc, rfl⟩ := List.mem_map.mp hf
  exact h c (List.fst_mem_of_mem_zipIdx hc)

/-- **Step M30's finder divides without a remainder**, in every round, if each guard has one coefficient for each unknown. -/
theorem first_exact (lim : M30Bound.Limits) (h : ∀ g ∈ gs, g.cs.length = n) : first? lim n gs = some (M30Bound.find lim n gs) := by
  unfold first?
  rw [(rounds_exact { facts := lim.facts } lim.rounds lim.pivots (initial_even h)).1]; rfl

/-- **So does step M41's, with its sums and restarts.** -/
theorem find_exact (lim : M41Pair.Limits) (h : ∀ g ∈ gs, g.cs.length = n) : find? lim n gs = some (M41Pair.find lim n gs) := by
  unfold find? M41Pair.find
  rw [first_exact _ h]
  generalize M30Bound.find _ n gs = r
  obtain ⟨r, w⟩ := r
  cases r with
  | excluded | point => rfl
  | stopped =>
    dsimp only
    rw [(rounds_exact lim lim.rounds (lim.pivots - w.pivots) (initial_even h)).2]; rfl

section Request

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a}

/-- **For a request the hypothesis always holds.** -/
theorem seek_exact (lim : M41Pair.Limits) : find? lim (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 = some (M41Pair.seek lim ρ e) :=
  find_exact lim fun g hg => system_length g hg

theorem seekValue_exact (lim : M41Pair.Limits) : find? lim (valueSystem ρ e v).1 (valueSystem ρ e v).2 = some (M41Pair.seekValue lim ρ e v) :=
  find_exact lim valueSystem_length

end Request

end Cleap.Bridge.M87Run
