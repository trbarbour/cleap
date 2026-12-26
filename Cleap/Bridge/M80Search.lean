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
* `rounds_over`: after a round of step M51, each earlier fact is there or one later fact implies it. So these retirements get their certificates without a search.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M80Search

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (implied Tab start Reply Work Src.key)
open Cleap.Bridge.M41Pair (Direction objective)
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

/-- **After step M51's rounds each earlier fact is still there, or one fact implies it.** This needs that nothing is evicted. -/
theorem rounds_over (he : lim.evict = false) {k fuel : Nat} {st : State} (h : Good n gs st) : Over (names st) (names (rounds lim n gs k fuel st).last) :=
  (rounds_keeps (P := fun s => Good n gs s ∧ Over (names st) (names s))
    ⟨fun s ps h => ⟨good_kept.touch (lim := lim) s ps h.1, by rw [touch_names]; exact h.2⟩, fun s ps d hs => by
      have hg := good_kept.add (lim := lim) s ps d hs.1
      refine ⟨hg, fun a ha => ?_⟩
      obtain ⟨b, hb, h1⟩ := hs.2 a ha
      obtain ⟨c, hc, h2⟩ := add_over (n := n) (gs := gs) he s ps d b hb
      exact ⟨c, hc, implied_trans (Good.wide h a ha) (Good.wide hs.1 b hb) (Good.wide hg c hc) h1 h2⟩⟩ k fuel st ⟨h, fun a ha => ⟨a, ha, implied_self _⟩⟩).2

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

/-- After some of step M51's rounds, **which the caller has worked out already**: `last` is their last state. The facts that one new fact implies go, each with that one as its
certificate. -/
def after (r : Run n gs) (lim : Limits) (k fuel : Nat) (last : State) (e : last = (M51Retire.rounds lim.old n gs k fuel r.st).last) : Run n gs :=
  have good : Good n gs last := e ▸ rounds_good r.good
  have over : Over (names r.st) (names last) := e ▸ rounds_over rfl r.good
  let gone : List (Gone n (names last)) := ((names r.st).filter (· ∉ names last)).attach.map fun ⟨a, h⟩ =>
    have h := (List.mem_filter.mp h).1
    let ⟨_, hb, hi⟩ := first_over a (names last) (over a h)
    ⟨a, Cert.single hi (Good.wide r.good a h) (Good.wide good _ hb) hb⟩
  ⟨last, good, .step r.trail (Good.wide good) gone fun a ha => if h : a ∈ names last then .inl h else .inr <| by
      show a ∈ List.map _ (List.map _ _)
      rw [List.map_map]
      exact List.mem_map.mpr ⟨⟨a, List.mem_filter.mpr ⟨ha, decide_eq_true h⟩⟩, List.mem_attach .., rfl⟩,
    fun a ha => (Trail.mem_step.mp ha).elim (Good.saved good a) fun ha => by
      obtain ⟨more, e'⟩ := rounds_grows (lim := lim.old) (k := k) (fuel := fuel) r.good
      show M23Round.find n gs last.lines last.lines.length a.1 = _
      rw [show last.lines = r.st.lines ++ more from e ▸ e']
      exact find_grown (by rw [List.length_append]; exact Nat.le_add_right _ _) (r.saved a ha)⟩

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
def retire (r : Run n gs) (f : Named) (c : Cert n f (names (drop r.st f))) : Run n gs where
  st := drop r.st f
  good := ⟨r.good.checked, fun g hg => r.good.live g (List.mem_filter.mp hg).1⟩
  trail := .step r.trail (fun a ha => Good.wide r.good a (mem_drop.mp ha).1) [⟨f, c⟩] fun a ha =>
    if e : a = f then .inr (e ▸ .head _) else .inl (mem_drop.mpr ⟨ha, e⟩)
  saved a ha := (Trail.mem_step.mp ha).elim (fun ha => Good.saved r.good a (mem_drop.mp ha).1) (r.saved a)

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
    let others := names (Run.drop r.st f)
    match otherwise n t others f fuel with
    | (none, fuel) => thin r t fuel fs
    | (some t', fuel) => match multipliers n t' others f fuel with
      | (none, fuel) => thin r t fuel fs
      | (some (times, parts), fuel) => match Cert.make? n f others times parts with
        | none => thin r t fuel fs
        | some c => thin (r.retire f c) t' fuel fs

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
    let d := M51Retire.rounds lim.old n gs 1 fuel r.st
    let next := r.after lim 1 fuel d.last rfl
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
    rw [rounds_step]
    unfold loop
    dsimp only
    rw [ite_eq_left h]
    split
    · exact loop_pairs h k _ probes (r.after lim 1 fuel _ rfl)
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
