import Cleap.Bridge.REP69Stop
import Cleap.Bridge.REP76Text

/-!
# Cleap.Bridge.REP96Exact: when an exact count survives a cut (step REP96, an experiment)

doc/TASK-LEAN-AFTER-976.md, "REP96"; doc/DESIGN.md D12, D23, D24, Q22; doc/reports/REPORT-REP96.md. The client of step REP69 says
`exact` if no path that waits stands for an assignment. That is a statement about the term at one fuel. A match that was cut for
want of fuel doesn't wait any more, so the count can be exact for the term and wrong for the query.

* `Judged term text`: the three things that a client can know, each with its proof. **`bounds`**: paths still wait.
  **`explored`**: the count is that of the term. **`justified`**: it is that of the text.
* **`count_stable`**: if no match was cut, more fuel gives the same count. `low_below`: what was counted is never too much,
  whether something was cut or not. **`low_full`**: if the counts add up to all assignments, nothing is missing, whatever was cut.
* **`judge_justified`**, the sufficient condition: exact, and no match cut. A spent node budget is no obstacle.
* `judge` puts these together, for a program with a `Setting`: typed at every fuel, and with the meaning of its text at some
  later fuel. **`setting`**: a generated query with the agreement proof of step REP76 has one, with no other premise than that
  its result is read. `judgeQuery` is the client for it. **`judgeQuery_justified`**: from fuel 1 and the node bound of the text
  on, its answer is `justified`.

**No command, rule or table reads this module.**
-/

namespace Cleap.REP96

open KicsLean Cleap.REP31 Cleap.REP35 Cleap.REP51 Cleap.REP59 Cleap.REP69 Cleap.REP76
open Cleap.REP24 (Reads round occurrences searchAt_round round_nodes)
open Cleap.REP37 (val val_coherent widen)

/-- The library's reference bits. A generated query has its own type, with `toRef` to this one. -/
abbrev Ref := KicsLean.Bool.L

/-! ## More fuel -/

section Fuel

variable {W : REP51.World} {t t' : Ref}

/-- A search that met no cut is the same for a term with more fuel. -/
theorem go_stable (h : ProbeBelow t t') : ∀ (b : Nat) (s : State), (go W t b s).raw.flags.narrowingCut = false →
    go W t' b s = go W t b s := by
  have keep : ∀ (b : Nat) (s : State), s.raw.flags.narrowingCut = true → (go W t b s).raw.flags.narrowingCut = true := by
    have one : ∀ (D : DecisionMap) (r : Result Ref), r.flags.narrowingCut = true → (visit t D r).2.flags.narrowingCut = true :=
      fun D r hr => by
        show (record D r (Normalize.probe D t)).flags.narrowingCut = true
        cases Normalize.probe D t <;> first | exact hr | rfl
    intro b
    induction b with
    | zero => exact fun _ h => h
    | succ b ih =>
      intro s hs
      rw [go]
      split
      · exact hs
      · split
        · exact ih _ (one _ _ hs)
        · split
          · exact hs
          · exact ih _ (one _ _ hs)
  intro b
  induction b with
  | zero => exact fun _ _ => rfl
  | succ b ih =>
    have one : ∀ (s : State) (x : Weighed) (front back : List Weighed),
        (go W t b (s.move W t x front back)).raw.flags.narrowingCut = false →
        go W t' b (s.move W t' x front back) = go W t b (s.move W t x front back) := by
      intro s x front back hf
      by_cases hc : Normalize.probe x.2 t = .cut
      · have : (s.move W t x front back).raw.flags.narrowingCut = true := by
          show (record x.2 s.raw (Normalize.probe x.2 t)).flags.narrowingCut = true
          rw [hc]; rfl
        rw [keep b _ this] at hf; cases hf
      · have : s.move W t' x front back = s.move W t x front back := by unfold State.move; rw [visit_eq h x.2 s.raw hc]
        rw [this]; exact ih _ hf
    intro s hf
    rw [go] at hf ⊢
    conv => rhs; rw [go]
    by_cases hw : s.wait = 0
    · rw [ite_eq_left hw, ite_eq_left hw]
    · rw [ite_eq_right hw] at hf ⊢
      rw [ite_eq_right hw]
      revert hf
      cases s.front with
      | cons x front => exact one _ _ _ _
      | nil =>
        cases s.back.reverse with
        | nil => exact fun _ => rfl
        | cons x front => exact one _ _ _ _

/-- Values survive more fuel, assignment by assignment. -/
theorem valued_mono (h : KicsLean.Bool.L.Approx t t') (v : Bool) : REP51.valued W t v ≤ REP51.valued W t' v := by
  unfold REP51.valued
  exact List.countP_mono_left fun x _ hx => decide_eq_true (KicsLean.Bool.L.sem_approx _ h (of_decide_eq_true hx))

/-- An assignment has at most one of the two values. -/
theorem valued_all : REP51.valued W t true + REP51.valued W t false ≤ (REP41.all (record W)).length := by
  unfold REP51.valued
  induction REP41.all (record W) with
  | nil => exact Nat.le_refl 0
  | cons x l ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases Semantics.sem (val (assign x)) t with
    | value b => cases b <;> simp <;> omega
    | _ => simp <;> omega

/-- The number of all assignments is the weight of the empty path. -/
theorem size_all (hW : (W.map Prod.fst).Nodup) : REP51.size W [] = (REP41.all (record W)).length := by
  rw [← region_size hW DecisionMap.wellScoped_nil (fun _ h => absurd h List.not_mem_nil)]
  exact List.countP_eq_length.mpr fun x _ => (satB_iff _ _).mpr fun _ h => absurd h List.not_mem_nil

end Fuel

section Client

variable {W : REP51.World} {g : Answer Ref → Bool} {P : Refining Ref} {n m budget : Nat}

/-- **An exact count survives if no match was cut.** The client's whole answer is the same at every larger fuel, whether the node
budget was spent or not. -/
theorem count_stable (h : n ≤ m) (hc : (count W g P.run n budget).reply.flags.narrowingCut = false) :
    count W g P.run m budget = count W g P.run n budget := by
  have hf : (go W (P.run n Supply.root) budget (start W)).raw.flags.narrowingCut = false := by
    refine Eq.trans ?_ hc
    show _ = (State.reply _).flags.narrowingCut
    unfold State.reply; split <;> rfl
  unfold count
  rw [go_stable (fun D => LawfulProbe.probe_approx D (P.refines Supply.root h)) budget _ hf]

variable (hT : Typed W (P.run n Supply.root)) (hg : ∀ b, Reads g (round (P.run n Supply.root) b).1.answers)
include hT hg

/-- What was counted lies between the bounds, for the term at this fuel. -/
theorem low_term (v : Bool) : (count W g P.run n budget).low v ≤ REP51.valued W (P.run n Supply.root) v ∧
    REP51.valued W (P.run n Supply.root) v ≤ (count W g P.run n budget).low v + (count W g P.run n budget).wait := by
  have := valued_between hT (count W g P.run n budget).reply.nodes (hg _) v
  rwa [count_between] at this

/-- **What was counted is never too much**, at this fuel and every larger one, whatever was cut. -/
theorem low_below (h : n ≤ m) (v : Bool) : (count W g P.run n budget).low v ≤ REP51.valued W (P.run m Supply.root) v :=
  Nat.le_trans (low_term hT hg v).1 (valued_mono (P.refines Supply.root h) v)

/-- **If the counts add up to all assignments, nothing is missing**, although a match may have been cut and paths may wait. -/
theorem low_full (h : n ≤ m) (hf : (count W g P.run n budget).low true + (count W g P.run n budget).low false = REP51.size W [])
    (v : Bool) : (count W g P.run n budget).low v = REP51.valued W (P.run m Supply.root) v := by
  have h₁ := low_below (budget := budget) hT hg h true
  have h₂ := low_below (budget := budget) hT hg h false
  have h₃ := valued_all (W := W) (t := P.run m Supply.root)
  rw [size_all hT.nodup] at hf
  cases v <;> omega

/-- An exact count is that of the term at this fuel. -/
theorem low_exact (he : (count W g P.run n budget).exact = true) (v : Bool) :
    (count W g P.run n budget).low v = REP51.valued W (P.run n Supply.root) v := by
  have h := low_term (budget := budget) hT hg v
  rw [show (count W g P.run n budget).wait = 0 from eq_of_beq he] at h
  exact Nat.le_antisymm h.1 h.2

end Client

/-! ## The three answers -/

/-- **What a client knows of a query.** `term v` is the count of the term that was searched, and `text v` that of the text. No
constructor claims more than it proves, and there is none that takes an exact count of the term for one of the text. -/
inductive Judged (term text : Bool → Nat) : Type
  /-- Paths wait that stand for `wait` assignments. -/
  | bounds (low : Bool → Nat) (wait : Nat) (h : ∀ v, low v ≤ term v ∧ term v ≤ low v + wait) (h' : ∀ v, low v ≤ text v)
  /-- Nothing waits, but a match was cut. The count is that of the term, and for the text only a lower bound. -/
  | explored (low : Bool → Nat) (h : ∀ v, low v = term v) (h' : ∀ v, low v ≤ text v)
  /-- The count is that of the text. -/
  | justified (low : Bool → Nat) (h : ∀ v, low v = text v)

/-- Which of the three answers it is. -/
inductive Known
  | bounds | explored | justified
  deriving DecidableEq, Repr

namespace Judged
variable {term text : Bool → Nat}

def known : Judged term text → Known
  | .bounds .. => .bounds
  | .explored .. => .explored
  | .justified .. => .justified

def low : Judged term text → Bool → Nat
  | .bounds l .. | .explored l .. | .justified l _ => l

/-- Whatever the answer, its numbers aren't too much for the text. -/
theorem low_text : ∀ (j : Judged term text) (v : Bool), j.low v ≤ text v
  | .bounds _ _ _ h, v | .explored _ _ h, v => h v
  | .justified _ h, v => Nat.le_of_eq (h v)

/-- **Only the third answer speaks of the text.** -/
theorem low_justified : ∀ (j : Judged term text), j.known = .justified → ∀ v, j.low v = text v
  | .justified _ h, _ => h

/-- The second answer speaks of the term. -/
theorem low_explored : ∀ (j : Judged term text), j.known = .explored → ∀ v, j.low v = term v
  | .explored _ h _, _ => h

end Judged

/-- **The premises of a judgement**, none of them about a run. -/
structure Setting (W : REP51.World) (g : Answer Ref → Bool) (P : Refining Ref) (text : Bool → Nat) : Prop where
  typed : ∀ n, Typed W (P.run n Supply.root)
  reads : ∀ n b, Reads g (round (P.run n Supply.root) b).1.answers
  /-- From every fuel on, some fuel gives the meaning of the text. -/
  reached : ∀ n, ∃ m, n ≤ m ∧ ∀ v, REP51.valued W (P.run m Supply.root) v = text v

/-- **The judgement**, at any fuel and budget. The raw reply decides between the three answers. -/
def judge {W : REP51.World} {g : Answer Ref → Bool} {P : Refining Ref} {text : Bool → Nat} (S : Setting W g P text)
    (n budget : Nat) : Judged (REP51.valued W (P.run n Supply.root)) text :=
  let c := count W g P.run n budget
  if hf : c.low true + c.low false = REP51.size W [] then
    .justified c.low fun v => (S.reached n).elim fun _ hm => (low_full (S.typed n) (S.reads n) hm.1 hf v).trans (hm.2 v)
  else if he : c.exact = true then
    if hc : c.reply.flags.narrowingCut = false then
      .justified c.low fun v => (S.reached n).elim fun _ hm => by
        have e := count_stable (W := W) (g := g) (P := P) hm.1 hc
        have h := low_exact (budget := budget) (S.typed _) (S.reads _) ((congrArg Count.exact e).trans he) v
        rw [e] at h; exact h.trans (hm.2 v)
    else .explored c.low (low_exact (S.typed n) (S.reads n) he)
      fun v => (S.reached n).elim fun _ hm => hm.2 v ▸ low_below (S.typed n) (S.reads n) hm.1 v
  else .bounds c.low c.wait (low_term (S.typed n) (S.reads n))
    fun v => (S.reached n).elim fun _ hm => hm.2 v ▸ low_below (S.typed n) (S.reads n) hm.1 v

/-- **The sufficient condition.** An exact count without a cut match is the third answer. The node budget isn't part of it. -/
theorem judge_justified {W : REP51.World} {g : Answer Ref → Bool} {P : Refining Ref} {text : Bool → Nat} (S : Setting W g P text)
    {n budget : Nat} (he : (count W g P.run n budget).exact = true)
    (hc : (count W g P.run n budget).reply.flags.narrowingCut = false) : (judge S n budget).known = .justified := by
  unfold judge
  dsimp only
  split
  · rfl
  · rfl

/-! ## Generated queries -/

/-- A match with more fuel, or more in its parts. -/
theorem test_mono {t t' f f' : Ref} (ht : KicsLean.Bool.L.Approx t t') (hf : KicsLean.Bool.L.Approx f f') : ∀ {n m : Nat}, n ≤ m →
    ∀ {b b' : Ref}, KicsLean.Bool.L.Approx b b' → KicsLean.Bool.L.Approx (test t f n b) (test t' f' m b') := by
  have body : ∀ {k k' : Ref → Ref}, (∀ b, KicsLean.Bool.L.Approx (k b) (k' b)) → ∀ {b b' : Ref}, KicsLean.Bool.L.Approx b b' →
      KicsLean.Bool.L.Approx (test.G t f k b) (test.G t' f' k' b') := by
    intro k k' hk b b' hb
    induction hb with
    | cut => exact .cut _
    | false => exact hf
    | true => exact ht
    | choice _ ih => exact .choice ih
    | fail => exact .fail
    | hole i => exact .choice fun
      | 0 => hk _
      | 1 => hk _
      | _ + 2 => .fail
    | guard _ ih => exact .guard ih
  intro n
  induction n with
  | zero => exact fun {m} _ => match m with
    | 0 => body fun _ => .cut _
    | _ + 1 => body fun _ => .cut _
  | succ n ih => exact fun {m} h => match m, h with
    | m + 1, h => body fun b => ih (Nat.le_of_succ_le_succ h) (KicsLean.Bool.L.Approx.refl b)

/-- **A program of step REP31 refines with fuel.** -/
theorem lift_mono (ι : Names) {n m : Nat} (h : n ≤ m) {Γ : Nat} (p : Src Γ) : ∀ {env env' : Fin Γ → Ref},
    (∀ x, KicsLean.Bool.L.Approx (env x) (env' x)) → KicsLean.Bool.L.Approx (p.lift ι n env) (p.lift ι m env') := by
  induction p with
  | lit | free | pick => exact fun _ => KicsLean.Bool.L.Approx.refl _
  | var x => exact fun hv => hv x
  | or k a b iha ihb => exact fun hv => .choice fun
    | 0 => iha hv
    | 1 => ihb hv
    | _ + 2 => .fail
  | bind e body ihe ihb => exact fun hv => ihb fun x => match x with
    | ⟨0, _⟩ => ihe hv
    | ⟨_ + 1, _⟩ => hv _
  | test e t f ihe iht ihf => exact fun hv => test_mono (iht hv) (ihf hv) h (ihe hv)
  | eq k a b iha ihb => exact fun hv => KicsLean.Bool.L.unify_mono _ (iha hv) (ihb hv)
  | post a b iha ihb =>
    intro _ _ hv
    show KicsLean.Bool.L.Approx (ensure.L n _ _) (ensure.L m _ _)
    rw [ensure_eq, ensure_eq]
    exact test_mono (ihb hv) .fail h (iha hv)

/-- A term in which nothing is cut. -/
inductive Whole : Ref → Prop
  | no : Whole .false
  | yes : Whole .true
  | choice {i : ID} {ars : List Nat} {alts : Nat → Ref} : (∀ k, Whole (alts k)) → Whole (.choice i ars alts)
  | fail : Whole .fail
  | hole {i : ID} : Whole (.hole i)
  | guard {g : ID} {bs : Binds} {x : Ref} : Whole x → Whole (.guard g (.bind bs) x)

theorem Whole.probe {D : DecisionMap} {t : Ref} (h : Whole t) : KicsLean.Bool.L.probe D t ≠ .cut := by
  induction h with
  | no | yes | fail => exact nofun
  | hole =>
    simp only [KicsLean.Bool.L.probe, KicsLean.Bool.L.resolve]
    repeat' split
    all_goals exact nofun
  | choice _ ih =>
    simp only [KicsLean.Bool.L.probe]
    split
    · exact nofun
    · split
      · exact ih _
      · exact nofun
  | guard _ ih =>
    simp only [KicsLean.Bool.L.probe]
    split
    · exact ih
    · exact nofun
    · next h => exact absurd h (checkConstraint_bind_ne_atom _ _)
    · exact nofun

/-- A search of such a term never reports a cut, at any budget. -/
theorem Whole.search {P : Program Ref} {n : Nat} (h : Whole (P n Supply.root)) (budget : Nat) :
    (searchAt P n budget).flags.narrowingCut = false := by
  rw [(searchAt_round P n budget).2.1]
  have hc := (REP24.round_honest (P n Supply.root) budget).cut
  cases e : (round (P n Supply.root) budget).1.cut with
  | nil => rfl
  | cons D l => exact absurd (hc D (e ▸ List.mem_cons_self)) h.probe

/-- One unit of fuel is enough for a match on an unknown. -/
theorem test_whole {t f : Ref} (ht : Whole t) (hf : Whole f) (n : Nat) {x : Ref} (hx : Whole x) : Whole (test t f (n + 1) x) := by
  show Whole (test.G t f (test t f n) x)
  induction hx with
  | no => exact hf
  | yes => exact ht
  | choice _ ih => exact .choice ih
  | fail => exact .fail
  | hole => exact .choice fun
    | 0 => by cases n <;> exact hf
    | 1 => by cases n <;> exact ht
    | _ + 2 => .fail
  | guard _ ih => exact .guard ih

theorem unify_whole (s : Supply) {a b : Ref} (ha : Whole a) (hb : Whole b) : Whole (unify s a b) := by
  have done : ∀ bs : Binds, Whole (unify.done s.id bs)
    | [] => .yes
    | _ :: _ => .guard .yes
  have const : ∀ c, Whole (KicsLean.Bool.L.unifyConst c b [] (unify.done s.id)) := fun c => by
    induction hb with
    | no | yes => simp only [KicsLean.Bool.L.unifyConst]; split <;> first | exact .yes | exact .fail
    | choice _ ih => exact .choice ih
    | fail => exact .fail
    | hole => exact done _
    | guard _ ih => exact .guard ih
  show Whole (KicsLean.Bool.L.unifyK a b [] (unify.done s.id))
  induction ha with
  | no | yes => exact const _
  | choice _ ih => exact .choice ih
  | fail => exact .fail
  | @hole i =>
    show Whole (KicsLean.Bool.L.bindK i b [] (unify.done s.id))
    clear const
    induction hb with
    | no | yes => exact done _
    | choice _ ih => exact .choice ih
    | fail => exact .fail
    | hole => simp only [KicsLean.Bool.L.bindK]; split <;> exact done _
    | guard _ ih => exact .guard ih
  | guard _ ih => exact .guard ih

/-- **A program of step REP31 cuts nothing at a positive fuel.** Its matches are nested, but none calls another. -/
theorem lift_whole (ι : Names) (n : Nat) {Γ : Nat} (p : Src Γ) : ∀ {env : Fin Γ → Ref}, (∀ x, Whole (env x)) →
    Whole (p.lift ι (n + 1) env) := by
  have bit : ∀ b, Whole (.ofBool b) := fun b => by cases b <;> first | exact .no | exact .yes
  induction p with
  | lit b => exact fun _ => bit b
  | free => exact fun _ => .hole
  | var x => exact fun hv => hv x
  | pick k b bs =>
    intro _ _
    refine .choice fun q => ?_
    split
    · exact bit _
    · exact .fail
  | or k a b iha ihb => exact fun hv => .choice fun
    | 0 => iha hv
    | 1 => ihb hv
    | _ + 2 => .fail
  | bind e body ihe ihb => exact fun hv => ihb fun x => match x with
    | ⟨0, _⟩ => ihe hv
    | ⟨_ + 1, _⟩ => hv _
  | test e t f ihe iht ihf => exact fun hv => test_whole (iht hv) (ihf hv) n (ihe hv)
  | eq k a b iha ihb => exact fun hv => unify_whole _ (iha hv) (ihb hv)
  | post a b iha ihb =>
    intro _ hv
    show Whole (ensure.L (n + 1) _ _)
    rw [ensure_eq]
    exact test_whole (ihb hv) .fail n (iha hv)

/-- The draws of a text as unknowns with types: each has as many values as alternatives. -/
def draws (r : Raw 0) : List (Supply × Nat) := r.label.draws.map fun d => ([d.1], d.2)
def world (r : Raw 0) : REP51.World := nest (widen (draws r))

/-- The world of step REP24, from the same list. -/
theorem draws_world (r : Raw 0) : (draws r).map (fun e => ((.prog e.1, e.2) : ID × Nat)) = r.world .top := List.map_map

theorem draws_nodup (r : Raw 0) : ((widen (draws r)).map Prod.fst).Nodup := by
  unfold widen draws
  rw [List.map_map, List.map_map]
  have : (r.label.draws.map Prod.fst).Nodup := r.alloc_fresh 0
  exact List.pairwise_map.mpr ((List.pairwise_map.mp this).imp fun h e => h (List.cons.inj e).1)

section Text

variable (r : Raw 0) (n : Nat)

theorem run_good : KicsLean.Bool.L.Good [] (r.run n Supply.root) := by
  rw [Raw.run_eq]; exact Src.lift_good n r.label (fun x => x.elim0) []

/-- A path of the search is linked in the sense of all three steps. -/
theorem run_linked {d : Nat} {D : DecisionMap} (hD : D ∈ levels (r.run n Supply.root) d) :
    REP28.Linked ((draws r).map fun e => (.prog e.1, e.2)) D := by
  rw [draws_world]; exact r.trans_linked .top n d D hD

/-- **The tree of every text fits its typed world**, at every fuel. -/
theorem run_typed : Typed (world r) (r.run n Supply.root) where
  nodup := by unfold world; rw [nest_keys]; exact draws_nodup r
  good := run_good r n
  linked d D hD := linked_nest (draws_nodup r) (REP28.levels_wellScoped (α := Ref) (run_good r n) ⟨d, hD⟩)
    (REP37.linked_widen (run_linked r n hD))

/-- The shares of steps REP24 and REP51 are the same on the answers of a search. -/
theorem shares_same (budget : Nat) (v : Bool) :
    REP51.shares (world r) (occurrences bit v (round (r.run n Supply.root) budget).1.answers) =
      REP24.shares (r.world .top) (occurrences bit v (searchAt r.run n budget).answers) := by
  rw [(searchAt_round r.run n budget).1]
  unfold REP24.shares REP51.shares occurrences
  rw [List.filter_reverse, List.map_reverse, List.sum_reverse]
  refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
  obtain ⟨d, hd⟩ := round_nodes (r.run n Supply.root) budget a.map
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mp ha).1)))
  have hl := run_linked r n hd
  rw [← draws_world, ← REP37.share_widen _ hl]
  exact (share_nest (draws_nodup r) (REP37.linked_widen hl)).symm

variable {r}

theorem run_reads (hS : r.settled = true) (b : Nat) : Reads bit (round (r.run n Supply.root) b).1.answers := by
  rw [Raw.run_eq]
  exact reads_of_settled (Src.lift_settled (by rw [← settled_erase, show erase r.label = r from r.erase_alloc 0]; exact hS) n) b

/-- **At every positive fuel the assignments with the value `v` are the ways in which the text gives `v`.** -/
theorem text_valued (hS : r.settled = true) (v : Bool) : REP51.valued (world r) (r.run (n + 1) Supply.root) v = r.ways v := by
  have hq := r.enough (n + 1) (Nat.le_refl _)
  have h := valued_between (run_typed r (n + 1)) r.nodes (run_reads (n + 1) hS _) v
  rw [(searchAt_round r.run (n + 1) r.nodes).2.2] at hq
  have hq : (round (r.run (n + 1) Supply.root) r.nodes).2 = [] := by
    cases e : (round (r.run (n + 1) Supply.root) r.nodes).2 with
    | nil => rfl
    | cons => rw [e] at hq; cases hq
  unfold between bounds at h
  rw [hq] at h
  exact (Nat.le_antisymm h.2 h.1).trans ((shares_same r (n + 1) r.nodes v).trans
    (Raw.count_from .top 0 hS n (Nat.le_refl _) v).symm)

end Text

/-- The program of a query over the reference's bits. The runtime's search of the query is this one, carried back
(`REP67.searchAt_ref`). -/
def refer (q : Program _root_.Bool.L) : Program Ref := fun n s => (q n s).toRef

variable {q : Program _root_.Bool.L} {o : Option (Raw 0)}

/-- **A query that follows its text refines with fuel.** -/
def refined (h : Follows q o) : Refining Ref where
  run := refer q
  refines s hn := by
    obtain ⟨r, _, h⟩ := h
    show KicsLean.Bool.L.Approx (q _ s).toRef (q _ s).toRef
    rw [show (q _ s).toRef = _ from h _ s, show (q _ s).toRef = _ from h _ s, Raw.trans_eq, Raw.trans_eq]
    exact lift_mono _ hn _ fun x => x.elim0

/-- The typed world of a query's text. Every draw is in it, also one that nothing reads. -/
def worldOf (o : Option (Raw 0)) : REP51.World := o.elim [] world

/-- **A generated query has a setting**: its agreement proof, and the check that its result is read. -/
theorem setting (h : Follows q o) (hS : reads o = true) : Setting (worldOf o) bit (refined h) (ways o) := by
  obtain ⟨r, rfl, hr⟩ := h
  have hS : r.given.settled = true := hS
  have hrun : refer q = r.given.run := funext fun n => funext fun s => hr n s
  have hw : world r = world r.given := by
    unfold world draws Raw.label
    rw [show (r.given.alloc 0).1.draws = _ from (r.known_alloc _ 0).1]
  show Setting (world r) bit ⟨refer q, _⟩ r.ways
  constructor
  · intro n
    show Typed (world r) (refer q n Supply.root)
    rw [hrun, hw]; exact run_typed _ n
  · intro n b
    show Reads bit (round (refer q n Supply.root) b).1.answers
    rw [hrun]; exact run_reads n hS b
  · intro n
    refine ⟨n + 1, Nat.le_succ n, fun v => ?_⟩
    show REP51.valued (world r) (refer q (n + 1) Supply.root) v = r.ways v
    rw [hrun, hw, text_valued n hS v]; exact r.given_ways v

/-- **The client for a generated query**, at any fuel, zero included, and any budget. -/
def judgeQuery (h : Follows q o) (hS : reads o = true) (n budget : Nat) :
    Judged (REP51.valued (worldOf o) (refer q n Supply.root)) (ways o) := judge (setting h hS) n budget

/-- **From one unit of fuel and the node bound of the text on, the client gives the third answer.** So the first two say what
fuel or budget is missing, and the condition of `judge_justified` loses nothing there. -/
theorem judgeQuery_justified (h : Follows q o) (hS : reads o = true) (n : Nat) {budget : Nat} (hb : nodes o ≤ budget) :
    (judgeQuery h hS (n + 1) budget).known = .justified := by
  obtain ⟨k, hk, hr, _, hw, hd, _⟩ := count_spec (worldOf o) bit (refined h).run (n + 1) budget
  have h' := h
  obtain ⟨r, rfl, hq⟩ := h'
  have hrun : refer q = r.given.run := funext fun n => funext fun s => hq n s
  refine judge_justified _ (beq_iff_eq.mpr ?_) ?_
  · rcases hd with hd | rfl
    · exact hd
    · have he : (searchAt (refer q) (n + 1) k).flags.budgetCut = false := by
        rw [hrun]; exact Raw.enough _ _ (by rw [r.given_nodes]; exact hb)
      rw [(searchAt_round _ _ _).2.2] at he
      rw [hw]
      show REP59.mass _ (round (refer q (n + 1) Supply.root) k).2 = 0
      cases e : (round (refer q (n + 1) Supply.root) k).2 with
      | nil => rfl
      | cons => rw [e] at he; cases he
  · rw [hr]
    refine Whole.search (P := refer q) ?_ k
    rw [hrun, Raw.run_eq]; exact lift_whole _ n _ fun x => x.elim0

end Cleap.REP96
