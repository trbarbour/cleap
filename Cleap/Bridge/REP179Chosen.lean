import Cleap.Bridge.REP168Inputs

/-!
# Cleap.Bridge.REP179Chosen: one world for a recursive input that the search chooses from a list (step REP179, an experiment)

doc/TASK-LEAN-AFTER-1440.md, "REP179"; doc/DESIGN.md D12, D23, D24, Q22; doc/reports/REPORT-REP179.md. Step REP168 counts a
recursive text for one known number. Each number has its own list of draws, so a client had to run one search for each. Here the
search chooses the number itself, and there is one world.

* `alts ds`: **one constructor for each position of the list `ds`, whose fields are the draws for the number there**. So `one ds`
  has one unknown, of this type. No assignment has a draw that its number doesn't make.
* `pick ds`: the program. It opens the unknown, and goes on with REP168's program for the number, in which each draw is now a
  field of the constructor (`rename`). No generated program has this form: there the draws have places of their own.
* **`pick_same`**: at every fuel it means for a position and its draws what REP168's program means.
* **`pick_setting`**, `pick_cut_free`, `pick_fails`: the premises of steps REP96 and REP114 hold, for every text and list.
  **`total_size`**, `counts_add`: assignments and answers are the sums over the list.
* **Repeated choices**: a number that stands twice in the list is counted twice (`total_repeated`). `tag` is the number with its
  draws. If the list repeats no number, no two assignments have the same tag (`tag_inj`).
* **`padded_count`**: with `k` draws too many each answer is counted `2 ^ k` times.

**No command, rule or table reads this module.**
-/

namespace Cleap.REP179

open KicsLean Cleap.REP59 Cleap.REP107 Cleap.REP157 Cleap.REP168
open Cleap.REP31 (bit Settled reads_of_settled)
open Cleap.REP37 (val val_coherent)
open Cleap.REP41 (Ty Val all)
open Cleap.REP51 (record assign code bitTy)
open Cleap.REP96 (Setting Whole)
open Cleap.REP114 (Interval)

/-! ## Draws with other names -/

/-- **A tree that asks only for the bits at the places `l`.** It has no guard. -/
inductive Drawn (l : List Supply) : Bit → Prop
  | false : Drawn l .false
  | true : Drawn l .true
  | choice {p : Supply} {alts : Nat → Bit} : p ∈ l → (∀ k, Drawn l (alts k)) → Drawn l (.choice (.prog p) [0, 0] alts)
  | fail : Drawn l .fail
  | hole {p : Supply} : p ∈ l → Drawn l (.hole (.prog p))
  | cut : Drawn l .cut

theorem test_drawn {l : List Supply} {t f : Bit} (ht : Drawn l t) (hf : Drawn l f) : ∀ (n : Nat) {x : Bit}, Drawn l x →
    Drawn l (REP31.test t f n x) := by
  have body : ∀ {k : Bit → Bit}, Drawn l (k .false) → Drawn l (k .true) → ∀ {x : Bit}, Drawn l x →
      Drawn l (REP31.test.G t f k x) := by
    intro k h₀ h₁ x hx
    induction hx with
    | false => exact hf
    | true => exact ht
    | choice hp _ ih => exact .choice hp ih
    | fail => exact .fail
    | hole hp => exact .choice hp fun | 0 => h₀ | 1 => h₁ | _ + 2 => .fail
    | cut => exact .cut
  intro n
  induction n with
  | zero => exact body .cut .cut
  | succ n ih => exact body (ih .false) (ih .true)

/-- The same tree with other names for its unknowns. Bindings keep their names, and a tree that is `Drawn` has none. -/
def rename (f : ID → ID) : Bit → Bit
  | .false => .false
  | .true => .true
  | .choice i ars alts => .choice (f i) ars fun k => rename f (alts k)
  | .fail => .fail
  | .hole i => .hole (f i)
  | .guard g c x => .guard g c (rename f x)
  | .cut => .cut

/-- The unknown that has the number and its draws. -/
abbrev top : ID := .prog Supply.root

/-- **A draw is a field of the chosen constructor**, by its position in the list of the draws. -/
def field (l : List Supply) : ID → ID
  | .prog p => .arg (l.idxOf p) top
  | i => i

section Rename

variable {l : List Supply} {t : Bit}

theorem idx_same {q : Supply} {l : List Supply} : (q :: l).idxOf q = 0 := by
  rw [List.idxOf_cons, (beq_iff_eq.mpr rfl : (q == q) = true)]; rfl

theorem idx_ne {p q : Supply} {l : List Supply} (h : q ≠ p) : (q :: l).idxOf p = l.idxOf p + 1 := by
  rw [List.idxOf_cons, beq_eq_false_iff_ne.mpr h]; rfl

theorem nth_idx : ∀ {l : List Supply} {p : Supply}, p ∈ l → nth l (l.idxOf p) = some p
  | q :: l, p, h => by
    rcases Decidable.em (q = p) with e | e
    · subst e; rw [idx_same]; rfl
    · have hp : p ∈ l := (List.mem_cons.mp h).resolve_left fun h => e h.symm
      rw [idx_ne e]; exact nth_idx hp

theorem idx_lt : ∀ {l : List Supply} {p : Supply}, p ∈ l → l.idxOf p < l.length
  | q :: l, p, h => by
    rcases Decidable.em (q = p) with e | e
    · subst e; rw [idx_same]; exact Nat.succ_pos _
    · rw [idx_ne e]; exact Nat.succ_lt_succ (idx_lt ((List.mem_cons.mp h).resolve_left fun h => e h.symm))

/-- **The names don't matter for the meaning.** -/
theorem rename_sem {σ σ' : Valuation} {f : ID → ID} (h : ∀ p ∈ l, σ (f (.prog p)) = σ' (.prog p)) (ht : Drawn l t) :
    KicsLean.Bool.L.sem σ (rename f t) = KicsLean.Bool.L.sem σ' t := by
  induction ht with
  | false | true | fail | cut => rfl
  | choice hp _ ih =>
    simp only [rename, KicsLean.Bool.L.sem, choose, h _ hp]
    split
    · next k hk => exact ih k
    · rfl
  | hole hp => simp only [rename, KicsLean.Bool.L.sem, h _ hp]

/-- Under the constructor that was chosen each draw has its type. -/
theorem rename_within {W : REP51.World} (ht : Drawn l t) : ∀ {K : DecisionMap} {k a : Nat} {cs : Ty .alts} {fs : Ty .fields},
    REP51.typeAt W K top = some (.data cs) → K.lookup top = some (.ctor k a) → REP51.altAt cs k = some fs →
    (∀ p ∈ l, REP51.fieldAt fs (l.idxOf p) = some bitTy) → REP51.Within W K (rename (field l) t) := by
  induction ht with
  | false => exact fun _ _ _ _ => .false
  | true => exact fun _ _ _ _ => .true
  | fail => exact fun _ _ _ _ => .fail
  | cut => exact fun _ _ _ _ => .cut
  | hole hp => exact fun h₁ h₂ h₃ h₄ => .hole (REP51.typeAt_field h₁ h₂ h₃ (h₄ _ hp))
  | choice hp _ ih =>
    intro K k a cs fs h₁ h₂ h₃ h₄
    refine .choice (cs := .alt .nil (.alt .nil .none)) (REP51.typeAt_field h₁ h₂ h₃ (h₄ _ hp)) ?_ fun j b _ => ?_
    · intro j b h
      match j, h with
      | 0, h => cases h; rfl
      | 1, h => cases h; rfl
    · refine ih j (a := a) ?_ ?_ h₃ h₄
      · exact h₁
      · exact h₂

theorem rename_good (ht : Drawn l t) : ∀ {S : Scope} {a : Nat}, (top, a) ∈ S → (∀ p ∈ l, l.idxOf p < a) →
    KicsLean.Bool.L.Good S (rename (field l) t) := by
  induction ht with
  | false => exact fun _ _ => .false
  | true => exact fun _ _ => .true
  | fail => exact fun _ _ => .fail
  | cut => exact fun _ _ => .cut
  | hole hp => exact fun h ha => .hole ⟨trivial, _, h, ha _ hp⟩
  | choice hp _ ih => exact fun h ha => .choice ⟨trivial, _, h, ha _ hp⟩ fun j _ _ => ih j (List.mem_cons_of_mem _ h) ha

end Rename

theorem rename_settled {f : ID → ID} {t : Bit} (h : Settled t) : Settled (rename f t) := by
  induction h with
  | false => exact .false
  | true => exact .true
  | choice _ ih => exact .choice ih
  | fail => exact .fail
  | guard _ ih => exact .guard ih
  | cut => exact .cut

theorem rename_whole {f : ID → ID} {t : Bit} (h : Whole t) : Whole (rename f t) := by
  induction h with
  | no => exact .no
  | yes => exact .yes
  | choice _ ih => exact .choice ih
  | fail => exact .fail
  | hole => exact .hole
  | guard _ ih => exact .guard ih

theorem rename_approx {f : ID → ID} {t t' : Bit} (h : KicsLean.Bool.L.Approx t t') :
    KicsLean.Bool.L.Approx (rename f t) (rename f t') := by
  induction h with
  | cut => exact .cut _
  | false => exact .false
  | true => exact .true
  | choice _ ih => exact .choice ih
  | fail => exact .fail
  | hole => exact .hole _
  | guard _ ih => exact .guard ih

/-! ## The world -/

/-- The fields of a world, by their positions. -/
theorem field_record : ∀ (W : REP51.World) (q : Nat), REP51.fieldAt (record W) q = (nth W q).map Prod.snd
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: W, q + 1 => field_record W q

theorem len_record : ∀ W : REP51.World, REP51.len (record W) = W.length
  | [] => rfl
  | _ :: W => congrArg (· + 1) (len_record W)

/-- What an assignment says of an unknown is the field at its position. -/
theorem assign_nth : ∀ {W : REP51.World} (x : Point W) {p : Supply}, p ∈ W.map Prod.fst →
    nth (code x : List GTerm) ((W.map Prod.fst).idxOf p) = some (assign x p)
  | (q, t) :: W, .pair v w, p, h => by
    rcases Decidable.em (q = p) with e | e
    · subst e
      rw [List.map_cons, idx_same]
      exact congrArg some (REP37.set_same _ _ _).symm
    · have hp := (List.mem_cons.mp h).resolve_left fun h => e h.symm
      rw [List.map_cons, idx_ne e]
      exact (assign_nth w hp).trans (congrArg some (REP37.set_other (fun h => e h.symm) _ _).symm)

end Cleap.REP179

namespace Cleap.REP168.Ask

open KicsLean Cleap.REP59 Cleap.REP107 Cleap.REP157 Cleap.REP168 Cleap.REP179
open Cleap.REP31 (bit Settled reads_of_settled)
open Cleap.REP37 (val val_coherent)
open Cleap.REP41 (Ty Val all)
open Cleap.REP51 (record assign code bitTy)
open Cleap.REP96 (Setting Whole)
open Cleap.REP114 (Interval)

variable {m : Nat} (a : Ask m)

/-- **One constructor for each position of the list**, whose fields are the draws for the number there. -/
def alts : List Nat → Ty .alts
  | [] => .none
  | d :: ds => .alt (record (a.world d)) (alts ds)

/-- **The one world**: one unknown of this type. -/
def one (ds : List Nat) : REP51.World := [(Supply.root, .data (a.alts ds))]

/-- The assignment for a position with its draws. -/
def point {ds : List Nat} (v : Val (a.alts ds)) : Point (a.one ds) := .pair (.con v) .unit

/-- What stands at a position, at the fuel `n`. -/
def branch (n : Nat) : Option Nat → Bit
  | some d => rename (field (a.draws d)) (a.ask (num d) n Supply.root)
  | none => .fail

/-- **The program that chooses the number.** -/
def pick (ds : List Nat) : Refining Bit where
  run n _ := .choice top (ds.map fun d => (a.draws d).length) fun k => a.branch n (nth ds k)
  refines _ h := .choice fun k => by
    unfold branch
    split
    · exact rename_approx ((a.known _).refines Supply.root h)
    · exact .fail

/-- The number at a position, with its draws. -/
def tag : {ds : List Nat} → Val (a.alts ds) → Nat × List GTerm
  | d :: _, .here x => (d, code x)
  | _ :: _, .there v => tag v

/-- What the text gives for a position with its draws. -/
def chosen : {ds : List Nat} → Val (a.alts ds) → Option Bool
  | d :: _, .here x => a.at' d x
  | _ :: _, .there v => chosen v

/-! ## The premises -/

theorem alts_at : ∀ (ds : List Nat) (k : Nat), REP51.altAt (a.alts ds) k = (nth ds k).map fun d => record (a.world d)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ds, k + 1 => alts_at ds k

theorem world_length (d : Nat) : (a.world d).length = (a.draws d).length := by
  unfold world flat REP51.nest; rw [List.length_map, List.length_map]

theorem world_keys (d : Nat) : (a.world d).map Prod.fst = a.draws d := by
  unfold world; rw [REP51.nest_keys]; unfold flat; rw [List.map_map]; exact List.map_id _

theorem nth_map {α β : Type} (f : α → β) : ∀ (l : List α) (k : Nat), nth (l.map f) k = (nth l k).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, k + 1 => nth_map f l k

theorem draw_field (d : Nat) {p : Supply} (hp : p ∈ a.draws d) :
    REP51.fieldAt (record (a.world d)) ((a.draws d).idxOf p) = some bitTy := by
  rw [field_record]; unfold world flat REP51.nest
  rw [nth_map, nth_map, nth_idx hp]; rfl

theorem draw_lt (d : Nat) {p : Supply} (hp : p ∈ a.draws d) : (a.draws d).idxOf p < (a.draws d).length :=
  idx_lt hp

theorem ask_drawn (d n : Nat) : Drawn (a.draws d) (a.ask (num d) n Supply.root) :=
  a.kept ⟨fun b => by cases b <;> constructor, .fail, .hole, fun he ht hf => test_drawn ht hf n he⟩

/-- **Every path of the search fits the one world**, for every list. -/
theorem pick_typed (ds : List Nat) (n : Nat) : Typed (a.one ds) ((a.pick ds).run n Supply.root) := by
  refine .of_within (List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩) ?_ ?_
  · refine .choice (cs := a.alts ds) rfl ?_ fun k b h => ?_
    · intro k b h
      rw [nth_map] at h
      rw [alts_at, Option.map_map, ← h]
      exact congrArg (Option.map · _) (funext fun d => (len_record _).trans (a.world_length d))
    · rw [nth_map] at h
      cases e : nth ds k with
      | none => exact .fail
      | some d =>
        exact rename_within (a.ask_drawn d n) (cs := a.alts ds) (fs := record (a.world d)) rfl (a := b) (k := k)
          (by simp only [DecisionMap.lookup, List.lookup, beq_self_eq_true])
          (by rw [alts_at, e]; rfl) fun p hp => a.draw_field d hp
  · refine .choice trivial fun k b h => ?_
    rw [nth_map] at h
    cases e : nth ds k with
    | none => exact .fail
    | some d =>
      rw [e] at h; cases h
      exact rename_good (a.ask_drawn d n) List.mem_cons_self fun p hp => a.draw_lt d hp

theorem pick_settled (ds : List Nat) (n : Nat) : Settled ((a.pick ds).run n Supply.root) := .choice fun k => by
  unfold branch
  split
  · exact rename_settled (REP31.test_settled .true .false n _)
  · exact .fail

/-- **From fuel 1 on no search reports a cut**, at any budget. -/
theorem pick_cut_free (ds : List Nat) (n budget : Nat) :
    (searchAt (a.pick ds).run (n + 1) budget).flags.narrowingCut = false :=
  Whole.search (.choice fun k => by
    unfold branch
    split
    · exact rename_whole (a.kept ⟨fun b => by cases b <;> constructor, .fail, fun _ => .hole,
        fun he ht hf => REP96.test_whole ht hf n he⟩)
    · exact .fail) budget

/-! ## The meaning -/

/-- An assignment is a position with the draws for the number there. -/
theorem open_point : ∀ {ds : List Nat} (v : Val (a.alts ds)), ∃ (d : Nat) (x : Point (a.world d)),
    nth ds (code v).1 = some d ∧ (code v).2 = code x ∧ a.chosen v = a.at' d x ∧ a.tag v = (d, code x)
  | d :: _, .here x => ⟨d, x, rfl, rfl, rfl, rfl⟩
  | _ :: _, .there v => open_point v

/-- **At every fuel the program means for a position and its draws what the program of the number means.** -/
theorem pick_same {ds : List Nat} (v : Val (a.alts ds)) : ∃ (d : Nat) (x : Point (a.world d)), a.tag v = (d, code x) ∧
    a.chosen v = a.at' d x ∧ ∀ n, meaning (a.pick ds) n (a.point v) = meaning (a.known d) n x := by
  obtain ⟨d, x, h₁, h₂, h₃, h₄⟩ := a.open_point v
  refine ⟨d, x, h₄, h₃, fun n => ?_⟩
  have htop : val (assign (a.point v)) top = .app (code v).1 (code v).2 :=
    REP37.set_same Supply.root (.app (code v).1 (code v).2) (fun _ => REP37.bitT 0)
  have hlen : (code v).2.length = (a.draws d).length := by
    rw [h₂, REP51.code_length, len_record, a.world_length]
  show KicsLean.Bool.L.sem _ (.choice top _ _) = _
  have hc : choose (val (assign (a.point v))) top (ds.map fun d => (a.draws d).length) = some (code v).1 := by
    refine choose_eq_some_iff.mpr ⟨by rw [htop]; rfl, ?_⟩
    rw [nth_map, h₁, htop]; exact congrArg some hlen.symm
  simp only [KicsLean.Bool.L.sem, hc, h₁]
  refine rename_sem (fun p hp => ?_) (a.ask_drawn d n)
  show (nth (val (assign (a.point v)) top).args _).getD _ = assign x p
  rw [htop]
  show (nth (code v).2 _).getD _ = _
  have := assign_nth x (p := p) (by rw [world_keys]; exact hp)
  rw [world_keys] at this
  rw [h₂, this]; rfl

theorem pick_meaning {ds : List Nat} (v : Val (a.alts ds)) {n : Nat} (hn : 1 ≤ n) :
    meaning (a.pick ds) n (a.point v) = .ofOption (a.chosen v) := by
  obtain ⟨d, x, _, h, h'⟩ := a.pick_same v
  rw [h', h]; exact a.meaning_known hn x

/-! ## The counts -/

/-- All assignments of the one world. -/
theorem all_one (ds : List Nat) : all (record (a.one ds)) = (all (a.alts ds)).map a.point := by
  show ((all (a.alts ds)).map Val.con).flatMap (fun v => [Val.unit].map (Val.pair v)) = _
  induction all (a.alts ds) with
  | nil => rfl
  | cons v l ih => exact congrArg (a.point v :: ·) ih

/-- **The counts add up**: over all assignments of the one world each answer is counted as often as in the worlds of the numbers
together, position by position. -/
theorem counts_add (v : Bool) : ∀ ds : List Nat, (all (a.alts ds)).countP (fun x => decide (a.chosen x = some v)) = a.total ds v
  | [] => rfl
  | d :: ds => (List.countP_append (l₁ := (all (record (a.world d))).map Val.here) (l₂ := (all (a.alts ds)).map Val.there)).trans
      (congr (congrArg (· + ·) List.countP_map) (List.countP_map.trans (counts_add v ds)))

/-- **The one world has as many assignments as the worlds of the numbers together.** -/
theorem total_size : ∀ ds : List Nat, (all (a.alts ds)).length = (ds.map fun d => (all (record (a.world d))).length).sum
  | [] => rfl
  | d :: ds => (List.length_append (as := (all (record (a.world d))).map Val.here) (bs := (all (a.alts ds)).map Val.there)).trans
      (congr (congrArg (· + ·) (List.length_map ..)) ((List.length_map ..).trans (total_size ds)))

/-- **The premises of steps REP96 and REP114**, for every text, list and arguments. -/
theorem pick_setting (ds : List Nat) : Setting (a.one ds) bit (a.pick ds) (a.total ds) where
  typed := a.pick_typed ds
  reads n budget := reads_of_settled (a.pick_settled ds n) budget
  reached n := ⟨n + 1, Nat.le_succ n, fun v => by
    refine Eq.trans ?_ (a.counts_add v ds)
    show (all (record (a.one ds))).countP (fun x => decide (meaning (a.pick ds) (n + 1) x = _)) = _
    rw [all_one, List.countP_map]
    refine congrArg (List.countP · _) (funext fun x => ?_)
    show decide (meaning (a.pick ds) (n + 1) (a.point x) = _) = _
    rw [a.pick_meaning x (Nat.succ_pos n)]
    cases a.chosen x with
    | none => simp [Sem.ofOption]
    | some w => cases v <;> cases w <;> rfl⟩

/-- **An assignment never gives a value exactly if the text fails there.** -/
theorem pick_fails {ds : List Nat} (v : Val (a.alts ds)) :
    Never (a.one ds) (a.pick ds) (a.point v) ↔ a.chosen v = none := by
  constructor
  · intro hx
    cases e : a.chosen v with
    | none => rfl
    | some b => exact absurd ((a.pick_meaning v (Nat.le_refl 1)).trans (by rw [e]; rfl)) (hx 1 b)
  · intro e
    refine never_later 1 fun n hn b hb => ?_
    rw [a.pick_meaning v hn, e] at hb; cases hb

/-- The failures, found by going through all assignments. -/
def pickDead (ds : List Nat) : Dead (a.one ds) (a.pick ds) where
  has | .pair (.con v) .unit => decide (a.chosen v = none)
  never | .pair (.con v) .unit, h => (a.pick_fails v).mpr (of_decide_eq_true h)

/-- **The client: one search for the whole list**, at any fuel and budget. -/
def pickInterval (ds : List Nat) (n budget : Nat) : Interval (a.total ds) :=
  REP114.interval (a.pick_setting ds) (a.pickDead ds) (REP114.lower_count (a.pick_setting ds) n budget)

/-! ## Repeated choices and distinct valuations -/

/-- **Each number is counted as often as it stands in the list.** -/
theorem total_repeated (v : Bool) (ds : List Nat) :
    a.total ds v = (ds.eraseDups.map fun d => ds.count d * a.ways d v).sum := by
  suffices ∀ (n : Nat) (ds : List Nat), ds.length ≤ n →
      a.total ds v = (ds.eraseDups.map fun d => ds.count d * a.ways d v).sum from this _ ds (Nat.le_refl _)
  have split : ∀ (d : Nat) (ds : List Nat), a.total ds v = ds.count d * a.ways d v + a.total (ds.filter fun b => !b == d) v := by
    intro d ds
    induction ds with
    | nil => simp [total]
    | cons e ds ih =>
      by_cases h : e = d
      · subst h
        rw [List.count_cons_self, List.filter_cons_of_neg (by simp), Nat.succ_mul]
        show a.ways e v + a.total ds v = _
        rw [ih]; omega
      · rw [List.count_cons_of_ne h, List.filter_cons_of_pos (by simp [h])]
        show a.ways e v + a.total ds v = _ + (a.ways e v + a.total _ v)
        rw [ih]; omega
  intro n
  induction n with
  | zero => intro ds h; rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)]; rfl
  | succ n ih =>
    intro ds h
    match ds, h with
    | [], _ => rfl
    | d :: ds, h =>
      rw [List.eraseDups_cons, List.map_cons, List.sum_cons, split d (d :: ds), List.filter_cons_of_neg (by simp)]
      refine congrArg (Nat.add _) ?_
      rw [ih _ (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ h))]
      refine congrArg List.sum (List.map_congr_left fun e he => ?_)
      have hne : e ≠ d := by
        have := (List.mem_filter.mp (List.mem_eraseDups.mp he)).2
        simpa using this
      rw [List.count_filter (by simp [hne]), List.count_cons_of_ne (Ne.symm hne)]

/-- The counts without the repetitions. -/
def distinct (ds : List Nat) (v : Bool) : Nat := a.total ds.eraseDups v

theorem tag_mem : ∀ {ds : List Nat} (v : Val (a.alts ds)), (a.tag v).1 ∈ ds
  | _ :: _, .here _ => List.mem_cons_self
  | _ :: _, .there v => List.mem_cons_of_mem _ (tag_mem v)

/-- **If no number is repeated, no two assignments have the same number and the same draws.** -/
theorem tag_inj : ∀ {ds : List Nat}, ds.Nodup → ∀ v w : Val (a.alts ds), a.tag v = a.tag w → v = w
  | _ :: _, _, .here x, .here y, h => congrArg _ (REP51.code_inj x y (Prod.mk.inj h).2)
  | _ :: _, hn, .here _, .there w, h =>
    absurd (show _ ∈ _ from (Prod.mk.inj h).1 ▸ a.tag_mem w) (List.nodup_cons.mp hn).1
  | _ :: _, hn, .there v, .here _, h =>
    absurd (show _ ∈ _ from (Prod.mk.inj h).1 ▸ a.tag_mem v) (List.nodup_cons.mp hn).1
  | _ :: _, hn, .there v, .there w, h => congrArg _ (tag_inj (List.nodup_cons.mp hn).2 v w h)

end Cleap.REP168.Ask

namespace Cleap.REP179

open Cleap.REP41 (Ty Val all)
open Cleap.REP51 (record)
open Cleap.REP107 (Point)

/-! ## Padding -/

/-- The part of an assignment that a world without the draws `E` has. -/
def front : (W : REP51.World) → {E : REP51.World} → Point (W ++ E) → Point W
  | [], _, _ => .unit
  | _ :: W, _, .pair v w => .pair v (front W w)

theorem product_count {α β β' γ γ' : Type} {k : Nat} {f : γ → Bool} {g : γ' → Bool} {P : α → β → γ} {Q : α → β' → γ'}
    {l : List β}
    {l' : List β'} (as : List α) (h : ∀ a, l.countP (fun b => f (P a b)) = l'.countP (fun b => g (Q a b)) * k) :
    (as.flatMap fun a => l.map (P a)).countP f = (as.flatMap fun a => l'.map (Q a)).countP g * k := by
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.countP_append, List.countP_append, ih, Nat.add_mul, List.countP_map,
      List.countP_map]
    exact congrArg (· + _) (h a)

/-- **Draws that nobody asks for multiply every count** by the number of their assignments. -/
theorem padded_count (E : REP51.World) : ∀ (W : REP51.World) (g : Point W → Bool),
    (all (record (W ++ E))).countP (fun x => g (front W x)) = (all (record W)).countP g * (all (record E)).length
  | [], g => by
    have h : ∀ (b : Bool) (l : List (Point E)), l.countP (fun _ => b) = [()].countP (fun _ => b) * l.length := fun b l => by
      cases b with
      | false =>
        have : ∀ l : List (Point E), l.countP (fun _ => false) = 0 := fun l => by
          induction l with
          | nil => rfl
          | cons _ _ ih => rw [List.countP_cons, ih]; rfl
        rw [this]; exact (Nat.zero_mul _).symm
      | true => rw [List.countP_true]; exact (Nat.one_mul _).symm
    exact h (g Val.unit) _
  | (_, t) :: W, g => product_count (all t) fun v => padded_count E W fun w => g (.pair v w)

end Cleap.REP179
