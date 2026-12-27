import Cleap.Bridge.REP97Move
import Cleap.Bridge.REP106Calls
import Cleap.Bridge.REP108Agree

/-!
# Cleap.Bridge.REP116Place: one call below the root (step REP116)

doc/TASK-LEAN-AFTER-1033.md (#1147), "REP116"; doc/DESIGN.md D12, D23, D24, Q22; doc/reports/REPORT-REP116.md. Step
REP97 moves the names of a term, step REP106 writes the calls of a query out under other names, and step REP96 judges
a count under the premises `Setting`, so far only at the root. This module puts the three together.

* **`trans_mv`**: an injective move of all names commutes with the translation of every text, at every fuel.
* **`outer_mv`**: a caller at `s ++ t` is the caller at `s` with `t` behind every name. **`square`**: so writing the
  calls out and moving commute, if the longer text gets the caller's names (`names_mv`). `single`: with one drawing
  call and no other draw the caller is the longer text one place further down.
* **`count_mv_text`, `count_place`**: the client of step REP69 returns the same numbers, flags, nodes and costs for
  the longer text at the root and for the caller at any place, at every fuel and budget.
* **`setting_at`**: the premises of step REP96 for a text under any names, so at every place. **`called_setting`**:
  the same for a caller.
* **`callerJudge`**: the judgement of a caller. `callerJudge_iff`: when it is `justified`, at any fuel.
  **`caller_fueled`**: at a positive fuel that is `exact`. `caller_enough`: and it comes from the text's node bound
  on.
* **`countCaller`**: a client that compares the world it is given with the caller's. `countCaller_exact`: its exact
  counts are those of the text.

**No command, rule or table reads this module, and the generator is unchanged.**
-/

namespace Cleap.REP116

open KicsLean Cleap.REP31 Cleap.REP35 Cleap.REP51 Cleap.REP56 Cleap.REP59 Cleap.REP69 Cleap.REP96 Cleap.REP97
open Cleap.REP106
open Cleap.REP24 (Reads round occurrences searchAt_round round_nodes)
open Cleap.REP37 (widen linked_widen)
open Cleap.REP76 (Follows reads ways nodes)

/-! ## Moving commutes with the translation -/

section Move

variable {f : Supply → Supply}

theorem mvL_ofBool (b : Bool) : mvL f (.ofBool b) = .ofBool b := by cases b <;> rfl

theorem mvL_bits (i : ID) (bs : List Bool) : mvL f (bits i bs) = bits (mv f i) bs := by
  refine congrArg (KicsLean.Bool.L.choice _ _) (funext fun q => ?_)
  show mvL f (match nth bs q with | some b => .ofBool b | none => .fail) = _
  cases nth bs q with
  | none => rfl
  | some b => exact mvL_ofBool b

theorem mvL_narrow (i : ID) {k k' : Ref → Ref} (h : ∀ b, mvL f (k b) = k' (mvL f b)) :
    mvL f (KicsLean.Bool.L.narrow i k) = KicsLean.Bool.L.narrow (mv f i) k' :=
  congrArg (KicsLean.Bool.L.choice _ _) (funext fun
    | 0 => h .false
    | 1 => h .true
    | _ + 2 => rfl)

theorem mvL_testG {t e : Ref} {k k' : Ref → Ref} (h : ∀ b, mvL f (k b) = k' (mvL f b)) (x : Ref) :
    mvL f (test.G t e k x) = test.G (mvL f t) (mvL f e) k' (mvL f x) := by
  induction x with
  | false | true | fail | cut => rfl
  | choice i ars alts ih => exact congrArg (KicsLean.Bool.L.choice _ ars) (funext ih)
  | hole i => exact mvL_narrow i h
  | guard g c x ih => exact congrArg (KicsLean.Bool.L.guard _ _) ih

theorem mvL_test (t e : Ref) : ∀ (n : Nat) (x : Ref), mvL f (test t e n x) = test (mvL f t) (mvL f e) n (mvL f x)
  | 0, x => mvL_testG (k' := cutK) (fun _ => rfl) x
  | n + 1, x => mvL_testG (mvL_test t e n) x

theorem mvL_ensure (n : Nat) (b x : Ref) : mvL f (ensure.L n b x) = ensure.L n (mvL f b) (mvL f x) := by
  rw [ensure_eq, ensure_eq, mvL_test]; rfl

/-- What a unification does with its bindings, and the same with moved names. -/
def Goes (f : Supply → Supply) (k k' : UnifyK) : Prop := ∀ bs, mvL f (k bs) = k' (mvM f bs)

theorem mvL_const {k k' : UnifyK} (h : Goes f k k') (c : Nat) (bs : Binds) (b : Ref) :
    mvL f (KicsLean.Bool.L.unifyConst c b bs k) = KicsLean.Bool.L.unifyConst c (mvL f b) (mvM f bs) k' := by
  induction b with
  | false | true =>
    simp only [mvL, KicsLean.Bool.L.unifyConst]
    split
    · exact h bs
    · rfl
  | fail | cut => rfl
  | choice i ars alts ih => exact congrArg (KicsLean.Bool.L.choice _ ars) (funext ih)
  | hole j => exact h _
  | guard g d x ih => exact congrArg (KicsLean.Bool.L.guard _ _) ih

theorem mvL_bindK (hf : Inj f) {k k' : UnifyK} (h : Goes f k k') (i : ID) (bs : Binds) (b : Ref) :
    mvL f (KicsLean.Bool.L.bindK i b bs k) = KicsLean.Bool.L.bindK (mv f i) (mvL f b) (mvM f bs) k' := by
  induction b with
  | false | true => exact h _
  | fail | cut => rfl
  | choice j ars alts ih => exact congrArg (KicsLean.Bool.L.choice _ ars) (funext ih)
  | hole j =>
    show mvL f (if i = j then k bs else k ((i, .alias j) :: bs)) =
      if mv f i = mv f j then k' (mvM f bs) else k' ((mv f i, .alias (mv f j)) :: mvM f bs)
    by_cases e : i = j
    · rw [ite_eq_left e, ite_eq_left (congrArg _ e)]; exact h bs
    · rw [ite_eq_right e, ite_eq_right fun e' => e (mv_inj hf e')]; exact h _
  | guard g d x ih => exact congrArg (KicsLean.Bool.L.guard _ _) ih

theorem mvL_unifyK (hf : Inj f) {k k' : UnifyK} (h : Goes f k k') (bs : Binds) (b a : Ref) :
    mvL f (KicsLean.Bool.L.unifyK a b bs k) = KicsLean.Bool.L.unifyK (mvL f a) (mvL f b) (mvM f bs) k' := by
  induction a with
  | false => exact mvL_const h 0 bs b
  | true => exact mvL_const h 1 bs b
  | fail | cut => rfl
  | choice i ars alts ih => exact congrArg (KicsLean.Bool.L.choice _ ars) (funext ih)
  | hole i => exact mvL_bindK hf h i bs b
  | guard g d x ih => exact congrArg (KicsLean.Bool.L.guard _ _) ih

theorem goes_done (s : Supply) : Goes f (unify.done s.id) (unify.done (f s).id)
  | [] => rfl
  | b :: bs => congrArg (fun l => KicsLean.Bool.L.guard (.prog (f s)) (.bind l) .true) (List.map_reverse (l := b :: bs))

theorem mvL_unify (hf : Inj f) (s : Supply) (a b : Ref) : mvL f (unify s a b) = unify (f s) (mvL f a) (mvL f b) :=
  mvL_unifyK hf (goes_done s) [] b a

/-- The names `ι`, moved by `f`. -/
def moved (hf : Inj f) (ι : Names) : Names := ⟨fun k => f (ι.site k), fun h => ι.inj (hf _ _ h)⟩

theorem mvL_push {Γ : Nat} (a : Ref) (env : Fin Γ → Ref) :
    (fun x => mvL f (push a env x)) = push (mvL f a) fun x => mvL f (env x) := funext fun
  | ⟨0, _⟩ => rfl
  | ⟨_ + 1, _⟩ => rfl

/-- **Moving commutes with the translation**: every text, every names, fuel and first number. -/
theorem trans_mv (hf : Inj f) (ι : Names) (n : Nat) {Γ : Nat} (r : Raw Γ) : ∀ (env : Fin Γ → Ref) (k : Nat),
    mvL f (r.trans ι n env k).1 = (r.trans (moved hf ι) n (fun x => mvL f (env x)) k).1 := by
  induction r with
  | lit b => exact fun _ _ => mvL_ofBool b
  | var | free => exact fun _ _ => rfl
  | pick b bs => exact fun _ _ => mvL_bits _ _
  | or a b iha ihb =>
    intro env k
    simp only [Raw.trans, Raw.trans_next]
    refine congrArg (KicsLean.Bool.L.choice _ _) (funext fun
      | 0 => iha env _
      | 1 => ihb env _
      | _ + 2 => rfl)
  | eq a b iha ihb =>
    intro env k
    simp only [Raw.trans, Raw.trans_next]
    rw [mvL_unify hf, iha, ihb]; rfl
  | bind a b iha ihb =>
    intro env k
    simp only [Raw.trans, Raw.trans_next]
    rw [ihb, mvL_push, iha]
  | post a b iha ihb =>
    intro env k
    simp only [Raw.trans, Raw.trans_next]
    rw [mvL_ensure, iha, ihb]
  | test e t g ihe iht ihg =>
    intro env k
    simp only [Raw.trans, Raw.trans_next]
    rw [mvL_test, ihe, iht, ihg]

/-- For a closed text. The names have to fit only for the text's own numbers. -/
theorem closed_mv (hf : Inj f) {ι ι' : Names} (r : Raw 0) (h : ∀ k < r.labels, ι'.site k = f (ι.site k)) (n : Nat) :
    mvL f (r.trans ι n nobody 0).1 = (r.trans ι' n nobody 0).1 := by
  rw [trans_mv hf, Raw.nobody_eq (fun x : Fin 0 => mvL f (nobody x))]
  exact trans_names n r nobody 0 0 fun k hk => by rw [Nat.zero_add]; exact (h k hk).symm

end Move

/-! ## A caller at another place -/

section Caller

variable {m : Nat} {raw : Fin m → Raw 0}

theorem siteOf_behind (s t : Supply) (top : Nat) : ∀ (l : List Supply) (j : Nat),
    siteOf (s ++ t) top l j = behind t (siteOf s top l j)
  | [], _ => rfl
  | q :: _, 0 => (List.append_assoc q s t).symm
  | _ :: l, j + 1 => siteOf_behind s t top l j

/-- **The path map of a caller moves with the caller.** -/
theorem names_mv (size : Fin m → Nat) (p : Body m 0) (s t : Supply) (j : Nat) :
    (names size p (s ++ t)).site j = behind t ((names size p s).site j) := siteOf_behind s t _ _ j

/-- **A caller further down**: the same term with `t` behind every name. -/
theorem outer_mv (p : Body m 0) (n : Nat) (s t : Supply) :
    mvL (behind t) (outer raw n n p s) = outer raw n n p (s ++ t) := by
  rw [called_inline, called_inline]
  exact closed_mv (behind_inj t) _ (fun k _ => names_mv _ p s t k) n

/-- **Moving and writing out commute.** First the calls and then the move, or first the move and then the calls: both
give the longer text with the caller's names at the new place. -/
theorem square (p : Body m 0) (n : Nat) (s t : Supply) :
    mvL (behind t) (outer raw n n p s) = ((p.inline raw).trans (names (sizes raw) p (s ++ t)) n nobody 0).1 ∧
      mvL (behind t) ((p.inline raw).trans (names (sizes raw) p s) n nobody 0).1 = outer raw n n p (s ++ t) :=
  ⟨(outer_mv p n s t).trans (called_inline p n _), (congrArg _ (called_inline p n s)).symm.trans (outer_mv p n s t)⟩

/-- **When a call is only a move.** If all draws are in one call at the number `k`, the caller is the longer text at
the place `k :: s`. -/
theorem single {p : Body m 0} {k : Nat} (h : (p.paths (sizes raw) 0).1 = inner k (p.inline raw).labels) (n : Nat)
    (s : Supply) : outer raw n n p s = ((p.inline raw).trans (.at (k :: s)) n nobody 0).1 := by
  refine (Prod.ext_iff.mp (called_trans n s p nobody 0 0 ?_)).1
  have go : ∀ c j, Fits (.at (k :: s)) s j ((List.range' j c).map fun i => [i, k]) := by
    intro c
    induction c with
    | zero => exact fun _ => trivial
    | succ c ih => exact fun j => ⟨rfl, ih (j + 1)⟩
  rw [h]; exact go _ 0

end Caller

/-! ## The premises of a judgement, under any names -/

section Text

variable (ι : Names) (r : Raw 0) (n : Nat)

/-- The draws of a text under the names `ι`. -/
def drawsAt : List (Supply × Nat) := r.label.draws.map fun d => (ι.site d.1, d.2)
/-- **The typed world of a text under the names `ι`.** -/
def textWorld : REP51.World := nest (widen (drawsAt ι r))

/-- At the root it is the world of step REP96. -/
theorem textWorld_top : textWorld .top r = REP96.world r := rfl

theorem drawsAt_world : (drawsAt ι r).map (fun e => ((.prog e.1, e.2) : ID × Nat)) = r.world ι := List.map_map

theorem drawsAt_nodup : ((widen (drawsAt ι r)).map Prod.fst).Nodup := by
  unfold widen drawsAt
  rw [List.map_map, List.map_map]
  have : (r.label.draws.map Prod.fst).Nodup := r.alloc_fresh 0
  exact List.pairwise_map.mpr ((List.pairwise_map.mp this).imp fun h e => h (ι.inj e))

/-- The term, as a program that is searched from the root. -/
abbrev runAt : Program Ref := r.runFrom ι 0

theorem runAt_lift (s : Supply) : runAt ι r n s = r.label.lift ι n nobody := Raw.runFrom_eq ι 0 r n s

theorem runAt_good : KicsLean.Bool.L.Good [] (runAt ι r n Supply.root) := by
  rw [runAt_lift]; exact Src.lift_good n _ (fun x => x.elim0) []

theorem runAt_linked {d : Nat} {D : DecisionMap} (hD : D ∈ levels (runAt ι r n Supply.root) d) :
    REP28.Linked ((drawsAt ι r).map fun e => (.prog e.1, e.2)) D := by
  rw [drawsAt_world]; exact r.trans_linked ι n d D hD

/-- **The tree fits the world**, whatever the names, at every fuel. -/
theorem runAt_typed : Typed (textWorld ι r) (runAt ι r n Supply.root) where
  nodup := by unfold textWorld; rw [nest_keys]; exact drawsAt_nodup ι r
  good := runAt_good ι r n
  linked d D hD := linked_nest (drawsAt_nodup ι r) (REP28.levels_wellScoped (α := Ref) (runAt_good ι r n) ⟨d, hD⟩)
    (REP37.linked_widen (runAt_linked ι r n hD))

theorem sharesAt (budget : Nat) (v : Bool) :
    REP51.shares (textWorld ι r) (occurrences bit v (round (runAt ι r n Supply.root) budget).1.answers) =
      REP24.shares (r.world ι) (occurrences bit v (searchAt (runAt ι r) n budget).answers) := by
  rw [(searchAt_round (runAt ι r) n budget).1]
  unfold REP24.shares REP51.shares occurrences
  rw [List.filter_reverse, List.map_reverse, List.sum_reverse]
  refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
  obtain ⟨d, hd⟩ := round_nodes (runAt ι r n Supply.root) budget a.map
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mp ha).1)))
  have hl := runAt_linked ι r n hd
  rw [← drawsAt_world, ← REP37.share_widen _ hl]
  exact (share_nest (drawsAt_nodup ι r) (REP37.linked_widen hl)).symm

/-- **Every path stands for an assignment.** -/
theorem runAt_size {d : Nat} {D : DecisionMap} (hD : D ∈ levels (runAt ι r n Supply.root) d) :
    0 < REP51.size (textWorld ι r) D := by
  have hl := runAt_linked ι r n hD
  have h := share_nest (drawsAt_nodup ι r) (linked_widen hl)
  rw [REP37.share_widen _ hl, drawsAt_world] at h
  unfold textWorld
  rw [← h]
  exact REP24.share_pos D (r.label.world_pos)

variable {r}

theorem runAt_reads (hS : r.settled = true) (b : Nat) : Reads bit (round (runAt ι r n Supply.root) b).1.answers := by
  rw [runAt_lift]
  have hS : r.label.settled = true := by rw [← settled_erase, show erase r.label = r from r.erase_alloc 0]; exact hS
  exact reads_of_settled (Src.lift_settled hS n) b

theorem valuedAt (hS : r.settled = true) (v : Bool) :
    REP51.valued (textWorld ι r) (runAt ι r (n + 1) Supply.root) v = r.ways v := by
  have hq := r.enough_from ι 0 (n + 1) (Nat.le_refl _)
  have h := valued_between (runAt_typed ι r (n + 1)) r.nodes (runAt_reads ι (n + 1) hS _) v
  rw [(searchAt_round (runAt ι r) (n + 1) r.nodes).2.2] at hq
  have hq : (round (runAt ι r (n + 1) Supply.root) r.nodes).2 = [] := by
    cases e : (round (runAt ι r (n + 1) Supply.root) r.nodes).2 with
    | nil => rfl
    | cons => rw [e] at hq; cases hq
  unfold between bounds at h
  rw [hq] at h
  exact (Nat.le_antisymm h.2 h.1).trans ((sharesAt ι r (n + 1) r.nodes v).trans
    (Raw.count_from ι 0 hS n (Nat.le_refl _) v).symm)

variable (r)

/-- A text under the names `ι` as a program that refines with fuel. -/
def refiningAt : Refining Ref where
  run := runAt ι r
  refines s hn := by
    show KicsLean.Bool.L.Approx (runAt ι r _ s) (runAt ι r _ s)
    rw [runAt_lift, runAt_lift]
    exact lift_mono _ hn _ fun x => x.elim0

variable {r}

/-- **The premises of step REP96 under any names.** The text's result has to be read. -/
theorem setting_at (hS : r.settled = true) : Setting (textWorld ι r) bit (refiningAt ι r) r.ways where
  typed n := runAt_typed ι r n
  reads n b := runAt_reads ι n hS b
  reached n := ⟨n + 1, Nat.le_succ n, valuedAt ι n hS⟩

/-- At a positive fuel no match is cut. -/
theorem uncut_at (W : REP51.World) (budget : Nat) :
    (count W bit (runAt ι r) (n + 1) budget).reply.flags.narrowingCut = false := by
  obtain ⟨k, _, hr, _⟩ := count_spec W bit (runAt ι r) (n + 1) budget
  rw [hr]
  refine Whole.search (P := runAt ι r) ?_ k
  rw [runAt_lift]; exact lift_whole _ n _ fun x => x.elim0

/-- **When the judgement is `justified`**, at any fuel, zero included: nothing waits and no match was cut. -/
theorem justified_at (hS : r.settled = true) (budget : Nat) : (judge (setting_at ι hS) n budget).known = .justified ↔
    (count (textWorld ι r) bit (runAt ι r) n budget).exact = true ∧
      (count (textWorld ι r) bit (runAt ι r) n budget).reply.flags.narrowingCut = false := by
  refine (REP108.judge_iff (setting_at ι hS) n budget).trans ⟨fun hj => hj.elim (fun hf => ?_) id, .inr⟩
  obtain ⟨he, hm⟩ := REP108.full_empty (setting_at ι hS) n budget hf
  refine ⟨he, ?_⟩
  obtain ⟨k, _, hr, hk, _⟩ := count_spec (textWorld ι r) bit (runAt ι r) n budget
  replace hm : mass _ (round (runAt ι r n Supply.root)
    (count (textWorld ι r) bit (runAt ι r) n budget).reply.nodes).1.cut = 0 := hm
  rw [hk] at hm
  rw [hr, (searchAt_round _ n k).2.1]
  cases hc : (round (runAt ι r n Supply.root) k).1.cut with
  | nil => rfl
  | cons D l =>
    obtain ⟨d, hD⟩ := round_nodes (runAt ι r n Supply.root) k D (by
      unfold REP24.everywhere REP24.Account.maps
      rw [hc]; simp only [List.mem_append, List.mem_cons, true_or, or_true])
    exact absurd (REP59.mass_zero.mp hm D (hc ▸ List.mem_cons_self)) (Nat.ne_of_gt (runAt_size ι r n hD))

/-- From the text's node bound on nothing waits. -/
theorem exact_at {budget : Nat} (hb : r.nodes ≤ budget) :
    (count (textWorld ι r) bit (runAt ι r) n budget).exact = true := by
  obtain ⟨k, _, _, _, hw, hd, _⟩ := count_spec (textWorld ι r) bit (runAt ι r) n budget
  refine beq_iff_eq.mpr ?_
  rcases hd with hd | rfl
  · exact hd
  · have he := r.enough_from ι 0 n hb
    rw [(searchAt_round _ _ _).2.2] at he
    rw [hw]
    show REP59.mass _ (round (runAt ι r n Supply.root) k).2 = 0
    cases e : (round (runAt ι r n Supply.root) k).2 with
    | nil => rfl
    | cons => rw [e] at he; cases he

end Text

/-! ## The same run under other names -/

section Same

/-- A map that gives each number of a text its name. Injective on what it has to move. -/
theorem carry (ι : Names) (c : Nat) : ∃ ρ : REP13.Renaming, ∀ k < c, ρ.to [k] = ι.site k := by
  induction c with
  | zero => exact ⟨.id, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ c ih =>
    obtain ⟨ρ, h⟩ := ih
    refine ⟨ρ.trans (REP13.swap (ρ.to [c]) (ι.site c)), fun k hk => ?_⟩
    show (REP13.swap (ρ.to [c]) (ι.site c)).to (ρ.to [k]) = ι.site k
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · have hp := h k hk
      exact (REP13.swap_fixes (fun e => Nat.ne_of_lt hk (List.cons.inj (ρ.inj e)).1)
        fun e => Nat.ne_of_lt hk (ι.inj (hp.symm.trans e))).trans hp
    · exact ite_eq_left rfl

theorem size_labels {Γ : Nat} (r : Raw Γ) : r.size = r.labels := by
  induction r with
  | lit | var | free | pick => rfl
  | or a b iha ihb | eq a b iha ihb => simp only [Raw.size, Raw.labels, iha, ihb, Nat.add_comm]
  | bind a b iha ihb | post a b iha ihb => simp only [Raw.size, Raw.labels, iha, ihb]
  | test e t f ihe iht ihf => simp only [Raw.size, Raw.labels, ihe, iht, ihf]

theorem drawn {r : Raw 0} {d : Nat × Nat} (hd : d ∈ r.label.draws) : d.1 < r.labels := by
  have h := (draws_sites r.label).subset (List.mem_map_of_mem hd)
  rw [show sites r.label = _ from (r.alloc_sites 0).1] at h
  have h := (List.mem_range'_1.mp h).2
  rwa [Nat.zero_add, size_labels] at h

/-- **The names don't matter to a client**: some injective move turns the count at the root into the count under the
names `ι`, at every fuel and budget. All numbers, flags, nodes and costs stay. -/
theorem count_mv_text (ι : Names) (r : Raw 0) : ∃ f, Inj f ∧ (∀ k < r.labels, f [k] = ι.site k) ∧ ∀ n budget,
    count (textWorld ι r) bit (runAt ι r) n budget = mvCount f (count (REP96.world r) bit r.run n budget) := by
  obtain ⟨ρ, h⟩ := carry ι r.labels
  refine ⟨ρ.to, fun _ _ => ρ.inj, h, fun n budget => ?_⟩
  have hW : textWorld ι r = mvW ρ.to (REP96.world r) := by
    unfold textWorld REP96.world nest widen mvW drawsAt draws
    simp only [List.map_map]
    exact List.map_congr_left fun d hd => Prod.ext (h d.1 (drawn hd)).symm rfl
  rw [hW]
  exact count_mv (fun _ _ => ρ.inj) _ bit_mv
    (closed_mv (ι := .top) (fun _ _ => ρ.inj) r (fun k hk => (h k hk).symm) n).symm budget

end Same

/-! ## A generated query at a place -/

/-- **REP108's open premise**: a generated query that follows its own text has a setting at every place. -/
theorem follows_setting {q : Program _root_.Bool.L} {r : Raw 0} (h : REP67.Agrees _root_.Bool.L.refIso q r.given)
    (hS : r.given.settled = true) (s : Supply) :
    Setting (textWorld (.at s) r.given) bit (REP108.startedAt ⟨r, rfl, h⟩ s) r.ways := by
  have e : (REP108.startedAt ⟨r, rfl, h⟩ s).run = (refiningAt (.at s) r.given).run :=
    funext fun n => funext fun _ => h n s
  have S := setting_at (.at s) hS
  exact ⟨fun n => e ▸ S.typed n, fun n b => e ▸ S.reads n b, fun n => by
    obtain ⟨k, hk, hv⟩ := S.reached n
    exact ⟨k, hk, fun v => (e ▸ hv v).trans (r.given_ways v)⟩⟩

/-! ## A generated caller -/

section Called

variable {m : Nat} {raw : Fin m → Raw 0} {p : Body m 0} {q : Program _root_.Bool.L} {o : Option (Raw 0)}

/-- **The caller's world at the place `s`**: each draw under the caller's name, with its type. -/
def callerWorld (raw : Fin m → Raw 0) (p : Body m 0) (s : Supply) : REP51.World :=
  textWorld (names (sizes raw) p s) (p.inline raw)

/-- The generated caller at the place `s`. The clients start at the root, so the program drops the
place that it gets. -/
def startAt (q : Program _root_.Bool.L) (s : Supply) : Program Ref := fun n _ => refer q n s

theorem startAt_eq (h : Called q raw p) (s : Supply) : startAt q s = runAt (names (sizes raw) p s) (p.inline raw) :=
  funext fun n => funext fun _ => (h n s).trans (called_inline p n s)

/-- The caller refines with fuel. -/
def callerAt (h : Called q raw p) (s : Supply) : Refining Ref where
  run := startAt q s
  refines s' hn := by rw [startAt_eq h s]; exact (refiningAt _ _).refines s' hn

/-- **The caller's world moves with the caller.** -/
theorem callerWorld_mv (s t : Supply) : callerWorld raw p (s ++ t) = mvW (behind t) (callerWorld raw p s) := by
  unfold callerWorld textWorld nest widen mvW drawsAt
  simp only [List.map_map]
  exact List.map_congr_left fun d _ => Prod.ext (names_mv _ p s t d.1) rfl

/-- **The count doesn't see the place**: all numbers, flags, nodes and costs, at every fuel and budget. -/
theorem count_place (h : Called q raw p) (s : Supply) (n budget : Nat) :
    count (callerWorld raw p s) bit (startAt q s) n budget =
      mvCount (behind s) (count (callerWorld raw p Supply.root) bit (startAt q Supply.root) n budget) := by
  rw [show callerWorld raw p s = _ from callerWorld_mv [] s]
  refine count_mv (behind_inj s) _ bit_mv ?_ budget
  exact (h n s).trans ((outer_mv p n [] s).symm.trans (congrArg _ (h n []).symm))

/-- **The premises of step REP96 for a generated caller**, at every place: its agreement with the texts, and the
check that the longer text's result is read. `o` is the text as `source%` reads it. -/
theorem called_setting (h : Called q raw p) (ho : o.map Raw.given = some (p.inline raw))
    (hS : reads o = true) (s : Supply) :
    Setting (callerWorld raw p s) bit (callerAt h s) (ways o) := by
  match o, ho, hS with
  | some r, ho, hS =>
    have ho : r.given = p.inline raw := Option.some.inj ho
    have hS : (p.inline raw).settled = true := ho ▸ hS
    have hw : r.ways = (p.inline raw).ways := funext fun v => by rw [← ho]; exact (r.given_ways v).symm
    have S := setting_at (names (sizes raw) p s) hS
    have e : (callerAt h s).run = (refiningAt (names (sizes raw) p s) (p.inline raw)).run := startAt_eq h s
    show Setting _ bit _ r.ways
    rw [hw]
    exact ⟨fun n => e ▸ S.typed n, fun n b => e ▸ S.reads n b, fun n => e ▸ S.reached n⟩

/-- **The judgement of a caller**, at any place, fuel and budget. -/
def callerJudge (h : Called q raw p) (ho : o.map Raw.given = some (p.inline raw)) (hS : reads o = true) (s : Supply)
    (n budget : Nat) : Judged (REP51.valued (callerWorld raw p s) (startAt q s n Supply.root)) (ways o) :=
  judge (called_setting h ho hS s) n budget

variable (h : Called q raw p) (ho : o.map Raw.given = some (p.inline raw)) (hS : reads o = true)
  (s : Supply) (n budget : Nat)

/-- **When a caller's count is justified**, at any fuel: nothing waits and no match was cut. -/
theorem callerJudge_iff : (callerJudge h ho hS s n budget).known = .justified ↔
    (count (callerWorld raw p s) bit (startAt q s) n budget).exact = true ∧
      (count (callerWorld raw p s) bit (startAt q s) n budget).reply.flags.narrowingCut = false := by
  have hS' : (p.inline raw).settled = true := by
    match o, ho, hS with
    | some r, ho, hS => exact (Option.some.inj ho : r.given = _) ▸ hS
  have j := justified_at (names (sizes raw) p s) n hS' budget
  rw [REP108.judge_iff] at j
  refine (REP108.judge_iff (called_setting h ho hS s) n budget).trans ?_
  rw [show (callerAt h s).run = (refiningAt (names (sizes raw) p s) (p.inline raw)).run from startAt_eq h s,
    show startAt q s = _ from startAt_eq h s]
  exact j

include h in
/-- No match of a caller is cut at a positive fuel. The definitions get the caller's fuel. -/
theorem caller_uncut (W : REP51.World) :
    (count W bit (startAt q s) (n + 1) budget).reply.flags.narrowingCut = false := by
  rw [startAt_eq h s]; exact uncut_at _ n W budget

/-- **At a positive fuel `justified` is `exact`**, as step REP108 found for a query without calls. -/
theorem caller_fueled : (callerJudge h ho hS s (n + 1) budget).known = .justified ↔
    (count (callerWorld raw p s) bit (startAt q s) (n + 1) budget).exact = true :=
  (callerJudge_iff h ho hS s (n + 1) budget).trans ⟨And.left, fun he => ⟨he, caller_uncut h s n budget _⟩⟩

/-- **And it comes**: from the node bound of the text on. -/
theorem caller_enough (hb : nodes o ≤ budget) : (callerJudge h ho hS s (n + 1) budget).known = .justified := by
  refine (caller_fueled h ho hS s n budget).mpr ?_
  rw [startAt_eq h s]
  refine exact_at _ _ ?_
  match o, ho, hb with
  | some r, ho, hb => rw [← (Option.some.inj ho : r.given = _), r.given_nodes]; exact hb

/-! ## A client that checks the world -/

/-- **The client for a caller.** It compares the world that it is given with the caller's own at `s`, and takes the
fuel `n + 1`. -/
def countCaller (raw : Fin m → Raw 0) (p : Body m 0) (q : Program _root_.Bool.L) (s : Supply) (W : REP51.World)
    (n budget : Nat) : Except REP77.Fault Count :=
  match compare (callerWorld raw p s) W with
  | some e => .error e
  | none => .ok (count W bit (startAt q s) (n + 1) budget)

theorem countCaller_ok {W : REP51.World} {c : Count} (hc : countCaller raw p q s W n budget = .ok c) :
    W = callerWorld raw p s ∧ c = count (callerWorld raw p s) bit (startAt q s) (n + 1) budget := by
  unfold countCaller at hc
  split at hc
  · cases hc
  · next e => cases compare_none e; exact ⟨rfl, (Except.ok.inj hc).symm⟩

include h ho hS in
/-- **An exact count that the client gives is that of the text.** No premise about the world or the run is left. -/
theorem countCaller_exact {W : REP51.World} {c : Count} (hc : countCaller raw p q s W n budget = .ok c)
    (he : c.exact = true) (v : Bool) : c.low v = ways o v := by
  obtain ⟨-, rfl⟩ := countCaller_ok s n budget hc
  exact REP108.clean_run (called_setting h ho hS s) (n + 1) budget he (caller_uncut h s n budget _) v

/-- **Every other world is refused**, at any budget. -/
theorem other_refused {W : REP51.World} (hW : W ≠ callerWorld raw p s) :
    ∃ e, countCaller raw p q s W n budget = .error e := by
  cases hc : countCaller raw p q s W n budget with
  | error e => exact ⟨e, rfl⟩
  | ok c => exact absurd (countCaller_ok s n budget hc).1 hW

end Called

end Cleap.REP116
