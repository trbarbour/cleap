import Cleap.Bridge.REP200Read
import Cleap.Bridge.REP201Paths

/-!
# Cleap.Bridge.REP210Count: counts for a generated definition, from the text that the reader gives (step REP210)

doc/TASK-LEAN-AFTER-1635.md, "REP210"; doc/DESIGN.md D3, D12, D23, D24, Q22; doc/reports/REPORT-REP210.md. Step REP200 reads the text of a
definition and proves that the generated program follows it. Step REP201 counts the paths of a program that has a text. This module joins them.

* **`query_ask`**: a query that matches on a call is the program of step REP201, if the called program follows the text. So nothing about the
  text has to be written by hand.
* **`spread F l`**: the recursion with its fuels apart. `l` constructors of an unknown number can be opened. `F j` has the fuels for the
  matches, that of a joined match and that of its caller, where `j` more can be opened. **`spread_run`**: the generated program has `l`, `j` and `j`.
* **`reads`**: with any fuels at all the program asks for nothing but the number and the draws, and says what the text means or is cut. So the
  bounds of step REP201 hold with either fuel short. **`cut_none`**: what is enough for a number `d`.
* **`one_tag`**: a path that found its number has one tag at most in a list without repetition.

**No command, rule or table reads this module.**
-/

namespace Cleap.REP210

open KicsLean Cleap.REP59 Cleap.REP157 Cleap.REP190 Cleap.REP201
open Cleap.REP37 (val_coherent)
open Cleap.REP76 (Own Match IsTest)

/-! ## A query on a generated definition -/

/-- **A query that matches on a call** of a program that follows a text, with the number at the label 0. -/
theorem query_ask {m : Nat} {q : Gen m} {r : REP190.Rec m} (h : Follows q r) {M : Match} (hM : IsTest M) (label : Nat)
    (args : Fin m → Bool ⊕ Fin label) {e : Fin m → Own} (he : ∀ i, (e i).toRef = (⟨r, label, args⟩ : Ask m).plain.arg Supply.root i) (n : Nat) :
    (M n (fun _ => .false) (fun _ => .true) (q n (Supply.site label Supply.root) (.hole (.prog place)) e)).toRef =
      (⟨r, label, args⟩ : Ask m).ask unknown n Supply.root := by
  rw [hM, h, show refs e = _ from funext he]; rfl

/-! ## The fuels apart -/

section Spread

variable {m : Nat} (r : REP190.Rec m)

/-- One level, with the fuel `n` for a joined match and `o` for its caller. `below` is the definition after one more opened constructor. -/
def level (n o : Nat) (below : Num → Calls m Bit) : Num → Calls m Bit
  | .zero => fun s env => r.base.run REP157.Rec.none n o s env 0
  | .succ x => fun s env => r.step.run (level n o below x) n o s env (r.base.next 0)
  | .choice i ars alts => fun s env => .choice i ars fun q => level n o below (alts q) s env
  | .hole i => fun s env => .choice i [0, 1] fun
    | 0 => below .zero s env
    | 1 => below (.succ (.hole (.arg 0 i))) s env
    | _ + 2 => .fail
  | .guard g c x => fun s env => .guard g c (level n o below x s env)
  | .fail => fun _ _ => .fail
  | .cut => fun _ _ => .cut

/-- **The recursion with its fuels apart.** -/
def spread (F : Nat → Nat × Nat) : Nat → Num → Calls m Bit
  | 0 => level r (F 0).1 (F 0).2 fun _ _ _ => .cut
  | l + 1 => level r (F (l + 1)).1 (F (l + 1)).2 (spread F l)

theorem level_run (n : Nat) (below : Num → Calls m Bit) : level r n n below = r.level n below := by
  funext x
  induction x with
  | zero => rfl
  | succ x ih => funext s e; show r.step.run (level r n n below x) n n s e _ = _; rw [ih]; rfl
  | choice i ars alts ih => funext s e; exact congrArg (KicsLean.Bool.L.choice i ars) (funext fun j => congrFun (congrFun (ih j) s) e)
  | hole i => rfl
  | guard g c x ih => funext s e; exact congrArg (KicsLean.Bool.L.guard g c) (congrFun (congrFun ih s) e)
  | fail | cut => rfl

/-- **The generated program uses one fuel for all three.** -/
theorem spread_run : ∀ n : Nat, spread r (fun j => (j, j)) n = r.run n
  | 0 => level_run r 0 _
  | n + 1 => by
    show level r (n + 1) (n + 1) (spread r (fun j => (j, j)) n) = _
    rw [level_run, spread_run n]; rfl

variable {r} {F : Nat → Nat × Nat}

theorem spread_zero (l : Nat) (s : Supply) (e : Fin m → Bit) :
    spread r F l .zero s e = r.base.run REP157.Rec.none (F l).1 (F l).2 s e 0 := by cases l <;> rfl

theorem spread_succ (l : Nat) (x : Num) (s : Supply) (e : Fin m → Bit) :
    spread r F l (.succ x) s e = r.step.run (spread r F l x) (F l).1 (F l).2 s e (r.base.next 0) := by cases l <;> rfl

/-- **It asks for the number, down to `zero`, and for the draws**, with any fuels. -/
theorem spread_along {σ : Valuation} {L : ID → Prop} (hσ : Coherent σ) : ∀ (l d : Nat) (i : ID) (s : Supply) (e : Fin m → Bit),
    KicsLean.N.L.decode (σ i) = some d → (∀ j, j ≤ d → L (part i j)) →
    (∀ p ∈ r.plain.places d s, L (.prog p) ∧ ∃ k, choose σ (.prog p) [0, 0] = some k) → (∀ x, Along σ L (e x)) →
    Along σ L (spread r F l (.hole i) s e) := by
  intro l
  induction l with
  | zero =>
    intro d i s e hd hL _ _
    obtain ⟨j, hj, h2⟩ := known_choice hd
    exact .choice (hL 0 (Nat.zero_le _)) hj (match j, h2 with | 0, _ => .cut | 1, _ => .cut)
  | succ l ih =>
    intro d i s e hd hL hp he
    cases d with
    | zero =>
      refine .choice (hL 0 (Nat.le_refl _)) (known_zero hd) ?_
      show Along σ L (spread r F l .zero s e)
      rw [spread_zero]
      exact kept_along.text (fun _ _ _ _ => .fail) _ _ _ s e _ hp he
    | succ d =>
      obtain ⟨hc, ha⟩ := known_succ hσ hd
      refine .choice (hL 0 (Nat.zero_le _)) hc ?_
      show Along σ L (spread r F l (.succ (.hole (.arg 0 i))) s e)
      rw [spread_succ]
      refine kept_along.text (self' := r.plain.places d) (fun s e hp he => ih d _ s e ha (fun j hj => ?_) hp he) _ _ _ s e _ ?_ he
      · rw [part_arg]; exact hL _ (Nat.succ_le_succ hj)
      · rw [← plain_next]; exact hp

variable (r F) in
/-- **What is enough for the number `d`**: `d + 1` constructors can be opened, and the matches have what they cost at each of them. -/
def Enough : Nat → Nat → Prop
  | 0, _ => False
  | l + 1, 0 => r.base.costs.1 ≤ (F l).1 ∧ r.base.costs.2 ≤ (F l).2
  | l + 1, d + 1 => (r.step.costs.1 ≤ (F l).1 ∧ r.step.costs.2 ≤ (F l).2) ∧ Enough l d

/-- **For the generated program that is step REP190's fuel.** -/
theorem enough_found : ∀ {n d : Nat}, r.found d ≤ n → Enough r (fun j => (j, j)) n d
  | 0, 0, h => Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_right 1 _) h)
  | 0, _ + 1, h => Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_right 1 _) h)
  | n + 1, 0, h => by
    have h : 1 + r.base.cost ≤ n + 1 := h
    have h : r.base.cost ≤ n := by omega
    exact ⟨Nat.le_trans (Nat.le_max_left _ _) h, Nat.le_trans (Nat.le_max_right _ _) h⟩
  | n + 1, d + 1, h => by
    have h : 1 + max r.step.cost (r.found d) ≤ n + 1 := h
    have h : max r.step.cost (r.found d) ≤ n := by omega
    have h₁ := Nat.le_trans (Nat.le_max_left _ _) h
    exact ⟨⟨Nat.le_trans (Nat.le_max_left _ _) h₁, Nat.le_trans (Nat.le_max_right _ _) h₁⟩,
      enough_found (Nat.le_trans (Nat.le_max_right _ _) h)⟩

/-- **It says what the text means, or is cut.** -/
theorem spread_says {σ : Valuation} (hσ : Coherent σ) {live : Prop} : ∀ (l d : Nat) (i : ID), KicsLean.N.L.decode (σ i) = some d →
    (live → Enough r F l d) → ∀ (s : Supply) (e : Fin m → Bit) (v : Fin m → Option Bool),
    (∀ i, Says live (KicsLean.Bool.L.sem σ (e i)) (v i)) →
    Says live (KicsLean.Bool.L.sem σ (spread r F l (.hole i) s e)) (r.mean (drawn σ) d s v) := by
  intro l
  induction l with
  | zero =>
    intro d i hd hl s e v _
    refine .inr ⟨hl, ?_⟩
    obtain ⟨j, hj, h2⟩ := known_choice hd
    show KicsLean.Bool.L.sem σ (.choice i [0, 1] _) = .cut
    rw [KicsLean.Bool.L.sem, hj]
    match j, h2 with
    | 0, _ => rfl
    | 1, _ => rfl
  | succ l ih =>
    intro d i hd hl s e v h
    show Says live (KicsLean.Bool.L.sem σ (.choice i [0, 1] _)) _
    cases d with
    | zero =>
      rw [KicsLean.Bool.L.sem, known_zero hd]
      show Says live (KicsLean.Bool.L.sem σ (spread r F l .zero s e)) _
      rw [spread_zero]
      exact r.base.says (fun _ _ _ _ => .inl rfl) _ _ (fun h => (hl h).1) (fun h => (hl h).2) s e v 0 h
    | succ d =>
      obtain ⟨hc, ha⟩ := known_succ hσ hd
      rw [KicsLean.Bool.L.sem, hc]
      show Says live (KicsLean.Bool.L.sem σ (spread r F l (.succ (.hole (.arg 0 i))) s e)) _
      rw [spread_succ]
      exact r.step.says (fun s e v h => ih d _ ha (fun h => (hl h).2) s e v h) _ _ (fun h => (hl h).1.1) (fun h => (hl h).1.2) s e v _ h

end Spread

/-! ## The counts -/

section Ask

variable {m : Nat} (a : Ask m) (F : Nat → Nat × Nat)

/-- **The program with its fuels apart**, for the unknown number. `c` is the fuel for the match on the answer. -/
def ask (l c : Nat) : Bit :=
  REP31.test .true .false c (spread a.text F l unknown (Supply.site a.label Supply.root) (a.plain.arg Supply.root))

/-- With one fuel it is step REP201's program. -/
theorem ask_run (n : Nat) : ask a (fun j => (j, j)) n n = a.ask unknown n Supply.root := by unfold ask; rw [spread_run]; rfl

variable {a F} {d : Nat}

theorem with_says (h : Free a.plain d) (x : REP107.Point (a.plain.world d)) (l c : Nat) :
    Says (Enough a.text F l d ∧ 0 < c) (KicsLean.Bool.L.sem (a.plain.with' d x) (ask a F l c)) (a.plain.at' d x) := by
  have hd : KicsLean.N.L.decode (a.plain.with' d x (.prog place)) = some d :=
    (congrArg _ (REP168.Ask.with_number x)).trans (number_decode d)
  have h₁ := spread_says (r := a.text) (F := F) (live := Enough a.text F l d ∧ 0 < c) (val_coherent _) l d (.prog place) hd (·.1)
    (Supply.site a.label Supply.root) _ _ (a.plain.arg_says _ _)
  have h₂ := Says.test (t := .true) (f := .false) (n := c) (·.2) h₁
    (.inl rfl : Says _ _ (some true)) (.inl rfl : Says _ _ (some false))
  have same : ∀ v : Option Bool, (v.bind fun v => bif v then some true else some false) = v
    | none | some false | some true => rfl
  rw [same] at h₂
  rw [← gives_with h x]
  show Says _ _ (a.text.plain.mean _ d _ _)
  rw [rec_mean]; exact h₂

/-- **With any fuels the program reads as its text.** So the bounds of step REP201 hold, whichever fuel is short. -/
theorem reads (h : Free a.plain d) (l c : Nat) : Reads a.plain d (ask a F l c) where
  settled := REP31.test_settled .true .false c _
  says x := (with_says h x l c).imp_right (·.2)
  along x := by
    have ok : ∀ p ∈ a.plain.draws d, a.plain.May d (.prog p) ∧ ∃ k, choose (a.plain.with' d x) (.prog p) [0, 0] = some k := fun p hp =>
      ⟨.inr ⟨p, hp, rfl⟩, REP168.Ask.with_choose x (apart h hp)⟩
    refine kept_along.one c (spread_along (val_coherent _) l d _ _ _ ?_ (fun j hj => .inl ⟨j, hj, rfl⟩)
      (fun p hp => ok p (List.mem_append_right _ hp)) fun i => ?_) .true .false
    · exact (congrArg _ (REP168.Ask.with_number x)).trans (number_decode d)
    · unfold REP168.Ask.arg
      split
      · next b _ => cases b <;> constructor
      · next l e =>
        obtain ⟨h₁, _, h₂⟩ := ok _ (List.mem_append_left _ (a.plain.front_mem e))
        exact .hole h₁ h₂

/-- **With enough fuel of each kind no path for `d` is cut.** -/
theorem cut_none (h : Free a.plain d) {l c : Nat} (hl : Enough a.text F l d) (hc : 0 < c) (budget : Nat) :
    a.plain.mass d (cuts (ask a F l c) budget) = 0 :=
  uncut h (reads h l c) fun x e => by
    have := e.symm.trans ((with_says h x l c).resolve_right fun h => h.1 ⟨hl, hc⟩)
    generalize a.plain.at' d x = w at this
    cases w <;> cases this

end Ask

/-! ## Positions of a list -/

section Tags

variable {m : Nat} {a : REP168.Ask m}

/-- **A path that found the number fits no other.** Step REP190 has this for `Spare`. -/
theorem fits_one {d e : Nat} (hs : Free a e) {D : DecisionMap} (hD : (part (.prog place) d, .ctor 0 0) ∈ D)
    (h : a.fits e D = true) : e = d := by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h _ hD) with h | h
  · obtain ⟨j, hj, h⟩ := List.any_eq_true.mp h
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    have hj := Nat.le_of_lt_succ (List.mem_range.mp hj)
    obtain rfl := part_inj (of_decide_eq_true h₁)
    change (number (e - d)).ctorIs 0 0 = true at h₂
    cases hk : e - d with
    | zero => omega
    | succ k => rw [hk] at h₂; cases h₂
  · obtain ⟨p, hp, h⟩ := List.any_eq_true.mp h
    have h₁ : part (.prog place) d = .prog p := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    cases d with
    | zero => cases h₁; exact absurd hp hs
    | succ d => cases h₁

/-- **In a list without repetition it has one tag at most**, so its valuations are counted once. This needs more than `Free`. -/
theorem one_tag {ds : List Nat} (hn : ds.Nodup) (hs : ∀ e ∈ ds, Free a e) {d : Nat} {D : DecisionMap}
    (hD : (part (.prog place) d, .ctor 0 0) ∈ D) : (a.tags ds D).length ≤ 1 := by
  show ((ds.filter fun e => a.fits e D).map _).length ≤ 1
  rw [List.length_map]
  have all : ∀ e ∈ ds.filter fun e => a.fits e D, e = d := fun e he =>
    fits_one (hs e (List.mem_filter.mp he).1) hD (List.mem_filter.mp he).2
  have hn := hn.filter fun e => a.fits e D
  generalize ds.filter (fun e => a.fits e D) = l at all hn
  match l with
  | [] => exact Nat.zero_le _
  | [_] => exact Nat.le_refl _
  | x :: y :: _ =>
    exact absurd ((all x List.mem_cons_self).trans (all y (List.mem_cons_of_mem _ List.mem_cons_self)).symm)
      ((List.nodup_cons.mp hn).1 <| · ▸ List.mem_cons_self)

end Tags

end Cleap.REP210
