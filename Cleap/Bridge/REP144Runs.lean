import Cleap.Bridge.REP144Walk

/-!
# Cleap.Bridge.REP144Runs: what the runtime makes of the failures of a nested text (step REP144, an experiment)

doc/TASK-LEAN-AFTER-1258.md, "REP144"; doc/DESIGN.md D12, D23, D24, Q22; doc/reports/REPORT-REP144.md. The module
`Cleap/Bridge/REP144Walk.lean` lists the paths on which a text of step REP77 fails. A search can be incomplete in two ways: a
match is cut for want of fuel, or the budget of nodes is spent. The term of step REP77 has no fuel, so `trim` gives it one.

* `trim`, `fueled`: a search that takes at most `n` matches one below another. The next one is `cut`.
* **`meaning_text`**: at each fuel an assignment gives what the text says, or `cut`. **`cut_left`**: at the depth of the text
  nothing is cut. `settingOf`: these are the premises of steps REP96 and REP114.
* **`never_iff`**: an assignment never gives a value exactly if the text fails there. **So a cut isn't taken for a failure**
  (`cut_live`), and a failure is one at every fuel.
* `dead`, `dead_mass`, **`dead_full`**, **`dead_books`**: the failures as a set of step REP107, their number as a sum of products,
  no larger set, and closed books.
* **`textInterval`**, **`left_open`**: the client. What it leaves open is only what the run hasn't counted yet.

**No command, rule or table reads this module.**
-/

namespace Cleap.REP144

open KicsLean Cleap.REP31 Cleap.REP51 Cleap.REP59 Cleap.REP69 Cleap.REP107 Cleap.REP123
open Cleap.REP37 (val val_coherent)
open Cleap.REP41 (Ty Val Var Env Kind)
open Cleap.REP77 (Ctx Src Locs below arities world top decode)
open Cleap.REP96 (Setting size_all)
open Cleap.REP114 (Interval)

/-! ## A search with fuel -/

/-- One unit of fuel, if there is one. -/
def pay : Nat → (Nat → Ref) → Ref
  | 0, _ => .cut
  | n + 1, f => f n

/-- **At most `n` matches one below another.** An equality costs nothing. -/
def trim : Ref → Nat → Ref
  | .choice i ars alts => fun n => pay n fun n => .choice i ars fun k => trim (alts k) n
  | .guard g c x => fun n => .guard g c (trim x n)
  | .false => fun _ => .false
  | .true => fun _ => .true
  | .fail => fun _ => .fail
  | .hole i => fun _ => .hole i
  | .cut => fun _ => .cut

theorem trim_approx : ∀ (t : Ref) {n m : Nat}, n ≤ m → KicsLean.Bool.L.Approx (trim t n) (trim t m)
  | .choice _ _ _, 0, _, _ => .cut _
  | .choice _ _ alts, _ + 1, _ + 1, h => 
    .choice fun k => trim_approx (alts k) (Nat.le_of_succ_le_succ h)
  | .guard _ _ x, _, _, h => .guard (trim_approx x h)
  | .false, _, _, _ => .false
  | .true, _, _, _ => .true
  | .fail, _, _, _ => .fail
  | .hole i, _, _, _ => .hole i
  | .cut, _, _, _ => .cut _

theorem trim_below : ∀ (t : Ref) (n : Nat), KicsLean.Bool.L.Approx (trim t n) t
  | .choice _ _ _, 0 => .cut _
  | .choice _ _ alts, n + 1 => .choice fun k => trim_below (alts k) n
  | .guard _ _ x, n => .guard (trim_below x n)
  | .false, _ => .false
  | .true, _ => .true
  | .fail, _ => .fail
  | .hole i, _ => .hole i
  | .cut, _ => .cut _

theorem trim_good {S : Scope} {t : Ref} (h : KicsLean.Bool.L.Good S t) : ∀ n, KicsLean.Bool.L.Good S (trim t n) := by
  induction h with
  | choice hi _ ih => exact fun
    | 0 => .cut
    | n + 1 => .choice hi fun k a hk => ih k a hk n
  | guard hc _ ih => exact fun n => .guard hc (ih n)
  | false => exact fun _ => .false
  | true => exact fun _ => .true
  | fail => exact fun _ => .fail
  | hole hi => exact fun _ => .hole hi
  | cut => exact fun _ => .cut

theorem trim_settled {t : Ref} (h : Settled t) : ∀ n, Settled (trim t n) := by
  induction h with
  | choice _ ih => exact fun
    | 0 => .cut
    | n + 1 => .choice fun k => ih k n
  | guard _ ih => exact fun n => .guard (ih n)
  | false => exact fun _ => .false
  | true => exact fun _ => .true
  | fail => exact fun _ => .fail
  | cut => exact fun _ => .cut

/-- **With less fuel a term says the same, or `cut`.** -/
theorem trim_sem (σ : Valuation) : ∀ (t : Ref) (n : Nat), KicsLean.Bool.L.sem σ (trim t n) = .cut ∨
    KicsLean.Bool.L.sem σ (trim t n) = KicsLean.Bool.L.sem σ t
  | .choice i ars alts, 0 => .inl rfl
  | .choice i ars alts, n + 1 => by
    simp only [trim, pay, KicsLean.Bool.L.sem]
    cases choose σ i ars with
    | none => exact .inr rfl
    | some k => exact trim_sem σ (alts k) n
  | .guard g (.atom a) x, n => .inl rfl
  | .guard g (.bind bs) x, n => by
    simp only [trim, KicsLean.Bool.L.sem, Constraint.gate_bind]
    split
    · exact trim_sem σ x n
    · exact .inr rfl
  | .false, _ => .inr rfl
  | .true, _ => .inr rfl
  | .fail, _ => .inr rfl
  | .hole i, _ => .inr rfl
  | .cut, _ => .inr rfl

/-- The matches of a text one below another. -/
def depth : {Γ : Ctx} → {g : Option (Ty .alts)} → Src Γ g → Nat
  | _, _, .ret _ => 0
  | _, _, .fail => 0
  | _, _, .same _ _ p => depth p
  | _, _, .case _ arms => depth arms + 1
  | _, _, .done => 0
  | _, _, .arm p arms => max (depth p) (depth arms)

/-- **At the depth of the text nothing is cut.** -/
theorem trim_depth : ∀ {Γ : Ctx} {g : Option (Ty .alts)} (p : Src Γ g) (L : Locs Γ) {n : Nat}, depth p ≤ n →
    match g, p.lift L with
    | none, t => trim t n = t
    | some _, f => ∀ i k, trim (f i k) n = f i k
  | _, _, .ret false, _, _, _ => rfl
  | _, _, .ret true, _, _, _ => rfl
  | _, _, .fail, _, _, _ => rfl
  | _, _, .same _ _ p, L, n, h => by
    show trim (.guard _ _ _) n = .guard _ _ _
    exact congrArg _ (trim_depth p L h)
  | _, _, .case x arms, L, n + 1, h => by
    show trim (.choice _ _ _) (n + 1) = .choice _ _ _
    exact congrArg _ (funext fun k => trim_depth arms L (Nat.le_of_succ_le_succ h) (L x) k)
  | _, _, .done, _, _, _ => fun _ _ => rfl
  | _, _, .arm (fs := fs) p arms, L, _, h => fun i k => match k with
    | 0 => trim_depth p (below i fs 0 L) (Nat.le_trans (Nat.le_max_left _ _) h)
    | k + 1 => trim_depth arms L (Nat.le_trans (Nat.le_max_right _ _) h) i k

section Text

variable {Γ : Ctx} (p : Src Γ none)

/-- **The text as a program with fuel.** -/
def fueled : Refining Ref := ⟨fun n _ => trim p.term n, fun _ h => trim_approx _ h⟩

theorem fueled_typed (n : Nat) : Typed (world 0 Γ) ((fueled p).run n Supply.root) where
  nodup := p.typed.nodup
  good := trim_good p.typed.good n
  linked d D hD := p.typed.linked d D (levels_below (fun D => LawfulProbe.probe_approx D (trim_below p.term n)) d D hD)

/-- The premises of steps REP96, REP104 and REP114, for every text. -/
theorem settingOf : Setting (world 0 Γ) bit (fueled p) p.ways where
  typed := fueled_typed p
  reads n b := reads_of_settled (trim_settled (p.settled (top 0)) n) b
  reached n := ⟨max n (depth p), Nat.le_max_left _ _, fun v => by
    show REP51.valued _ (trim p.term _) v = _
    rw [show trim p.term (max n (depth p)) = p.term from trim_depth p (top 0) (Nat.le_max_right _ _)]
    exact p.valued v⟩

/-! ## A failure isn't a cut -/

/-- What the term gives without fuel. -/
theorem term_text (x : Point (world 0 Γ)) : Semantics.sem (val (assign x)) p.term = Sem.ofOption (gives p x) :=
  p.lift_sem (val_coherent _) (REP77.top_gives 0 x)

/-- **At each fuel an assignment gives what the text says, or `cut`.** -/
theorem meaning_text (n : Nat) (x : Point (world 0 Γ)) :
    meaning (fueled p) n x = .cut ∨ meaning (fueled p) n x = Sem.ofOption (gives p x) := by
  rw [← term_text]; exact trim_sem _ _ n

/-- **At the depth of the text no assignment is cut.** -/
theorem cut_left {n : Nat} (h : depth p ≤ n) (x : Point (world 0 Γ)) :
    meaning (fueled p) n x = Sem.ofOption (gives p x) := by
  rw [← term_text]
  exact congrArg (Semantics.sem (val (assign x))) (trim_depth p (top 0) h)

/-- **An assignment never gives a value exactly if the text fails there.** -/
theorem never_iff (x : Point (world 0 Γ)) : Never (world 0 Γ) (fueled p) x ↔ gives p x = none := by
  constructor
  · intro h
    cases e : gives p x with
    | none => rfl
    | some b => exact absurd ((cut_left p (Nat.le_refl _) x).trans (by rw [e]; rfl)) (h (depth p) b)
  · intro e
    refine never_later (depth p) fun m hm v hv => ?_
    rw [cut_left p hm, e] at hv; cases hv

/-- **A failure that a search has found is one of the text**, at any fuel. -/
theorem fail_text {n : Nat} {x : Point (world 0 Γ)} (h : meaning (fueled p) n x = .fail) : (failures p).any (on · x) = true :=
  (failures_iff p x).mpr ((never_iff p x).mp (fail_stays h))

/-- **An assignment with a value is on no path of the list**, although the search says `cut` there. -/
theorem cut_live {x : Point (world 0 Γ)} {b : Bool} (h : gives p x = some b) : (failures p).any (on · x) = false :=
  Bool.eq_false_iff.mpr fun h' => nomatch ((failures_iff p x).mp h').symm.trans h

/-! ## The failures as a set -/

/-- **The failures of the text**, at every fuel at once. -/
def dead : Dead (world 0 Γ) (fueled p) := failing (failures p) fun D hD x hx =>
  (never_iff p x).mpr ((failures_iff p x).mp (List.any_eq_true.mpr ⟨D, hD, hx⟩))

/-- **Their number is a sum of products.** -/
theorem dead_mass : (dead p).mass = REP59.mass (world 0 Γ) (failures p) :=
  (mass_failing (REP77.world_nodup Γ 0) (failures_fit p) _).trans
    (REP133.mass_apart (REP77.world_nodup Γ 0) (failures_good p) (failures_apart p))

/-- **No failure is missing**: every other set of failures is inside it. -/
theorem dead_full (F : Dead (world 0 Γ) (fueled p)) (x : Point (world 0 Γ)) (h : F.has x = true) : (dead p).has x = true :=
  (failures_iff p x).mpr ((never_iff p x).mp (F.never x h))

theorem dead_most (F : Dead (world 0 Γ) (fueled p)) : F.mass ≤ (dead p).mass :=
  List.countP_mono_left fun x _ hx => dead_full p F x hx

/-- **The books are closed**: the counts of the text and the failures make up the world. -/
theorem dead_books : p.ways true + p.ways false + (dead p).mass = REP51.size (world 0 Γ) [] := by
  rw [size_all (REP77.world_nodup Γ 0), ← p.valued true, ← p.valued false]
  unfold REP51.valued Dead.mass
  induction REP41.all (record (world 0 Γ)) with
  | nil => rfl
  | cons x l ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons, List.length_cons]
    have hd : (dead p).has x = decide (gives p x = none) := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact failures_iff p x
    rw [term_text, hd]
    cases gives p x with
    | none => simp [Sem.ofOption] at ih ⊢; omega
    | some b => cases b <;> simp [Sem.ofOption] at ih ⊢ <;> omega

/-! ## The client -/

/-- **The client**: what a run has counted, with the failures of the text. -/
def textInterval (n budget : Nat) : Interval p.ways :=
  narrow (settingOf p) (dead p) (REP114.lower_count (settingOf p) n budget) _ (dead_mass p)

/-- What a run has counted. -/
abbrev counted (n budget : Nat) : Bool → Nat := (count (world 0 Γ) bit (fueled p).run n budget).low

/-- **What is too much is only what the run hasn't counted yet of the other value.** -/
theorem text_high (n budget : Nat) (v : Bool) :
    (textInterval p n budget).high v = p.ways v + (p.ways (!v) - counted p n budget (!v)) := by
  have hl := REP114.lower_count (settingOf p) n budget
  unfold textInterval
  rw [narrow_eq, (REP114.interval_bounds _ _ hl v).2, REP114.high_gap (settingOf p) _ hl v]
  have : REP114.missed (dead p) p.ways = 0 := by
    have := dead_books p
    unfold REP114.missed; omega
  rw [this, Nat.zero_add]

/-- **What stays open are values that the run hasn't counted**, and never a failure. So it is all the incomplete search's. -/
theorem left_open (n budget : Nat) : REP114.unknown (dead p) (counted p n budget) =
    (p.ways true - counted p n budget true) + (p.ways false - counted p n budget false) := by
  have := dead_books p
  have := REP114.lower_count (settingOf p) n budget true
  have := REP114.lower_count (settingOf p) n budget false
  unfold REP114.unknown counted; omega

end Text

end Cleap.REP144
