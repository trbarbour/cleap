import Cleap.Bridge.REP190Fuels
import Cleap.Bridge.REP190Paths

/-!
# Cleap.Bridge.REP201Paths: counting paths of a program with two fuels (step REP201)

doc/TASK-LEAN-AFTER-1570.md, "REP201"; doc/DESIGN.md D12, D23, D24, Q22; doc/reports/REPORT-REP201.md. Step REP190 has a text with two fuels
for `callingDeep`, and theorems on the paths over an unknown number. Those theorems are for the older text with one fuel. Here they
hold for both.

* `Text.plain`, `Rec.plain`: a text without its fuels, which is one of step REP157. It has the same labels and the same meaning
  (`plain_next`, `plain_mean`), so the same draws and assignments. `plain_old`: an older text comes back unchanged.
* **`Kept.text`**, **`run_along`**: a property that the constructs keep holds for a run with any two fuels. So what the program asks for
  is a part of the number, or a draw.
* `Ask m`: a call of such a text, and `ask` its program. `old_ask`: with an older text it is step REP168's.
* **`Reads a d t`**: all that the counts need of a term `t`: under each assignment for `d` it asks for nothing else, and says what the
  text means or is cut. **`answers_between`**, **`failed_between`**, `answers_exact`, **`total_exact`**: the counts, for every such term.
  No fuel is in them. **`Ask.reads`**: the program is one, at every fuel.
* **`cut_none`**: from the fuel `found d` on no path for `d` is cut.
* `Free a d`: the place of the number is no draw for `d`. **It is the only premise on labels**. **`free_iff`**: it says that no
  argument is drawn at the label 0. The other half of step REP190's `Spare` isn't used.

**No command, rule or table reads this module.**
-/

namespace Cleap.REP201

open KicsLean Cleap.REP59 Cleap.REP107 Cleap.REP157 Cleap.REP190
open Cleap.REP24 (round everywhere round_nodes round_honest at_most_one)
open Cleap.REP31 (Settled push)
open Cleap.REP37 (val val_coherent set set_same set_other)
open Cleap.REP41 (Ty Val all)
open Cleap.REP51 (record assign code bitTy)

/-! ## A text without its fuels -/

section Plain

variable {rec : Bool} {m : Nat}

/-- **The text of step REP157 with the same constructs.** A level of a joined match is a match there. -/
def _root_.Cleap.REP190.Text.plain : {Γ : Nat} → REP190.Text rec m Γ → REP157.Text rec m Γ
  | _, .lit b => .lit b
  | _, .var x => .var x
  | _, .free => .free
  | _, .test e t f => .test e.plain t.plain f.plain
  | _, .bind a b => .bind a.plain b.plain
  | _, .post a b => .post a.plain b.plain
  | _, .inside a => .inside a.plain
  | _, .self h f => .self h f
  | _, .enter q => q.plain
  | _, .leave q => q.plain

def _root_.Cleap.REP190.Rec.plain (r : REP190.Rec m) : REP157.Rec m := ⟨r.base.plain, r.step.plain⟩

theorem plain_next : ∀ {Γ : Nat} (a : REP190.Text rec m Γ) (k : Nat), a.plain.next k = a.next k
  | _, .lit _, _ | _, .var _, _ | _, .free, _ | _, .self _ _, _ => rfl
  | _, .test e t f, k => by
    show t.plain.next (f.plain.next (e.plain.next k)) = _
    rw [plain_next e, plain_next f, plain_next t]; rfl
  | _, .bind a b, k | _, .post a b, k => by
    show b.plain.next (a.plain.next k) = _
    rw [plain_next a, plain_next b]; rfl
  | _, .inside a, k => congrArg (fun x => k + min 1 x) (plain_next a 0)
  | _, .enter q, k | _, .leave q, k => plain_next q k

/-- **The meaning is the same.** The fuels only say when the program is cut. -/
theorem plain_mean {draw : ID → Option Bool} {self : Calls m (Option Bool)} : ∀ {Γ : Nat} (a : REP190.Text rec m Γ) (s : Supply)
    (env : Fin Γ → Option Bool) (k : Nat), a.plain.mean draw self s env k = a.mean draw self s env k
  | _, .lit _, _, _, _ | _, .var _, _, _, _ | _, .free, _, _, _ | _, .self _ _, _, _, _ => rfl
  | _, .test e t f, s, env, k => by
    show (e.plain.mean draw self s env k).bind (fun v => bif v then t.plain.mean draw self s env (f.plain.next (e.plain.next k)) else
      f.plain.mean draw self s env (e.plain.next k)) = _
    rw [plain_mean e, plain_next e, plain_next f, plain_mean t, plain_mean f]; rfl
  | _, .bind a b, s, env, k => by
    show b.plain.mean draw self s (push (a.plain.mean draw self s env k) env) (a.plain.next k) = _
    rw [plain_mean a, plain_next a, plain_mean b]; rfl
  | _, .post a b, s, env, k => by
    show (a.plain.mean draw self s env k).bind (fun v => bif v then b.plain.mean draw self s env (a.plain.next k) else none) = _
    rw [plain_mean a, plain_next a, plain_mean b]; rfl
  | _, .inside a, _, env, _ => plain_mean a _ env 0
  | _, .enter q, s, env, k | _, .leave q, s, env, k => plain_mean q s env k

theorem rec_mean (r : REP190.Rec m) (draw : ID → Option Bool) : ∀ d : Nat, r.plain.mean draw d = r.mean draw d
  | 0 => funext fun s => funext fun e => plain_mean r.base s e 0
  | d + 1 => funext fun s => funext fun e => by
    show r.step.plain.mean draw (r.plain.mean draw d) s e (r.base.plain.next 0) = _
    rw [rec_mean r draw d, plain_next, plain_mean]; rfl

/-- **An older text comes back**, so all that is known of it holds here too. -/
theorem plain_old : ∀ {Γ : Nat} (a : REP157.Text rec m Γ), (REP190.Text.old a).plain = a
  | _, .lit _ | _, .var _ | _, .free | _, .self _ _ => rfl
  | _, .test e t f => by
    show REP157.Text.test (REP190.Text.old e).plain (REP190.Text.old t).plain (REP190.Text.old f).plain = _
    rw [plain_old e, plain_old t, plain_old f]
  | _, .bind a b => by
    show REP157.Text.bind (REP190.Text.old a).plain (REP190.Text.old b).plain = _
    rw [plain_old a, plain_old b]
  | _, .post a b => by
    show REP157.Text.post (REP190.Text.old a).plain (REP190.Text.old b).plain = _
    rw [plain_old a, plain_old b]
  | _, .inside a => congrArg REP157.Text.inside (plain_old a)

theorem rec_old (r : REP157.Rec m) : (REP190.Rec.old r).plain = r := by
  cases r with | mk base step => exact (congrArg (REP157.Rec.mk · _) (plain_old base)).trans (congrArg (REP157.Rec.mk _) (plain_old step))

end Plain

/-! ## Properties of a run -/

/-- **A property of terms that the constructs keep, with two fuels.** `draw` has the places at which it may draw. In step REP168 the rule
for a match speaks of one fuel for the match and its branches. Here the branches of an opened bit are terms of their own, and one can
be cut while the other terms aren't. So the property holds for `cut` too. -/
structure Kept (Q : Bit → Prop) (draw : Supply → Prop) : Prop where
  lit : ∀ b, Q (bif b then .true else .false)
  fail : Q .fail
  cut : Q .cut
  free : ∀ {p}, draw p → Q (.hole (.prog p))
  test : ∀ {e t f : Bit} {k : Bit → Bit}, Q e → Q t → Q f → Q (k .false) → Q (k .true) → Q (REP31.test.G t f k e)

section Run

variable {rec : Bool} {m : Nat} {Q : Bit → Prop} {draw : Supply → Prop}

/-- A match with one fuel is such a match. -/
theorem Kept.one (h : Kept Q draw) (n : Nat) {e t f : Bit} (he : Q e) (ht : Q t) (hf : Q f) : Q (REP31.test t f n e) := by
  rw [← REP190.Text.opened_const]
  exact h.test he ht hf (by cases n; exact h.cut; exact hf) (by cases n; exact h.cut; exact ht)

/-- **A run keeps what the constructs keep**, at any two fuels. -/
theorem Kept.text (h : Kept Q draw) {self : Calls m Bit} {self' : Supply → List Supply}
    (hs : ∀ s e, (∀ p ∈ self' s, draw p) → (∀ i, Q (e i)) → Q (self s e)) : ∀ {Γ : Nat} (a : REP190.Text rec m Γ) (n o : Nat)
      (s : Supply) (env : Fin Γ → Bit) (k : Nat), (∀ p ∈ a.plain.places self' s k, draw p) → (∀ x, Q (env x)) →
      Q (a.run self n o s env k)
  | _, .lit b, _, _, _, _, _, _, _ => h.lit b
  | _, .var x, _, _, _, _, _, _, he => he x
  | _, .free, _, _, _, _, _, hp, _ => h.free (hp _ List.mem_cons_self)
  | _, .test e t f, n, o, s, env, k, hp, he => by
    have hp : ∀ p ∈ e.plain.places self' s k ++ (f.plain.places self' s (e.plain.next k) ++
      t.plain.places self' s (f.plain.next (e.plain.next k))), draw p := hp
    rw [plain_next e, plain_next f] at hp
    have ht := fun n => h.text hs t n o s env _ (fun p hm => hp p (List.mem_append_right _ (List.mem_append_right _ hm))) he
    have hf := fun n => h.text hs f n o s env _ (fun p hm => hp p (List.mem_append_right _ (List.mem_append_left _ hm))) he
    exact h.test (h.text hs e n o s env k (fun p hm => hp p (List.mem_append_left _ hm)) he) (ht n) (hf n)
      (match n with | 0 => h.cut | n + 1 => hf n) (match n with | 0 => h.cut | n + 1 => ht n)
  | _, .bind a b, n, o, s, env, k, hp, he => by
    have hp : ∀ p ∈ a.plain.places self' s k ++ b.plain.places self' s (a.plain.next k), draw p := hp
    rw [plain_next a] at hp
    exact h.text hs b n o s _ _ (fun p hm => hp p (List.mem_append_right _ hm)) fun
      | ⟨0, _⟩ => h.text hs a n o s env k (fun p hm => hp p (List.mem_append_left _ hm)) he
      | ⟨_ + 1, hx⟩ => he ⟨_, Nat.lt_of_succ_lt_succ hx⟩
  | _, .post a b, n, o, s, env, k, hp, he => by
    have hp : ∀ p ∈ a.plain.places self' s k ++ b.plain.places self' s (a.plain.next k), draw p := hp
    rw [plain_next a] at hp
    show Q (KicsLean.ensure.L n _ _)
    rw [REP31.ensure_eq]
    exact h.one n (h.text hs a n o s env k (fun p hm => hp p (List.mem_append_left _ hm)) he)
      (h.text hs b n o s env _ (fun p hm => hp p (List.mem_append_right _ hm)) he) h.fail
  | _, .inside a, n, _, s, env, _, hp, he => h.text hs a n n _ env 0 hp he
  | _, .self _ f, _, _, _, _, _, hp, he => hs _ _ hp fun i => he (f i)
  | _, .enter q, n, _, s, env, k, hp, he => h.text hs q n n s env k hp he
  | _, .leave q, _, o, s, env, k, hp, he => h.text hs q o o s env k hp he

theorem run_zero (r : REP190.Rec m) (n : Nat) (s : Supply) (e : Fin m → Bit) :
    r.run n .zero s e = r.base.run REP157.Rec.none n n s e 0 := by cases n <;> rfl

theorem run_succ (r : REP190.Rec m) (n : Nat) (x : Num) (s : Supply) (e : Fin m → Bit) :
    r.run n (.succ x) s e = r.step.run (r.run n x) n n s e (r.base.next 0) := by cases n <;> rfl

/-- **The recursion keeps it**, for a number that is there. -/
theorem Kept.run (h : Kept Q draw) (r : REP190.Rec m) (n : Nat) : ∀ (d : Nat) (s : Supply) (e : Fin m → Bit),
    (∀ p ∈ r.plain.places d s, draw p) → (∀ i, Q (e i)) → Q (r.run n (REP168.num d) s e)
  | 0, s, e, hp, he => by
    show Q (r.run n .zero s e)
    rw [run_zero]; exact h.text (fun _ _ _ _ => h.fail) _ n n s e _ hp he
  | d + 1, s, e, hp, he => by
    show Q (r.run n (.succ (REP168.num d)) s e)
    rw [run_succ]
    refine h.text (self' := r.plain.places d) (h.run r n d) _ n n s e _ ?_ he
    rw [← plain_next]; exact hp

end Run

/-! ## What a run asks for -/

section Asks

variable {σ : Valuation} {L : ID → Prop}

theorem test_along {t f e : Bit} {k : Bit → Bit} (he : Along σ L e) (ht : Along σ L t) (hf : Along σ L f) (h₀ : Along σ L (k .false))
    (h₁ : Along σ L (k .true)) : Along σ L (REP31.test.G t f k e) := by
  induction he with
  | false => exact hf
  | true => exact ht
  | fail => exact .fail
  | cut => exact .cut
  | choice hi hc _ ih => exact .choice hi hc ih
  | @hole i j hi hc => exact .choice hi hc (match j with | 0 => h₀ | 1 => h₁ | _ + 2 => .fail)

theorem kept_along : Kept (Along σ L) (fun p => L (.prog p) ∧ ∃ k, choose σ (.prog p) [0, 0] = some k) :=
  ⟨fun b => by cases b <;> constructor, .fail, .cut, fun h => h.2.elim fun _ hk => .hole h.1 hk, test_along⟩

/-- **A run on the unknown number `i` asks for the number, down to `zero`, and for the draws**, with both fuels. -/
theorem run_along {m : Nat} (r : REP190.Rec m) (hσ : Coherent σ) : ∀ (n d : Nat) (i : ID) (s : Supply) (e : Fin m → Bit),
    KicsLean.N.L.decode (σ i) = some d → (∀ j, j ≤ d → L (part i j)) →
    (∀ p ∈ r.plain.places d s, L (.prog p) ∧ ∃ k, choose σ (.prog p) [0, 0] = some k) → (∀ x, Along σ L (e x)) →
    Along σ L (r.run n (.hole i) s e) := by
  intro n
  induction n with
  | zero =>
    intro d i s e hd hL _ _
    obtain ⟨j, hj, h2⟩ := known_choice hd
    exact .choice (hL 0 (Nat.zero_le _)) hj (match j, h2 with | 0, _ => .cut | 1, _ => .cut)
  | succ n ih =>
    intro d i s e hd hL hp he
    cases d with
    | zero =>
      refine .choice (hL 0 (Nat.le_refl _)) (known_zero hd) ?_
      exact kept_along.run r n 0 s e hp he
    | succ d =>
      obtain ⟨hc, ha⟩ := known_succ hσ hd
      refine .choice (hL 0 (Nat.zero_le _)) hc ?_
      show Along σ L (r.run n (.succ (.hole (.arg 0 i))) s e)
      rw [run_succ]
      refine kept_along.text (self' := r.plain.places d) (fun s e hp he => ih d _ s e ha (fun j hj => ?_) hp he) _ n n s e _ ?_ he
      · rw [part_arg]; exact hL _ (Nat.succ_le_succ hj)
      · rw [← plain_next]; exact hp

end Asks

/-! ## The premise on labels -/

section Labels

variable {m : Nat} (a : REP168.Ask m)

/-- **The place of the number is no draw for `d`.** -/
def Free (d : Nat) : Prop := place ∉ a.draws d

/-- **It says that no argument is drawn at the label 0**, and it is the same for each number. The label of the call may be 0 too. -/
theorem free_iff (d : Nat) : Free a d ↔ ∀ i l, a.args i = .inr l → l.val ≠ 0 := by
  constructor
  · intro h i l hi hl
    refine h (List.mem_append_left _ ?_)
    have := a.front_mem (s := Supply.root) hi
    rw [hl] at this; exact this
  · intro h hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨l, hl, e⟩ := List.mem_map.mp hm
      obtain ⟨i, _, hi⟩ := List.any_eq_true.mp (List.mem_filter.mp hl).2
      exact h i l (of_decide_eq_true hi) (List.cons.inj e).1
    · have up : ∀ {s : Supply} {k k' : Nat} {p : Supply}, REP168.Among s k k' p → s.length < p.length := by
        intro s k k' p ⟨j, ⟨q, e⟩, _⟩
        rw [e, List.length_append, List.length_cons]; omega
      refine absurd (?_ : (Supply.site a.label Supply.root).length < place.length) (Nat.lt_irrefl 1)
      cases d with
      | zero => exact up (REP168.places_among (fun _ _ h => (List.not_mem_nil h).elim) _ _ _ _ hm)
      | succ d => exact up (REP168.places_among (REP168.rec_below a.text d) _ _ _ _ hm)

/-- Step REP190's premise is enough. -/
theorem spare_free {a : REP168.Ask m} (h : a.Spare) (d : Nat) : Free a d := (free_iff a d).mpr h.2

end Labels

/-! ## Assignments -/

section Assignment

variable {m : Nat} {a : REP168.Ask m} {d : Nat}

theorem apart (h : Free a d) {p : Supply} (hp : p ∈ a.draws d) : p ≠ place := fun e => h (e ▸ hp)

/-- **Here the premise is used**: the number doesn't replace the bit of a draw. So the text means the same with and without it. -/
theorem gives_with (h : Free a d) (x : Point (a.world d)) : a.gives d (a.with' d x) = a.at' d x := by
  have e₁ := (a.ask_says (val_coherent (set place (number d) (assign x))) (REP168.Ask.num_sem _ d) 1).resolve_right fun h =>
    h.1 (by rw [REP168.Ask.num_need]; exact Nat.le_refl _)
  have e₂ := a.meaning_known (Nat.le_refl 1) x
  have e₃ : KicsLean.Bool.L.sem (a.with' d x) (a.ask (REP168.num d) 1 Supply.root) =
      KicsLean.Bool.L.sem (val (assign x)) (a.ask (REP168.num d) 1 Supply.root) := by
    refine a.kept (Q := fun t => KicsLean.Bool.L.sem (a.with' d x) t = KicsLean.Bool.L.sem (val (assign x)) t)
      ⟨fun b => by cases b <;> rfl, rfl, fun {p} hp => ?_, fun {e t f} he ht hf => ?_⟩
    · have : a.with' d x (.prog p) = val (assign x) (.prog p) := set_other (apart h hp) _ _
      simp only [KicsLean.Bool.L.sem, this]
    · have h₁ := (REP157.test_sem (σ := a.with' d x) t f 1 e).resolve_right fun h => nomatch h.1
      have h₂ := (REP157.test_sem (σ := val (assign x)) t f 1 e).resolve_right fun h => nomatch h.1
      rw [h₁, h₂, he, ht, hf]
  have e : Sem.ofOption (a.gives d (a.with' d x)) = Sem.ofOption (a.at' d x) := e₁.symm.trans (e₃.trans e₂)
  generalize a.gives d (a.with' d x) = v at e
  generalize a.at' d x = w at e
  cases v <;> cases w <;> cases e <;> rfl

/-- **All that the counts need of a term**, for the number `d`. -/
structure Reads (a : REP168.Ask m) (d : Nat) (t : Bit) : Prop where
  settled : Settled t
  along : ∀ x : Point (a.world d), Along (a.with' d x) (a.May d) t
  says : ∀ x : Point (a.world d), KicsLean.Bool.L.sem (a.with' d x) t = .ofOption (a.at' d x) ∨
    KicsLean.Bool.L.sem (a.with' d x) t = .cut

variable {t : Bit}

/-- What an assignment satisfies on a path belongs to its number. -/
theorem fits_of_holds (h : Free a d) (x : Point (a.world d)) {e : ID × Decision} (hm : a.May d e.1) {k b : Nat} (he : e.2 = .ctor k b)
    (hh : e.2.holds (a.with' d x) e.1 = true) : (REP168.Ask.numberPart d e || a.drawPart d e) = true := by
  obtain ⟨i, dec⟩ := e
  obtain rfl : dec = _ := he
  rcases hm with ⟨j, hj, rfl⟩ | ⟨p, hp, rfl⟩
  · refine Bool.or_eq_true_iff.mpr (.inl (List.any_eq_true.mpr ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le hj),
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, ?_⟩⟩))
    change ((a.with' d x) (part (.prog place) j)).ctorIs k b = true at hh
    rw [REP168.Ask.with', part_val (set_same _ _ _) hj] at hh; exact hh
  · refine Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨p, hp, Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, ?_⟩⟩))
    obtain ⟨as, e, hl⟩ := Decision.holds_ctor_iff.mp hh
    rw [REP168.Ask.with_bit x (apart h hp)] at e
    cases hb : bitAt x p <;> rw [hb] at e <;> cases e <;> cases hl <;> rfl

/-- **An assignment for `d` is on a path exactly if the path fits `d` and shows its bits.** -/
theorem sat_iff (h : Free a d) (ht : Reads a d t) (x : Point (a.world d)) {l : Nat} {D : DecisionMap} (hD : D ∈ levels t l) :
    satB (a.with' d x) D = (a.fits d D && agrees (bitOf D) (a.draws d) (bitAt x)) := by
  have hn := levels_nodup _ _ D hD
  refine Bool.eq_iff_iff.mpr ((satB_iff _ _).trans (Iff.trans ?_ Bool.and_eq_true_iff.symm))
  constructor
  · intro hs
    have hA := path_asks (ht.along x) l D hD hs
    refine ⟨List.all_eq_true.mpr fun e he => ?_, List.all_eq_true.mpr fun p hp => ?_⟩
    · obtain ⟨hm, k, b, hk⟩ := hA.only e he
      exact fits_of_holds h x hm hk (hs e he)
    · unfold bitOf
      cases hl : D.lookup (.prog p) with
      | none => rfl
      | some dec =>
        cases dec with
        | alias => rfl
        | ctor k b =>
          obtain ⟨as, e, _⟩ := Decision.holds_ctor_iff.mp (hs _ (DecisionMap.lookup_mem hl))
          rw [REP168.Ask.with_bit x (apart h hp)] at e
          show (bitAt x p == (k == 1)) = true
          cases hb : bitAt x p <;> rw [hb] at e <;> cases e <;> rfl
  · intro ⟨hf, hb⟩ e he
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hf e he) with h' | h'
    · exact REP168.Ask.holds_of_fits x h'
    · obtain ⟨p, hp, h'⟩ := List.any_eq_true.mp h'
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h'
      obtain ⟨i, dec⟩ := e
      obtain rfl : i = _ := of_decide_eq_true h₁
      have hl := DecisionMap.lookup_of_mem hn he
      have hb := List.all_eq_true.mp hb p hp
      unfold bitOf at hb
      rw [hl] at hb
      have hw := REP168.Ask.with_bit x (apart h hp)
      rcases Bool.or_eq_true_iff.mp h₂ with h₂ | h₂
      all_goals
        obtain rfl : dec = _ := of_decide_eq_true h₂
        refine Decision.holds_ctor_iff.mpr ⟨[], ?_, rfl⟩
        rw [hw]
      · exact congrArg (fun b : Bool => GTerm.app b.toNat []) (beq_iff_eq.mp hb)
      · exact congrArg (fun b : Bool => GTerm.app b.toNat []) (beq_iff_eq.mp hb)

/-- **`2 ^ k` assignments for `d` are on a path that fits `d` and left `k` of its draws open**, and none on another. -/
theorem weight_count (h : Free a d) (ht : Reads a d t) {l : Nat} {D : DecisionMap} (hD : D ∈ levels t l) :
    (all (record (a.world d))).countP (fun x => satB (a.with' d x) D) = a.weight d D := by
  have hk := a.world_keys d
  have hc := agrees_count (bitOf D) (a.world_bits d) (by rw [hk]; exact a.draws_nodup d)
  rw [hk] at hc
  refine (congrArg (List.countP · _) (funext fun x => sat_iff h ht x hD)).trans ((countP_and _ _ _).trans ?_)
  unfold REP168.Ask.weight REP168.Ask.seen
  rw [hc, List.countP_map]; rfl

end Assignment

/-! ## The paths of a round -/

section Paths

variable (t : Bit) (budget : Nat)

/-- The paths of the answers `v`, those that fail, and those that are open: cut, or waiting for budget. -/
def says (v : Bool) : List DecisionMap := ((round t budget).1.answers.filter fun b => REP31.bit b == v).map Answer.map
def fails : List DecisionMap := (round t budget).1.failed
def cuts : List DecisionMap := (round t budget).1.cut
def opens : List DecisionMap := cuts t budget ++ (round t budget).2

variable {t budget}

/-- How often an assignment is on the paths of each kind. -/
theorem kinds (p : DecisionMap → Bool) : (everywhere (round t budget)).countP p =
    (says t budget true).countP p + (says t budget false).countP p + (fails t budget).countP p + (opens t budget).countP p := by
  have split : ∀ l : List (Answer Bit), (l.map Answer.map).countP p =
      ((l.filter fun b => REP31.bit b == true).map Answer.map).countP p +
        ((l.filter fun b => REP31.bit b == false).map Answer.map).countP p := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [List.map_cons, List.countP_cons, ih, List.filter_cons, List.filter_cons]
      cases REP31.bit b
      · show _ = ((l.filter fun b => REP31.bit b == true).map Answer.map).countP p +
          (b.map :: (l.filter fun b => REP31.bit b == false).map Answer.map).countP p
        rw [List.countP_cons]; omega
      · show _ = (b.map :: (l.filter fun b => REP31.bit b == true).map Answer.map).countP p +
          ((l.filter fun b => REP31.bit b == false).map Answer.map).countP p
        rw [List.countP_cons]; omega
  unfold everywhere REP24.Account.maps says fails opens cuts
  rw [List.countP_append, List.countP_append, List.countP_append, List.countP_append, split]
  omega

theorem mem_says {v : Bool} : ∀ D ∈ says t budget v, D ∈ everywhere (round t budget) := fun _ hD => by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hD
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mp hb).1))
theorem mem_fails : ∀ D ∈ fails t budget, D ∈ everywhere (round t budget) := fun _ hD =>
  List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hD))
theorem mem_opens : ∀ D ∈ opens t budget, D ∈ everywhere (round t budget) := fun _ hD =>
  (List.mem_append.mp hD).elim (fun h => List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ h)))
    (List.mem_append_right _)

end Paths

/-! ## The counts, for any term that reads as the text -/

section Counts

variable {m : Nat} {a : REP168.Ask m} {d : Nat} {t : Bit} {budget : Nat}

theorem mass_count (h : Free a d) (ht : Reads a d t) {Ds : List DecisionMap} (hD : ∀ D ∈ Ds, D ∈ everywhere (round t budget)) :
    a.mass d Ds = ((all (record (a.world d))).map fun x => Ds.countP (satB (a.with' d x))).sum := by
  refine Eq.trans ?_ (countP_swap (fun x D => satB (a.with' d x) D) _ Ds)
  refine congrArg List.sum (List.map_congr_left fun D hm => ?_)
  obtain ⟨l, hl⟩ := round_nodes _ budget D (hD D hm)
  exact (weight_count h ht hl).symm

/-- **The paths of a round share out the assignments for each number**, at every budget. -/
theorem all_paths (h : Free a d) (ht : Reads a d t) :
    a.mass d (everywhere (round t budget)) = (all (record (a.world d))).length := by
  rw [mass_count h ht fun _ h => h, ← REP168.Ask.sum_ones]
  exact congrArg List.sum (List.map_congr_left fun x _ => on_one (ht.along x) budget)

section One

variable (ht : Reads a d t) (x : Point (a.world d))
include ht

/-- What the probe of a path says of an assignment on it. -/
theorem path_stands {D : DecisionMap} (hD : D ∈ everywhere (round t budget)) (hs : satB (a.with' d x) D = true) :
    Stands (a.with' d x) (a.May d) t (KicsLean.Bool.L.probe D t) := by
  have hs := (satB_iff _ _).mp hs
  obtain ⟨l, hl⟩ := round_nodes _ budget D hD
  exact along_probe (path_asks (ht.along x) l D hl hs).ctor hs (ht.along x)

/-- **On the path of an answer the text gives that answer.** -/
theorem says_right {v : Bool} (hp : 0 < (says t budget v).countP (satB (a.with' d x))) : a.at' d x = some v := by
  obtain ⟨D, hD, hs⟩ := List.countP_pos_iff.mp hp
  have hst := path_stands ht x (mem_says D hD) hs
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hD
  obtain ⟨hb, hv⟩ := List.mem_filter.mp hb
  have hpr : KicsLean.Bool.L.probe b.map t = .value b.value := (round_honest _ budget).answers b hb
  rw [hpr] at hst
  cases hst with
  | value e =>
    have hw : KicsLean.Bool.L.sem (a.with' d x) b.value = .value v := by
      have hv := beq_iff_eq.mp hv
      unfold REP31.bit at hv
      rcases REP31.probe_settled ht.settled hpr with e | e <;> rw [e] at hv ⊢ <;> cases hv <;> rfl
    rcases ht.says x with e' | e'
    · have := e'.symm.trans (e.trans hw)
      cases hx : a.at' d x with
      | none => rw [hx] at this; cases this
      | some w => rw [hx] at this; cases this; rfl
    · exact nomatch e'.symm.trans (e.trans hw)

/-- **On a path that fails it gives nothing.** A path that is cut is never one of these. -/
theorem fails_right (hp : 0 < (fails t budget).countP (satB (a.with' d x))) : a.at' d x = none := by
  obtain ⟨D, hD, hs⟩ := List.countP_pos_iff.mp hp
  have hst := path_stands ht x (mem_fails D hD) hs
  have hpr : KicsLean.Bool.L.probe D t = .fail := (round_honest _ budget).failed D hD
  rw [hpr] at hst
  cases hst with
  | fail e =>
    rcases ht.says x with e' | e'
    · have := e'.symm.trans e
      cases hx : a.at' d x with
      | none => rfl
      | some w => rw [hx] at this; cases this
    · exact nomatch e'.symm.trans e

/-- The answers are right, and an assignment whose answer isn't found is on an open path. The same holds for the failures. -/
theorem one_bounds (v : Bool) :
    ((says t budget v).countP (satB (a.with' d x)) ≤ (decide (a.at' d x = some v)).toNat ∧
      (decide (a.at' d x = some v)).toNat ≤
        (says t budget v).countP (satB (a.with' d x)) + (opens t budget).countP (satB (a.with' d x))) ∧
    (fails t budget).countP (satB (a.with' d x)) ≤ (decide (a.at' d x = none)).toNat ∧
      (decide (a.at' d x = none)).toNat ≤
        (fails t budget).countP (satB (a.with' d x)) + (opens t budget).countP (satB (a.with' d x)) := by
  have h₁ := (kinds (satB (a.with' d x))).symm.trans (on_one (ht.along x) budget)
  have ht' := says_right ht x (budget := budget) (v := true)
  have hf := says_right ht x (budget := budget) (v := false)
  have hn := fails_right ht x (budget := budget)
  generalize a.at' d x = w at *
  match w with
  | none =>
    have t0 := Nat.eq_zero_of_not_pos fun h => nomatch ht' h
    have f0 := Nat.eq_zero_of_not_pos fun h => nomatch hf h
    rw [t0, f0] at h₁
    cases v
    · rw [f0]; exact ⟨⟨Nat.zero_le _, Nat.zero_le _⟩, by show _ ≤ 1; omega, by show 1 ≤ _; omega⟩
    · rw [t0]; exact ⟨⟨Nat.zero_le _, Nat.zero_le _⟩, by show _ ≤ 1; omega, by show 1 ≤ _; omega⟩
  | some true =>
    have n0 := Nat.eq_zero_of_not_pos fun h => nomatch hn h
    have f0 := Nat.eq_zero_of_not_pos fun h => nomatch hf h
    rw [n0, f0] at h₁
    rw [n0]
    refine ⟨?_, Nat.zero_le _, Nat.zero_le _⟩
    cases v
    · rw [f0]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · exact ⟨by show _ ≤ 1; omega, by show 1 ≤ _; omega⟩
  | some false =>
    have n0 := Nat.eq_zero_of_not_pos fun h => nomatch hn h
    have t0 := Nat.eq_zero_of_not_pos fun h => nomatch ht' h
    rw [n0, t0] at h₁
    rw [n0]
    refine ⟨?_, Nat.zero_le _, Nat.zero_le _⟩
    cases v
    · exact ⟨by show _ ≤ 1; omega, by show 1 ≤ _; omega⟩
    · rw [t0]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩

end One

/-- **The answers of a round for the number `d`**, each with its weight, are never more than the text gives, and what is missing is on
an open path. -/
theorem answers_between (h : Free a d) (ht : Reads a d t) (v : Bool) : a.mass d (says t budget v) ≤ a.ways d v ∧
    a.ways d v ≤ a.mass d (says t budget v) + a.mass d (opens t budget) := by
  unfold REP168.Ask.ways
  rw [mass_count h ht mem_says, mass_count h ht mem_opens, countP_sum, ← sum_add]
  exact ⟨sum_le fun x _ => (one_bounds ht x v).1.1, sum_le fun x _ => (one_bounds ht x v).1.2⟩

/-- **The same for the failures.** So a cut is never counted as one. -/
theorem failed_between (h : Free a d) (ht : Reads a d t) : a.mass d (fails t budget) ≤ (a.dead d).mass ∧
    (a.dead d).mass ≤ a.mass d (fails t budget) + a.mass d (opens t budget) := by
  show _ ≤ (all (record (a.world d))).countP (fun x => decide (a.at' d x = none)) ∧
    (all (record (a.world d))).countP (fun x => decide (a.at' d x = none)) ≤ _
  rw [mass_count h ht mem_fails, mass_count h ht mem_opens, countP_sum, ← sum_add]
  exact ⟨sum_le fun x _ => (one_bounds ht x true).2.1, sum_le fun x _ => (one_bounds ht x true).2.2⟩

/-- **The counts are exact as soon as no open path belongs to `d`.** Paths for other numbers may be cut. -/
theorem answers_exact (h : Free a d) (ht : Reads a d t) (ho : a.mass d (opens t budget) = 0) (v : Bool) :
    a.mass d (says t budget v) = a.ways d v := by
  have := answers_between (budget := budget) h ht v
  omega

/-- **One search for a list of numbers.** Each position of the list has its count, so a number that stands twice counts twice, as in
`total`. -/
theorem total_exact (v : Bool) : ∀ {ds : List Nat}, (∀ d ∈ ds, Free a d) → (∀ d ∈ ds, Reads a d t) →
    a.massAll ds (opens t budget) = 0 → a.massAll ds (says t budget v) = a.total ds v
  | [], _, _, _ => rfl
  | d :: ds, h, ht, ho => by
    have ho : a.mass d (opens t budget) + a.massAll ds (opens t budget) = 0 := ho
    show a.mass d _ + a.massAll ds _ = a.ways d v + a.total ds v
    rw [answers_exact (h d List.mem_cons_self) (ht d List.mem_cons_self) (by omega) v,
      total_exact v (fun e he => h e (List.mem_cons_of_mem _ he)) (fun e he => ht e (List.mem_cons_of_mem _ he)) (by omega)]

/-- **If a term is never cut for `d`, no path for `d` is.** -/
theorem uncut (h : Free a d) (ht : Reads a d t) (hc : ∀ x : Point (a.world d), KicsLean.Bool.L.sem (a.with' d x) t ≠ .cut) :
    a.mass d (cuts t budget) = 0 := by
  have hm : ∀ D ∈ cuts t budget, D ∈ everywhere (round t budget) := fun D hD => mem_opens D (List.mem_append_left _ hD)
  rw [mass_count h ht hm]
  suffices ∀ l : List (Point (a.world d)), (l.map fun x => (cuts t budget).countP (satB (a.with' d x))).sum = 0 from this _
  intro l
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ih, REP24.countP_zero fun D hD hs => ?_]
    have hst := path_stands ht x (hm D hD) hs
    have hpr : KicsLean.Bool.L.probe D t = .cut := (round_honest _ budget).cut D hD
    rw [hpr] at hst
    cases hst with
    | cut e => exact hc x e

end Counts

/-! ## A call of a text with two fuels -/

/-- **A call**, at the label `label` of its caller, as in step REP168. Each argument is a known bit or the draw at an earlier label. -/
structure Ask (m : Nat) where
  text : REP190.Rec m
  label : Nat
  args : Fin m → Bool ⊕ Fin label

namespace Ask

variable {m : Nat} (a : Ask m)

/-- The call of the text without its fuels. It has the draws, the assignments, the tags and the counts. -/
def plain : REP168.Ask m := ⟨a.text.plain, a.label, a.args⟩

/-- **The program**, for any tree as its number. It ends with a match on the answer. -/
def ask (x : Num) : Program Bit := fun n s =>
  REP31.test .true .false n (a.text.run n x (Supply.site a.label s) (a.plain.arg s))

theorem old_plain (b : REP168.Ask m) : (⟨.old b.text, b.label, b.args⟩ : Ask m).plain = b :=
  congrArg (REP168.Ask.mk · b.label b.args) (rec_old b.text)

/-- **With an older text it is step REP168's program**, at every fuel. So the older counts are these. -/
theorem old_ask (b : REP168.Ask m) (x : Num) (n : Nat) (s : Supply) :
    (⟨.old b.text, b.label, b.args⟩ : Ask m).ask x n s = b.ask x n s := by
  unfold ask
  rw [old_plain]; exact congrArg (REP31.test .true .false n) (REP190.Rec.old_run b.text n x _ _)

variable {a} {d : Nat}

/-- **What the program says for `d`**: from the fuel `found d` on what the text means, and below it that or `cut`. -/
theorem with_says (h : Free a.plain d) (x : Point (a.plain.world d)) (n : Nat) :
    Says (a.text.found d ≤ n) (KicsLean.Bool.L.sem (a.plain.with' d x) (a.ask unknown n Supply.root)) (a.plain.at' d x) := by
  have hd : KicsLean.N.L.decode (a.plain.with' d x (.prog place)) = some d := (congrArg _ (REP168.Ask.with_number x)).trans (number_decode d)
  have hσ : Coherent (a.plain.with' d x) := val_coherent _
  have h₁ := a.text.run_says (live := a.text.found d ≤ n) hσ n unknown d
    (by show Sem.ofOption (KicsLean.N.L.decode (a.plain.with' d x (.prog place))) = _; rw [hd]; rfl)
    (fun l => by
      show (match KicsLean.N.L.decode (a.plain.with' d x (.prog place)) with | some d => a.text.found d | none => 0) ≤ n
      rw [hd]; exact l)
    (Supply.site a.label Supply.root) _ _ (a.plain.arg_says _ _)
  have pos : 0 < a.text.found d := by cases d <;> simp only [REP190.Rec.found] <;> omega
  have h₂ := Says.test (t := .true) (f := .false) (n := n) (fun l => Nat.lt_of_lt_of_le pos l) h₁
    (.inl rfl : Says _ _ (some true)) (.inl rfl : Says _ _ (some false))
  have same : ∀ v : Option Bool, (v.bind fun v => bif v then some true else some false) = v
    | none | some false | some true => rfl
  rw [same] at h₂
  rw [← gives_with h x]
  show Says _ _ (a.text.plain.mean _ d _ _)
  rw [rec_mean]; exact h₂

/-- **The program reads as its text**, at every fuel. -/
theorem reads (h : Free a.plain d) (n : Nat) : Reads a.plain d (a.ask unknown n Supply.root) where
  settled := REP31.test_settled .true .false n _
  says x := (with_says h x n).imp_right (·.2)
  along x := by
    have ok : ∀ p ∈ a.plain.draws d, a.plain.May d (.prog p) ∧ ∃ k, choose (a.plain.with' d x) (.prog p) [0, 0] = some k := fun p hp =>
      ⟨.inr ⟨p, hp, rfl⟩, REP168.Ask.with_choose x (apart h hp)⟩
    refine kept_along.one n (run_along a.text (val_coherent _) n d _ _ _ ?_ (fun j hj => .inl ⟨j, hj, rfl⟩)
      (fun p hp => ok p (List.mem_append_right _ hp)) fun i => ?_) .true .false
    · exact (congrArg _ (REP168.Ask.with_number x)).trans (number_decode d)
    · unfold REP168.Ask.arg
      split
      · next b _ => cases b <;> constructor
      · next l e =>
        obtain ⟨h₁, _, h₂⟩ := ok _ (List.mem_append_left _ (a.plain.front_mem e))
        exact .hole h₁ h₂

/-- **From the fuel `found d` on no path for `d` is cut.** Only the budget can leave something open then. -/
theorem cut_none (h : Free a.plain d) {n : Nat} (hn : a.text.found d ≤ n) (budget : Nat) :
    a.plain.mass d (cuts (a.ask unknown n Supply.root) budget) = 0 :=
  uncut h (reads h n) fun x e => by
    have := e.symm.trans ((with_says h x n).resolve_right fun h => h.1 hn)
    generalize a.plain.at' d x = w at this
    cases w <;> cases this

/-- The runtime's answers are these paths, in the opposite order. -/
theorem reported (n budget : Nat) (v : Bool) :
    ((searchAt (a.ask unknown) n budget).answers.filter fun b => REP31.bit b == v).map Answer.map =
      (says (a.ask unknown n Supply.root) budget v).reverse := by
  rw [(REP24.searchAt_round (a.ask unknown) n budget).1, List.filter_reverse, List.map_reverse]; rfl

end Ask

end Cleap.REP201
