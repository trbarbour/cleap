import Cleap.Bridge.REP114Interval
import Cleap.Bridge.REP157Recursion

/-!
# Cleap.Bridge.REP168Inputs: counts for a recursive text, for known inputs from a small list (step REP168, an experiment)

doc/TASK-LEAN-AFTER-1379.md, "REP168"; doc/DESIGN.md D12, D23, D24, Q22; doc/reports/REPORT-REP168.md. Step REP157 has the text of
a definition that calls itself, and what it means for each number. It counts nothing, since the numbers aren't a finite type.
For one known number the draws are finitely many bits. So a client can count there, input by input.

* `Ask m`: a call of a recursive text with `m` bits as arguments, each known or a draw of the caller. The number isn't part of it.
* `places`, `world d`: the draws for the number `d`, each a bit. The list depends on `d`.
* **`setting`**: the premises of steps REP96 and REP114 hold for every `Ask` and every number `d`. The program ends with a match
  on the answer, since the runtime can't count an answer that is an unknown bit.
* `cut_free`: from fuel 1 on no search of it reports a cut, at any budget. **`fails_iff`**: the assignments that never give a value
  are the failures of the text.
* **`inputInterval`**: the client for one number. **`total_between`**: for a list of numbers the intervals add up.
* **`unknown_same`**: for an unknown number with the value `d` the program says the same, from fuel `d + 2` on.
* **`no_world`**: an unknown number itself has no world: its search leaves every list of finite types at some fuel.

**No command, rule or table reads this module.**
-/

namespace Cleap.REP168

open KicsLean Cleap.REP59 Cleap.REP107 Cleap.REP157
open Cleap.REP31 (bit Settled reads_of_settled push ensure_eq)
open Cleap.REP37 (val val_coherent)
open Cleap.REP96 (Setting Whole)
open Cleap.REP114 (Interval)

/-! ## The draws -/

section Draws

variable {rec : Bool} {m : Nat}

/-- **The places of a body's draws**, in the order of their labels. `self` has those of a call of the definition itself. -/
def _root_.Cleap.REP157.Text.places (self : Supply → List Supply) : {Γ : Nat} → Text rec m Γ → Supply → Nat → List Supply
  | _, .lit _, _, _ => []
  | _, .var _, _, _ => []
  | _, .free, s, k => [Supply.site k s]
  | _, .test e t f, s, k => e.places self s k ++ (f.places self s (e.next k) ++ t.places self s (f.next (e.next k)))
  | _, .bind a b, s, k => a.places self s k ++ b.places self s (a.next k)
  | _, .post a b, s, k => a.places self s k ++ b.places self s (a.next k)
  | _, .inside a, s, k => a.places self (Supply.site k s) 0
  | _, .self _ _, s, k => self (Supply.site k s)

/-- The draws of the recursion for the number `d`. -/
def _root_.Cleap.REP157.Rec.places (r : Rec m) : Nat → Supply → List Supply
  | 0, s => r.base.places (fun _ => []) s 0
  | d + 1, s => r.step.places (r.places d) s (r.base.next 0)

theorem next_le : ∀ {Γ : Nat} (a : Text rec m Γ) (k : Nat), k ≤ a.next k
  | _, .lit _, _ | _, .var _, _ => Nat.le_refl _
  | _, .free, _ | _, .self _ _, _ => Nat.le_succ _
  | _, .inside _, _ => Nat.le_add_right _ _
  | _, .test e t f, k => Nat.le_trans (next_le e k) (Nat.le_trans (next_le f _) (next_le t _))
  | _, .bind a b, k | _, .post a b, k => Nat.le_trans (next_le a k) (next_le b _)

/-- The place `p` is `s` or below it. -/
def Below (s p : Supply) : Prop := ∃ q : Supply, p = q ++ s

/-- A place below the site of a label from `k` to `k'`. -/
def Among (s : Supply) (k k' : Nat) (p : Supply) : Prop := ∃ j, Below (j :: s) p ∧ k ≤ j ∧ j < k'

theorem Among.mono {s p : Supply} {k k' l l' : Nat} (h : Among s k k' p) (hl : l ≤ k) (hl' : k' ≤ l') : Among s l l' p :=
  h.imp fun _ h => ⟨h.1, Nat.le_trans hl h.2.1, Nat.lt_of_lt_of_le h.2.2 hl'⟩

theorem Among.apart {s p : Supply} {k k' k'' : Nat} (h : Among s k k' p) (h' : Among s k' k'' p) : False := by
  obtain ⟨j, ⟨q, e⟩, _, hj⟩ := h
  obtain ⟨j', ⟨q', e'⟩, hj', _⟩ := h'
  have := (List.cons.inj (List.append_inj_right' (e.symm.trans e') rfl)).1
  omega

/-- **Each draw has the label of its site.** -/
theorem places_among {self : Supply → List Supply} (hs : ∀ s, ∀ p ∈ self s, Below s p) : ∀ {Γ : Nat} (a : Text rec m Γ)
    (s : Supply) (k : Nat), ∀ p ∈ a.places self s k, Among s k (a.next k) p
  | _, .lit _, _, _ | _, .var _, _, _ => fun _ h => (List.not_mem_nil h).elim
  | _, .free, s, k => fun p h => ⟨k, ⟨[], List.mem_singleton.mp h⟩, Nat.le_refl _, Nat.lt_succ_self _⟩
  | _, .self _ _, s, k => fun p h => ⟨k, hs _ p h, Nat.le_refl _, Nat.lt_succ_self _⟩
  | _, .inside a, s, k => fun p h => by
    obtain ⟨j, ⟨q, e⟩, _, hj⟩ := places_among hs a _ _ p h
    refine ⟨k, ⟨q ++ [j], e.trans (by rw [List.append_assoc]; rfl)⟩, Nat.le_refl _, ?_⟩
    show k < k + min 1 (a.next 0)
    omega
  | _, .bind a b, s, k => fun p h => (List.mem_append.mp h).elim
      (fun h => (places_among hs a s k p h).mono (Nat.le_refl _) (next_le b _))
      fun h => (places_among hs b s _ p h).mono (next_le a k) (Nat.le_refl _)
  | _, .post a b, s, k => fun p h => (List.mem_append.mp h).elim
      (fun h => (places_among hs a s k p h).mono (Nat.le_refl _) (next_le b _))
      fun h => (places_among hs b s _ p h).mono (next_le a k) (Nat.le_refl _)
  | _, .test e t f, s, k => fun p h => (List.mem_append.mp h).elim
      (fun h => (places_among hs e s k p h).mono (Nat.le_refl _) (Nat.le_trans (next_le f _) (next_le t _)))
      fun h => (List.mem_append.mp h).elim
        (fun h => (places_among hs f s _ p h).mono (next_le e k) (next_le t _))
        fun h => (places_among hs t s _ p h).mono (Nat.le_trans (next_le e k) (next_le f _)) (Nat.le_refl _)

/-- **No two draws have the same place.** -/
theorem places_nodup {self : Supply → List Supply} (hs : ∀ s, ∀ p ∈ self s, Below s p) (hn : ∀ s, (self s).Nodup) :
    ∀ {Γ : Nat} (a : Text rec m Γ) (s : Supply) (k : Nat), (a.places self s k).Nodup := by
  have join : ∀ {s : Supply} {k k' k'' : Nat} {l l' : List Supply}, l.Nodup → l'.Nodup → (∀ p ∈ l, Among s k k' p) →
      (∀ p ∈ l', Among s k' k'' p) → (l ++ l').Nodup := fun h h' ha hb =>
    List.nodup_append.mpr ⟨h, h', fun p hp q hq e => (ha p hp).apart (hb p (e ▸ hq))⟩
  intro Γ a
  induction a with
  | lit | var => exact fun _ _ => .nil
  | free => exact fun _ _ => List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩
  | self _ _ => exact fun _ _ => hn _
  | inside a ih => exact fun _ _ => ih _ _
  | bind a b iha ihb | post a b iha ihb =>
    exact fun s k => join (iha s k) (ihb s _) (places_among hs a s k) (places_among hs b s _)
  | test e t f ihe iht ihf =>
    intro s k
    refine join (ihe s k) (join (ihf s _) (iht s _) (places_among hs f s _) (places_among hs t s _)) (places_among hs e s k)
      (k'' := t.next (f.next (e.next k))) fun p h => (List.mem_append.mp h).elim ?_ ?_
    · exact fun h => (places_among hs f s _ p h).mono (Nat.le_refl _) (next_le t _)
    · exact fun h => (places_among hs t s _ p h).mono (next_le f _) (Nat.le_refl _)

theorem rec_below (r : Rec m) : ∀ (d : Nat) (s : Supply), ∀ p ∈ r.places d s, Below s p := by
  have up : ∀ {s : Supply} {k k' : Nat} {p : Supply}, Among s k k' p → Below s p := fun ⟨j, ⟨q, e⟩, _⟩ =>
    ⟨q ++ [j], e.trans (by rw [List.append_assoc]; rfl)⟩
  intro d
  induction d with
  | zero => exact fun s p h => up (places_among (fun _ _ h => (List.not_mem_nil h).elim) _ s _ p h)
  | succ d ih => exact fun s p h => up (places_among ih _ s _ p h)

theorem rec_nodup (r : Rec m) : ∀ (d : Nat) (s : Supply), (r.places d s).Nodup
  | 0, s => places_nodup (fun _ _ h => (List.not_mem_nil h).elim) (fun _ => .nil) _ s _
  | d + 1, s => places_nodup (rec_below r d) (rec_nodup r d) _ s _

end Draws

/-! ## Properties of a run -/

/-- **A property of terms that the constructs of a text keep.** `draw` has the places at which it may draw. -/
structure Kept (n : Nat) (Q : Bit → Prop) (draw : Supply → Prop) : Prop where
  lit : ∀ b, Q (bif b then .true else .false)
  fail : Q .fail
  free : ∀ {p}, draw p → Q (.hole (.prog p))
  test : ∀ {e t f}, Q e → Q t → Q f → Q (REP31.test t f n e)

section Run

variable {rec : Bool} {m n : Nat} {Q : Bit → Prop} {draw : Supply → Prop}

theorem Kept.text (h : Kept n Q draw) {self : Text.Calls m Bit} {self' : Supply → List Supply}
    (hs : ∀ s e, (∀ p ∈ self' s, draw p) → (∀ i, Q (e i)) → Q (self s e)) : ∀ {Γ : Nat} (a : Text rec m Γ) (s : Supply)
      (env : Fin Γ → Bit) (k : Nat), (∀ p ∈ a.places self' s k, draw p) → (∀ x, Q (env x)) → Q (a.run n self s env k)
  | _, .lit b, _, _, _, _, _ => h.lit b
  | _, .var x, _, _, _, _, he => he x
  | _, .free, _, _, _, hp, _ => h.free (hp _ List.mem_cons_self)
  | _, .test e t f, s, env, k, hp, he => h.test
      (h.text hs e s env k (fun p hm => hp p (List.mem_append_left _ hm)) he)
      (h.text hs t s env _ (fun p hm => hp p (List.mem_append_right _ (List.mem_append_right _ hm))) he)
      (h.text hs f s env _ (fun p hm => hp p (List.mem_append_right _ (List.mem_append_left _ hm))) he)
  | _, .bind a b, s, env, k, hp, he => h.text hs b s _ _ (fun p hm => hp p (List.mem_append_right _ hm)) fun
      | ⟨0, _⟩ => h.text hs a s env k (fun p hm => hp p (List.mem_append_left _ hm)) he
      | ⟨_ + 1, hx⟩ => he ⟨_, Nat.lt_of_succ_lt_succ hx⟩
  | _, .post a b, s, env, k, hp, he => by
    show Q (KicsLean.ensure.L n _ _)
    rw [ensure_eq]
    exact h.test (h.text hs a s env k (fun p hm => hp p (List.mem_append_left _ hm)) he)
      (h.text hs b s env _ (fun p hm => hp p (List.mem_append_right _ hm)) he) h.fail
  | _, .inside a, s, env, _, hp, he => h.text hs a _ env 0 hp he
  | _, .self _ f, s, env, _, hp, he => hs _ _ hp fun i => he (f i)

/-- A known number, as a tree. -/
def num : Nat → Num
  | 0 => .zero
  | d + 1 => .succ (num d)

theorem run_zero (r : Rec m) (n : Nat) (s : Supply) (e : Fin m → Bit) : r.run n (num 0) s e = r.base.run n Rec.none s e 0 := by
  cases n <;> rfl

theorem run_succ (r : Rec m) (n d : Nat) (s : Supply) (e : Fin m → Bit) :
    r.run n (num (d + 1)) s e = r.step.run n (r.run n (num d)) s e (r.base.next 0) := by cases n <;> rfl

/-- **The recursion keeps it too**, for a known number. -/
theorem Kept.run (h : Kept n Q draw) (r : Rec m) : ∀ (d : Nat) (s : Supply) (e : Fin m → Bit), (∀ p ∈ r.places d s, draw p) →
    (∀ i, Q (e i)) → Q (r.run n (num d) s e)
  | 0, s, e, hp, he => by rw [run_zero]; exact h.text (fun _ _ _ _ => h.fail) _ s e _ hp he
  | d + 1, s, e, hp, he => by rw [run_succ]; exact h.text (self' := r.places d) (h.run r d) _ s e _ hp he

theorem text_mono {n' : Nat} (hn : n ≤ n') {self self' : Text.Calls m Bit}
    (hs : ∀ s e e', (∀ i, KicsLean.Bool.L.Approx (e i) (e' i)) → KicsLean.Bool.L.Approx (self s e) (self' s e')) :
      ∀ {Γ : Nat} (a : Text rec m Γ) (s : Supply) (env env' : Fin Γ → Bit) (k : Nat), (∀ x, KicsLean.Bool.L.Approx (env x) (env' x)) →
      KicsLean.Bool.L.Approx (a.run n self s env k) (a.run n' self' s env' k)
  | _, .lit _, _, _, _, _, _ | _, .free, _, _, _, _, _ => KicsLean.Bool.L.Approx.refl _
  | _, .var x, _, _, _, _, he => he x
  | _, .test e t f, s, env, env', k, he => REP96.test_mono (text_mono hn hs t s env env' _ he) (text_mono hn hs f s env env' _ he) hn
      (text_mono hn hs e s env env' k he)
  | _, .bind a b, s, env, env', k, he => text_mono hn hs b s _ _ _ fun
      | ⟨0, _⟩ => text_mono hn hs a s env env' k he
      | ⟨_ + 1, hx⟩ => he ⟨_, Nat.lt_of_succ_lt_succ hx⟩
  | _, .post a b, s, env, env', k, he => by
    show KicsLean.Bool.L.Approx (KicsLean.ensure.L n _ _) (KicsLean.ensure.L n' _ _)
    rw [ensure_eq, ensure_eq]
    exact REP96.test_mono (text_mono hn hs b s env env' _ he) .fail hn (text_mono hn hs a s env env' k he)
  | _, .inside a, s, env, env', _, he => text_mono hn hs a _ env env' 0 he
  | _, .self _ f, _, _, _, _, he => hs _ _ _ fun i => he (f i)

/-- **More fuel refines a run** on a known number. -/
theorem run_mono {n' : Nat} (hn : n ≤ n') (r : Rec m) : ∀ (d : Nat) (s : Supply) (e e' : Fin m → Bit),
    (∀ i, KicsLean.Bool.L.Approx (e i) (e' i)) → KicsLean.Bool.L.Approx (r.run n (num d) s e) (r.run n' (num d) s e')
  | 0, s, e, e', he => by rw [run_zero, run_zero]; exact text_mono hn (fun _ _ _ _ => .fail) _ s e e' _ he
  | d + 1, s, e, e', he => by rw [run_succ, run_succ]; exact text_mono hn (run_mono hn r d) _ s e e' _ he

end Run

/-! ## A call with known inputs -/

/-- **A call of a recursive text**, at the label `label` of its caller. Each argument is a known bit, or the draw at an earlier
label. The number is given separately. -/
structure Ask (m : Nat) where
  text : Rec m
  label : Nat
  args : Fin m → Bool ⊕ Fin label

namespace Ask

variable {m : Nat} (a : Ask m)

/-- An argument as a term. -/
def arg (s : Supply) (i : Fin m) : Bit := match a.args i with
  | .inl b => bif b then .true else .false
  | .inr l => .hole (Supply.idAt l s)

/-- **The program** for a number. It ends with a match on the answer. -/
def ask (x : Num) : Program Bit := fun n s =>
  REP31.test .true .false n (a.text.run n x (Supply.site a.label s) (a.arg s))

/-- The caller's draws that the call gets. -/
def front (s : Supply) : List Supply :=
  List.map (fun l : Fin a.label => Supply.site l s) ((List.finRange a.label).filter fun l =>
    (List.finRange m).any fun i => decide (a.args i = .inr l))

/-- **All draws for the number `d`.** -/
def draws (d : Nat) : List Supply := a.front Supply.root ++ a.text.places d (Supply.site a.label Supply.root)

/-- **The world for the number `d`**: each draw is a bit. -/
def flat (d : Nat) : REP37.World := (a.draws d).map (·, [0, 0])
def world (d : Nat) : REP51.World := REP51.nest (a.flat d)

theorem front_mem {s : Supply} {i : Fin m} {l : Fin a.label} (h : a.args i = .inr l) : Supply.site l s ∈ a.front s :=
  List.mem_map_of_mem (f := fun l : Fin a.label => Supply.site l s) (List.mem_filter.mpr
    ⟨List.mem_finRange l, List.any_eq_true.mpr ⟨i, List.mem_finRange i, decide_eq_true h⟩⟩)

theorem draws_nodup (d : Nat) : (a.draws d).Nodup := by
  refine List.nodup_append.mpr ⟨?_, rec_nodup _ _ _, ?_⟩
  · refine List.pairwise_map.mpr (((List.nodup_finRange _).filter _).imp fun h e => h (Fin.ext (List.cons.inj e).1))
  · intro p hp q hq e
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨u, hu⟩ := rec_below _ _ _ q hq
    have := (List.cons.inj (List.append_inj_right' (s₁ := []) (e.trans hu) rfl)).1
    exact absurd l.2 (by omega)

theorem flat_nodup (d : Nat) : ((a.flat d).map Prod.fst).Nodup := by
  unfold flat; rw [List.map_map]; exact (List.map_id (a.draws d)).symm ▸ a.draws_nodup d

/-- The whole program keeps what a text keeps. -/
theorem kept {n d : Nat} {Q : Bit → Prop} (h : Kept n Q (· ∈ a.draws d)) : Q (a.ask (num d) n Supply.root) := by
  refine h.test (h.run a.text d _ _ (fun p hp => List.mem_append_right _ hp) fun i => ?_) (h.lit true) (h.lit false)
  unfold arg
  split
  · exact h.lit _
  · next l e => exact h.free (List.mem_append_left _ (a.front_mem e))

/-- **The program for a known number**, whose fuel refines it. -/
def known (d : Nat) : Refining Bit := ⟨a.ask (num d), fun _ h =>
  REP96.test_mono .true .false h (run_mono h _ _ _ _ _ fun _ => KicsLean.Bool.L.Approx.refl _)⟩

/-! ## The premises -/

theorem typed (d n : Nat) : Typed (a.world d) ((a.known d).run n Supply.root) := by
  have hg : KicsLean.Bool.L.Good [] (a.ask (num d) n Supply.root) := a.kept (Q := KicsLean.Bool.L.Good [])
    ⟨fun b => by cases b <;> constructor, .fail, fun _ => .hole trivial, fun he ht hf => REP37.test_good n ht hf he⟩
  have hw : REP37.Within (a.flat d) (a.ask (num d) n Supply.root) := a.kept
    ⟨fun b => by cases b <;> constructor, .fail, fun h => .hole (.root (List.mem_map_of_mem (f := (·, [0, 0])) h)),
      fun he ht hf => REP37.test_within ht hf n he⟩
  exact {
    nodup := by unfold world; rw [REP51.nest_keys]; exact a.flat_nodup d
    good := hg
    linked := fun k D hD => REP51.linked_nest (a.flat_nodup d) (REP28.levels_wellScoped (α := Bit) hg ⟨k, hD⟩)
      (REP37.linkedTree_of_within (a.flat_nodup d) hw k D hD) }

/-- **From fuel 1 on no search reports a cut**, at any budget. -/
theorem cut_free (d n budget : Nat) : (searchAt (a.known d).run (n + 1) budget).flags.narrowingCut = false :=
  Whole.search (a.kept ⟨fun b => by cases b <;> constructor, .fail, fun _ => .hole, fun he ht hf => REP96.test_whole ht hf n he⟩)
    budget

/-! ## What it counts -/

/-- An argument for an assignment. -/
def given (σ : Valuation) (i : Fin m) : Option Bool := match a.args i with
  | .inl b => some b
  | .inr l => drawn σ (Supply.idAt l Supply.root)

/-- **What the text gives** for the number `d`, with no fuel in it. -/
def gives (d : Nat) (σ : Valuation) : Option Bool := a.text.mean (drawn σ) d (Supply.site a.label Supply.root) (a.given σ)

theorem arg_says (σ : Valuation) (live : Prop) (i : Fin m) :
    Says live (KicsLean.Bool.L.sem σ (a.arg Supply.root i)) (a.given σ i) := by
  unfold arg given
  split
  · next b _ => exact .inl (by cases b <;> rfl)
  · exact .inl rfl

/-- **What the program says**, for any tree that stands for the number `d`: with enough fuel what the text gives, and with less
fuel that or `cut`. -/
theorem ask_says {σ : Valuation} (hσ : Coherent σ) {x : Num} {d : Nat} (hx : KicsLean.N.L.sem σ x = .value d) (n : Nat) :
    Says (need σ x ≤ n) (KicsLean.Bool.L.sem σ (a.ask x n Supply.root)) (a.gives d σ) := by
  have h := Says.test (t := .true) (f := .false) (fun l => Nat.lt_of_lt_of_le (need_pos x d hx) l)
    (a.text.run_says (live := need σ x ≤ n) hσ n x d hx id (Supply.site a.label Supply.root) _ _ (a.arg_says σ _))
    (.inl rfl : Says _ _ (some true)) (.inl rfl : Says _ _ (some false))
  refine (congrArg (Says _ _) ?_).mp h
  show (a.gives d σ).bind _ = _
  cases a.gives d σ with
  | none => rfl
  | some v => cases v <;> rfl

theorem num_sem (σ : Valuation) : ∀ d, KicsLean.N.L.sem σ (num d) = .value d
  | 0 => rfl
  | d + 1 => by rw [num, KicsLean.N.L.sem, num_sem σ d]; rfl

theorem num_need (σ : Valuation) : ∀ d, need σ (num d) = 1
  | 0 => rfl
  | d + 1 => num_need σ d

/-- **An unknown number.** If its value is `d`, the program says from fuel `d + 2` on what it says for the known number `d`. -/
theorem unknown_same {σ : Valuation} (hσ : Coherent σ) {i : ID} {d : Nat} (hd : KicsLean.N.L.decode (σ i) = some d) {n k : Nat}
    (hn : d + 2 ≤ n) (hk : 1 ≤ k) :
    KicsLean.Bool.L.sem σ (a.ask (.hole i) n Supply.root) = KicsLean.Bool.L.sem σ (a.ask (num d) k Supply.root) := by
  have h₁ := a.ask_says hσ (x := .hole i) (d := d) (by simp only [KicsLean.N.L.sem, hd]; rfl) n
  have h₂ := a.ask_says hσ (num_sem σ d) k
  have e₁ := h₁.resolve_right fun h => h.1 (by simp only [need, hd]; exact hn)
  have e₂ := h₂.resolve_right fun h => h.1 (by rw [num_need]; exact hk)
  exact e₁.trans e₂.symm

/-- **Below that fuel it can only be cut**: a value or a failure is right at every fuel. -/
theorem unknown_any {σ : Valuation} (hσ : Coherent σ) {i : ID} {d : Nat} (hd : KicsLean.N.L.decode (σ i) = some d) (n : Nat) :
    KicsLean.Bool.L.sem σ (a.ask (.hole i) n Supply.root) = KicsLean.Bool.L.sem σ (a.ask (num d) 1 Supply.root) ∨
      KicsLean.Bool.L.sem σ (a.ask (.hole i) n Supply.root) = .cut := by
  have h₁ := a.ask_says hσ (x := .hole i) (d := d) (by simp only [KicsLean.N.L.sem, hd]; rfl) n
  have e₂ := (a.ask_says hσ (num_sem σ d) 1).resolve_right fun h => h.1 (by rw [num_need]; exact Nat.le_refl _)
  exact h₁.imp (·.trans e₂.symm) (·.2)

/-- What the text gives for an assignment of the world. -/
def at' (d : Nat) (x : Point (a.world d)) : Option Bool := a.gives d (val (REP51.assign x))

/-- **The counts of the text**, over all assignments, one by one. -/
def ways (d : Nat) (v : Bool) : Nat := (REP41.all (REP51.record (a.world d))).countP fun x => decide (a.at' d x = some v)

theorem meaning_known {d n : Nat} (hn : 1 ≤ n) (x : Point (a.world d)) : meaning (a.known d) n x = .ofOption (a.at' d x) :=
  (a.ask_says (val_coherent _) (num_sem _ d) n).resolve_right fun h => h.1 (by rw [num_need]; exact hn)

/-- **The premises of steps REP96 and REP114**, for every text, number and list of arguments. -/
theorem setting (d : Nat) : Setting (a.world d) bit (a.known d) (a.ways d) where
  typed := a.typed d
  reads n budget := reads_of_settled (REP31.test_settled .true .false n _) budget
  reached n := ⟨n + 1, Nat.le_succ n, fun v => by
    refine congrArg (List.countP · _) (funext fun x => ?_)
    show decide (meaning (a.known d) (n + 1) x = _) = _
    rw [a.meaning_known (Nat.succ_pos n)]
    cases a.at' d x with
    | none => simp [Sem.ofOption]
    | some w => cases v <;> cases w <;> rfl⟩

/-! ## Failures -/

/-- **An assignment never gives a value exactly if the text fails there.** A cut isn't a failure. -/
theorem fails_iff (d : Nat) (x : Point (a.world d)) : Never (a.world d) (a.known d) x ↔ a.at' d x = none := by
  constructor
  · intro hx
    cases e : a.at' d x with
    | none => rfl
    | some v => exact absurd ((a.meaning_known (Nat.le_refl 1) x).trans (by rw [e]; rfl)) (hx 1 v)
  · intro e
    refine never_later 1 fun n hn v hv => ?_
    rw [a.meaning_known hn, e] at hv; cases hv

/-- The failures, found by going through all assignments. -/
def dead (d : Nat) : Dead (a.world d) (a.known d) :=
  ⟨fun x => decide (a.at' d x = none), fun x h => (a.fails_iff d x).mpr (of_decide_eq_true h)⟩

/-! ## The clients -/

/-- What a run has counted. -/
abbrev counted (d n budget : Nat) : Bool → Nat := (REP69.count (a.world d) bit (a.known d).run n budget).low

/-- **The client for one number**, at any fuel and budget, without knowing the failures. -/
def inputInterval (d n budget : Nat) : Interval (a.ways d) :=
  REP114.interval (a.setting d) .none (REP114.lower_count (a.setting d) n budget)

/-- **With the failures of the text.** -/
def failInterval (d n budget : Nat) : Interval (a.ways d) :=
  REP114.interval (a.setting d) (a.dead d) (REP114.lower_count (a.setting d) n budget)

/-- **The counts for a list of numbers.** Each number has its own world, so the assignments are pairs of a number and the bits
that are drawn for it. -/
def total (ds : List Nat) (v : Bool) : Nat := (ds.map (a.ways · v)).sum

/-- **The intervals add up.** -/
theorem total_between (I : ∀ d, Interval (a.ways d)) (v : Bool) : ∀ ds : List Nat,
    (ds.map fun d => (I d).low v).sum ≤ a.total ds v ∧ a.total ds v ≤ (ds.map fun d => (I d).high v).sum
  | [] => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | d :: ds => ⟨Nat.add_le_add ((I d).holds v).1 (total_between I v ds).1,
      Nat.add_le_add ((I d).holds v).2 (total_between I v ds).2⟩

end Ask

/-! ## An unknown number has no world -/

/-- The recursion that only counts down. -/
def down : Rec 0 := ⟨.lit true, .self rfl fun i => i.elim0⟩

/-- A call of it with the number at the caller's label 0. -/
def downAsk : Ask 0 := ⟨down, 1, fun i => i.elim0⟩

/-- The `j`-th predecessor of the unknown at the place `p`. -/
def pred (p : Supply) : Nat → ID
  | 0 => .prog p
  | j + 1 => .arg 0 (pred p j)

/-- The path on which `j` successors were found. -/
def path (p : Supply) : Nat → DecisionMap
  | 0 => []
  | j + 1 => (pred p j, .ctor 1 1) :: path p j

theorem pred_inj {p : Supply} : ∀ {j l : Nat}, pred p j = pred p l → j = l
  | 0, 0, _ => rfl
  | 0, _ + 1, h | _ + 1, 0, h => nomatch h
  | _ + 1, _ + 1, h => congrArg (· + 1) (pred_inj (ID.arg.inj h).2)

theorem path_lookup {p : Supply} : ∀ (j l : Nat), (path p j).lookup (pred p l) = if l < j then some (.ctor 1 1) else none
  | 0, _ => rfl
  | j + 1, l => by
    simp only [path, DecisionMap.lookup, List.lookup]
    split
    · next e => rw [ite_eq_left (by rw [pred_inj (eq_of_beq e)]; exact Nat.lt_succ_self _)]
    · next e =>
      have hne : l ≠ j := fun h => by subst h; exact absurd (beq_self_eq_true _) (by rw [e]; exact nofun)
      refine (path_lookup j l).trans ?_
      by_cases h : l < j
      · rw [ite_eq_left h, ite_eq_left (Nat.lt_succ_of_lt h)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem path_canon (p : Supply) (j : Nat) (i : ID) : (path p j).canon i = i := by
  have : (path p j).hasAlias = false := by
    induction j with
    | zero => rfl
    | succ j ih => exact ih
  unfold DecisionMap.canon; rw [this]; rfl

/-- The search asks for one predecessor after the other, as far as the fuel goes. -/
theorem down_need (p : Supply) (j : Nat) (k : Bit → Bit) : ∀ (r n l : Nat) (s : Supply) (e : Fin 0 → Bit), l + r = j → r ≤ n →
    KicsLean.Bool.L.probe (path p j) (REP31.test.G .true .false k (down.run n (.hole (pred p l)) s e)) =
      .need (pred p j) [0, 1] := by
  intro r
  induction r with
  | zero =>
    intro n l s e hl _
    obtain rfl : l = j := by omega
    have : ∃ alts, down.run n (.hole (pred p l)) s e = .choice (pred p l) [0, 1] alts := by cases n <;> exact ⟨_, rfl⟩
    obtain ⟨alts, h⟩ := this
    rw [h]
    simp only [REP31.test.G, KicsLean.Bool.L.probe, path_canon, path_lookup, Nat.lt_irrefl, ite_false]
  | succ r ih =>
    intro n l s e hl hn
    match n, hn with
    | n + 1, hn =>
      have hr : down.run (n + 1) (.hole (pred p l)) s e = .choice (pred p l) [0, 1] fun
          | 0 => down.run n .zero s e
          | 1 => down.run n (.succ (.hole (pred p (l + 1)))) s e
          | _ + 2 => .fail := rfl
      have hs : ∀ x, down.run n (.succ x) s e = down.run n x (Supply.site 0 s) fun i => i.elim0 := fun x => by
        cases n <;> exact congrArg (down.level _ _ x _) (funext fun i => i.elim0)
      rw [hr]
      simp only [REP31.test.G, KicsLean.Bool.L.probe, path_canon, path_lookup, show l < j by omega, ite_true]
      show KicsLean.Bool.L.probe (path p j) (REP31.test.G .true .false k (down.run n (.succ (.hole (pred p (l + 1)))) s e)) = _
      rw [hs]
      exact ih n (l + 1) _ _ (by omega) (Nat.le_of_succ_le_succ hn)

theorem down_level (n : Nat) : ∀ j, j ≤ n + 1 →
    path [0] j ∈ levels (downAsk.ask (.hole (.prog [0])) n Supply.root) j
  | 0, _ => List.mem_cons_self
  | j + 1, h => by
    refine List.mem_flatMap.mpr ⟨path [0] j, down_level n j (Nat.le_of_succ_le h), ?_⟩
    have : ∃ k, downAsk.ask (.hole (.prog [0])) n Supply.root =
        REP31.test.G .true .false k (down.run n (.hole (pred [0] 0)) (Supply.site 1 Supply.root) (downAsk.arg Supply.root)) := by
      cases n <;> exact ⟨_, rfl⟩
    obtain ⟨k, hk⟩ := this
    rw [hk]
    show _ ∈ children _ (KicsLean.Bool.L.probe _ _)
    rw [down_need [0] j k j n 0 _ _ (Nat.zero_add j) (Nat.le_of_succ_le_succ h)]
    exact List.mem_cons_of_mem _ List.mem_cons_self

/-- How deep a type is. -/
def depth : {k : REP41.Kind} → REP41.Ty k → Nat
  | _, .data cs => depth cs + 1
  | _, .none => 0
  | _, .alt fs cs => max (depth fs) (depth cs)
  | _, .nil => 0
  | _, .field t fs => max (depth t) (depth fs)

theorem alt_depth : ∀ {k : REP41.Kind} (t : REP41.Ty k) {q : Nat} {fs : REP41.Ty .fields}, REP51.altAt t q = some fs →
    depth fs ≤ depth t
  | _, .alt _ _, 0, _, h => by cases h; exact Nat.le_max_left _ _
  | _, .alt _ cs, _ + 1, _, h => Nat.le_trans (alt_depth cs h) (Nat.le_max_right _ _)
  | _, .data _, _, _, h | _, .none, _, _, h | _, .nil, _, _, h | _, .field _ _, _, _, h => nomatch h

theorem field_depth : ∀ {k : REP41.Kind} (t : REP41.Ty k) {q : Nat} {u : REP41.Ty .type}, REP51.fieldAt t q = some u →
    depth u ≤ depth t
  | _, .field _ _, 0, _, h => by cases h; exact Nat.le_max_left _ _
  | _, .field _ fs, _ + 1, _, h => Nat.le_trans (field_depth fs h) (Nat.le_max_right _ _)
  | _, .data _, _, _, h | _, .none, _, _, h | _, .nil, _, _, h | _, .alt _ _, _, _, h => nomatch h

/-- Each predecessor has a type of smaller depth. -/
theorem pred_depth {W : REP51.World} {D : DecisionMap} {p : Supply} : ∀ (j : Nat) {t : REP41.Ty .type},
    REP51.typeAt W D (pred p j) = some t → ∃ t₀, REP51.root W p = some t₀ ∧ depth t + j ≤ depth t₀
  | 0, t, h => ⟨t, h, Nat.le_refl _⟩
  | j + 1, t, h => by
    simp only [pred, REP51.typeAt] at h
    split at h
    · next u k a hu _ =>
      obtain ⟨t₀, h₀, hd⟩ := pred_depth j hu
      obtain ⟨fs, hf, ht⟩ := Option.bind_eq_some_iff.mp h
      have h₁ := field_depth fs ht
      have h₂ := alt_depth _ hf
      cases u with
      | data cs => exact ⟨t₀, h₀, by simp only [depth, REP51.alts] at hd h₂; omega⟩
    · cases h

/-- **An unknown number has no world.** Whatever finite types the unknowns are given, at some fuel the search goes below them. So
the premise that fails is `Setting.typed`, and it fails for a program that draws nothing but the number. -/
theorem no_world (W : REP51.World) : ¬ ∀ n, Typed W (downAsk.ask (.hole (.prog [0])) n Supply.root) := by
  intro h
  let n := match REP51.root W [0] with
    | some t => depth t
    | none => 0
  have hl := (h n).linked (n + 1) _ (down_level n (n + 1) (Nat.le_refl _)) _ List.mem_cons_self
  unfold REP51.fitsB at hl
  split at hl
  · cases hl
  · next t ht =>
    obtain ⟨t₀, h₀, hd⟩ := pred_depth n ht
    have : n = depth t₀ := by show (match REP51.root W [0] with | some t => depth t | none => 0) = _; rw [h₀]
    cases t with
    | data cs => simp only [depth] at hd; omega

end Cleap.REP168
