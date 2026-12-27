import Cleap.Bridge.REP96Exact

/-!
# Cleap.Bridge.REP107Fail: failures that stay failures (step REP107, an experiment)

doc/TASK-LEAN-AFTER-1017.md, "REP107"; doc/DESIGN.md D12, D23, D24, Q22; doc/reports/REPORT-REP107.md. If the assignments that
were counted with `true`, those with `false` and those that can never give a value make up the world, then the counts are those
of the text, although a match was cut and nobody knows what it gives.

* `Never W P x`: the assignment `x` gives no value at any fuel. `never_later`: it is enough to show it from some fuel on.
  **`fail_stays`**: a failure at one fuel is one at every larger fuel. A cut isn't.
* **`Dead W P`**: a set of assignments with the proof that none of them ever gives a value. `Dead.fails` has those that fail at
  a fuel. **`Dead.search`** has those that a search has closed: they satisfy no answer, no cut path and no waiting path.
  `Dead.path` takes a path and a proof about it. `Dead.or` joins two sets, and counts no assignment twice.
* `Dead.apart`: no assignment of such a set gives a value at any fuel.
* **`upper`**: a source gives `v` at most `size - low (!v) - dead` times. **`certify`**: if the three numbers make up the world,
  the counts are right.
* `search_mass`, **`open_above`**: from a search alone, a source gives `v` at most as often as was counted, with the assignments
  of the cut and the waiting paths added.
* `Dies D t`: the term gives nothing on the path `D`, by its shape. `test_noTrue` and `ensure_barren` show it for a demand whose
  match has no `true`, at every fuel at once. `Dead.dying` makes a set of it.
* `failed_closed`: every path that the search filed under failure is in `Dead.search`, with all of its assignments.

**No command, rule or table reads this module.**
-/

namespace Cleap.REP107

open KicsLean Cleap.REP24 Cleap.REP51 Cleap.REP59 Cleap.REP69 Cleap.REP96
open Cleap.REP37 (val val_coherent)

abbrev Ref := KicsLean.Bool.L

/-! ## A failure stays -/

/-- **A failure survives more fuel**, as a value does. -/
theorem fail_approx (σ : Valuation) {t t' : Ref} (h : KicsLean.Bool.L.Approx t t') :
    KicsLean.Bool.L.sem σ t = .fail → KicsLean.Bool.L.sem σ t' = .fail := by
  induction h with
  | cut _ => exact fun hv => nomatch hv
  | false | true | fail | hole _ => exact id
  | choice _ ih =>
    intro hv
    simp only [KicsLean.Bool.L.sem] at hv ⊢
    split at hv
    · next q _ => exact ih q hv
    · rfl
  | @guard _ c x x' _ ih =>
    intro hv
    simp only [KicsLean.Bool.L.sem] at hv ⊢
    cases c with
    | atom => exact nomatch hv
    | bind bs =>
      rw [Constraint.gate_bind] at hv ⊢
      split
      · next hc => rw [ite_eq_left hc] at hv; exact ih hv
      · rfl

section World

variable (W : REP51.World) (P : Refining Ref)

/-- An assignment of the world. -/
abbrev Point := REP41.Val (record W)

variable {W}

/-- What the program means under an assignment, at the fuel `n`. -/
def meaning (n : Nat) (x : Point W) : Sem Bool := Semantics.sem (val (assign x)) (P.run n Supply.root)

variable (W)

/-- **The assignment gives no value**, at any fuel. -/
def Never (x : Point W) : Prop := ∀ n v, meaning P n x ≠ .value v

variable {W P}

theorem value_stays {n m : Nat} (h : n ≤ m) {x : Point W} {v : Bool} (hx : meaning P n x = .value v) :
    meaning P m x = .value v := KicsLean.Bool.L.sem_approx _ (P.refines Supply.root h) hx

/-- What holds from some fuel on holds at every fuel, since values survive. -/
theorem never_later {x : Point W} (n : Nat) (h : ∀ m, n ≤ m → ∀ v, meaning P m x ≠ .value v) : Never W P x := fun k v hk =>
  h (max n k) (Nat.le_max_left _ _) v (value_stays (Nat.le_max_right _ _) hk)

/-- **A failure at one fuel is enough.** -/
theorem fail_stays {n : Nat} {x : Point W} (h : meaning P n x = .fail) : Never W P x := never_later n fun m hm v hv => by
  have := fail_approx _ (P.refines Supply.root hm) h
  exact nomatch hv.symm.trans this

/-! ## Sets of failing assignments -/

variable (W P)

/-- **Assignments that never give a value**, with the proof. The set is computed. -/
structure Dead where
  has : Point W → Bool
  never : ∀ x, has x = true → Never W P x

variable {W P}

namespace Dead

/-- The number of its assignments. -/
def mass (F : Dead W P) : Nat := (REP41.all (record W)).countP F.has

/-- **None of them gives a value**, whatever the fuel. So they are apart from all assignments that were counted or will be. -/
theorem apart (F : Dead W P) (n : Nat) (v : Bool) : ∀ x, ¬ (F.has x = true ∧ meaning P n x = .value v) :=
  fun x ⟨h, hv⟩ => F.never x h n v hv

def none : Dead W P := ⟨fun _ => false, fun _ h => nomatch h⟩

/-- The assignments that fail at the fuel `n`. -/
def fails (n : Nat) : Dead W P := ⟨fun x => decide (meaning P n x = .fail), fun _ h => fail_stays (of_decide_eq_true h)⟩

/-- All assignments of a path, with a proof about each of them. -/
def path (D : DecisionMap) (h : ∀ x : Point W, satB (val (assign x)) D = true → Never W P x) : Dead W P :=
  ⟨fun x => satB (val (assign x)) D, h⟩

/-- Two sets as one. An assignment that is in both counts once. -/
def or (F G : Dead W P) : Dead W P := ⟨fun x => F.has x || G.has x, fun x h =>
  ((Bool.or_eq_true _ _).mp h).elim (F.never x) (G.never x)⟩

end Dead

/-! ## The books with failures -/

variable {g : Answer Ref → Bool} {text : Bool → Nat} (S : Setting W g P text) (F : Dead W P)
include S

theorem books : text true + text false + F.mass ≤ REP51.size W [] := by
  obtain ⟨m, _, hm⟩ := S.reached 0
  rw [size_all (S.typed 0).nodup, ← hm true, ← hm false]
  unfold REP51.valued Dead.mass
  induction REP41.all (record W) with
  | nil => exact Nat.le_refl 0
  | cons x l ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons, List.length_cons]
    have h := fun v => F.apart m v x
    unfold meaning at h
    cases hf : F.has x with
    | true =>
      have h := fun v (e : Semantics.sem (val (assign x)) (P.run m Supply.root) = .value v) => h v ⟨hf, e⟩
      rw [ite_eq_right (fun e => h true (of_decide_eq_true e)), ite_eq_right (fun e => h false (of_decide_eq_true e))]
      simp; omega
    | false => cases Semantics.sem (val (assign x)) (P.run m Supply.root) with
      | value b => cases b <;> simp <;> omega
      | _ => simp <;> omega

/-- **The upper bound with failures**, for any lower bound of the other value. -/
theorem upper {low : Bool → Nat} {v : Bool} (h : low (!v) ≤ text (!v)) :
    text v ≤ REP51.size W [] - low (!v) - F.mass := by
  have := books S F
  cases v <;> simp only [Bool.not_true, Bool.not_false] at h ⊢ <;> omega

/-- **The certificate**: what was counted and what never gives a value make up the world. Then the counts are those of the text,
whatever was cut. -/
theorem certify {low : Bool → Nat} (h : ∀ v, low v ≤ text v) (hf : low true + low false + F.mass = REP51.size W []) (v : Bool) :
    low v = text v := by
  have := books S F
  have := h true
  have := h false
  cases v <;> omega

/-- The certificate for a run of the client of step REP69, at any fuel and budget. -/
theorem certify_count {n budget : Nat}
    (hf : (count W g P.run n budget).low true + (count W g P.run n budget).low false + F.mass = REP51.size W []) (v : Bool) :
    (count W g P.run n budget).low v = text v :=
  certify S F (fun v => (S.reached n).elim fun _ hm => hm.2 v ▸ low_below (S.typed n) (S.reads n) hm.1 v) hf v

omit S F

/-! ## What a search has closed -/

/-- The paths of a round that aren't closed as failures: answers, cuts, and those that wait. -/
def openPaths (t : Ref) (budget : Nat) : List DecisionMap :=
  (round t budget).1.answers.map Answer.map ++ ((round t budget).1.cut ++ (round t budget).2)

theorem everywhere_perm (t : Ref) (budget : Nat) :
    (everywhere (round t budget)).Perm ((round t budget).1.failed ++ openPaths t budget) := by
  unfold everywhere Account.maps openPaths
  simp only [List.append_assoc]
  exact List.perm_append_comm_assoc _ _ _

theorem open_one (t : Ref) (budget : Nat) (σ : Valuation) :
    (round t budget).1.failed.countP (satB σ) + (openPaths t budget).countP (satB σ) ≤ 1 := by
  rw [← List.countP_append, ← (everywhere_perm t budget).countP_eq]
  exact at_most_one t budget σ

/-- **What a search has closed**: the assignments that satisfy no answer, no cut path and no waiting path. Some satisfy a path
that failed. The others were refused by a guard on the way, and no path has them. -/
def Dead.search (hT : ∀ m, Typed W (P.run m Supply.root)) (n budget : Nat) : Dead W P where
  has x := !(openPaths (P.run n Supply.root) budget).any (satB (val (assign x)))
  never x h := never_later n fun m hm v hv => by
    have h : (openPaths (P.run n Supply.root) budget).any (satB (val (assign x))) = false := by
      rwa [Bool.not_eq_true'] at h
    have no := fun D hD => (List.any_eq_false.mp h) D hD
    rcases REP28.placed_later budget v (fun D => LawfulProbe.probe_approx D (P.refines Supply.root hm)) (hT m).good
      (val_coherent _) hv with ⟨a, ha, hs, _⟩ | ⟨D, hD, hs⟩
    · exact no _ (List.mem_append_left _ (List.mem_map_of_mem ha)) ((satB_iff _ _).mpr hs)
    · exact no D (List.mem_append_right _ hD) ((satB_iff _ _).mpr hs)

/-- **A path that failed is closed with all its assignments.** This is about the whole path that the search filed. -/
theorem failed_closed (hT : ∀ m, Typed W (P.run m Supply.root)) (n budget : Nat) {D : DecisionMap}
    (hD : D ∈ (round (P.run n Supply.root) budget).1.failed) {x : Point W} (hx : satB (val (assign x)) D = true) :
    (Dead.search hT n budget).has x = true := by
  have h := open_one (P.run n Supply.root) budget (val (assign x))
  have : 0 < (round (P.run n Supply.root) budget).1.failed.countP (satB (val (assign x))) := List.countP_pos_iff.mpr ⟨D, hD, hx⟩
  show (!(openPaths _ _).any _) = true
  rw [Bool.not_eq_true', List.any_eq_false]
  intro E hE hs
  have : 0 < (openPaths (P.run n Supply.root) budget).countP (satB (val (assign x))) := List.countP_pos_iff.mpr ⟨E, hE, hs⟩
  omega

/-- **The books of a search**: every assignment is closed, or in an open path. -/
theorem search_mass (hT : ∀ m, Typed W (P.run m Supply.root)) (n budget : Nat) :
    (Dead.search hT n budget).mass + mass W (openPaths (P.run n Supply.root) budget) = REP51.size W [] := by
  have hn : ∀ D ∈ openPaths (P.run n Supply.root) budget, ∃ d, D ∈ levels (P.run n Supply.root) d := fun D hD =>
    round_nodes _ budget D ((everywhere_perm _ _).mem_iff.mpr (List.mem_append_right _ hD))
  rw [mass_swap (hT n) hn, size_all (hT n).nodup]
  unfold Dead.mass
  rw [countP_sum, ← sum_add]
  refine Eq.trans (congrArg List.sum (List.map_congr_left (g := fun _ => 1) fun x _ => ?_)) ?_
  · have h := open_one (P.run n Supply.root) budget (val (assign x))
    show (!(openPaths _ _).any _).toNat + _ = 1
    cases ha : (openPaths (P.run n Supply.root) budget).any (satB (val (assign x))) with
    | true =>
      obtain ⟨D, hD, hs⟩ := List.any_eq_true.mp ha
      have : 0 < (openPaths (P.run n Supply.root) budget).countP (satB (val (assign x))) := List.countP_pos_iff.mpr ⟨D, hD, hs⟩
      show 0 + _ = 1
      omega
    | false =>
      rw [countP_zero fun D hD hs => List.any_eq_false.mp ha D hD hs]; rfl
  · induction REP41.all (record W) with
    | nil => rfl
    | cons x l ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.add_comm]

/-- The answers of the two values are all answers. -/
theorem shares_two (g : Answer Ref → Bool) (l : List (Answer Ref)) :
    REP51.shares W (occurrences g true l) + REP51.shares W (occurrences g false l) = mass W (l.map Answer.map) := by
  rw [← shares_mass]
  unfold REP51.shares occurrences
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases g a <;> simp only [decide_true, reduceCtorEq, decide_false, ite_true, Bool.false_eq_true, ite_false, List.map_cons,
      List.sum_cons] <;> omega

include S in
/-- **An upper bound from the search alone**: what was counted, with the assignments of the cut paths and of those that wait. A
cut path must be in it, and a failed one needn't. -/
theorem open_above (n budget : Nat) (v : Bool) : text v ≤ (between W g (P.run n Supply.root) budget v).low +
    mass W ((round (P.run n Supply.root) budget).1.cut ++ (round (P.run n Supply.root) budget).2) := by
  have h := search_mass S.typed n budget
  have hl : (between W g (P.run n Supply.root) budget (!v)).low ≤ text (!v) := (S.reached n).elim fun m hm =>
    hm.2 (!v) ▸ Nat.le_trans (valued_between (S.typed n) budget (S.reads n budget) (!v)).1
      (valued_mono (P.refines Supply.root hm.1) (!v))
  have hu := upper S (Dead.search S.typed n budget) (low := fun v => (between W g (P.run n Supply.root) budget v).low) hl
  unfold openPaths at h
  rw [mass_append, ← shares_two g] at h
  have e : ∀ w, (between W g (P.run n Supply.root) budget w).low =
      REP51.shares W (occurrences g w (round (P.run n Supply.root) budget).1.answers) := fun _ => rfl
  simp only [e] at hu ⊢
  cases v <;> simp only [Bool.not_true, Bool.not_false] at hu ⊢ <;> omega

end World

/-! ## Failure without a run

A match that was cut may still be known to give nothing: `(match x with | true => false | false => false) &> r` fails, whatever
`x` is. This is a proof about the term with any fuel. Nothing is searched. -/

/-- No leaf is `true`, and none is open. -/
inductive NoTrue : Ref → Prop
  | no : NoTrue .false
  | choice {i : ID} {ars : List Nat} {alts : Nat → Ref} : (∀ k, NoTrue (alts k)) → NoTrue (.choice i ars alts)
  | fail : NoTrue .fail
  | guard {g : ID} {c : Constraint} {x : Ref} : NoTrue x → NoTrue (.guard g c x)
  | cut : NoTrue .cut

/-- No leaf is a value. -/
inductive Barren : Ref → Prop
  | choice {i : ID} {ars : List Nat} {alts : Nat → Ref} : (∀ k, Barren (alts k)) → Barren (.choice i ars alts)
  | fail : Barren .fail
  | guard {g : ID} {c : Constraint} {x : Ref} : Barren x → Barren (.guard g c x)
  | cut : Barren .cut

/-- A match without `true` in its branches never gives `true`, at any fuel and for any bit. -/
theorem test_noTrue {t f : Ref} (ht : NoTrue t) (hf : NoTrue f) : ∀ (n : Nat) (b : Ref), NoTrue (REP31.test t f n b) := by
  have body : ∀ k : Ref → Ref, (∀ b, NoTrue (k b)) → ∀ b, NoTrue (REP31.test.G t f k b) := by
    intro k hk b
    induction b with
    | false => exact hf
    | true => exact ht
    | choice _ _ _ ih => exact .choice ih
    | fail => exact .fail
    | cut => exact .cut
    | guard _ _ _ ih => exact .guard ih
    | hole i => exact .choice fun
      | 0 => hk _
      | 1 => hk _
      | _ + 2 => .fail
  intro n
  induction n with
  | zero => exact body _ fun _ => .cut
  | succ n ih => exact body _ ih

/-- **A demand that is never `true` leaves nothing**, whatever stands behind it. -/
theorem ensure_barren {b : Ref} (hb : NoTrue b) (n : Nat) (x : Ref) : Barren (ensure.L n b x) := by
  have body : ∀ k : Ref → Ref, Barren (ensure.G x k b) := by
    intro k
    induction hb with
    | no | fail => exact .fail
    | choice _ ih => exact .choice ih
    | guard _ ih => exact .guard ih
    | cut => exact .cut
  cases n <;> exact body _

/-- **The term gives nothing on the path**: the choices that the path has decided are followed, and what is there is barren. -/
inductive Dies (D : DecisionMap) : Ref → Prop
  | here {t : Ref} : Barren t → Dies D t
  | step {i : ID} {ars : List Nat} {alts : Nat → Ref} {k a : Nat} : (i, .ctor k a) ∈ D → Dies D (alts k) →
      Dies D (.choice i ars alts)
  | guard {g : ID} {c : Constraint} {x : Ref} : Dies D x → Dies D (.guard g c x)

theorem Barren.sem {t : Ref} (h : Barren t) (σ : Valuation) : ∀ v, KicsLean.Bool.L.sem σ t ≠ .value v := by
  induction h with
  | fail | cut => exact fun _ hv => nomatch hv
  | choice _ ih =>
    intro v hv
    simp only [KicsLean.Bool.L.sem] at hv
    split at hv
    · next k _ => exact ih k v hv
    · cases hv
  | guard _ ih => exact fun v hv => ih v (Constraint.gate_value hv).2

theorem Dies.sem {D : DecisionMap} {t : Ref} (h : Dies D t) {σ : Valuation} (hs : satB σ D = true) :
    ∀ v, KicsLean.Bool.L.sem σ t ≠ .value v := by
  induction h with
  | here h => exact h.sem σ
  | step hi _ ih =>
    intro v hv
    obtain ⟨as, he, _⟩ := Decision.holds_ctor_iff.mp ((satB_iff _ _).mp hs _ hi)
    simp only [KicsLean.Bool.L.sem] at hv
    split at hv
    · next k' hk =>
      have := (choose_eq_some_iff.mp hk).1
      rw [he] at this
      cases this; exact ih v hv
    · cases hv
  | guard _ ih => exact fun v hv => ih v (Constraint.gate_value hv).2

/-- **All assignments of a path on which the program dies at every fuel** from `n` on. -/
def Dead.dying {W : REP51.World} {P : Refining Ref} (D : DecisionMap) (n : Nat) (h : ∀ m, n ≤ m → Dies D (P.run m Supply.root)) :
    Dead W P :=
  .path D fun _ hx => never_later n fun m hm => (h m hm).sem hx

end Cleap.REP107
