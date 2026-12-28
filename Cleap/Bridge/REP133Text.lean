import Cleap.Bridge.REP115Local
import Cleap.Bridge.REP123Paths

/-!
# Cleap.Bridge.REP133Text: the failing paths of a query, from its text (step REP133, an experiment)

doc/TASK-LEAN-AFTER-1201.md, "REP133"; doc/DESIGN.md D23, D24, Q22; doc/reports/REPORT-REP133.md. Step REP123 counts failures from
a list of paths, and each path needed a proof by hand that nothing comes of it. Here a walk over the text finds the paths, and
one theorem has the proof for all texts.

* **`walk`**: by recursion on the text. A leaf is a path with what the text gives there: nothing, a bit, or an unknown that nobody
  has read. It splits a path only where a bit is read, with step REP123's `meet`, so also a conflict through equalities ends a
  path. There is no fuel and no budget. A `let` hands on the walk of its expression, and nothing is done for one that isn't read.
* `tidy`: if all leaves of a part say the same, the part is one leaf. So a demand that can't hold is one path, whatever it reads.
* **`walk_right`**: each assignment of a path is on exactly one of its leaves, and that leaf says what the text gives.
* **`failures`**, **`failures_iff`**: the leaves with nothing. An assignment is on one of them exactly if the text fails there.
  `failures_apart`: they are disjoint. `failures_fit`: they are paths of the typed world.
* `mass_apart`: the plain sum of step REP59 is the number of assignments of a list of *disjoint* paths.
* **`dead`**, **`dead_mass`**: the failures as a set of step REP107, with its number. **`dead_full`**: no failure is missing.
* **`textDead`**: the same for a generated query with the generator's labels, and `text_books`: counts and failures make up the
  world.

**No command, rule or table reads this module.**
-/

namespace Cleap.REP133

open KicsLean Cleap.REP24 Cleap.REP31 Cleap.REP51 Cleap.REP59 Cleap.REP107 Cleap.REP123
open Cleap.REP37 (val val_coherent widen bitT)
open Cleap.REP115 (worldOf runs draws_nodup)

/-! ## The walk -/

/-- **What a text gives on a path**: nothing, a bit, or the bit of an unknown that nothing has read. -/
inductive Gives
  | none
  | bit (b : Bool)
  | open (k : Nat)
  deriving DecidableEq

abbrev Leaf := DecisionMap × Gives

/-- What happens on a path. -/
abbrev Walk := DecisionMap → List Leaf

/-- The name of a draw, at the root. -/
abbrev name (k : Nat) : ID := .prog [k]

/-- The draw `k` takes the alternative `j`. -/
abbrev takes (k j : Nat) : DecisionMap := [(name k, .ctor j 0)]

/-- Go on with more entries, if they agree with the path. -/
def under (D E : DecisionMap) (f : Walk) : List Leaf := match meet D E with
  | none => []
  | some M => f M

/-- **Read a draw**: one part for each alternative that agrees with the path. -/
def split (k n : Nat) (f : Nat → Walk) : Walk := fun D => (List.range n).flatMap fun j => under D (takes k j) (f j)

/-- Read a result, and go on with its bit. -/
def force (v : Gives) (f : Bool → Walk) : Walk := fun D => match v with
  | .none => [(D, .none)]
  | .bit b => f b D
  | .open k => split k 2 (fun j => f (Nat.beq j 1)) D

/-- **Leaves that all say the same are one leaf.** -/
def tidy (D : DecisionMap) (l : List Leaf) : List Leaf := match l with
  | [] => []
  | (_, v) :: t => if t.all (fun e => e.2 == v) then [(D, v)] else l

/-- What `=:=` gives for two bits. -/
def match2 (x y : Bool) : Gives := if x = y then .bit true else .none

/-- `=:=` on two results. Two unknowns are made equal, and none of them is read on that path. -/
def same (u v : Gives) : Walk := match u, v with
  | .open i, .open j => if i = j then fun D => [(D, .bit true)] else fun D =>
      under D [(name i, .alias (name j))] (fun M => [(M, .bit true)]) ++
        (under D (takes i 0) (fun M => under M (takes j 1) fun N => [(N, .none)]) ++
          under D (takes i 1) (fun M => under M (takes j 0) fun N => [(N, .none)]))
  | _, _ => force u fun x => force v fun y D => [(D, match2 x y)]

/-- **The leaves of a text below a path.** -/
def walk : {Γ : Nat} → Src Γ → (Fin Γ → Walk) → Walk
  | _, .lit b, _ => fun D => [(D, .bit b)]
  | _, .var x, env => env x
  | _, .free k, _ => fun D => [(D, .open k)]
  | _, .pick k b bs, _ => fun D => tidy D (split k (b :: bs).length (fun j M => [(M, match nth (b :: bs) j with
      | some b => .bit b
      | none => .none)]) D)
  | _, .or k a b, env => fun D => tidy D (split k 2 (fun j => if Nat.beq j 0 then walk a env else walk b env) D)
  | _, .bind e body, env => walk body (push (walk e env) env)
  | _, .test e t f, env => fun D => tidy D ((walk e env D).flatMap fun l =>
      force l.2 (fun b => if b then walk t env else walk f env) l.1)
  | _, .eq _ a b, env => fun D => tidy D ((walk a env D).flatMap fun l => match l.2 with
      | .none => [(l.1, .none)]
      | u => (walk b env l.1).flatMap fun l' => same u l'.2 l'.1)
  | _, .post a c, env => fun D => tidy D ((walk a env D).flatMap fun l =>
      force l.2 (fun b => if b then walk c env else fun D => [(D, .none)]) l.1)

/-! ## What the leaves say -/

section Right

variable {W : REP51.World}

/-- A draw of the world, with `n` alternatives. -/
def Drawn (W : REP51.World) (k n : Nat) : Prop := root W [k] = some (choiceTy (List.replicate n 0))

/-- The alternative that an assignment has for a draw. -/
def index (x : Point W) (k : Nat) : Nat := match assign x [k] with
  | .app j _ => j

theorem index_app (x : Point W) {k n : Nat} (h : Drawn W k n) :
    val (assign x) (name k) = .app (index x k) [] ∧ index x k < n := by
  obtain ⟨w, hw⟩ := assign_root x h
  have hm : code w ∈ REP37.vals (List.replicate n 0) := by
    rw [← all_choiceTy]; exact List.mem_map_of_mem (REP41.mem_all w)
  obtain ⟨j, a, l, h₁, h₂, e⟩ := REP37.vals_mem hm
  obtain ⟨hj, rfl⟩ := nth_replicate h₁
  cases List.mem_singleton.mp h₂
  have e : assign x [k] = .app j [] := hw.trans e
  unfold index
  show assign x [k] = _ ∧ _
  rw [e]; exact ⟨rfl, hj⟩

theorem fits_takes {k n j : Nat} (h : Drawn W k n) (hj : j < n) : Fits W (takes k j) := by
  refine ⟨List.pairwise_singleton _ _, fun e he => ?_⟩
  cases List.mem_singleton.mp he
  have : nth (List.replicate n 0) j = some 0 := by
    clear h he
    induction n generalizing j with
    | zero => exact absurd hj (Nat.not_lt_zero _)
    | succ n ih => cases j with
      | zero => rfl
      | succ j => exact ih (Nat.lt_of_succ_lt_succ hj)
  simp only [fitsB, typeAt, show root W [k] = _ from h]
  refine decide_eq_true ?_
  show (altAt (bitAlts _) j).map _ = _
  rw [altAt_bits this]; rfl

theorem fits_same {i j n : Nat} (hi : Drawn W i n) (hj : Drawn W j n) : Fits W [(name i, .alias (name j))] := by
  refine ⟨List.pairwise_singleton _ _, fun e he => ?_⟩
  cases List.mem_singleton.mp he
  simp only [fitsB, typeAt, show root W [i] = _ from hi, show root W [j] = _ from hj, decide_true]

theorem on_takes (x : Point W) {k n j : Nat} (h : Drawn W k n) : on (takes k j) x = decide (index x k = j) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, satB_iff]
  have e := (index_app x h).1
  constructor
  · intro hs
    obtain ⟨as, h', _⟩ := Decision.holds_ctor_iff.mp (hs _ (List.mem_singleton_self _))
    exact (GTerm.app.inj (e.symm.trans h')).1
  · rintro rfl _ he
    cases List.mem_singleton.mp he
    exact Decision.holds_ctor_iff.mpr ⟨[], e, rfl⟩

theorem on_same (x : Point W) {i j n m : Nat} (hi : Drawn W i n) (hj : Drawn W j m) :
    on [(name i, .alias (name j))] x = decide (index x i = index x j) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, satB_iff]
  have ei := (index_app x hi).1
  have ej := (index_app x hj).1
  constructor
  · intro hs
    have h := Decision.holds_alias_iff.mp (hs _ (List.mem_singleton_self _))
    exact (GTerm.app.inj (ei.symm.trans (h.trans ej))).1
  · intro h _ he
    cases List.mem_singleton.mp he
    exact Decision.holds_alias_iff.mpr (ei.trans (h ▸ ej.symm))

/-- What a leaf says under an assignment. -/
def Gives.at (x : Point W) : Gives → Option Bool
  | .none => Option.none
  | .bit b => some b
  | .open k => some (Nat.beq (index x k) 1)

/-- A leaf of the world: its path has the types, and its unknown is a bit. -/
def Fine (W : REP51.World) (e : Leaf) : Prop := Good W e.1 ∧ ∀ k, e.2 = .open k → Drawn W k 2

/-- What the leaves with an assignment say. -/
def seen (x : Point W) (l : List Leaf) : List (Option Bool) := l.filterMap fun e => if on e.1 x then some (e.2.at x) else none

/-- **Of the assignments in `c` each is on exactly one leaf, and it says `m`.** The others are on none. -/
structure Part (l : List Leaf) (c : Point W → Bool) (m : Point W → Option Bool) : Prop where
  fine : ∀ e ∈ l, Fine W e
  seen : ∀ x, seen x l = if c x then [m x] else []

/-- The walk is right about `m`, on every path. -/
def Says (w : Walk) (m : Point W → Option Bool) : Prop := ∀ D, Good W D → Part (w D) (on D) m

theorem seen_append (x : Point W) (l l' : List Leaf) : REP133.seen x (l ++ l') = REP133.seen x l ++ REP133.seen x l' :=
  List.filterMap_append

namespace Part

variable {l l' : List Leaf} {c c' : Point W → Bool} {m m' : Point W → Option Bool}

theorem congr (h : Part l c m) (hc : ∀ x, c x = c' x) (hm : ∀ x, c x = true → m x = m' x) : Part l c' m' :=
  ⟨h.fine, fun x => by
    rw [h.seen x, ← hc x]
    cases hx : c x with
    | false => rfl
    | true => rw [hm x hx]⟩

theorem nil (h : ∀ x, c x = false) : Part [] c m := ⟨fun _ h => (nomatch h), fun x => by rw [h x]; rfl⟩

theorem one {D : DecisionMap} {v : Gives} (h : Fine W (D, v)) : Part [(D, v)] (on D) fun x : Point W => v.at x :=
  ⟨fun _ he => by cases List.mem_singleton.mp he; exact h, fun x => by
    unfold REP133.seen
    rw [List.filterMap_cons]
    cases on D x <;> rfl⟩

theorem append (h : Part l c m) (h' : Part l' c' m) (ha : ∀ x, c x = true → c' x = false) :
    Part (l ++ l') (fun x => c x || c' x) m :=
  ⟨fun e he => (List.mem_append.mp he).elim (h.fine e) (h'.fine e), fun x => by
    rw [seen_append, h.seen, h'.seen]
    cases hx : c x with
    | false => rfl
    | true => rw [ha x hx]; rfl⟩

/-- **Go on from each leaf.** -/
theorem chain (h : Part l c m) {f : Leaf → List Leaf} {F : Option Bool → Point W → Option Bool}
    (hf : ∀ e ∈ l, Part (f e) (on e.1) fun x => F (e.2.at x) x) : Part (l.flatMap f) c fun x => F (m x) x := by
  refine ⟨fun e he => ?_, fun x => ?_⟩
  · obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp he
    exact (hf a ha).fine e he
  · have : REP133.seen x (l.flatMap f) = (REP133.seen x l).map (F · x) := by
      clear h
      induction l with
      | nil => rfl
      | cons e l ih =>
        rw [List.flatMap_cons, seen_append, ih fun a ha => hf a (List.mem_cons_of_mem _ ha), (hf e List.mem_cons_self).seen x]
        unfold REP133.seen
        rw [List.filterMap_cons]
        cases on e.1 x <;> rfl
    rw [this, h.seen x]
    cases c x <;> rfl

theorem tidy {D : DecisionMap} (hD : Good W D) (h : Part l (on D) m) : Part (tidy D l) (on D) m := by
  cases l with
  | nil => exact h
  | cons a t =>
    show Part (if (t.all fun e => e.2 == a.2) = true then [(D, a.2)] else a :: t) (on D) m
    split
    · next ht =>
      have all : ∀ e ∈ a :: t, e.2 = a.2 := fun e he => (List.mem_cons.mp he).elim (· ▸ rfl) fun he =>
        eq_of_beq (List.all_eq_true.mp ht e he)
      refine (one ⟨hD, (h.fine a List.mem_cons_self).2⟩).congr (fun _ => rfl) fun x hx => ?_
      have hs := h.seen x
      rw [hx] at hs
      have : m x ∈ REP133.seen x (a :: t) := by rw [hs]; exact List.mem_cons_self
      obtain ⟨e, he, hm⟩ := List.mem_filterMap.mp this
      split at hm
      · rw [← Option.some.inj hm, all e he]
      · cases hm
    · exact h

/-- More entries on the path. -/
theorem under {D E : DecisionMap} (hD : Good W D) (hE : Fits W E) {f : Walk} (h : Says f m) :
    Part (under D E f) (fun x => on D x && on E x) m := by
  unfold REP133.under
  split
  · next hM => exact nil fun x => meet_none hD hE hM (val_coherent _)
  · next M hM => exact (h M (meet_good hD hE hM)).congr (fun x => meet_sat hD hE hM (val_coherent _)) fun _ _ => rfl

end Part

/-- **Reading a draw is right**: the part of an assignment is that of its alternative. -/
theorem split_says {k n : Nat} (hk : Drawn W k n) {f : Nat → Walk} {m : Nat → Point W → Option Bool}
    (h : ∀ j, j < n → Says (f j) (m j)) : Says (split k n f) fun x => m (index x k) x := fun D hD => by
  have go : ∀ a, a ≤ n → Part ((List.range a).flatMap fun j => under D (takes k j) (f j))
      (fun x => on D x && decide (index x k < a)) fun x => m (index x k) x := by
    intro a
    induction a with
    | zero => exact fun _ => .nil fun x => Bool.and_false _
    | succ a ih =>
      intro ha
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have h' : Part (under D (takes k a) (f a)) (fun x => on D x && decide (index x k = a)) fun x => m (index x k) x :=
        (Part.under hD (fits_takes hk ha) (h a ha)).congr (fun x => by rw [on_takes x hk]) fun x hx => by
          rw [Bool.and_eq_true, on_takes x hk] at hx
          rw [of_decide_eq_true hx.2]
      refine ((ih (Nat.le_of_succ_le ha)).append h' fun x hx => ?_).congr (fun x => ?_) fun _ _ => rfl
      · rw [Bool.and_eq_true] at hx
        rw [decide_eq_false (Nat.ne_of_lt (of_decide_eq_true hx.2)), Bool.and_false]
      · rw [← Bool.and_or_distrib_left, ← Bool.decide_or]
        exact congrArg (on D x && ·) (decide_eq_decide.mpr Nat.lt_succ_iff_lt_or_eq.symm)
  exact (go n (Nat.le_refl n)).congr (fun x => by rw [decide_eq_true (index_app x hk).2, Bool.and_true]) fun _ _ => rfl

theorem none_says : Says (W := W) (fun D => [(D, .none)]) fun _ => none := fun _ hD => .one ⟨hD, fun _ h => nomatch h⟩
theorem bit_says (b : Bool) : Says (W := W) (fun D => [(D, .bit b)]) fun _ => some b :=
  fun _ hD => .one ⟨hD, fun _ h => nomatch h⟩

theorem force_says {v : Gives} (hv : ∀ k, v = .open k → Drawn W k 2) {f : Bool → Walk} {m : Bool → Point W → Option Bool}
    (h : ∀ b, Says (f b) (m b)) : Says (force v f) fun x : Point W => (v.at x).bind (m · x) := by
  cases v with
  | none => exact none_says
  | bit b => exact h b
  | «open» k => exact split_says (hv k rfl) (m := fun j => m (Nat.beq j 1)) fun j _ => h _

theorem match2_says (x y : Bool) : Says (W := W) (fun D => [(D, match2 x y)]) fun _ => if x = y then some true else none := by
  unfold match2
  split
  · exact bit_says _
  · exact none_says

/-- **`=:=` is right**, also where two unknowns are made equal. -/
theorem same_says {u v : Gives} (hu : ∀ k, u = .open k → Drawn W k 2) (hv : ∀ k, v = .open k → Drawn W k 2) :
    Says (same u v) fun x : Point W => (u.at x).bind fun a => (v.at x).bind fun b => if a = b then some true else none := by
  unfold same
  split
  · next i j =>
    have hi := hu i rfl
    have hj := hv j rfl
    split
    · next e => subst e; exact fun D hD => (bit_says true D hD).congr (fun _ => rfl) fun x _ => (ite_eq_left rfl).symm
    · intro D hD
      have two : ∀ {a b : Nat}, a < 2 → b < 2 → Part (under D (takes i a) fun M => under M (takes j b) fun N => [(N, .none)])
          (fun x => on D x && decide (index x i = a ∧ index x j = b)) fun _ => none := fun {a b} ha hb => by
        unfold REP133.under
        split
        · next hM =>
          refine .nil fun x => ?_
          have := meet_none hD (fits_takes hi ha) hM (val_coherent (assign x))
          rw [show satB _ (takes i a) = _ from on_takes x hi] at this
          rw [Bool.decide_and, ← Bool.and_assoc, this]; rfl
        · next M hM =>
          refine (Part.under (meet_good hD (fits_takes hi ha) hM) (fits_takes hj hb) none_says).congr (fun x => ?_)
            fun _ _ => rfl
          rw [on_takes x hj, show on M x = _ from meet_sat hD (fits_takes hi ha) hM (val_coherent (assign x)),
            show satB _ (takes i a) = _ from on_takes x hi, Bool.decide_and, Bool.and_assoc]
      have goal : (fun x : Point W => (Gives.at x (.open i)).bind fun a => (Gives.at x (.open j)).bind fun b =>
          if a = b then some true else none) = fun x => if index x i = index x j then some true else none := funext fun x => by
        have h₁ := (index_app x hi).2
        have h₂ := (index_app x hj).2
        show (if Nat.beq (index x i) 1 = Nat.beq (index x j) 1 then _ else _) = _
        match index x i, index x j, h₁, h₂ with
        | 0, 0, _, _ | 0, 1, _, _ | 1, 0, _, _ | 1, 1, _, _ => rfl
      rw [goal]
      have eq := (Part.under hD (fits_same hi hj) (bit_says true)).congr (m' := fun x =>
        if index x i = index x j then some true else none) (fun x => by rw [on_same x hi hj]) fun x hx => by
          rw [Bool.and_eq_true, on_same x hi hj] at hx
          rw [ite_eq_left (of_decide_eq_true hx.2)]
      have ne : ∀ {a b : Nat}, a ≠ b → ∀ x : Point W, (on D x && decide (index x i = a ∧ index x j = b)) = true →
          none = if index x i = index x j then some true else none := fun hab x hx => by
        rw [Bool.and_eq_true, decide_eq_true_iff] at hx
        rw [ite_eq_right fun e => hab (hx.2.1.symm.trans (e.trans hx.2.2))]
      refine (eq.append (((two (Nat.succ_pos 1) (Nat.lt_succ_self 1)).congr (fun _ => rfl) (ne nofun)).append
        ((two (Nat.lt_succ_self 1) (Nat.succ_pos 1)).congr (fun _ => rfl) (ne nofun)) fun x hx => ?_) fun x hx => ?_).congr
        (fun x => ?_) fun _ _ => rfl
      all_goals
        have h₁ := (index_app x hi).2
        have h₂ := (index_app x hj).2
        revert h₁ h₂
        first | revert hx | skip
        generalize index x i = a
        generalize index x j = b
        cases on D x
        · simp
        · match a, b with
          | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp
          | a + 2, _ | _, b + 2 => intros; omega
  · exact force_says hu (m := fun a (x : Point W) => (v.at x).bind fun b => if a = b then some true else none) fun a =>
      force_says hv (m := fun b _ => if a = b then some true else none) fun b => match2_says a b

/-- **The walk is right about every text** whose draws are in the world. -/
theorem walk_right {Γ : Nat} (p : Src Γ) : (∀ d ∈ p.draws, Drawn W d.1 d.2) → ∀ {env : Fin Γ → Walk}
    {env' : Point W → Fin Γ → Option Bool}, (∀ y, Says (env y) (env' · y)) →
    Says (walk p env) fun x => p.eval (index x) (env' x) := by
  have left : ∀ {l l' : List (Nat × Nat)}, (∀ d ∈ l ++ l', Drawn W d.1 d.2) → ∀ d ∈ l, Drawn W d.1 d.2 :=
    fun h d hd => h d (List.mem_append_left _ hd)
  have right : ∀ {l l' : List (Nat × Nat)}, (∀ d ∈ l ++ l', Drawn W d.1 d.2) → ∀ d ∈ l', Drawn W d.1 d.2 :=
    fun h d hd => h d (List.mem_append_right _ hd)
  induction p with
  | lit b => exact fun _ _ _ _ => bit_says b
  | var y => exact fun _ _ _ h => h y
  | free k => exact fun hp _ _ _ D hD => .one ⟨hD, fun k' e => by cases e; exact hp _ (List.mem_singleton_self _)⟩
  | pick k b bs =>
    intro hp _ _ _ D hD
    refine (split_says (hp _ (List.mem_singleton_self _)) (m := fun j _ => nth (b :: bs) j) (fun j _ => ?_) D hD).tidy hD
    cases nth (b :: bs) j with
    | none => exact none_says
    | some b => exact bit_says b
  | or k a b iha ihb =>
    intro hp env env' h D hD
    refine ((split_says (left hp _ (List.mem_singleton_self _)) (m := fun j x => bif Nat.beq j 0 then a.eval (index x) (env' x)
      else b.eval (index x) (env' x)) (fun j _ => ?_)) D hD).tidy hD
    cases Nat.beq j 0 with
    | true => exact iha (left (right hp)) h
    | false => exact ihb (right (right hp)) h
  | bind e body ihe ihb =>
    intro hp env env' h
    exact ihb (right hp) (env' := fun x => push (e.eval (index x) (env' x)) (env' x)) fun
      | ⟨0, _⟩ => ihe (left hp) h
      | ⟨_ + 1, _⟩ => h _
  | test e t f ihe iht ihf =>
    intro hp env env' h D hD
    have he := ihe (left hp) h D hD
    refine ((he.chain (F := fun v x => v.bind fun b => if b then t.eval (index x) (env' x) else f.eval (index x) (env' x))
      fun l hl => force_says (he.fine l hl).2 (m := fun b x => if b then t.eval (index x) (env' x) else f.eval (index x) (env' x))
        (fun b => ?_) l.1 (he.fine l hl).1).congr (fun _ => rfl) fun x _ => ?_).tidy hD
    · cases b with
      | true => exact iht (left (right hp)) h
      | false => exact ihf (right (right hp)) h
    · simp only [Src.eval]
      cases e.eval (index x) (env' x) with
      | none => rfl
      | some b => cases b <;> rfl
  | eq g a b iha ihb =>
    intro hp env env' h D hD
    have ha := iha (left hp) h D hD
    refine ((ha.chain (F := fun u x => u.bind fun a => (b.eval (index x) (env' x)).bind fun b =>
      if a = b then some true else none)
      fun l hl => ?_).congr (fun _ => rfl) fun x _ => ?_).tidy hD
    · have hl' := ha.fine l hl
      have hb := ihb (right hp) h l.1 hl'.1
      split
      · next e => rw [e]; exact none_says _ hl'.1
      · exact hb.chain (F := fun v x => (l.2.at x).bind fun a => v.bind fun b => if a = b then some true else none)
          fun l' h' => same_says hl'.2 (hb.fine l' h').2 _ (hb.fine l' h').1
    · simp only [Src.eval]
      cases a.eval (index x) (env' x) with
      | none => rfl
      | some u => cases b.eval (index x) (env' x) with
        | none => rfl
        | some v => cases u <;> cases v <;> rfl
  | post a b iha ihb =>
    intro hp env env' h D hD
    have ha := iha (left hp) h D hD
    refine ((ha.chain (F := fun v x => v.bind fun c => if c then b.eval (index x) (env' x) else none)
      fun l hl => force_says (ha.fine l hl).2 (m := fun c x => if c then b.eval (index x) (env' x) else none)
        (fun c => ?_) l.1 (ha.fine l hl).1).congr (fun _ => rfl) fun x _ => ?_).tidy hD
    · cases c with
      | true => exact ihb (right hp) h
      | false => exact none_says
    · simp only [Src.eval]
      cases a.eval (index x) (env' x) with
      | none => rfl
      | some b => cases b <;> rfl

end Right

/-! ## Disjoint paths -/

section Lists

variable {W : REP51.World}

/-- If no assignment is on two paths of a list, they are disjoint. -/
theorem apart_of (hW : (W.map Prod.fst).Nodup) : ∀ {L : List DecisionMap}, (∀ E ∈ L, Fits W E) →
    (∀ x : Point W, L.countP (on · x) ≤ 1) → Apart W L
  | [], _, _ => .nil
  | D :: L, hL, h => by
    refine .cons (fun E hE => ?_) (apart_of hW (fun E h => hL E (List.mem_cons_of_mem _ h)) fun x =>
      Nat.le_trans (List.Sublist.countP_le (List.sublist_cons_self D L)) (h x))
    rw [common_points hW (hL D List.mem_cons_self) (hL E (List.mem_cons_of_mem _ hE))]
    refine points_none fun x => Bool.eq_false_iff.mpr fun hx => ?_
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hx
    have := h x
    rw [List.countP_cons, h₁, ite_eq_left rfl] at this
    have : 0 < L.countP (on · x) := List.countP_pos_iff.mpr ⟨E, hE, h₂⟩
    omega

/-- **The plain sum of a list of disjoint paths** is the number of their assignments. The premise is needed. -/
theorem mass_apart (hW : (W.map Prod.fst).Nodup) {L : List DecisionMap} (hL : ∀ E ∈ L, Good W E) (h : Apart W L) :
    cover W [] L = REP59.mass W L := by
  have := union_two hW (fun E h => (hL E h).fits) (L' := []) (fun _ h => nomatch h) h .nil
  have none : shared W L [] = 0 := by
    unfold shared
    rw [show (L.flatMap fun D => ([] : List DecisionMap).map (D, ·)) = [] from List.flatMap_eq_nil_iff.mpr fun _ _ => rfl]; rfl
  rw [none, List.append_nil] at this
  exact this.trans (congrArg List.sum (List.map_congr_left fun D hD => alone_size hW (hL D hD)))

end Lists

/-! ## The failures of a source -/

/-- The leaves of a whole text. -/
def leaves (p : Src 0) : List Leaf := walk p nobody []

/-- **The paths on which a text gives nothing.** -/
def failures (p : Src 0) : List DecisionMap := (leaves p).filterMap fun e => if e.2 = .none then some e.1 else none

section Source

variable {p : Src 0} (hF : p.Fresh)
include hF

theorem world_keys : ((worldOf p).map Prod.fst).Nodup := by unfold worldOf; rw [nest_keys]; exact draws_nodup hF

theorem drawn : ∀ d ∈ p.draws, Drawn (worldOf p) d.1 d.2 := fun d hd => by
  refine root_of_mem (world_keys hF) ?_
  unfold worldOf nest widen
  exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, List.mem_map_of_mem hd, rfl⟩, rfl⟩

/-- Each assignment is on one leaf of the text, which says what the text gives. -/
theorem leaves_part : Part (W := worldOf p) (leaves p) (fun _ => true) fun x => p.eval (index x) nobody :=
  (walk_right p (drawn hF) (env' := fun _ => nobody) (fun y => y.elim0) [] good_nil).congr (fun _ => rfl) fun _ _ => rfl

theorem failures_good : ∀ D ∈ failures p, Good (worldOf p) D := fun D hD => by
  obtain ⟨e, he, h⟩ := List.mem_filterMap.mp hD
  split at h
  · cases h; exact ((leaves_part hF).fine e he).1
  · cases h

theorem failures_fit : ∀ D ∈ failures p, Fits (worldOf p) D := fun D hD => (failures_good hF D hD).fits

/-- **An assignment is on one path if the text fails there, and on none otherwise.** -/
theorem failures_count (x : Point (worldOf p)) :
    (failures p).countP (on · x) = if p.eval (index x) nobody = none then 1 else 0 := by
  have h := (leaves_part hF).seen x
  rw [ite_eq_left rfl] at h
  have : (failures p).countP (on · x) = (seen x (leaves p)).countP (· == none) := by
    unfold failures seen
    clear h
    induction leaves p with
    | nil => rfl
    | cons e l ih =>
      obtain ⟨D, v⟩ := e
      simp only [List.filterMap_cons]
      cases v <;> cases hx : on D x <;>
        simp only [ite_true, reduceCtorEq, ite_false, Bool.false_eq_true, List.countP_cons, hx, ih, Gives.at] <;> rfl
  rw [this, h]
  cases p.eval (index x) nobody <;> rfl

/-- **The list is exactly the failures of the text.** -/
theorem failures_iff (x : Point (worldOf p)) : (failures p).any (on · x) = true ↔ p.eval (index x) nobody = none := by
  have h := failures_count hF x
  rw [List.any_eq_true, ← List.countP_pos_iff, h]
  split
  · next e => exact ⟨fun _ => e, fun _ => Nat.one_pos⟩
  · next e => exact ⟨fun h => absurd h (Nat.lt_irrefl _), fun h => absurd h e⟩

theorem failures_apart : Apart (worldOf p) (failures p) :=
  apart_of (world_keys hF) (failures_fit hF) fun x => by
    rw [failures_count hF x]; split
    · exact Nat.le_refl _
    · exact Nat.zero_le _

/-! ## What the runtime makes of them -/

omit hF in
/-- **The translation means what the text says** under an assignment of the typed world, with one unit of fuel or more. -/
theorem lift_index (n : Nat) (x : Point (worldOf p)) {Γ : Nat} (q : Src Γ) : (∀ d ∈ q.draws, Drawn (worldOf p) d.1 d.2) →
    ∀ {env : Fin Γ → REP107.Ref} {env' : Fin Γ → Option Bool},
      (∀ y, KicsLean.Bool.L.gsem (val (assign x)) (env y) = REP37.gres (env' y)) →
      KicsLean.Bool.L.gsem (val (assign x)) (q.lift .top (n + 1) env) = REP37.gres (q.eval (index x) env') := by
  have left : ∀ {l l' : List (Nat × Nat)}, (∀ d ∈ l ++ l', Drawn (worldOf p) d.1 d.2) → ∀ d ∈ l, Drawn (worldOf p) d.1 d.2 :=
    fun h d hd => h d (List.mem_append_left _ hd)
  have right : ∀ {l l' : List (Nat × Nat)}, (∀ d ∈ l ++ l', Drawn (worldOf p) d.1 d.2) → ∀ d ∈ l', Drawn (worldOf p) d.1 d.2 :=
    fun h d hd => h d (List.mem_append_right _ hd)
  have lits : ∀ b, KicsLean.Bool.L.gsem (val (assign x)) (.ofBool b) = REP37.gres (some b) := fun b => by cases b <;> rfl
  have draw : ∀ {k m : Nat}, Drawn (worldOf p) k m →
      choose (val (assign x)) (Names.top.id k) (List.replicate m 0) = some (index x k) := fun {k m} hk => by
    obtain ⟨e, hj⟩ := index_app x hk
    have : ∀ {m j : Nat}, j < m → nth (List.replicate m 0) j = some 0 := by
      intro m
      induction m with
      | zero => exact fun h => absurd h (Nat.not_lt_zero _)
      | succ m ih => intro j h; cases j with
        | zero => rfl
        | succ j => exact ih (Nat.lt_of_succ_lt_succ h)
    refine choose_eq_some_iff.mpr ⟨by rw [show val (assign x) (Names.top.id k) = _ from e]; rfl, ?_⟩
    rw [show val (assign x) (Names.top.id k) = _ from e]; exact this hj
  have cond : ∀ (v : Option Bool) (t f : Option Bool), REP37.gcond (REP37.gres v) (REP37.gres t) (REP37.gres f) =
      REP37.gres (match v with
        | some true => t
        | some false => f
        | none => none) := fun v t f => match v with
    | none | some true | some false => rfl
  induction q with
  | lit b => exact fun _ _ _ _ => lits b
  | var y => exact fun _ _ _ h => h y
  | free k =>
    intro hq _ _ _
    have hk : Drawn (worldOf p) k 2 := hq _ (List.mem_singleton_self _)
    obtain ⟨e, hj⟩ := index_app x hk
    show Sem.value (val (assign x) (name k)) = Sem.value (REP37.codeBit (Nat.beq (index x k) 1))
    rw [e]
    match index x k, hj with
    | 0, _ | 1, _ => rfl
  | pick k b bs =>
    intro hq _ _ _
    refine (REP37.gsem_choice _ (draw (hq _ (List.mem_singleton_self _)))).trans ?_
    show _ = REP37.gres (nth (b :: bs) _)
    cases nth (b :: bs) (index x k) with
    | none => rfl
    | some b => exact lits b
  | or k a b iha ihb =>
    intro hq env env' h
    have hk : Drawn (worldOf p) k 2 := left hq _ (List.mem_singleton_self _)
    refine (REP37.gsem_choice _ (draw hk)).trans ?_
    simp only [Src.eval]
    match hj : index x k, (index_app x hk).2 with
    | 0, _ => exact iha (left (right hq)) h
    | 1, _ => exact ihb (right (right hq)) h
  | bind e body ihe ihb =>
    exact fun hq env env' h => ihb (right hq) fun
      | ⟨0, _⟩ => ihe (left hq) h
      | ⟨_ + 1, _⟩ => h _
  | test e t f ihe iht ihf =>
    intro hq env env' h
    refine (REP37.gsem_test _ _ _ n _).trans ?_
    rw [ihe (left hq) h, iht (left (right hq)) h, ihf (right (right hq)) h, cond]; rfl
  | eq g a b iha ihb =>
    intro hq env env' h
    refine (REP37.gsem_unify _ _ (iha (left hq) h) (ihb (right hq) h)).trans ?_
    simp only [Src.eval]
    cases a.eval (index x) env' with
    | none => rfl
    | some u => cases b.eval (index x) env' with
      | none => rfl
      | some v => cases u <;> cases v <;> rfl
  | post a b iha ihb =>
    intro hq env env' h
    show KicsLean.Bool.L.gsem _ (ensure.L _ _ _) = _
    rw [REP31.ensure_eq]
    refine (REP37.gsem_test _ _ _ n _).trans ?_
    rw [iha (left hq) h, ihb (right hq) h]
    refine (cond _ _ none).trans ?_
    simp only [Src.eval]
    cases a.eval (index x) env' with
    | none => rfl
    | some u => cases u <;> rfl

/-- What the program means at a positive fuel. -/
theorem meaning_eval (n : Nat) (x : Point (worldOf p)) :
    meaning (runs p) (n + 1) x = .ofOption (p.eval (index x) nobody) := by
  show KicsLean.Bool.L.sem _ (p.lift .top (n + 1) nobody) = _
  rw [KicsLean.Bool.L.sem_eq_gsem, lift_index n x p (drawn hF) (env' := nobody) fun y => y.elim0]
  cases p.eval (index x) nobody with
  | none => rfl
  | some b => cases b <;> rfl

/-- **An assignment never gives a value exactly if the text fails there.** -/
theorem never_iff (x : Point (worldOf p)) : Never (worldOf p) (runs p) x ↔ p.eval (index x) nobody = none := by
  constructor
  · intro h
    cases e : p.eval (index x) nobody with
    | none => rfl
    | some b => exact absurd (meaning_eval hF 0 x) (by rw [e]; exact h 1 b)
  · intro e
    refine never_later 1 fun m hm v hv => ?_
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [meaning_eval hF, e] at hv
    cases hv

/-- **The failures of the text as a set of step REP107**, with one proof for all texts. -/
def dead : Dead (worldOf p) (runs p) := failing (failures p) fun D hD x hx =>
  (never_iff hF x).mpr ((failures_iff hF x).mp (List.any_eq_true.mpr ⟨D, hD, hx⟩))

/-- **Its number is a sum of products.** -/
theorem dead_mass : (dead hF).mass = REP59.mass (worldOf p) (failures p) :=
  (mass_failing (world_keys hF) (failures_fit hF) _).trans (mass_apart (world_keys hF) (failures_good hF) (failures_apart hF))

/-- **No failure is missing**: every other set of failures is inside it. -/
theorem dead_full (F : Dead (worldOf p) (runs p)) (x : Point (worldOf p)) (h : F.has x = true) : (dead hF).has x = true :=
  (failures_iff hF x).mpr ((never_iff hF x).mp (F.never x h))

/-- **The books are closed**: the counts of the text and the failures make up the world. -/
theorem dead_books (hS : p.settled = true) : p.ways true + p.ways false + (dead hF).mass = REP51.size (worldOf p) [] := by
  rw [Cleap.REP96.size_all (world_keys hF), ← REP115.run_valued hF hS 0 true, ← REP115.run_valued hF hS 0 false]
  unfold REP51.valued Dead.mass
  induction REP41.all (record (worldOf p)) with
  | nil => rfl
  | cons x l ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons, List.length_cons]
    have hm : Semantics.sem (val (assign x)) (p.run (0 + 1) Supply.root) = _ := meaning_eval hF 0 x
    have hd : (dead hF).has x = decide (p.eval (index x) nobody = none) := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact failures_iff hF x
    rw [hm, hd]
    cases p.eval (index x) nobody with
    | none => simp [Sem.ofOption] at ih ⊢; omega
    | some b => cases b <;> simp [Sem.ofOption] at ih ⊢ <;> omega

end Source

/-! ## A generated query -/

section Query

open Cleap.REP35 (Raw)
open Cleap.REP76 (reads ways)
open Cleap.REP101 (LateFollows)
open Cleap.REP115 (lateWorldOf lateRefined late_setting late_run late_ways late_settled)
open Cleap.REP114 (Interval)

/-- **The failing paths of a query**, from its text and the generator's labels. -/
def textFailures (o : Option (Raw 0)) : List DecisionMap := o.elim [] fun r => failures (r.given.late 0).1

variable {q : Program _root_.Bool.L} {o : Option (Raw 0)}

theorem refined_runs {r : Raw 0} (h : LateFollows q (some r)) : lateRefined h = runs (r.given.late 0).1 := by
  obtain ⟨r', e, h'⟩ := h
  cases e
  unfold lateRefined runs; congr 1; exact late_run h'

theorem text_never (h : LateFollows q o) : ∀ D ∈ textFailures o, ∀ x : Point (lateWorldOf o), on D x = true →
    Never (lateWorldOf o) (lateRefined h) x := by
  cases o with
  | none => exact fun _ h => nomatch h
  | some r =>
    rw [refined_runs h]
    exact fun D hD x hx => (dead (REP85.late_fresh r.given)).never x (List.any_eq_true.mpr ⟨D, hD, hx⟩)

/-- **The failures of a generated query**, at every fuel at once. Nothing is searched. -/
def textDead (h : LateFollows q o) : Dead (lateWorldOf o) (lateRefined h) := failing (textFailures o) (text_never h)

theorem text_mass (h : LateFollows q o) : (textDead h).mass = REP59.mass (lateWorldOf o) (textFailures o) := by
  obtain ⟨r, rfl, _⟩ := id h
  exact dead_mass (REP85.late_fresh r.given)

theorem text_apart (o : Option (Raw 0)) : Apart (lateWorldOf o) (textFailures o) := by
  cases o with
  | none => exact .nil
  | some r => exact failures_apart (REP85.late_fresh r.given)

/-- **No set of failures has more.** -/
theorem text_full (h : LateFollows q o) (F : Dead (lateWorldOf o) (lateRefined h)) : F.mass ≤ (textDead h).mass := by
  obtain ⟨r, rfl, _⟩ := id h
  refine List.countP_mono_left fun x _ hx => (failures_iff (REP85.late_fresh r.given) x).mpr ?_
  refine (never_iff (REP85.late_fresh r.given) x).mp ?_
  have := F.never x hx
  rwa [refined_runs h] at this

/-- **The counts of the text and its failures make up the world.** -/
theorem text_books (h : LateFollows q o) (hS : reads o = true) :
    ways o true + ways o false + (textDead h).mass = REP51.size (lateWorldOf o) [] := by
  obtain ⟨r, rfl, _⟩ := id h
  have hw : ∀ v, (r.given.late 0).1.ways v = ways (some r) v := fun v => (late_ways r.given v).trans (r.given_ways v)
  rw [← hw, ← hw]
  exact dead_books (REP85.late_fresh r.given) ((late_settled r.given).trans hS)

/-- **The client**: what a run has counted, with the failures of the text. -/
def textInterval (h : LateFollows q o) (hS : reads o = true) (n budget : Nat) : Interval (ways o) :=
  narrow (late_setting h hS) (textDead h) (REP114.lower_count (late_setting h hS) n budget) _ (text_mass h)

/-- **What is too much is only what the run hasn't counted yet of the other value.** -/
theorem text_high (h : LateFollows q o) (hS : reads o = true) (n budget : Nat) (v : Bool) :
    let low := (REP69.count (lateWorldOf o) bit (lateRefined h).run n budget).low
    (textInterval h hS n budget).high v = ways o v + (ways o (!v) - low (!v)) := by
  intro low
  have hl := REP114.lower_count (late_setting h hS) n budget
  unfold textInterval
  rw [narrow_eq, (REP114.interval_bounds _ _ hl v).2, REP114.high_gap (late_setting h hS) _ hl v]
  have : REP114.missed (textDead h) (ways o) = 0 := by
    have := text_books h hS
    unfold REP114.missed; omega
  rw [this, Nat.zero_add]

end Query

end Cleap.REP133
