import Lean.Data.Name

/-!
# Cleap.Bridge.V30Runs: what the old comparison of an arm asks for beyond its text (step V30.3)

doc/TASK-LEAN-AFTER-451.md, V30. `V21Exact.sameRuns` compares an arm of a unit with the right side of a class's
equation. It walks both terms, and where neither mentions something watched (a level, or a function that the arm was
given) it asks Lean whether the two are convertible. It ignores the types of binders in what it walks. It runs in
`MetaM`, so nothing can be proved about it. This module has the same walk as a function on a type of terms, with
Lean's answers as an argument, and proves what it comes to:

* `accepts_iff`: it accepts two terms exactly if `needs` finds a list of pairs, and every pair is convertible. So
  that list is all that it asks of the types.
* `accepts_of_alike`: two terms that differ in the types of binders alone are accepted, given that pairs of
  unwatched terms that differ so are convertible, and within the limit on nesting.
* `Alike.rename`: that relation survives other names for constants. So it holds for the texts of every unit once it
  holds for the texts of one, if they come from the same templates.

These are theorems about the model. `Cleap.Bridge.V30Tests` compares the model with `sameRuns` on the arms of units.
-/

namespace Cleap.Bridge.V30Runs

/-- **An expression as text**, without the names of what it binds, metadata, and the mark of a `have`. Whatever the
walk doesn't look into (a sort, a literal, a projection) is an atom, by its text. -/
inductive Txt where
  | const (n : Lean.Name) (levels : String)
  | var (n : Lean.Name)
  | bvar (i : Nat)
  | app (f x : Txt)
  | lam (t b : Txt)
  | pi (t b : Txt)
  | letE (t v b : Txt)
  | atom (s : String)
  deriving DecidableEq, Repr

/-- What the walk asks of Lean, or of its caller. -/
structure Asks where
  /-- Whether a constant or a variable is watched. -/
  watched : Txt → Bool
  /-- Whether an argument is an instance of a class: the walk wants the same expression there. -/
  isInst : Txt → Bool

variable (A : Asks)

/-- Whether a term mentions something watched. -/
def Txt.mentions : Txt → Bool
  | .app f x => f.mentions || x.mentions
  | .lam t b | .pi t b => t.mentions || b.mentions
  | .letE t v b => t.mentions || v.mentions || b.mentions
  | e => A.watched e

/-- Two terms that the walk leaves to convertibility. -/
def quiet (a b : Txt) : Bool := !a.mentions A && !b.mentions A

/-- Two applications: one head, a constant or a variable, and as many arguments, pair by pair by `r`. -/
def spine (r : Txt → Txt → Bool) : Txt → Txt → Bool
  | .app f x, .app g y => spine r f g && (if A.isInst x then x = y else r x y)
  | .const n u, .const m v => n = m && u = v
  | .var n, .var m => n = m
  | .bvar i, .bvar j => i = j
  | _, _ => false

/-- **The walk of `V21Exact.sameRuns`.** The number is its limit on nesting, and `conv` is Lean's answer on two
terms that mention nothing watched. -/
def accepts (conv : Txt → Txt → Bool) : Nat → Txt → Txt → Bool
  | 0, _, _ => false
  | n + 1, a, b =>
    if a = b then true
    else if quiet A a b then conv a b
    else match a, b with
      | .app f x, .app g y => spine A (accepts conv n) (.app f x) (.app g y)
      | .lam _ c, .lam _ d => accepts conv n c d
      | _, _ => false

/-- The pairs that two applications leave to convertibility; `none` where the walk refuses. -/
def spineNeeds (r : Txt → Txt → Option (List (Txt × Txt))) : Txt → Txt → Option (List (Txt × Txt))
  | .app f x, .app g y =>
    match spineNeeds r f g, (if A.isInst x then (if x = y then some [] else none) else r x y) with
    | some l, some l' => some (l ++ l')
    | _, _ => none
  | .const n u, .const m v => if n = m && u = v then some [] else none
  | .var n, .var m => if n = m then some [] else none
  | .bvar i, .bvar j => if i = j then some [] else none
  | _, _ => none

/-- **What the walk leaves to convertibility**: the pairs that it would ask Lean about, or `none` where it refuses
whatever the answers are. -/
def needs : Nat → Txt → Txt → Option (List (Txt × Txt))
  | 0, _, _ => none
  | n + 1, a, b =>
    if a = b then some []
    else if quiet A a b then some [(a, b)]
    else match a, b with
      | .app f x, .app g y => spineNeeds A (needs n) (.app f x) (.app g y)
      | .lam _ c, .lam _ d => needs n c d
      | _, _ => none

/-- Every pair of the list is convertible, and there is a list. -/
def Holds (conv : Txt → Txt → Bool) (l? : Option (List (Txt × Txt))) : Prop :=
  ∃ l, l? = some l ∧ ∀ p ∈ l, conv p.1 p.2 = true

variable {A}

theorem holds_nil (conv : Txt → Txt → Bool) : Holds conv (some []) := ⟨[], rfl, fun _ h => nomatch h⟩

theorem not_holds_none (conv : Txt → Txt → Bool) : ¬ Holds conv none := fun ⟨_, h, _⟩ => nomatch h

theorem neither (conv : Txt → Txt → Bool) : false = true ↔ Holds conv none :=
  ⟨(nomatch ·), (absurd · (not_holds_none conv))⟩

theorem holds_if (conv : Txt → Txt → Bool) (b : Bool) : Holds conv (if b then some [] else none) ↔ b = true := by
  cases b with
  | false => exact (neither conv).symm
  | true => exact ⟨fun _ => rfl, fun _ => holds_nil conv⟩

theorem spine_iff {conv : Txt → Txt → Bool} {r : Txt → Txt → Bool}
    {r' : Txt → Txt → Option (List (Txt × Txt))} (h : ∀ a b, r a b = true ↔ Holds conv (r' a b)) :
    ∀ a b, spine A r a b = true ↔ Holds conv (spineNeeds A r' a b) := by
  intro a
  induction a with
  | app f x ihf _ =>
    intro b
    cases b with
    | app g y =>
      have hx : (if A.isInst x then decide (x = y) else r x y) = true ↔
          Holds conv (if A.isInst x then (if x = y then some [] else none) else r' x y) := by
        cases A.isInst x with
        | false => exact h x y
        | true =>
          by_cases e : x = y
          · subst e; simpa using holds_nil conv
          · simpa [e] using not_holds_none conv
      simp only [spine, spineNeeds, Bool.and_eq_true]
      rw [ihf g, hx]
      constructor
      · rintro ⟨⟨l, e, hl⟩, l', e', hl'⟩
        rw [e, e']
        exact ⟨l ++ l', rfl, fun p hp => (List.mem_append.mp hp).elim (hl p) (hl' p)⟩
      · rintro ⟨l, e, hl⟩
        split at e
        · next l₁ l₂ e₁ e₂ =>
          cases e
          exact ⟨⟨l₁, e₁, fun p hp => hl p (List.mem_append.mpr (.inl hp))⟩,
            l₂, e₂, fun p hp => hl p (List.mem_append.mpr (.inr hp))⟩
        · cases e
    | _ => exact neither conv
  | const n u =>
    intro b
    cases b with
    | const m v => exact (holds_if conv (n = m && u = v)).symm
    | _ => exact neither conv
  | var n =>
    intro b
    cases b with
    | var m =>
      have := (holds_if conv (decide (n = m))).symm
      simpa only [spine, spineNeeds, decide_eq_true_eq] using this
    | _ => exact neither conv
  | bvar i =>
    intro b
    cases b with
    | bvar j =>
      have := (holds_if conv (decide (i = j))).symm
      simpa only [spine, spineNeeds, decide_eq_true_eq] using this
    | _ => exact neither conv
  | _ => intro b; cases b <;> exact neither conv

/-- **What the walk asks for is `needs`, and nothing else**: it accepts exactly if every pair on that list is
convertible. -/
theorem accepts_iff (conv : Txt → Txt → Bool) :
    ∀ n a b, accepts A conv n a b = true ↔ Holds conv (needs A n a b) := by
  intro n
  induction n with
  | zero => exact fun _ _ => neither conv
  | succ n ih =>
    intro a b
    unfold accepts needs
    by_cases e : a = b
    · rw [ite_eq_left e, ite_eq_left e]; exact ⟨fun _ => holds_nil conv, fun _ => rfl⟩
    rw [ite_eq_right e, ite_eq_right e]
    cases quiet A a b with
    | true =>
      exact ⟨fun h => ⟨_, rfl, fun p hp => by cases List.mem_singleton.mp hp; exact h⟩,
        fun ⟨l, hl, h⟩ => by cases hl; exact h (a, b) (List.mem_singleton.mpr rfl)⟩
    | false =>
      cases a <;> cases b <;>
        first
        | exact spine_iff ih _ _
        | exact ih _ _
        | exact neither conv

/-! ## Terms that differ in the types of binders alone -/

/-- Whether the head of a term is a constant or a variable. The walk refuses another. -/
def Txt.headed : Txt → Bool
  | .app f _ => f.headed
  | .const .. | .var _ | .bvar _ => true
  | _ => false

/-- How deep the walk goes into a term. -/
def Txt.depth : Txt → Nat
  | .app f x => max f.depth (x.depth + 1)
  | .lam _ b => b.depth + 1
  | _ => 1

variable (A) in
/-- **Two terms that are one but for the types of binders**, at places that the walk gets to. -/
inductive Alike : Txt → Txt → Prop
  | same (a : Txt) : Alike a a
  | lam (t t' : Txt) {b c : Txt} : Alike b c → Alike (.lam t b) (.lam t' c)
  | app {f g x y : Txt} : f.headed = true → Alike f g → (A.isInst x = true → x = y) → Alike x y →
      Alike (.app f x) (.app g y)

theorem depth_pos : ∀ a : Txt, 1 ≤ a.depth
  | .app f _ => Nat.le_trans (depth_pos f) (Nat.le_max_left ..)
  | .lam .. => Nat.le_add_left ..
  | .const .. | .var _ | .bvar _ | .pi .. | .letE .. | .atom _ => Nat.le_refl _

variable (A) in
/-- What is left to convertibility: unwatched terms that differ in the types of binders alone. -/
def Mild (l? : Option (List (Txt × Txt))) : Prop :=
  ∃ l, l? = some l ∧ ∀ p ∈ l, Alike A p.1 p.2 ∧ quiet A p.1 p.2 = true

theorem mild_nil : Mild A (some []) := ⟨[], rfl, fun _ h => nomatch h⟩

theorem spineNeeds_app {r : Txt → Txt → Option (List (Txt × Txt))} {f g x y : Txt}
    (h₁ : Mild A (spineNeeds A r f g)) (hi : A.isInst x = true → x = y) (h₂ : Mild A (r x y)) :
    Mild A (spineNeeds A r (.app f x) (.app g y)) := by
  obtain ⟨l₁, e₁, h₁⟩ := h₁
  have h₂ : Mild A (if A.isInst x then (if x = y then some [] else none) else r x y) := by
    cases e : A.isInst x with
    | false => exact h₂
    | true => simpa [hi e] using mild_nil
  obtain ⟨l₂, e₂, h₂⟩ := h₂
  refine ⟨l₁ ++ l₂, ?_, fun p hp => (List.mem_append.mp hp).elim (h₁ p) (h₂ p)⟩
  simp only [spineNeeds, e₁, e₂]

/-- The walk on a term's own application asks for nothing. -/
theorem spineNeeds_same {n : Nat} : ∀ {f : Txt}, f.headed = true → f.depth ≤ n + 1 →
    Mild A (spineNeeds A (needs A n) f f)
  | .app f x, h, hd => by
    have hd := Nat.max_le.mp hd
    refine spineNeeds_app (spineNeeds_same (f := f) h hd.1) (fun _ => rfl) ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (depth_pos x) (Nat.le_of_succ_le_succ hd.2))
    unfold needs
    rw [ite_eq_left rfl]
    exact mild_nil
  | .const .., _, _ => by simpa [spineNeeds] using mild_nil
  | .var _, _, _ => by simpa [spineNeeds] using mild_nil
  | .bvar _, _, _ => by simpa [spineNeeds] using mild_nil

theorem spineNeeds_alike {n : Nat} (ih : ∀ {a b}, Alike A a b → a.depth ≤ n → Mild A (needs A n a b)) {f g : Txt}
    (h : Alike A f g) : f.headed = true → f.depth ≤ n + 1 → Mild A (spineNeeds A (needs A n) f g) := by
  induction h with
  | same a => exact spineNeeds_same
  | lam => intro h; cases h
  | app hf _ hi hx ihf _ =>
    intro _ hd
    have hd := Nat.max_le.mp hd
    exact spineNeeds_app (ihf hf hd.1) hi (ih hx (Nat.le_of_succ_le_succ hd.2))

/-- **For two terms that differ in the types of binders alone, the walk never refuses by itself.** It leaves pairs
of unwatched terms, which differ so too. -/
theorem needs_of_alike : ∀ {n : Nat} {a b : Txt}, Alike A a b → a.depth ≤ n → Mild A (needs A n a b)
  | 0, a, _, _, hd => absurd (Nat.le_trans (depth_pos a) hd) (Nat.not_succ_le_zero 0)
  | n + 1, a, b, h, hd => by
    unfold needs
    by_cases e : a = b
    · rw [ite_eq_left e]; exact mild_nil
    rw [ite_eq_right e]
    cases q : quiet A a b with
    | true => exact ⟨_, rfl, fun p hp => by cases List.mem_singleton.mp hp; exact ⟨h, q⟩⟩
    | false =>
      cases h with
      | same => exact absurd rfl e
      | lam _ _ h => exact needs_of_alike h (Nat.le_of_succ_le_succ hd)
      | app hf hfg hi hx =>
        exact spineNeeds_alike (fun h hd => needs_of_alike h hd) (.app hf hfg hi hx) hf hd

/-- **The old comparison follows from the text and one premise on types** (V30.3): two terms that differ in the
types of binders alone pass it, where unwatched terms that differ so are convertible. -/
theorem accepts_of_alike {conv : Txt → Txt → Bool} {n : Nat} {a b : Txt} (h : Alike A a b) (hd : a.depth ≤ n)
    (types : ∀ x y, Alike A x y → quiet A x y = true → conv x y = true) : accepts A conv n a b = true := by
  obtain ⟨l, e, hl⟩ := needs_of_alike h hd
  exact (accepts_iff conv n a b).mpr ⟨l, e, fun p hp => types _ _ (hl p hp).1 (hl p hp).2⟩

/-! ## Every unit, and not only one -/

/-- A term with other constants. -/
def Txt.rename (f : Lean.Name → Lean.Name) : Txt → Txt
  | .const n u => .const (f n) u
  | .app g x => .app (g.rename f) (x.rename f)
  | .lam t b => .lam (t.rename f) (b.rename f)
  | .pi t b => .pi (t.rename f) (b.rename f)
  | .letE t v b => .letE (t.rename f) (v.rename f) (b.rename f)
  | e => e

theorem headed_rename (f : Lean.Name → Lean.Name) : ∀ a : Txt, (a.rename f).headed = a.headed
  | .app g _ => headed_rename f g
  | .const .. | .var _ | .bvar _ | .lam .. | .pi .. | .letE .. | .atom _ => rfl

theorem depth_rename (f : Lean.Name → Lean.Name) : ∀ a : Txt, (a.rename f).depth = a.depth
  | .app g x => by
    show max (g.rename f).depth ((x.rename f).depth + 1) = _
    rw [depth_rename f g, depth_rename f x]; rfl
  | .lam _ b => congrArg (· + 1) (depth_rename f b)
  | .const .. | .var _ | .bvar _ | .pi .. | .letE .. | .atom _ => rfl

/-- **The relation doesn't depend on the unit's names.** `B` is what the walk is asked for the other unit; an
instance there has to be one here. -/
theorem Alike.rename {B : Asks} (f : Lean.Name → Lean.Name)
    (hi : ∀ x, B.isInst (x.rename f) = true → A.isInst x = true) {a b : Txt} (h : Alike A a b) :
    Alike B (a.rename f) (b.rename f) := by
  induction h with
  | same a => exact .same _
  | lam t t' _ ih => exact .lam _ _ ih
  | app hf _ hx _ ihf ihx =>
    exact .app ((headed_rename f _).trans hf) ihf (fun h => congrArg _ (hx (hi _ h))) ihx

/-- Decides `Alike`. -/
def alike : Txt → Txt → Bool
  | .app f x, .app g y =>
    decide (Txt.app f x = .app g y) || (f.headed && alike f g && (!A.isInst x || x = y) && alike x y)
  | .lam t b, .lam t' c => decide (Txt.lam t b = .lam t' c) || alike b c
  | a, b => a = b

theorem alike_sound : ∀ {a b : Txt}, alike (A := A) a b = true → Alike A a b := by
  intro a
  induction a with
  | app f x ihf ihx =>
    intro b h
    cases b with
    | app g y =>
      simp only [alike, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      rcases h with h | ⟨⟨⟨hf, hg⟩, hi⟩, hx⟩
      · exact h ▸ .same _
      · exact .app hf (ihf hg) (fun e => hi.elim (fun e' => by rw [e] at e'; cases e') id) (ihx hx)
    | _ => cases h
  | lam t b _ ihb =>
    intro c h
    cases c with
    | lam t' c =>
      simp only [alike, Bool.or_eq_true, decide_eq_true_eq] at h
      exact h.elim (fun h => h ▸ .same _) fun h => .lam _ _ (ihb h)
    | _ => cases h
  | _ =>
    intro b h
    simp only [alike, decide_eq_true_eq] at h
    exact h ▸ .same _

/-! ## The premise can't be left out, and is asked only where nothing is watched -/

/-- A watched constant `G`, and no instances. -/
def small : Asks := ⟨(· = .const `G ""), fun _ => false⟩

/-- A function handed to `G` that runs nothing, with its binder of type `t`. -/
def idle (t : String) : Txt := .app (.const `G "") (.lam (.atom t) (.const `cut ""))

/-- A function handed to `G` that calls it, likewise. -/
def busy (t : String) : Txt := .app (.const `G "") (.lam (.atom t) (.app (.const `G "") (.bvar 0)))

/-- **The smallest missing premise**: the two texts are alike, and the walk accepts them only if Lean converts the
two functions, which are one but for the type of what they bind. -/
theorem idle_needs : Alike small (idle "A") (idle "B") ∧ needs small 200 (idle "A") (idle "B") =
    some [(.lam (.atom "A") (.const `cut ""), .lam (.atom "B") (.const `cut ""))] ∧
    accepts small (fun _ _ => false) 200 (idle "A") (idle "B") = false :=
  ⟨.app rfl (.same _) (nomatch ·) (.lam _ _ (.same _)), by decide, by decide⟩

/-- Where the function makes a call, the types are never compared. -/
theorem busy_needs : needs small 200 (busy "A") (busy "B") = some [] := by decide

end Cleap.Bridge.V30Runs
