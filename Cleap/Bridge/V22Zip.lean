import Cleap.Bridge.V21ListCase
import Cleap.Bridge.V21Occ

/-!
# Cleap.Bridge.V22Zip: the obligation of G3 through a nested selection (step V22.2, W2, H1)

doc/TASK-V22.md W2. `List.zipWith` is a recursion on its first list. On `cons h t` it hands its
second list to a matcher, whose `cons` continuation, on `h'` and `t'`, applies the head's function,
which takes two supplies, one at each arrow, and makes the recursive call on both tails. Step V21
gave the obligation of refusal G3 for a recursion that selects on a predicate's result
(`Cleap.Bridge.V21Occ`). This is the same obligation for a selection inside the recursion's own.

* **The data** (`Tm`, `Step`): the step's two arms, `nil` and `cons` of the second list, before
  inlining. A call of the recursion carries one digit. A call of the head's function carries two, one
  for each arrow. Bindings of results and of closures are kept apart, as in `V21Occ.Ctx`.
* **Erasure** (`Erases`): the data's meaning is the unit's `cons` equation, checked by the kernel.
  Results are lists or elements, so a meaning is a pair (`Two`) and a term uses one side of it.
* **One judgement** (`Reached`, `Executed`): `Reached` says that the recursion, on a path, reaches
  its step on `cons h t`, at a supply and with a second list. `Executed` adds the arm the second list
  selects there with its fields, and a call of that arm, with the arrow and the supply. So the
  outer list's arm, the inner list's arm and both of the head's supplies are in one statement about one
  path.
* **H1** (`OnePer`, `onePer_of_linear`): on one path, each supply is given to one occurrence. The two
  arms are never on one path, by the selection's own uniqueness (`SelectsL.unique`); two calls of
  one arm always are.
* **H2** (`Executed.disjoint`): over the whole recursion, two executed calls neither of which is made
  inside the other have disjoint supplies. The two supplies of one head call are two such.
* **Adequacy** (`zip_adequate`): the recursion depends on the head's function only at the calls
  executed.

**What W2 needed beyond `ListCase`.** `ListCase` says which continuation the inner matcher runs, on
which fields. The recursive call takes the *selected* tail `t'` for its second list, so the
recursion's judgement carries that list as well as its own, and each step's path is the outer
list's decisions, then the inner's, then the recursive call's.

A path here is a sequence of alternatives. Where one choice occurs in both lists, some paths take
two different alternatives of it; a search never runs those. The obligation holds on them too.
-/

namespace Cleap.Bridge.V22Zip

open KicsLean (ID Supply NonDet)
open Cleap.Bridge.V20Filter (prefix_comparable)
open Cleap.Bridge.V21ListCase
open Cleap.Bridge.V21Occ (Ops readEnv Cmp Disjoint disjoint_sites)

local notation "LL" => _root_.List.L

/-! ## The data -/

/-- A term of an arm, over the results of its calls, before inlining. -/
inductive Tm where
  /-- The recursive call on both tails, at `site d s`. -/
  | call (d : Nat)
  /-- The head's function on both heads, its first arrow at `site a s` and its second at `site b s`. -/
  | head (a b : Nat)
  /-- A read of the `i`-th enclosing binding: a bound result, or one run of a bound closure. -/
  | ref (i : Nat)
  /-- `let r := v; b`: `v` is computed once, whatever `b` does with `r`. -/
  | letV (v b : Tm)
  /-- `let c := fun _ => v; b`: `v` is computed at each run of `c`. -/
  | letC (v b : Tm)
  /-- A pure operation of no result, by number. -/
  | op0 (f : Nat)
  /-- A pure operation of one result. -/
  | op1 (f : Nat) (x : Tm)
  /-- A pure operation of two results. -/
  | op2 (f : Nat) (x y : Tm)
  deriving DecidableEq, Repr, Inhabited

/-- The step on `cons h t`: the arm for each constructor of the second list. -/
structure Step where
  nil : Tm
  cons : Tm
  deriving DecidableEq, Repr, Inhabited

/-! ## Erasure -/

/-- A result: an element, or a list. A term uses the side of its own type; the other is `fail`. -/
structure Two (γ : Type) where
  elt : γ
  lst : LL γ

/-- A list as a result. -/
def Two.ofL {γ : Type} [NonDet γ] (l : LL γ) : Two γ := ⟨NonDet.fail, l⟩

/-- An element as a result. -/
def Two.ofE {γ : Type} (e : γ) : Two γ := ⟨e, .fail⟩

/-- The meaning of a term, given the recursive call's result by digit and the head's by its two. -/
def Tm.den {γ : Type} [NonDet γ] (o : Ops (Two γ)) (R : Nat → LL γ) (H : Nat → Nat → γ) :
    List (Unit → Two γ) → Tm → Two γ
  | _, .call d => .ofL (R d)
  | _, .head a b => .ofE (H a b)
  | ρ, .ref i => readEnv o ρ i
  | ρ, .letV v b => b.den o R H ((fun _ => v.den o R H ρ) :: ρ)
  | ρ, .letC v b => b.den o R H ((fun _ => v.den o R H ρ) :: ρ)
  | _, .op0 f => o.f0 f
  | ρ, .op1 f x => o.f1 f (x.den o R H ρ)
  | ρ, .op2 f x y => o.f2 f (x.den o R H ρ) (y.den o R H ρ)

/-- The head's function, taking a supply at each arrow. -/
abbrev HeadFn (α β γ : Type) := Supply → α → Supply → β → γ

/-- One level of the recursion: the level below, a fuel, a supply, the head's function, the second
list and the first. -/
abbrev Level (α β γ : Type) :=
  (Supply → HeadFn α β γ → LL β → LL α → LL γ) → Nat → Supply → HeadFn α β γ → LL β → LL α → LL γ

variable {α β γ : Type} [NonDet α] [NonDet β] [NonDet γ]

/-- **The equations of one level**, beside `cons`: a choice and a guard of the first list continue at
the same supply, and a narrowed hole on the level below. -/
structure IsZipG (G : Level α β γ) : Prop where
  nil : ∀ k n s f y, G k n s f y .nil = .nil
  choice : ∀ k n s f y i ars alts,
    G k n s f y (.choice i ars alts) = NonDet.choice i ars fun j => G k n s f y (alts j)
  fail : ∀ k n s f y, G k n s f y .fail = NonDet.fail
  hole : ∀ k n s f y i, G k n s f y (.hole i) = _root_.List.L.narrow i (k s f y)
  guard : ∀ k n s f y g c x, G k n s f y (.guard g c x) = NonDet.guard g c (G k n s f y x)
  cut : ∀ k n s f y, G k n s f y .cut = NonDet.cut

/-- The fuel levels. The unit takes its first list first; its level takes it last. -/
structure IsZipL (L : Nat → Supply → HeadFn α β γ → LL α → LL β → LL γ) (G : Level α β γ) :
    Prop where
  zero : ∀ s f x y, L 0 s f x y = G (fun _ _ _ _ => NonDet.cut) 0 s f y x
  succ : ∀ n s f x y, L (n + 1) s f x y = G (fun s f y x => L n s f x y) (n + 1) s f y x

/-- **Erasing the occurrences gives the unit's equation** on `cons h t`: the matcher `M` on the
second list, with the two arms' meanings. The `nil` arm has no tail and no second head, so a call
there has no meaning; the check refuses one. -/
def Erases (G : Level α β γ) (M : Nat → (Unit → LL γ) → (β → LL β → LL γ) → LL β → LL γ)
    (o₀ : α → Ops (Two γ)) (o₁ : α → β → Ops (Two γ)) (B : Step) : Prop :=
  ∀ k n s f y h t, G k n s f y (.cons h t) =
    M n (fun _ => (B.nil.den (o₀ h) (fun _ => .fail) (fun _ _ => NonDet.fail) []).lst)
      (fun h' t' => (B.cons.den (o₁ h h') (fun d => G k n (Cleap.Supply.site d s) f t' t)
        (fun a b => f (Cleap.Supply.site a s) h (Cleap.Supply.site b s) h') []).lst) y

/-! ## The occurrences a path executes -/

/-- What a supply is given to: the recursion, or an arrow of the head's function, in the call whose
arrows take the supplies at `a` and `b`. -/
inductive Tgt where
  | self
  | arrow (i a b : Nat)
  deriving DecidableEq, Repr

/-- A supply given by an executed call: the address of its occurrence, its digit, and what it is
given to. -/
structure Call where
  addr : List Nat
  digit : Nat
  tgt : Tgt
  deriving DecidableEq, Repr

/-- The call one level further in, below step `i`. -/
def Call.under (i : Nat) (c : Call) : Call := { c with addr := i :: c.addr }

theorem Call.under_digit (i : Nat) (c : Call) : (c.under i).digit = c.digit := rfl

/-- The supplies a term gives, given those of each run of the bindings in scope. -/
def Tm.calls : List (List Call) → Tm → List Call
  | _, .call d => [⟨[], d, .self⟩]
  | _, .head a b => [⟨[0], a, .arrow 0 a b⟩, ⟨[1], b, .arrow 1 a b⟩]
  | ρ, .ref i => (ρ[i]?).getD []
  | ρ, .letV v b => (v.calls ρ).map (·.under 0) ++ (b.calls ([] :: ρ)).map (·.under 1)
  | ρ, .letC v b => b.calls (v.calls ρ :: ρ)
  | _, .op0 _ => []
  | ρ, .op1 _ x => x.calls ρ
  | ρ, .op2 _ x y => (x.calls ρ).map (·.under 0) ++ (y.calls ρ).map (·.under 1)

/-- The arm the second list selects. -/
def Step.arm {F : Type} (B : Step) : Option F → Tm
  | none => B.nil
  | some _ => B.cons

/-- The arm's number: the first step of an address. -/
def armNo {F : Type} : Option F → Nat
  | none => 0
  | some _ => 1

/-- **The supplies a step gives on a path** of its second list `y`: those of the arm `y` selects
there. -/
def Runs (n : Nat) (y : LL β) (B : Step) (π : List Nat) (c : Call) : Prop :=
  ∃ o, SelectsL n y π o ∧ ∃ c₀ ∈ (B.arm o).calls [], c = c₀.under (armNo o)

/-- **The obligation (H1)**: on one path, two supplies given that are one supply are given by one
occurrence. -/
def OnePer (n : Nat) (y : LL β) (B : Step) : Prop :=
  ∀ {π₁ π₂ : List Nat} {c₁ c₂ : Call}, Runs n y B π₁ c₁ → Runs n y B π₂ c₂ → Cmp π₁ π₂ →
    c₁.digit = c₂.digit → c₁.addr = c₂.addr

/-- Every read is in scope. -/
def Tm.scoped : Nat → Tm → Bool
  | _, .call _ | _, .head _ _ | _, .op0 _ => true
  | n, .ref i => decide (i < n)
  | n, .letV v b | n, .letC v b => v.scoped n && b.scoped (n + 1)
  | n, .op1 _ x => x.scoped n
  | n, .op2 _ x y => x.scoped n && y.scoped n

/-- An arm's check: its reads are in scope, its digits are distinct, and so are its addresses. -/
def Tm.once (t : Tm) : Bool :=
  t.scoped 0 && decide ((t.calls []).map (·.digit)).Nodup && decide ((t.calls []).map (·.addr)).Nodup

/-- **The check**: in each arm, each digit is used at most once. The two arms may share one. -/
def Step.linear (B : Step) : Bool := B.nil.once && B.cons.once

/-- Two entries of a list that agree where the list has no repetition are one entry. -/
theorem eq_of_nodup {A B : Type} {f : A → B} {l : List A} (h : (l.map f).Nodup) {a b : A}
    (ha : a ∈ l) (hb : b ∈ l) (e : f a = f b) : a = b := by
  induction l with
  | nil => cases ha
  | cons c l ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with rfl | ma <;> rcases List.mem_cons.mp hb with rfl | mb
    · rfl
    · exact absurd (e ▸ List.mem_map_of_mem mb) h.1
    · exact absurd (e.symm ▸ List.mem_map_of_mem ma) h.1
    · exact ih h.2 ma mb

theorem arm_once {F : Type} {B : Step} (hB : B.linear = true) (o : Option F) :
    (((B.arm o).calls []).map (·.digit)).Nodup ∧ (((B.arm o).calls []).map (·.addr)).Nodup := by
  simp only [Step.linear, Tm.once, Bool.and_eq_true, decide_eq_true_eq] at hB
  cases o with
  | none => exact ⟨hB.1.1.2, hB.1.2⟩
  | some _ => exact ⟨hB.2.1.2, hB.2.2⟩

omit [NonDet α] [NonDet γ] in
/-- Two supplies given on one path are given by one arm, on one path of the second list: two
alternatives of the selection are never on one path. -/
theorem Runs.same {n : Nat} {y : LL β} {B : Step} {π₁ π₂ : List Nat} {c₁ c₂ : Call}
    (r₁ : Runs n y B π₁ c₁) (r₂ : Runs n y B π₂ c₂) (hπ : Cmp π₁ π₂) :
    π₁ = π₂ ∧ ∃ o, SelectsL n y π₁ o ∧ ∃ d₁ ∈ (B.arm o).calls [], ∃ d₂ ∈ (B.arm o).calls [],
      c₁ = d₁.under (armNo o) ∧ c₂ = d₂.under (armNo o) := by
  obtain ⟨o₁, s₁, d₁, m₁, rfl⟩ := r₁
  obtain ⟨o₂, s₂, d₂, m₂, rfl⟩ := r₂
  have : π₁ = π₂ ∧ o₁ = o₂ := by
    rcases hπ with hπ | hπ
    · exact s₁.unique s₂ hπ
    · obtain ⟨e, e'⟩ := s₂.unique s₁ hπ
      exact ⟨e.symm, e'.symm⟩
  obtain ⟨rfl, rfl⟩ := this
  exact ⟨rfl, o₁, s₁, d₁, m₁, d₂, m₂, rfl, rfl⟩

omit [NonDet α] [NonDet γ] in
/-- **The check gives the obligation (H1)**, for every fuel and every second list. -/
theorem onePer_of_linear {B : Step} (hB : B.linear = true) (n : Nat) (y : LL β) : OnePer n y B := by
  intro π₁ π₂ c₁ c₂ r₁ r₂ hπ e
  obtain ⟨-, o, -, d₁, m₁, d₂, m₂, rfl, rfl⟩ := r₁.same r₂ hπ
  rw [eq_of_nodup (arm_once hB o).1 m₁ m₂ e]

omit [NonDet α] [NonDet γ] in
/-- An occurrence executed on one path gives one supply, on one path of the second list. -/
theorem runs_fun {B : Step} (hB : B.linear = true) {n : Nat} {y : LL β} {π₁ π₂ : List Nat}
    {c₁ c₂ : Call} (r₁ : Runs n y B π₁ c₁) (r₂ : Runs n y B π₂ c₂) (hπ : Cmp π₁ π₂)
    (e : c₁.addr = c₂.addr) : π₁ = π₂ ∧ c₁ = c₂ := by
  obtain ⟨eπ, o, -, d₁, m₁, d₂, m₂, rfl, rfl⟩ := r₁.same r₂ hπ
  simp only [Call.under, List.cons.injEq, true_and] at e
  exact ⟨eπ, by rw [eq_of_nodup (arm_once hB o).2 m₁ m₂ e]⟩

/-! ## The whole recursion -/

/-- **The steps the recursion reaches** (`Reached B n s y x π Q m s' y' h t`): at fuel `n` and supply
`s`, on the first list `x` and the second `y`, along the path `π`, its step on `cons h t`, at fuel
`m` and supply `s'`, with the second list `y'`. `Q` names the calls that led there, outermost first.
A recursive call runs in the `cons` arm, on the paths of `y` that select it, and takes the selected
tail for its second list. -/
inductive Reached (B : Step) : Nat → Supply → LL β → LL α → List Nat → List (List Nat) →
    Nat → Supply → LL β → α → LL α → Prop
  | here {n : Nat} {s : Supply} {y : LL β} {h : α} {t : LL α} :
      Reached B n s y (.cons h t) [] [] n s y h t
  | deeper {n : Nat} {s : Supply} {y : LL β} {h : α} {t : LL α} {h' : β} {t' : LL β}
      {πy π : List Nat} {c : Call} {Q : List (List Nat)} {m : Nat} {s' : Supply} {y' : LL β}
      {h₁ : α} {t₁ : LL α} :
      SelectsL n y πy (some (h', t')) → c ∈ B.cons.calls [] → c.tgt = .self →
      Reached B n (Cleap.Supply.site c.digit s) t' t π Q m s' y' h₁ t₁ →
      Reached B n s y (.cons h t) (πy ++ π) ((c.under 1).addr :: Q) m s' y' h₁ t₁
  | alt {n : Nat} {s : Supply} {y : LL β} {i : ID} {ars : List Nat} {alts : Nat → LL α} {j : Nat}
      {π : List Nat} {Q : List (List Nat)} {m : Nat} {s' : Supply} {y' : LL β} {h : α} {t : LL α} :
      Reached B n s y (alts j) π Q m s' y' h t →
      Reached B n s y (.choice i ars alts) (j :: π) Q m s' y' h t
  | guard {n : Nat} {s : Supply} {y : LL β} {g : ID} {c : KicsLean.Constraint} {x : LL α}
      {π : List Nat} {Q : List (List Nat)} {m : Nat} {s' : Supply} {y' : LL β} {h : α} {t : LL α} :
      Reached B n s y x π Q m s' y' h t → Reached B n s y (.guard g c x) π Q m s' y' h t
  | hole {n : Nat} {s : Supply} {y : LL β} {i : ID} {π : List Nat} {Q : List (List Nat)} {m : Nat}
      {s' : Supply} {y' : LL β} {h : α} {t : LL α} :
      Reached B n s y (.cons (NonDet.hole (.child 0 i)) (NonDet.hole (.child 1 i))) π Q m s' y' h t →
      Reached B (n + 1) s y (.hole i) (1 :: π) Q m s' y' h t

/-- **One judgement (W2).** `Executed B n s y x π Q h t o c s'`: along the path `π`, the recursion
reaches its step on `cons h t` (the first list's arm), the second list selects `o` there (its arm,
with its fields), and the arm gives the supply `s'` to `c.tgt` (the recursion, or one arrow of the
head's function). `Q` is the address of the occurrence that gives it. -/
def Executed (B : Step) (n : Nat) (s : Supply) (y : LL β) (x : LL α) (π : List Nat)
    (Q : List (List Nat)) (h : α) (t : LL α) (o : Option (β × LL β)) (c : Call) (s' : Supply) :
    Prop :=
  ∃ π₀ π₁ Q₀ m s₀ y₀, Reached B n s y x π₀ Q₀ m s₀ y₀ h t ∧ SelectsL m y₀ π₁ o ∧
    c ∈ (B.arm o).calls [] ∧ π = π₀ ++ π₁ ∧ Q = Q₀ ++ [(c.under (armNo o)).addr] ∧
    s' = Cleap.Supply.site c.digit s₀

/-- A step's supply lies below the recursion's. -/
theorem Reached.supply {B : Step} {n : Nat} {s : Supply} {y : LL β} {x : LL α} {π : List Nat}
    {Q : List (List Nat)} {m : Nat} {s' : Supply} {y' : LL β} {h : α} {t : LL α}
    (r : Reached B n s y x π Q m s' y' h t) : ∃ w : List Nat, s' = w ++ s := by
  induction r with
  | here => exact ⟨[], rfl⟩
  | @deeper _ _ _ _ _ _ _ _ _ c _ _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨w, rfl⟩ := ih
    exact ⟨w ++ [c.digit], by simp [Cleap.Supply.site]⟩
  | alt _ ih => exact ih
  | guard _ ih => exact ih
  | hole _ ih => exact ih

/-- **H2: independent calls have disjoint supplies.** Two supplies given on one path, neither to a
call made inside the other's (neither address is a prefix of the other), are disjoint. The two
supplies of one call of the head's function are such a pair, at every step. -/
theorem Executed.disjoint {B : Step} (hB : B.linear = true) {n : Nat} {s : Supply} {y : LL β}
    {x : LL α} {π₁ π₂ : List Nat} {Q₁ Q₂ : List (List Nat)} {h₁ h₂ : α} {t₁ t₂ : LL α}
    {o₁ o₂ : Option (β × LL β)} {c₁ c₂ : Call} {s₁ s₂ : Supply}
    (e₁ : Executed B n s y x π₁ Q₁ h₁ t₁ o₁ c₁ s₁) (e₂ : Executed B n s y x π₂ Q₂ h₂ t₂ o₂ c₂ s₂)
    (hπ : Cmp π₁ π₂) (h₁₂ : ¬ Q₁ <+: Q₂) (h₂₁ : ¬ Q₂ <+: Q₁) : Disjoint s₁ s₂ := by
  obtain ⟨π₀, ρ₁, P₁, m₁, u₁, y₁, i₁, l₁, g₁, rfl, rfl, rfl⟩ := e₁
  obtain ⟨π₀', ρ₂, P₂, m₂, u₂, y₂, i₂, l₂, g₂, rfl, rfl, rfl⟩ := e₂
  have run : ∀ {m : Nat} {y : LL β} {ρ : List Nat} {o : Option (β × LL β)} {c : Call},
      SelectsL m y ρ o → c ∈ (B.arm o).calls [] → Runs m y B ρ (c.under (armNo o)) :=
    fun hs hc => ⟨_, hs, _, hc, rfl⟩
  induction i₁ generalizing π₀' P₂ with
  | here =>
    cases i₂ with
    | here =>
      have hq : (c₁.under (armNo o₁)).addr ≠ (c₂.under (armNo o₂)).addr := fun e => h₁₂ (by simp [e])
      exact disjoint_sites (fun e => hq (onePer_of_linear hB _ _ (run l₁ g₁) (run l₂ g₂) hπ e)) [] [] _
    | @deeper _ s _ _ _ _ _ _ _ c _ _ _ _ _ _ hs hc _ i₂ =>
      have r := run (o := some _) hs hc
      have hq : (c₁.under (armNo o₁)).addr ≠ (c.under 1).addr := fun e => h₁₂ (by simp [e])
      obtain ⟨w, rfl⟩ := i₂.supply
      rw [List.append_assoc] at hπ
      exact disjoint_sites (fun e => hq (onePer_of_linear hB _ _ (run l₁ g₁) r hπ.right e)) []
        (c₂.digit :: w) _
  | @deeper n s y h t h' t' πy π c Q m s' y' h₁ t₁ hs hc hself i₁ ih =>
    have r := run (o := some _) hs hc
    cases i₂ with
    | here =>
      have hq : (c.under 1).addr ≠ (c₂.under (armNo o₂)).addr := fun e => h₂₁ (by simp [e])
      obtain ⟨w, rfl⟩ := i₁.supply
      rw [List.append_assoc] at hπ
      exact disjoint_sites (fun e => hq (onePer_of_linear hB _ _ r (run l₂ g₂) hπ.left e))
        (c₁.digit :: w) [] _
    | @deeper _ _ _ _ _ _ _ _ _ c' _ _ _ _ _ _ hs' hc' _ i₂ =>
      have r' := run (o := some _) hs' hc'
      rw [List.append_assoc, List.append_assoc] at hπ
      by_cases hq : (c.under 1).addr = (c'.under 1).addr
      · obtain ⟨rfl, ec⟩ := runs_fun hB r r' hπ.left.right hq
        obtain ⟨-, e⟩ := hs.unique hs' (List.prefix_refl _)
        injection e with e
        injection e with e e'
        subst e e'
        have ed : (c.under 1).digit = (c'.under 1).digit := congrArg Call.digit ec
        simp only [Call.under_digit] at ed
        rw [← ed] at i₂
        refine ih l₁ _ _ i₂ hπ.tail ?_ ?_
        · exact fun h => h₁₂ (by simpa [hq] using h)
        · exact fun h => h₂₁ (by simpa [hq] using h)
      · obtain ⟨w, rfl⟩ := i₁.supply
        obtain ⟨w', rfl⟩ := i₂.supply
        exact disjoint_sites (fun e => hq (onePer_of_linear hB _ _ r r' hπ.left.right e))
          (c₁.digit :: w) (c₂.digit :: w') _
  | alt _ ih => cases i₂ with
    | alt i₂ =>
      obtain ⟨rfl, hπ'⟩ := Cmp.cons hπ
      exact ih l₁ _ _ i₂ hπ' h₁₂ h₂₁
  | guard _ ih => cases i₂ with
    | guard i₂ => exact ih l₁ _ _ i₂ hπ h₁₂ h₂₁
  | hole _ ih => cases i₂ with
    | hole i₂ => exact ih l₁ _ _ i₂ (Cmp.tail (π := [1]) hπ) h₁₂ h₂₁

/-! ## Adequacy -/

omit [NonDet α] [NonDet β] in
/-- A term's meaning depends on the calls' results only at the calls it makes. -/
theorem den_congr {o : Ops (Two γ)} {R R' : Nat → LL γ} {H H' : Nat → Nat → γ} {t : Tm} :
    ∀ {ρ : List (List Call)} {η η' : List (Unit → Two γ)},
      (∀ c ∈ t.calls ρ, (c.tgt = .self → R c.digit = R' c.digit) ∧
        ∀ i a b, c.tgt = .arrow i a b → H a b = H' a b) →
      η.length = ρ.length → η'.length = ρ.length →
      (∀ i, (∀ c ∈ (ρ[i]?).getD [], (c.tgt = .self → R c.digit = R' c.digit) ∧
        ∀ i a b, c.tgt = .arrow i a b → H a b = H' a b) → readEnv o η i = readEnv o η' i) →
      t.den o R H η = t.den o R' H' η' := by
  have left : ∀ {P : Call → Prop} {i j : Nat} {l l' : List Call},
      (∀ {i : Nat} {c : Call}, P (c.under i) → P c) →
      (∀ c ∈ l.map (·.under i) ++ l'.map (·.under j), P c) → (∀ c ∈ l, P c) ∧ ∀ c ∈ l', P c :=
    fun hP h => ⟨fun c hc => hP (h _ (List.mem_append_left _ (List.mem_map_of_mem hc))),
      fun c hc => hP (h _ (List.mem_append_right _ (List.mem_map_of_mem hc)))⟩
  induction t with
  | call d =>
    intro ρ η η' h _ _ _
    exact congrArg Two.ofL ((h _ (List.mem_singleton.mpr rfl)).1 rfl)
  | head a b =>
    intro ρ η η' h _ _ _
    exact congrArg Two.ofE ((h _ List.mem_cons_self).2 0 a b rfl)
  | ref i => intro ρ η η' h _ _ he; exact he i h
  | letV v b ihv ihb =>
    intro ρ η η' h hl hl' he
    obtain ⟨h₁, h₂⟩ := left (fun h => h) h
    refine ihb h₂ (by simp [hl]) (by simp [hl']) fun i hi => ?_
    cases i with
    | zero => exact ihv h₁ hl hl' he
    | succ i => exact he i hi
  | letC v b ihv ihb =>
    intro ρ η η' h hl hl' he
    refine ihb h (by simp [hl]) (by simp [hl']) fun i hi => ?_
    cases i with
    | zero => exact ihv hi hl hl' he
    | succ i => exact he i hi
  | op0 f => intros; rfl
  | op1 f x ih =>
    intro ρ η η' h hl hl' he
    exact congrArg (o.f1 f) (ih h hl hl' he)
  | op2 f x y ihx ihy =>
    intro ρ η η' h hl hl' he
    obtain ⟨h₁, h₂⟩ := left (fun h => h) h
    simp only [Tm.den, ihx h₁ hl hl' he, ihy h₂ hl hl' he]

/-- The head's functions `f` and `f'` agree at a step's call: on its two heads, with its two
supplies. -/
def AgreeAt (f f' : HeadFn α β γ) (s : Supply) (h : α) (h' : β) (a b : Nat) : Prop :=
  f (Cleap.Supply.site a s) h (Cleap.Supply.site b s) h' =
    f' (Cleap.Supply.site a s) h (Cleap.Supply.site b s) h'

/-- `f` and `f'` agree at every call of the head's function that the recursion executes. -/
def Agree (B : Step) (n : Nat) (s : Supply) (y : LL β) (x : LL α) (f f' : HeadFn α β γ) : Prop :=
  ∀ {π Q m s' y' h t πy h' t' c i a b}, Reached B n s y x π Q m s' y' h t →
    SelectsL m y' πy (some (h', t')) → c ∈ B.cons.calls [] → c.tgt = .arrow i a b →
    AgreeAt f f' s' h h' a b

variable {L : Nat → Supply → HeadFn α β γ → LL α → LL β → LL γ} {G : Level α β γ}
  {M : Nat → (Unit → LL γ) → (β → LL β → LL γ) → LL β → LL γ} {o₀ : α → Ops (Two γ)}
  {o₁ : α → β → Ops (Two γ)} {B : Step}

/-- The level fuel `n` hands to a narrowed hole. -/
def lowerZ (L : Nat → Supply → HeadFn α β γ → LL α → LL β → LL γ) :
    Nat → Supply → HeadFn α β γ → LL β → LL α → LL γ
  | 0 => fun _ _ _ _ => NonDet.cut
  | n + 1 => fun s f y x => L n s f x y

omit [NonDet α] [NonDet β] [NonDet γ] in
theorem zipL_eq (hL : IsZipL L G) (n : Nat) (s : Supply) (f : HeadFn α β γ) (x : LL α) (y : LL β) :
    L n s f x y = G (lowerZ L n) n s f y x := by
  cases n
  · exact hL.zero s f x y
  · exact hL.succ _ s f x y

/-- One fuel level of adequacy, given the narrowed hole's case. -/
theorem zip_adequate_level (hL : IsZipL L G) (hG : IsZipG G) (hE : Erases G M o₀ o₁ B)
    (hM : ListCase M) (f f' : HeadFn α β γ) (n : Nat)
    (hhole : ∀ s y i, Agree B n s y (.hole i) f f' → L n s f (.hole i) y = L n s f' (.hole i) y) :
    ∀ (x : LL α) (s : Supply) (y : LL β), Agree B n s y x f f' → L n s f x y = L n s f' x y := by
  intro x
  induction x with
  | nil => intro s y _; rw [zipL_eq hL, hG.nil, zipL_eq hL, hG.nil]
  | cons h t ih =>
    intro s y hyp
    rw [zipL_eq hL, hE, zipL_eq hL n s f', hE]
    apply hM.dependence
    intro πy o sel
    match o with
    | none => rfl
    | some (h', t') =>
      refine congrArg Two.lst (den_congr (ρ := []) (fun c hc => ⟨fun hself => ?_, ?_⟩) rfl rfl
        fun _ _ => rfl)
      · show G _ _ _ _ _ _ = G _ _ _ _ _ _
        rw [← zipL_eq hL, ← zipL_eq hL]
        exact ih _ _ fun r sel' hc' ht => hyp (.deeper sel hc hself r) sel' hc' ht
      · exact fun i a b ht => hyp .here sel hc ht
  | choice i ars alts ih =>
    intro s y hyp
    rw [zipL_eq hL, hG.choice, zipL_eq hL n s f', hG.choice]
    congr 1; funext j
    rw [← zipL_eq hL, ← zipL_eq hL]
    exact ih j s y fun r => hyp (.alt r)
  | fail => intro s y _; rw [zipL_eq hL, hG.fail, zipL_eq hL n s f', hG.fail]
  | hole i => exact fun s y hyp => hhole s y i hyp
  | guard g c x ih =>
    intro s y hyp
    rw [zipL_eq hL, hG.guard, zipL_eq hL n s f', hG.guard, ← zipL_eq hL, ← zipL_eq hL,
      ih s y fun r => hyp (.guard r)]
  | cut => intro s y _; rw [zipL_eq hL, hG.cut, zipL_eq hL n s f', hG.cut]

/-- **Adequacy**: two functions that agree at every call of the head's function that the judgement
lists give the same recursion, at every fuel, supply and pair of lists. -/
theorem zip_adequate (hL : IsZipL L G) (hG : IsZipG G) (hE : Erases G M o₀ o₁ B) (hM : ListCase M)
    (f f' : HeadFn α β γ) : ∀ (n : Nat) (s : Supply) (x : LL α) (y : LL β),
      Agree B n s y x f f' → L n s f x y = L n s f' x y := by
  intro n
  induction n with
  | zero =>
    intro s x y hyp
    refine zip_adequate_level hL hG hE hM f f' 0 (fun s y i _ => ?_) x s y hyp
    rw [zipL_eq hL, hG.hole, zipL_eq hL, hG.hole]; rfl
  | succ n ihn =>
    intro s x y hyp
    refine zip_adequate_level hL hG hE hM f f' (n + 1) (fun s y i hh => ?_) x s y hyp
    rw [zipL_eq hL, hG.hole, zipL_eq hL, hG.hole]
    unfold _root_.List.L.narrow
    congr 1; funext j
    rcases j with _ | _ | j
    · show L n s f .nil y = L n s f' .nil y
      rw [zipL_eq hL, hG.nil, zipL_eq hL, hG.nil]
    · exact ihn s _ y fun r => hh (.hole r)
    · rfl

/-! ## The order of inspection (W3) -/

omit [NonDet β] [NonDet γ] in
/-- **An empty first list gives the empty list, whatever the second is**: the second isn't inspected
there, so one that fails is no failure. -/
theorem zip_nil (hL : IsZipL L G) (hG : IsZipG G) (n : Nat) (s : Supply) (f : HeadFn α β γ)
    (y : LL β) : L n s f .nil y = .nil := by rw [zipL_eq hL, hG.nil]

omit [NonDet α] in
/-- **On `cons`, the second list is inspected first, and decides whether the head's function is
applied.** Where it is empty the result is the `nil` arm's, whatever the function is; where it fails
the result fails. -/
theorem zip_cons (hL : IsZipL L G) (hE : Erases G M o₀ o₁ B) (hM : ListCase M) (n : Nat)
    (s : Supply) (f : HeadFn α β γ) (h : α) (t : LL α) :
    L n s f (.cons h t) .nil =
        (B.nil.den (o₀ h) (fun _ => .fail) (fun _ _ => NonDet.fail) []).lst ∧
      L n s f (.cons h t) .fail = NonDet.fail := by
  obtain ⟨MG, hML, hMG⟩ := hM.equations
  constructor
  · rw [zipL_eq hL, hE, caseListL_nil hML hMG]
  · rw [zipL_eq hL, hE, caseListL_eq hML, hMG.fail]

/-! ## The obligation -/

/-- **What refusal G3 protects**, for a unit of this class with levels `L`, `G` and matcher `M`,
stated on the occurrences `B` of its body before inlining. -/
structure ZipObl (L : Nat → Supply → HeadFn α β γ → LL α → LL β → LL γ) (G : Level α β γ)
    (M : Nat → (Unit → LL γ) → (β → LL β → LL γ) → LL β → LL γ) (o₀ : α → Ops (Two γ))
    (o₁ : α → β → Ops (Two γ)) (B : Step) : Prop where
  /-- The unit's levels are the class's. -/
  levels : IsZipL L G ∧ IsZipG G
  /-- Erasing the occurrences gives the unit's equation. -/
  erases : Erases G M o₀ o₁ B
  /-- The selection the paths are read by is this matcher's. -/
  matcher : ListCase M
  /-- The `nil` arm makes no call. -/
  noCall : B.nil.calls [] = []
  /-- H1: at each step, on each path, each supply is given to one occurrence. -/
  once : ∀ (n : Nat) (y : LL β), OnePer n y B
  /-- H2: independent calls on one path have disjoint supplies. -/
  disjoint : ∀ {n : Nat} {s : Supply} {y : LL β} {x : LL α} {π₁ π₂ : List Nat}
    {Q₁ Q₂ : List (List Nat)} {h₁ h₂ : α} {t₁ t₂ : LL α} {o₁ o₂ : Option (β × LL β)} {c₁ c₂ : Call}
    {s₁ s₂ : Supply}, Executed B n s y x π₁ Q₁ h₁ t₁ o₁ c₁ s₁ →
    Executed B n s y x π₂ Q₂ h₂ t₂ o₂ c₂ s₂ → Cmp π₁ π₂ → ¬ Q₁ <+: Q₂ → ¬ Q₂ <+: Q₁ → Disjoint s₁ s₂
  /-- The recursion depends on the head's function only at the calls executed. -/
  covers : ∀ (f f' : HeadFn α β γ) (n : Nat) (s : Supply) (x : LL α) (y : LL β),
    Agree B n s y x f f' → L n s f x y = L n s f' x y

/-- **The obligation from the data**: the equations, the erasure, the matcher's evidence and the two
checks. -/
theorem zipObl_of (hL : IsZipL L G) (hG : IsZipG G) (hE : Erases G M o₀ o₁ B) (hM : ListCase M)
    (hB : B.linear = true) (hN : B.nil.calls [] = []) : ZipObl L G M o₀ o₁ B :=
  { levels := ⟨hL, hG⟩
    erases := hE
    matcher := hM
    noCall := hN
    once := onePer_of_linear hB
    disjoint := fun e₁ e₂ => e₁.disjoint hB e₂
    covers := fun f f' => zip_adequate hL hG hE hM f f' }

end Cleap.Bridge.V22Zip
