import Cleap.Bridge.V20Filter

/-!
# Cleap.Bridge.V21Occ: the obligation of refusal G3, on occurrences before inlining (steps V21.2, V21.3)

doc/TASK-V21.md W3–W7, H1–H3. V20's `G3Inv` is stated on a unit's defining equations, which are
read after inlining. A body that makes two independent recursive calls at one supply and a body that
binds one call and reads its result twice have the same equations, so no theorem whose premises are
those equations tells them apart (`Cleap.Bridge.V21Twin`). Refusal G3 exists to tell them apart.
The obligation is therefore stated on data: the occurrences of the body before inlining.

* **The data** (`Ctx`, `Body`): the `cons` step of a body of V20's class. A recursive call carries
  its supply's digit; a binding of a result (`letV`), a binding of a closure (`letC`) and a read of
  either (`ref`) are kept apart from a copy; pure operations are opaque, by number; a matcher
  (`mtch`) carries the digit of the predicate call it inspects and its two continuations. The data
  is read by a metaprogram (`Cleap.Bridge.V21Read`), which is trusted for the reading.
* **Erasure** (`Body.den`, `Erases`): the data's meaning, given the unit's level, matcher and
  predicate. The kernel checks that it is the unit's `cons` equation.
* **The occurrences a path executes** (`Ctx.calls`, `Runs`): each with an address. The value of a
  result binding is one occurrence, however often the result is read. A closure's calls occur once
  for each run. A continuation runs on the paths on which the scrutinee selects it (`Sel`): that is
  the matcher's equations (H2 of step V20), not a list of trusted consumers (W5).
* **The obligation** (`OnePer`, H1): on one path, two executed calls given one supply are one
  occurrence. `Body.linear` decides a sufficient condition (`onePer_of_linear`).
* **What it gives** (`DCall.disjoint`, H2): over the whole recursion, two executed calls on one
  path, neither made inside the other, have disjoint supplies: no supply lies below both. With
  V20's `G3Inv` the calls listed are all the calls the recursion depends on (`G3Obl`).
-/

namespace Cleap.Bridge.V21Occ

open KicsLean (ID Supply NonDet)
open Cleap.Bridge.V20Filter

local notation "BL" => _root_.Bool.L
local notation "LL" => _root_.List.L

/-! ## The data -/

/-- A term over the results of recursive calls, before inlining. -/
inductive Ctx where
  /-- A recursive call on the tail, at `site d s`. -/
  | call (d : Nat)
  /-- A read of the `i`-th enclosing binding: a bound result, or one run of a bound closure. -/
  | ref (i : Nat)
  /-- `let r := v; b`: `v` is computed once, whatever `b` does with `r`. -/
  | letV (v b : Ctx)
  /-- `let c := fun _ => v; b`: `v` is computed at each run of `c`. -/
  | letC (v b : Ctx)
  /-- A pure operation of no result (a constant), by number. -/
  | op0 (f : Nat)
  /-- A pure operation of one result. -/
  | op1 (f : Nat) (x : Ctx)
  /-- A pure operation of two results. -/
  | op2 (f : Nat) (x y : Ctx)
  deriving DecidableEq, Repr, Inhabited

/-- The `cons` step of a body, before inlining. A matcher occurs in tail position only, so that a
path through its scrutinee's decisions is a path through the step's result. -/
inductive Body where
  | tail (c : Ctx)
  | letV (v : Ctx) (b : Body)
  | letC (v : Ctx) (b : Body)
  /-- The matcher on the predicate's call at `site a s`, with its two continuations. -/
  | mtch (a : Nat) (c c₁ : Body)
  deriving DecidableEq, Repr, Inhabited

/-! ## Erasure -/

/-- The pure operations of a body, by number. -/
structure Ops (β : Type) where
  f0 : Nat → β
  f1 : Nat → β → β
  f2 : Nat → β → β → β

/-- Entry `i` of a list, or `z`. -/
def nth {β : Type} (z : β) : List β → Nat → β
  | [], _ => z
  | x :: _, 0 => x
  | _ :: l, i + 1 => nth z l i

/-- Operations given as lists, by position; `z` where there is none. -/
def Ops.ofLists {β : Type} (z : β) (l0 : List β) (l1 : List (β → β)) (l2 : List (β → β → β)) :
    Ops β := ⟨nth z l0, nth (fun _ => z) l1, nth (fun _ _ => z) l2⟩

/-- Binding `i` of an environment, run. A read outside the scope has no meaning of its own (`linear`
refuses it); it is given operation `0`. -/
def readEnv {β : Type} (o : Ops β) : List (Unit → β) → Nat → β
  | [], _ => o.f0 0
  | c :: _, 0 => c ()
  | _ :: ρ, i + 1 => readEnv o ρ i

/-- The meaning of a term, given the recursive calls' results by digit. A bound result and a bound
closure mean the same: erasing the occurrences is what forgets the difference. -/
def Ctx.den {β : Type} (o : Ops β) (R : Nat → β) : List (Unit → β) → Ctx → β
  | _, .call d => R d
  | ρ, .ref i => readEnv o ρ i
  | ρ, .letV v b => b.den o R ((fun _ => v.den o R ρ) :: ρ)
  | ρ, .letC v b => b.den o R ((fun _ => v.den o R ρ) :: ρ)
  | _, .op0 f => o.f0 f
  | ρ, .op1 f x => o.f1 f (x.den o R ρ)
  | ρ, .op2 f x y => o.f2 f (x.den o R ρ) (y.den o R ρ)

/-- The meaning of a step, given the matcher `M` and the predicate's results by digit. -/
def Body.den {β : Type} (o : Ops β) (R : Nat → β) (M : (Unit → β) → (Unit → β) → BL → β)
    (P : Nat → BL) : List (Unit → β) → Body → β
  | ρ, .tail c => c.den o R ρ
  | ρ, .letV v b => b.den o R M P ((fun _ => v.den o R ρ) :: ρ)
  | ρ, .letC v b => b.den o R M P ((fun _ => v.den o R ρ) :: ρ)
  | ρ, .mtch a c c₁ => M (fun _ => c.den o R M P ρ) (fun _ => c₁.den o R M P ρ) (P a)

/-- **Erasing the occurrences gives the unit's equation** on `cons h t`. -/
def Erases {α : Type} (G : (Supply → Pred α → LL α → LL α) → Nat → Supply → Pred α → LL α → LL α)
    (M : Nat → (Unit → LL α) → (Unit → LL α) → BL → LL α) (o : α → Ops (LL α)) (B : Body) : Prop :=
  ∀ k n s p h t, G k n s p (.cons h t) =
    B.den (o h) (fun d => G k n (Cleap.Supply.site d s) p t) (M n)
      (fun a => p (Cleap.Supply.site a s) h) []

/-! ## The occurrences a path executes -/

/-- An executed call: the address of its occurrence, its supply's digit, and whether it is the
recursion's (else the predicate's). -/
structure Call where
  addr : List Nat
  digit : Nat
  isRec : Bool
  deriving DecidableEq, Repr

/-- The call one level further in, below step `i`. -/
def Call.under (i : Nat) (c : Call) : Call := { c with addr := i :: c.addr }

/-- The calls of a term, given those of each run of the bindings in scope. -/
def Ctx.calls : List (List Call) → Ctx → List Call
  | _, .call d => [⟨[], d, true⟩]
  | ρ, .ref i => (ρ[i]?).getD []
  | ρ, .letV v b => (v.calls ρ).map (·.under 0) ++ (b.calls ([] :: ρ)).map (·.under 1)
  | ρ, .letC v b => b.calls (v.calls ρ :: ρ)
  | _, .op0 _ => []
  | ρ, .op1 _ x => x.calls ρ
  | ρ, .op2 _ x y => (x.calls ρ).map (·.under 0) ++ (y.calls ρ).map (·.under 1)

/-- A selection: for the predicate call at a digit, the continuation its result selects on a
decision path. -/
abbrev Sel := Nat → List Nat → Bool → Prop

/-- **The calls a step executes on a path** (`Runs S ρ B π c`). The matcher first makes the
predicate's call, then runs the continuation the call's result selects on the path. -/
inductive Runs (S : Sel) : List (List Call) → Body → List Nat → Call → Prop
  | tail {ρ : List (List Call)} {t : Ctx} {c : Call} : c ∈ t.calls ρ → Runs S ρ (.tail t) [] c
  | bound {ρ : List (List Call)} {v : Ctx} {b : Body} {c : Call} :
      c ∈ v.calls ρ → Runs S ρ (.letV v b) [] (c.under 0)
  | letV {ρ : List (List Call)} {v : Ctx} {b : Body} {π : List Nat} {c : Call} :
      Runs S ([] :: ρ) b π c → Runs S ρ (.letV v b) π (c.under 1)
  | letC {ρ : List (List Call)} {v : Ctx} {b : Body} {π : List Nat} {c : Call} :
      Runs S (v.calls ρ :: ρ) b π c → Runs S ρ (.letC v b) π c
  | pred {ρ : List (List Call)} {a : Nat} {b b₁ : Body} : Runs S ρ (.mtch a b b₁) [] ⟨[], a, false⟩
  | fst {ρ : List (List Call)} {a : Nat} {b b₁ : Body} {πd π : List Nat} {c : Call} :
      S a πd false → Runs S ρ b π c → Runs S ρ (.mtch a b b₁) (πd ++ π) (c.under 0)
  | snd {ρ : List (List Call)} {a : Nat} {b b₁ : Body} {πd π : List Nat} {c : Call} :
      S a πd true → Runs S ρ b₁ π c → Runs S ρ (.mtch a b b₁) (πd ++ π) (c.under 1)

/-- Two decision paths lie on one path. -/
def Cmp (π₁ π₂ : List Nat) : Prop := π₁ <+: π₂ ∨ π₂ <+: π₁

theorem Cmp.symm {π₁ π₂ : List Nat} (h : Cmp π₁ π₂) : Cmp π₂ π₁ := Or.symm h

theorem Cmp.left {π₁ π₁' π₂ : List Nat} (h : Cmp (π₁ ++ π₁') π₂) : Cmp π₁ π₂ := by
  rcases h with h | h
  · exact .inl ((List.prefix_append _ _).trans h)
  · exact prefix_comparable (List.prefix_append _ _) h

theorem Cmp.right {π₁ π₂ π₂' : List Nat} (h : Cmp π₁ (π₂ ++ π₂')) : Cmp π₁ π₂ := h.symm.left.symm

theorem Cmp.tail {π π₁ π₂ : List Nat} (h : Cmp (π ++ π₁) (π ++ π₂)) : Cmp π₁ π₂ :=
  h.imp (List.prefix_append_right_inj _).mp (List.prefix_append_right_inj _).mp

theorem Cmp.cons {i j : Nat} {π₁ π₂ : List Nat} (h : Cmp (i :: π₁) (j :: π₂)) :
    i = j ∧ Cmp π₁ π₂ := by
  rcases h with h | h <;> obtain ⟨e, h⟩ := List.cons_prefix_cons.mp h
  · exact ⟨e, .inl h⟩
  · exact ⟨e.symm, .inr h⟩

/-- **The obligation (H1)**: on one path, two executed calls given one supply are one occurrence. -/
def OnePer (S : Sel) (B : Body) : Prop :=
  ∀ {π₁ π₂ : List Nat} {c₁ c₂ : Call}, Runs S [] B π₁ c₁ → Runs S [] B π₂ c₂ → Cmp π₁ π₂ →
    c₁.digit = c₂.digit → c₁.addr = c₂.addr

/-- A selection makes at most one decision per path (the matcher's H2). -/
def Sel.Unique (S : Sel) : Prop :=
  ∀ {a : Nat} {π₁ π₂ : List Nat} {b₁ b₂ : Bool}, S a π₁ b₁ → S a π₂ b₂ → Cmp π₁ π₂ →
    π₁ = π₂ ∧ b₁ = b₂

/-! ## The decidable check -/

/-- Every read is in scope. -/
def Ctx.scoped : Nat → Ctx → Bool
  | _, .call _ | _, .op0 _ => true
  | n, .ref i => decide (i < n)
  | n, .letV v b | n, .letC v b => v.scoped n && b.scoped (n + 1)
  | n, .op1 _ x => x.scoped n
  | n, .op2 _ x y => x.scoped n && y.scoped n

/-- The digits of a list of calls. -/
def digits (l : List Call) : List Nat := l.map (·.digit)

/-- The check: along each path, the digits used are distinct. `acc` holds those used so far. -/
def Body.linearAt (acc : List Nat) (ρ : List (List Call)) : Body → Bool
  | .tail c => c.scoped ρ.length && decide (acc ++ digits (c.calls ρ)).Nodup
  | .letV v b => v.scoped ρ.length && b.linearAt (acc ++ digits (v.calls ρ)) ([] :: ρ)
  | .letC v b => v.scoped ρ.length && b.linearAt acc (v.calls ρ :: ρ)
  | .mtch a c c₁ => c.linearAt (acc ++ [a]) ρ && c₁.linearAt (acc ++ [a]) ρ

/-- On each path, each digit is used at most once. -/
def Body.linear (B : Body) : Bool := B.linearAt [] []

/-- Two entries of a list with distinct digits and one digit are one entry. -/
theorem eq_of_digit {l : List Call} (h : (digits l).Nodup) {c₁ c₂ : Call} (h₁ : c₁ ∈ l)
    (h₂ : c₂ ∈ l) (e : c₁.digit = c₂.digit) : c₁ = c₂ := by
  induction l with
  | nil => cases h₁
  | cons c l ih =>
    simp only [digits, List.map_cons, List.nodup_cons] at h
    have mem : ∀ {x : Call}, x ∈ l → x.digit ∈ digits l := fun hx => List.mem_map_of_mem hx
    rcases List.mem_cons.mp h₁ with e₁ | m₁ <;> rcases List.mem_cons.mp h₂ with e₂ | m₂
    · exact e₁.trans e₂.symm
    · exact absurd (show c.digit ∈ digits l from e₁ ▸ e ▸ mem m₂) h.1
    · exact absurd (show c.digit ∈ digits l from e₂ ▸ e ▸ mem m₁) h.1
    · exact ih h.2 m₁ m₂

/-- What the check establishes at a point of the body. -/
theorem linearAt_sound {S : Sel} (hS : S.Unique) {B : Body} :
    ∀ {acc : List Nat} {ρ : List (List Call)}, B.linearAt acc ρ = true →
      acc.Nodup ∧ (∀ {π : List Nat} {c : Call}, Runs S ρ B π c → c.digit ∉ acc) ∧
      ∀ {π₁ π₂ : List Nat} {c₁ c₂ : Call}, Runs S ρ B π₁ c₁ → Runs S ρ B π₂ c₂ → Cmp π₁ π₂ →
        c₁.digit = c₂.digit → c₁ = c₂ := by
  induction B with
  | tail t =>
    intro acc ρ h
    simp only [Body.linearAt, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨-, h⟩ := h
    obtain ⟨ha, hd, hne⟩ := List.nodup_append.mp h
    refine ⟨ha, ?_, ?_⟩
    · intro π c r hc
      cases r with | tail m => exact hne _ hc _ (List.mem_map_of_mem m) rfl
    · intro π₁ π₂ c₁ c₂ r₁ r₂ _ e
      cases r₁ with | tail m₁ => cases r₂ with | tail m₂ => exact eq_of_digit hd m₁ m₂ e
  | letV v b ih =>
    intro acc ρ h
    simp only [Body.linearAt, Bool.and_eq_true] at h
    obtain ⟨hacc, hnew, hone⟩ := ih h.2
    obtain ⟨ha, hd, hne⟩ := List.nodup_append.mp hacc
    refine ⟨ha, ?_, ?_⟩
    · intro π c r hc
      cases r with
      | bound m => exact hne _ hc _ (List.mem_map_of_mem m) rfl
      | letV r => exact hnew r (List.mem_append_left _ hc)
    · intro π₁ π₂ c₁ c₂ r₁ r₂ hπ e
      cases r₁ with
      | bound m₁ => cases r₂ with
        | bound m₂ => rw [eq_of_digit hd m₁ m₂ e]
        | letV r₂ =>
          exact absurd (List.mem_append_right _ (List.mem_map.mpr ⟨_, m₁, e⟩)) (hnew r₂)
      | letV r₁ => cases r₂ with
        | bound m₂ =>
          exact absurd (List.mem_append_right _ (List.mem_map.mpr ⟨_, m₂, e.symm⟩)) (hnew r₁)
        | letV r₂ => rw [hone r₁ r₂ hπ e]
  | letC v b ih =>
    intro acc ρ h
    simp only [Body.linearAt, Bool.and_eq_true] at h
    obtain ⟨hacc, hnew, hone⟩ := ih h.2
    refine ⟨hacc, ?_, ?_⟩
    · intro π c r; cases r with | letC r => exact hnew r
    · intro π₁ π₂ c₁ c₂ r₁ r₂ hπ e
      cases r₁ with | letC r₁ => cases r₂ with | letC r₂ => exact hone r₁ r₂ hπ e
  | mtch a c c₁ ih ih₁ =>
    intro acc ρ h
    simp only [Body.linearAt, Bool.and_eq_true] at h
    obtain ⟨hacc, hnew, hone⟩ := ih h.1
    obtain ⟨-, hnew₁, hone₁⟩ := ih₁ h.2
    obtain ⟨ha, -, hne⟩ := List.nodup_append.mp hacc
    refine ⟨ha, ?_, ?_⟩
    · intro π c r hc
      cases r with
      | pred => exact hne _ hc _ (List.mem_singleton.mpr rfl) rfl
      | fst _ r => exact hnew r (List.mem_append_left _ hc)
      | snd _ r => exact hnew₁ r (List.mem_append_left _ hc)
    · intro π₁ π₂ c₁ c₂ r₁ r₂ hπ e
      have last : a ∈ acc ++ [a] := List.mem_append_right _ (List.mem_singleton.mpr rfl)
      cases r₁ with
      | pred => cases r₂ with
        | pred => rfl
        | fst _ r₂ => exact absurd (show _ ∈ acc ++ [a] from e ▸ last) (hnew r₂)
        | snd _ r₂ => exact absurd (show _ ∈ acc ++ [a] from e ▸ last) (hnew₁ r₂)
      | fst s₁ r₁ => cases r₂ with
        | pred => exact absurd (show _ ∈ acc ++ [a] from e.symm ▸ last) (hnew r₁)
        | fst s₂ r₂ =>
          obtain ⟨rfl, -⟩ := hS s₁ s₂ hπ.left.right
          rw [hone r₁ r₂ hπ.tail e]
        | snd s₂ r₂ => exact absurd (hS s₁ s₂ hπ.left.right).2 (by decide)
      | snd s₁ r₁ => cases r₂ with
        | pred => exact absurd (show _ ∈ acc ++ [a] from e.symm ▸ last) (hnew₁ r₁)
        | fst s₂ r₂ => exact absurd (hS s₁ s₂ hπ.left.right).2 (by decide)
        | snd s₂ r₂ =>
          obtain ⟨rfl, -⟩ := hS s₁ s₂ hπ.left.right
          rw [hone₁ r₁ r₂ hπ.tail e]

/-- **The check gives the obligation**, for every selection that decides once per path. -/
theorem onePer_of_linear {S : Sel} (hS : S.Unique) {B : Body} (h : B.linear = true) :
    OnePer S B := fun r₁ r₂ hπ e => congrArg Call.addr ((linearAt_sound (S := S) hS h).2.2 r₁ r₂ hπ e)

/-! ## An occurrence determines its call and its path -/

/-- An address names at most one call of a term. -/
theorem calls_fun {t : Ctx} : ∀ {ρ : List (List Call)},
    (∀ l ∈ ρ, ∀ c₁ ∈ l, ∀ c₂ ∈ l, c₁.addr = c₂.addr → c₁ = c₂) →
    ∀ c₁ ∈ t.calls ρ, ∀ c₂ ∈ t.calls ρ, c₁.addr = c₂.addr → c₁ = c₂ := by
  -- two parts side by side, below steps `0` and `1`
  have two : ∀ {l l' : List Call}, (∀ c₁ ∈ l, ∀ c₂ ∈ l, c₁.addr = c₂.addr → c₁ = c₂) →
      (∀ c₁ ∈ l', ∀ c₂ ∈ l', c₁.addr = c₂.addr → c₁ = c₂) →
      ∀ c₁ ∈ l.map (·.under 0) ++ l'.map (·.under 1),
        ∀ c₂ ∈ l.map (·.under 0) ++ l'.map (·.under 1), c₁.addr = c₂.addr → c₁ = c₂ := by
    intro l l' hl hl' c₁ h₁ c₂ h₂ e
    rcases List.mem_append.mp h₁ with h₁ | h₁ <;> rcases List.mem_append.mp h₂ with h₂ | h₂ <;>
      obtain ⟨d₁, m₁, rfl⟩ := List.mem_map.mp h₁ <;> obtain ⟨d₂, m₂, rfl⟩ := List.mem_map.mp h₂ <;>
      simp only [Call.under, List.cons.injEq] at e
    · rw [hl _ m₁ _ m₂ e.2]
    · exact absurd e.1 (by decide)
    · exact absurd e.1 (by decide)
    · rw [hl' _ m₁ _ m₂ e.2]
  have nil : ∀ c₁ ∈ ([] : List Call), ∀ c₂ ∈ ([] : List Call), c₁.addr = c₂.addr → c₁ = c₂ :=
    fun _ h => nomatch h
  induction t with
  | call d =>
    intro ρ _ c₁ h₁ c₂ h₂ _
    rw [List.mem_singleton.mp h₁, List.mem_singleton.mp h₂]
  | ref i =>
    intro ρ hρ
    simp only [Ctx.calls]
    cases e : ρ[i]? with
    | none => exact nil
    | some l => exact hρ l (List.mem_of_getElem? e)
  | letV v b ihv ihb =>
    intro ρ hρ
    exact two (ihv hρ) (ihb (ρ := [] :: ρ) fun l hl => by
      rcases List.mem_cons.mp hl with rfl | hl
      · exact nil
      · exact hρ l hl)
  | letC v b ihv ihb =>
    intro ρ hρ
    exact ihb (ρ := v.calls ρ :: ρ) fun l hl => by
      rcases List.mem_cons.mp hl with rfl | hl
      · exact ihv hρ
      · exact hρ l hl
  | op0 f => intro ρ _; exact nil
  | op1 f x ih => intro ρ hρ; exact ih hρ
  | op2 f x y ihx ihy => intro ρ hρ; exact two (ihx hρ) (ihy hρ)

/-- **An occurrence executed on one path is one call, on one decision path.** -/
theorem runs_fun {S : Sel} (hS : S.Unique) {B : Body} : ∀ {ρ : List (List Call)},
    (∀ l ∈ ρ, ∀ c₁ ∈ l, ∀ c₂ ∈ l, c₁.addr = c₂.addr → c₁ = c₂) →
    ∀ {π₁ π₂ : List Nat} {c₁ c₂ : Call}, Runs S ρ B π₁ c₁ → Runs S ρ B π₂ c₂ → Cmp π₁ π₂ →
      c₁.addr = c₂.addr → π₁ = π₂ ∧ c₁ = c₂ := by
  induction B with
  | tail t =>
    intro ρ hρ π₁ π₂ c₁ c₂ r₁ r₂ _ e
    cases r₁ with | tail m₁ => cases r₂ with | tail m₂ => exact ⟨rfl, calls_fun hρ _ m₁ _ m₂ e⟩
  | letV v b ih =>
    intro ρ hρ π₁ π₂ c₁ c₂ r₁ r₂ hπ e
    have hρ' : ∀ l ∈ ([] :: ρ : List (List Call)), ∀ c₁ ∈ l, ∀ c₂ ∈ l, c₁.addr = c₂.addr → c₁ = c₂ := by
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact fun _ h => nomatch h
      · exact hρ l hl
    cases r₁ with
    | bound m₁ => cases r₂ with
      | bound m₂ =>
        simp only [Call.under, List.cons.injEq] at e
        exact ⟨rfl, by rw [calls_fun hρ _ m₁ _ m₂ e.2]⟩
      | letV r₂ => simp [Call.under] at e
    | letV r₁ => cases r₂ with
      | bound m₂ => simp [Call.under] at e
      | letV r₂ =>
        simp only [Call.under, List.cons.injEq] at e
        obtain ⟨eπ, ec⟩ := ih hρ' r₁ r₂ hπ e.2
        exact ⟨eπ, by rw [ec]⟩
  | letC v b ih =>
    intro ρ hρ π₁ π₂ c₁ c₂ r₁ r₂ hπ e
    cases r₁ with | letC r₁ => cases r₂ with | letC r₂ =>
      refine ih (fun l hl => ?_) r₁ r₂ hπ e
      rcases List.mem_cons.mp hl with rfl | hl
      · exact calls_fun hρ
      · exact hρ l hl
  | mtch a c c₁ ih ih₁ =>
    intro ρ hρ π₁ π₂ d₁ d₂ r₁ r₂ hπ e
    cases r₁ with
    | pred => cases r₂ with
      | pred => exact ⟨rfl, rfl⟩
      | fst _ r₂ => simp [Call.under] at e
      | snd _ r₂ => simp [Call.under] at e
    | fst s₁ r₁ => cases r₂ with
      | pred => simp [Call.under] at e
      | fst s₂ r₂ =>
        obtain ⟨rfl, -⟩ := hS s₁ s₂ hπ.left.right
        simp only [Call.under, List.cons.injEq] at e
        obtain ⟨eπ, ec⟩ := ih hρ r₁ r₂ hπ.tail e.2
        exact ⟨by rw [eπ], by rw [ec]⟩
      | snd s₂ r₂ => simp [Call.under] at e
    | snd s₁ r₁ => cases r₂ with
      | pred => simp [Call.under] at e
      | fst s₂ r₂ => simp [Call.under] at e
      | snd s₂ r₂ =>
        obtain ⟨rfl, -⟩ := hS s₁ s₂ hπ.left.right
        simp only [Call.under, List.cons.injEq] at e
        obtain ⟨eπ, ec⟩ := ih₁ hρ r₁ r₂ hπ.tail e.2
        exact ⟨by rw [eπ], by rw [ec]⟩

/-! ## The whole recursion -/

section Rec

variable {α : Type} [NonDet α]

/-- The selection of the class's matcher at fuel `n`, supply `s`, on the element `h`: from the
predicate's result alone. -/
def selF (p : Pred α) (n : Nat) (s : Supply) (h : α) : Sel :=
  fun a π b => SelectsB n (p (Cleap.Supply.site a s) h) π b

omit [NonDet α] in
/-- The matcher's equations give one selection per path (H2 of step V20). -/
theorem selF_unique (p : Pred α) (n : Nat) (s : Supply) (h : α) : (selF p n s h).Unique := by
  intro a π₁ π₂ b₁ b₂ h₁ h₂ hπ
  rcases hπ with hπ | hπ
  · exact SelectsB.unique h₁ h₂ hπ
  · obtain ⟨e, e'⟩ := SelectsB.unique h₂ h₁ hπ
    exact ⟨e.symm, e'.symm⟩

/-- **The invocations of the step, with their occurrences** (`DInv B p n s x π Q k m s' h t`): V20's
`InvokedF`, where the invocation at depth `k + 1` names the occurrence of the recursive call that
made it. `Q` is the list of those occurrences' addresses, outermost first. -/
inductive DInv (B : Body) (p : Pred α) :
    Nat → Supply → LL α → List Nat → List (List Nat) → Nat → Nat → Supply → α → LL α → Prop
  | here {n : Nat} {s : Supply} {h : α} {t : LL α} : DInv B p n s (.cons h t) [] [] 0 n s h t
  | deeper {n : Nat} {s : Supply} {h : α} {t : LL α} {πd π : List Nat} {c : Call}
      {Q : List (List Nat)} {k m : Nat} {s' : Supply} {h' : α} {t' : LL α} :
      Runs (selF p n s h) [] B πd c → c.isRec = true →
      DInv B p n (Cleap.Supply.site c.digit s) t π Q k m s' h' t' →
      DInv B p n s (.cons h t) (πd ++ π) (c.addr :: Q) (k + 1) m s' h' t'
  | alt {n : Nat} {s : Supply} {i : ID} {ars : List Nat} {alts : Nat → LL α} {j : Nat}
      {π : List Nat} {Q : List (List Nat)} {k m : Nat} {s' : Supply} {h : α} {t : LL α} :
      DInv B p n s (alts j) π Q k m s' h t →
      DInv B p n s (.choice i ars alts) (j :: π) Q k m s' h t
  | guard {n : Nat} {s : Supply} {g : ID} {c : KicsLean.Constraint} {x : LL α} {π : List Nat}
      {Q : List (List Nat)} {k m : Nat} {s' : Supply} {h : α} {t : LL α} :
      DInv B p n s x π Q k m s' h t → DInv B p n s (.guard g c x) π Q k m s' h t
  | hole {n : Nat} {s : Supply} {i : ID} {π : List Nat} {Q : List (List Nat)} {k m : Nat}
      {s' : Supply} {h : α} {t : LL α} :
      DInv B p n s (.cons (KicsLean.NonDet.hole (.child 0 i)) (KicsLean.NonDet.hole (.child 1 i)))
        π Q k m s' h t →
      DInv B p (n + 1) s (.hole i) (1 :: π) Q k m s' h t

/-- **An executed call of the recursion** (`DCall B p n s x π Q s'`): the occurrence `q` of a call
that an invocation executes; `Q` is the invocation's address with `q` at the end, and `s'` the
supply the call is given. -/
def DCall (B : Body) (p : Pred α) (n : Nat) (s : Supply) (x : LL α) (π : List Nat)
    (Q : List (List Nat)) (s' : Supply) : Prop :=
  ∃ π₀ π₁ Q₀ k m s₀ h t c, DInv B p n s x π₀ Q₀ k m s₀ h t ∧
    Runs (selF p m s₀ h) [] B π₁ c ∧ π = π₀ ++ π₁ ∧ Q = Q₀ ++ [c.addr] ∧
    s' = Cleap.Supply.site c.digit s₀

/-- Two supplies are disjoint: no supply lies below both (a supply below `s` is `w ++ s`). -/
def Disjoint (s₁ s₂ : Supply) : Prop := ∀ b : Supply, s₁ <:+ b → ¬ s₂ <:+ b

/-- Supplies below two different sites of one supply are disjoint. -/
theorem disjoint_sites {d₁ d₂ : Nat} (h : d₁ ≠ d₂) (w₁ w₂ s : List Nat) :
    Disjoint (w₁ ++ Cleap.Supply.site d₁ s) (w₂ ++ Cleap.Supply.site d₂ s) := by
  intro b h₁ h₂
  have e₁ : (d₁ :: s) <:+ b := (List.suffix_append _ _).trans h₁
  have e₂ : (d₂ :: s) <:+ b := (List.suffix_append _ _).trans h₂
  have := (List.suffix_of_suffix_length_le e₁ e₂ (by simp)).eq_of_length (by simp)
  exact h (List.cons.inj this).1

omit [NonDet α] in
theorem Disjoint.symm {s₁ s₂ : Supply} (h : Disjoint s₁ s₂) : Disjoint s₂ s₁ :=
  fun b h₂ h₁ => h b h₁ h₂

/-- An invocation's supply lies below the recursion's. -/
theorem DInv.supply {B : Body} {p : Pred α} {n : Nat} {s : Supply} {x : LL α} {π : List Nat}
    {Q : List (List Nat)} {k m : Nat} {s' : Supply} {h : α} {t : LL α}
    (i : DInv B p n s x π Q k m s' h t) : ∃ w : List Nat, s' = w ++ s := by
  induction i with
  | here => exact ⟨[], rfl⟩
  | @deeper _ _ _ _ _ _ c _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨w, rfl⟩ := ih
    exact ⟨w ++ [c.digit], by simp [Cleap.Supply.site]⟩
  | alt _ ih => exact ih
  | guard _ ih => exact ih
  | hole _ ih => exact ih

theorem noEnv : ∀ l ∈ ([] : List (List Call)), ∀ c₁ ∈ l, ∀ c₂ ∈ l, c₁.addr = c₂.addr → c₁ = c₂ :=
  fun _ h => nomatch h

/-- **H2, the statement refusal G3 makes: independent calls have disjoint supplies.** In a
recursion whose step meets the obligation, two calls executed on one path, neither made inside the
other (neither address is a prefix of the other), are given disjoint supplies. -/
theorem DCall.disjoint {B : Body} {p : Pred α}
    (hB : ∀ n s h, OnePer (selF p n s h) B) {n : Nat} {s : Supply} {x : LL α} {π₁ π₂ : List Nat}
    {Q₁ Q₂ : List (List Nat)} {s₁ s₂ : Supply} (h₁ : DCall B p n s x π₁ Q₁ s₁)
    (h₂ : DCall B p n s x π₂ Q₂ s₂) (hπ : Cmp π₁ π₂) (h₁₂ : ¬ Q₁ <+: Q₂) (h₂₁ : ¬ Q₂ <+: Q₁) :
    Disjoint s₁ s₂ := by
  obtain ⟨π₀, ρ₁, P₁, k₁, m₁, t₁, e₁, l₁, c₁, i₁, r₁, rfl, rfl, rfl⟩ := h₁
  obtain ⟨π₀', ρ₂, P₂, k₂, m₂, t₂, e₂, l₂, c₂, i₂, r₂, rfl, rfl, rfl⟩ := h₂
  induction i₁ generalizing π₀' P₂ k₂ with
  | @here n s h t =>
    cases i₂ with
    | here =>
      have hq : c₁.addr ≠ c₂.addr := fun e => h₁₂ (by simp [e])
      exact disjoint_sites (fun e => hq (hB _ _ _ r₁ r₂ hπ e)) [] [] _
    | @deeper _ _ _ _ _ _ c _ _ _ _ _ _ r _ i₂ =>
      have hq : c₁.addr ≠ c.addr := fun e => h₁₂ (by simp [e])
      obtain ⟨w, rfl⟩ := i₂.supply
      rw [List.append_assoc] at hπ
      have := disjoint_sites (fun e => hq (hB n s h r₁ r (Cmp.right hπ) e)) []
        (c₂.digit :: w) s
      simpa [Cleap.Supply.site] using this
  | @deeper n s h t πd π c Q k m s' h' t' r hc i₁ ih =>
    cases i₂ with
    | here =>
      have hq : c.addr ≠ c₂.addr := fun e => h₂₁ (by simp [e])
      obtain ⟨w, rfl⟩ := i₁.supply
      rw [List.append_assoc] at hπ
      have := disjoint_sites (fun e => hq (hB _ t₂ e₂ r r₂ (Cmp.left hπ) e)) (c₁.digit :: w)
        [] t₂
      simpa [Cleap.Supply.site] using this
    | @deeper _ _ _ _ πd' π' c' Q' _ _ _ _ _ r' _ i₂ =>
      rw [List.append_assoc, List.append_assoc] at hπ
      by_cases hq : c.addr = c'.addr
      · obtain ⟨rfl, rfl⟩ := runs_fun (S := selF p n s h) (selF_unique p n s h) noEnv r r' hπ.left.right hq
        refine ih r₁ _ _ _ i₂ ?_ ?_ ?_
        · exact hπ.tail
        · exact fun h => h₁₂ (by simpa using h)
        · exact fun h => h₂₁ (by simpa using h)
      · obtain ⟨w, rfl⟩ := i₁.supply
        obtain ⟨w', rfl⟩ := i₂.supply
        have := disjoint_sites (fun e => hq (hB _ _ _ r r' hπ.left.right e)) (c₁.digit :: w)
          (c₂.digit :: w') s
        simpa [Cleap.Supply.site] using this
  | alt _ ih => cases i₂ with
    | alt i₂ =>
      obtain ⟨rfl, hπ'⟩ := Cmp.cons hπ
      exact ih r₁ _ _ _ i₂ hπ' h₁₂ h₂₁
  | guard _ ih => cases i₂ with
    | guard i₂ => exact ih r₁ _ _ _ i₂ hπ h₁₂ h₂₁
  | hole _ ih => cases i₂ with
    | hole i₂ => exact ih r₁ _ _ _ i₂ (Cmp.tail (π := [1]) hπ) h₁₂ h₂₁

/-! ## The occurrences and V20's invariant -/

/-- **The data has the class's shape**: closures may be bound first; then the matcher on the call at
`a`, each of whose continuations makes at least one recursive call, and all of them at its digit. -/
def Body.tiedAt (a j₁ j₂ : Nat) (ρ : List (List Call)) : Body → Bool
  | .letC v b => b.tiedAt a j₁ j₂ (v.calls ρ :: ρ)
  | .mtch a' (.tail c) (.tail c₁) =>
    decide (a' = a) && atDigit j₁ (c.calls ρ) && atDigit j₂ (c₁.calls ρ)
  | _ => false
where
  /-- At least one call, each recursive and at the digit. -/
  atDigit (j : Nat) (l : List Call) : Bool :=
    !l.isEmpty && l.all fun c => c.isRec && decide (c.digit = j)

/-- The digits of data of the class's shape: the predicate's and the two continuations'. -/
def Body.digits? (ρ : List (List Call)) : Body → Option (Nat × Nat × Nat)
  | .letC v b => b.digits? (v.calls ρ :: ρ)
  | .mtch a (.tail c) (.tail c₁) =>
    match c.calls ρ, c₁.calls ρ with
    | d₁ :: _, d₂ :: _ => some (a, d₁.digit, d₂.digit)
    | _, _ => none
  | _ => none

theorem atDigit_all {j : Nat} {l : List Call} (h : Body.tiedAt.atDigit j l = true) {c : Call}
    (hc : c ∈ l) : c.isRec = true ∧ c.digit = j := by
  simp only [Body.tiedAt.atDigit, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.2 c hc

theorem atDigit_some {j : Nat} {l : List Call} (h : Body.tiedAt.atDigit j l = true) :
    ∃ c ∈ l, c.isRec = true ∧ c.digit = j := by
  cases l with
  | nil => simp [Body.tiedAt.atDigit] at h
  | cons c l => exact ⟨c, List.mem_cons_self, atDigit_all h List.mem_cons_self⟩

/-- The digit of the recursive call in the continuation selected. -/
def pick (j₁ j₂ : Nat) : Bool → Nat
  | false => j₁
  | true => j₂

/-- On a path on which a continuation is selected, the data runs a recursive call at its digit. -/
theorem runs_of_sel {S : Sel} {a j₁ j₂ : Nat} {B : Body} : ∀ {ρ : List (List Call)},
    B.tiedAt a j₁ j₂ ρ = true → ∀ {πd : List Nat} {b : Bool}, S a πd b →
      ∃ c, Runs S ρ B πd c ∧ c.isRec = true ∧ c.digit = pick j₁ j₂ b := by
  induction B with
  | tail _ => intro ρ h; simp [Body.tiedAt] at h
  | letV _ _ _ => intro ρ h; simp [Body.tiedAt] at h
  | letC v b ih =>
    intro ρ h πd b' hs
    obtain ⟨c, r, hc⟩ := ih (ρ := v.calls ρ :: ρ) h hs
    exact ⟨c, .letC r, hc⟩
  | mtch a' c c₁ _ _ =>
    intro ρ h πd b hs
    match c, c₁, h with
    | .tail c, .tail c₁, h =>
      simp only [Body.tiedAt, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, h₁⟩, h₂⟩ := h
      cases b with
      | false =>
        obtain ⟨c, m, hc⟩ := atDigit_some h₁
        exact ⟨c.under 0, List.append_nil πd ▸ .fst hs (.tail m), hc⟩
      | true =>
        obtain ⟨c, m, hc⟩ := atDigit_some h₂
        exact ⟨c.under 1, List.append_nil πd ▸ .snd hs (.tail m), hc⟩

/-- A recursive call the data runs on a path is the selected continuation's. -/
theorem sel_of_runs {S : Sel} {a j₁ j₂ : Nat} {B : Body} : ∀ {ρ : List (List Call)},
    B.tiedAt a j₁ j₂ ρ = true → ∀ {πd : List Nat} {c : Call}, Runs S ρ B πd c → c.isRec = true →
      ∃ b, S a πd b ∧ c.digit = pick j₁ j₂ b := by
  induction B with
  | tail _ => intro ρ h; simp [Body.tiedAt] at h
  | letV _ _ _ => intro ρ h; simp [Body.tiedAt] at h
  | letC v b ih =>
    intro ρ h πd c r hc
    cases r with | letC r => exact ih (ρ := v.calls ρ :: ρ) h r hc
  | mtch a' c c₁ _ _ =>
    intro ρ h πd d r hd
    match c, c₁, h with
    | .tail c, .tail c₁, h =>
      simp only [Body.tiedAt, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, h₁⟩, h₂⟩ := h
      cases r with
      | pred => cases hd
      | fst hs r => cases r with
        | tail m => rw [List.append_nil]; exact ⟨false, hs, (atDigit_all h₁ m).2⟩
      | snd hs r => cases r with
        | tail m => rw [List.append_nil]; exact ⟨true, hs, (atDigit_all h₂ m).2⟩

/-- **The invocations with occurrences are V20's invocations**: forgetting the occurrences gives
`InvokedF`, and every invocation there comes from an occurrence. -/
theorem dinv_iff {B : Body} {a j₁ j₂ : Nat} (hB : B.tiedAt a j₁ j₂ [] = true) {p : Pred α}
    {n : Nat} {s : Supply} {x : LL α} {π : List Nat} {k m : Nat} {s' : Supply} {h : α} {t : LL α} :
    (∃ Q, DInv B p n s x π Q k m s' h t) ↔ InvokedF a j₁ j₂ p n s x π k m s' h t := by
  constructor
  · rintro ⟨Q, i⟩
    induction i with
    | here => exact .here
    | deeper r hc _ ih =>
      obtain ⟨b, hs, e⟩ := sel_of_runs hB r hc
      cases b with
      | false => simp only [pick] at e; exact .deeper₁ hs (e ▸ ih)
      | true => simp only [pick] at e; exact .deeper₂ hs (e ▸ ih)
    | alt _ ih => exact .alt ih
    | guard _ ih => exact .guard ih
    | hole _ ih => exact .hole ih
  · intro i
    induction i with
    | here => exact ⟨_, .here⟩
    | @deeper₁ n s h _ _ _ _ _ _ _ _ hs _ ih =>
      obtain ⟨Q, ih⟩ := ih
      obtain ⟨c, r, hc, e⟩ := runs_of_sel (S := selF p n s h) hB hs
      simp only [pick] at e
      exact ⟨_, .deeper r hc (e ▸ ih)⟩
    | @deeper₂ n s h _ _ _ _ _ _ _ _ hs _ ih =>
      obtain ⟨Q, ih⟩ := ih
      obtain ⟨c, r, hc, e⟩ := runs_of_sel (S := selF p n s h) hB hs
      simp only [pick] at e
      exact ⟨_, .deeper r hc (e ▸ ih)⟩
    | alt _ ih => obtain ⟨Q, ih⟩ := ih; exact ⟨Q, .alt ih⟩
    | guard _ ih => obtain ⟨Q, ih⟩ := ih; exact ⟨Q, .guard ih⟩
    | hole _ ih => obtain ⟨Q, ih⟩ := ih; exact ⟨Q, .hole ih⟩

/-- In data that passes both checks the predicate's digit is neither recursive call's: the premises
`filterClass_inv` takes, from the occurrences alone. The validator is the other producer of them
(`filter_H3`). -/
theorem ne_of_linear {a j₁ j₂ : Nat} {B : Body} : ∀ {acc : List Nat} {ρ : List (List Call)},
    B.linearAt acc ρ = true → B.tiedAt a j₁ j₂ ρ = true → a ≠ j₁ ∧ a ≠ j₂ := by
  induction B with
  | tail _ => intro acc ρ _ h; simp [Body.tiedAt] at h
  | letV _ _ _ => intro acc ρ _ h; simp [Body.tiedAt] at h
  | letC v b ih =>
    intro acc ρ hl h
    simp only [Body.linearAt, Bool.and_eq_true] at hl
    exact ih hl.2 h
  | mtch a' c c₁ _ _ =>
    intro acc ρ hl h
    match c, c₁, h, hl with
    | .tail c, .tail c₁, h, hl =>
      simp only [Body.tiedAt, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [Body.linearAt, Bool.and_eq_true, decide_eq_true_eq] at hl
      obtain ⟨⟨rfl, h₁⟩, h₂⟩ := h
      obtain ⟨d₁, m₁, -, rfl⟩ := atDigit_some h₁
      obtain ⟨d₂, m₂, -, rfl⟩ := atDigit_some h₂
      have last : a' ∈ acc ++ [a'] := List.mem_append_right _ (List.mem_singleton.mpr rfl)
      exact ⟨(List.nodup_append.mp hl.1.2).2.2 _ last _ (List.mem_map_of_mem m₁),
        (List.nodup_append.mp hl.2.2).2.2 _ last _ (List.mem_map_of_mem m₂)⟩

/-- **What refusal G3 protects**, for a unit of V20's class with levels `L`, `G` and matcher `M`,
stated on the occurrences `B` of its body before inlining. -/
structure G3Obl (L : Nat → Supply → Pred α → LL α → LL α)
    (G : (Supply → Pred α → LL α → LL α) → Nat → Supply → Pred α → LL α → LL α)
    (M : Nat → (Unit → LL α) → (Unit → LL α) → BL → LL α) (o : α → Ops (LL α)) (B : Body)
    (a j₁ j₂ : Nat) : Prop where
  /-- Erasing the occurrences gives the unit's equation. -/
  erases : Erases G M o B
  /-- The matcher's equations: `Sel`, the selection H1 reads paths by, is this matcher's
  (`caseBoolL_selected`, `caseBoolL_adequate`). -/
  matcher : ∃ MG : (BL → LL α) → Nat → (Unit → LL α) → (Unit → LL α) → BL → LL α,
    IsCaseBoolL M MG ∧ IsCaseBoolG MG
  /-- H1: at each invocation, on each path, each supply is given to at most one occurrence. -/
  once : ∀ (p : Pred α) (n : Nat) (s : Supply) (h : α), OnePer (selF p n s h) B
  /-- V20's invariant. -/
  inv : ∀ (n : Nat) (p : Pred α) (x : LL α), G3Inv L a j₁ j₂ n p x
  /-- The recursion depends on its predicate only at the invocations the occurrences make. -/
  covers : ∀ (n : Nat) (s : Supply) (p : Pred α) (x : LL α),
    FAdequate L a n s p x fun π k m s' h t => ∃ Q, DInv B p n s x π Q k m s' h t
  /-- H2: independent calls on one path have disjoint supplies. -/
  disjoint : ∀ (p : Pred α) (n : Nat) (s : Supply) (x : LL α) {π₁ π₂ : List Nat}
    {Q₁ Q₂ : List (List Nat)} {s₁ s₂ : Supply}, DCall B p n s x π₁ Q₁ s₁ →
    DCall B p n s x π₂ Q₂ s₂ → Cmp π₁ π₂ → ¬ Q₁ <+: Q₂ → ¬ Q₂ <+: Q₁ → Disjoint s₁ s₂

/-- **H1 and H2 from the data**: the two checks, the erasure and V20's invariant. -/
theorem g3Obl_of {L : Nat → Supply → Pred α → LL α → LL α}
    {G : (Supply → Pred α → LL α → LL α) → Nat → Supply → Pred α → LL α → LL α}
    {M : Nat → (Unit → LL α) → (Unit → LL α) → BL → LL α} {o : α → Ops (LL α)} {B : Body}
    {MG : (BL → LL α) → Nat → (Unit → LL α) → (Unit → LL α) → BL → LL α}
    {a j₁ j₂ : Nat} (hE : Erases G M o B) (hM : IsCaseBoolL M MG) (hMG : IsCaseBoolG MG)
    (hB : B.linear = true) (hT : B.tiedAt a j₁ j₂ [] = true)
    (hI : ∀ n p x, G3Inv L a j₁ j₂ n p x) : G3Obl L G M o B a j₁ j₂ :=
  have once : ∀ (p : Pred α) (n : Nat) (s : Supply) (h : α), OnePer (selF p n s h) B :=
    fun p n s h => onePer_of_linear (S := selF p n s h) (selF_unique p n s h) hB
  { erases := hE
    matcher := ⟨MG, hM, hMG⟩
    once := once
    inv := hI
    covers := fun n s p x p' hyp => (hI n p x).1 s p' fun π k m s' h t i =>
      hyp π k m s' h t ((dinv_iff hT).mpr i)
    disjoint := fun p _ _ _ _ _ _ _ _ _ h₁ h₂ => h₁.disjoint (once p) h₂ }

end Rec

end Cleap.Bridge.V21Occ
