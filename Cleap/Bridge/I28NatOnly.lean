import Cleap.Bridge.PairComplete

/-!
# Cleap.Bridge.I28NatOnly: a finite check that a typing context has number roots only (step I28)

doc/TASK-LEAN-PARALLEL-478.md, I28. The lifter gives each definition a **site table** `f.ctxR`, which reads a path from
the outermost site inward: a site of its own, or the table of a call, which reads the rest of the path. `NatOnly f.ctx`
says that every *data* site at every path is a number.

**What is allowed at a path**: nothing, a branch site (a choice), and a data site of type code `nat`. A data site of
type code `bool` or `prod a b` isn't (`okSite`).

**The rule.** A set of tables is *closed* (`Closed`) when each table of the set, at each site number and rest of a path,
has an allowed value, or has the value that a table of the set has at the rest. Then all their values are allowed
(`Closed.all`): the rest is shorter, so the delegation ends, also where a table delegates to itself. A table is checked
row by row below a bound `B` (`Rows`, `Rows.join`), and *as a function* from `B` on (`table_of_rows`): a bound that is
too small leaves a statement about the numbers `k + B` that isn't true by computation.
-/

namespace Cleap.Bridge.I28

open KicsLean (Site TypeCode TypingCtx)
open Cleap.Bridge.PairComplete (NatOnly)

/-- A site table: a path, read from the outermost site inward. -/
abbrev Table := List Nat → Option Site

/-- **What `NatOnly` allows at one path.** -/
def okSite : Option Site → Bool
  | some (.data .nat) | some .branch | none => true
  | some (.data .bool) | some (.data (.prod _ _)) => false

/-- `okSite` decides the property at one path. -/
theorem okSite_iff (o : Option Site) : okSite o = true ↔ ∀ s, o = some (.data s) → s = .nat := by
  constructor
  · rintro h s rfl
    cases s with
    | nat => rfl
    | bool => cases h
    | prod a b => cases h
  · intro h
    match o with
    | none | some .branch | some (.data .nat) => rfl
    | some (.data .bool) => cases h _ rfl
    | some (.data (.prod _ _)) => cases h _ rfl

/-- **`NatOnly` is that check at every path.** -/
theorem natOnly_iff (S : TypingCtx) : NatOnly S ↔ ∀ p, okSite (S p) = true :=
  ⟨fun h p => (okSite_iff _).mpr (h p), fun h p => (okSite_iff _).mp (h p)⟩

/-- One path with a value that isn't allowed refutes the property. -/
theorem not_natOnly {S : TypingCtx} (p : List Nat) (h : okSite (S p) = false) : ¬ NatOnly S := fun hS => by
  rw [(natOnly_iff S).mp hS p] at h; cases h

/-! ## The rule -/

/-- What a table may have at a site number with the rest `rest` of a path: an allowed value, or that of a table of `Ts`
at `rest`. -/
def Step (Ts : List Table) (rest : List Nat) (o : Option Site) : Prop :=
  okSite o = true ∨ ∃ T ∈ Ts, o = T rest

/-- A table all of whose values are allowed, or are those of a table of `Ts` at a shorter path. -/
def Reads (Ts : List Table) (R : Table) : Prop :=
  okSite (R []) = true ∧ ∀ m rest, Step Ts rest (R (m :: rest))

/-- **Closed**: every table of the set delegates to tables of the set only. -/
def Closed (Ts : List Table) : Prop := ∀ R ∈ Ts, Reads Ts R

/-- **The rule**: in a closed set every value at every path is allowed. By induction on the path. -/
theorem Closed.all {Ts : List Table} (h : Closed Ts) : ∀ (p : List Nat), ∀ R ∈ Ts, okSite (R p) = true
  | [], R, hR => (h R hR).1
  | m :: rest, R, hR => by
    rcases (h R hR).2 m rest with h' | ⟨T, hT, e⟩
    · exact h'
    · rw [e]; exact h.all rest T hT

theorem natOnly_of_all {R : Table} (h : ∀ p, okSite (R p) = true) : NatOnly fun p => R p.reverse :=
  (natOnly_iff _).mpr fun p => h p.reverse

/-- **The context of a query reads its path reversed**, and every path is a reversed path; so the direction plays no
part in the property (it does in the refutation, `not_natOnly_reverse`). -/
theorem natOnly_of_closed {Ts : List Table} (h : Closed Ts) {R : Table} (hR : R ∈ Ts) :
    NatOnly fun p => R p.reverse :=
  natOnly_of_all fun p => h.all p R hR

/-- A path of the table with a value that isn't allowed, read in the table's direction, refutes the property: the root is
the reversed path. -/
theorem not_natOnly_reverse {R : Table} (r : List Nat) (h : okSite (R r) = false) :
    ¬ NatOnly fun p => R p.reverse :=
  not_natOnly r.reverse (by rw [List.reverse_reverse]; exact h)

/-! ## A table by its rows, and beyond them -/

/-- The site numbers from `lo` up to, and without, `hi` have a step. -/
def Rows (Ts : List Table) (R : Table) (lo hi : Nat) : Prop :=
  ∀ m, lo ≤ m → m < hi → ∀ rest, Step Ts rest (R (m :: rest))

/-- One row. -/
theorem Rows.one {Ts : List Table} {R : Table} (m : Nat) (h : ∀ rest, Step Ts rest (R (m :: rest))) :
    Rows Ts R m (m + 1) := fun m' h₁ h₂ => by
  cases Nat.le_antisymm h₁ (Nat.le_of_lt_succ h₂); exact h

/-- Two stretches, so that a proof is as deep as the logarithm of the bound. -/
theorem Rows.join {Ts : List Table} {R : Table} {lo mid hi : Nat} (h₁ : Rows Ts R lo mid) (h₂ : Rows Ts R mid hi) :
    Rows Ts R lo hi := fun m hl hh =>
  match Nat.lt_or_ge m mid with
  | .inl h => h₁ m hl h
  | .inr h => h₂ m h hh

theorem Rows.empty {Ts : List Table} {R : Table} : Rows Ts R 0 0 := fun _ _ h => absurd h (Nat.not_lt_zero _)

/-- A row with a site of its own, or with none: the value at `[m]` is computed, and there is nothing below it. -/
theorem step_site {Ts : List Table} {R : Table} {m : Nat} (h₀ : okSite (R [m]) = true)
    (h₁ : ∀ a r, R (m :: a :: r) = none) : ∀ rest, Step Ts rest (R (m :: rest))
  | [] => .inl h₀
  | a :: r => .inl (by rw [h₁ a r]; rfl)

/-- A row of a call: the callee's table at the rest. -/
theorem step_call {Ts : List Table} {R T : Table} {m : Nat} (hT : T ∈ Ts) (h : ∀ rest, R (m :: rest) = T rest) :
    ∀ rest, Step Ts rest (R (m :: rest)) := fun rest => .inr ⟨T, hT, h rest⟩

/-- A row of a call to a table that has its own theorem already. -/
theorem step_known {Ts : List Table} {R T : Table} {m : Nat} (hT : ∀ p, okSite (T p) = true)
    (h : ∀ rest, R (m :: rest) = T rest) : ∀ rest, Step Ts rest (R (m :: rest)) :=
  fun rest => .inl (by rw [h rest]; exact hT rest)

/-- **A whole table**: its value at no site, the rows below `B`, and, *for every* `k` and rest, nothing at `k + B`. The
last premise is what a bound that is too small can't have. -/
theorem table_of_rows {Ts : List Table} {R : Table} (B : Nat) (h₀ : okSite (R []) = true) (h : Rows Ts R 0 B)
    (hB : ∀ k rest, R ((k + B) :: rest) = none) : Reads Ts R :=
  ⟨h₀, fun m rest => match Nat.lt_or_ge m B with
    | .inl hm => h m (Nat.zero_le m) hm rest
    | .inr hm => .inl (by rw [← Nat.sub_add_cancel hm, hB]; rfl)⟩

/-- The empty set is closed, and a table can be put in front of a set that it reads. -/
theorem forall_nil {P : Table → Prop} : ∀ R ∈ ([] : List Table), P R := fun _ h => nomatch h
theorem forall_cons {P : Table → Prop} {T : Table} {Ts : List Table} (h : P T) (hs : ∀ R ∈ Ts, P R) :
    ∀ R ∈ T :: Ts, P R := fun R hR => by
  cases hR with
  | head => exact h
  | tail _ hR => exact hs R hR

/-! ## Flatness is another property -/

/-- `NatOnly` implies flatness: a number isn't a pair. -/
theorem flat_of_natOnly {S : TypingCtx} (h : NatOnly S) : KicsLean.FlatCtx S := fun p a b e => by
  cases h p _ e

/-- The converse fails: a Boolean root is flat. -/
theorem flat_not_natOnly : ∃ S : TypingCtx, KicsLean.FlatCtx S ∧ ¬ NatOnly S := by
  refine ⟨fun _ => some (.data .bool), ?_, not_natOnly [] rfl⟩
  intro _ _ _ e; cases e

end Cleap.Bridge.I28
