import KicsLean.SortedAnswers

/-!
# Cleap.Bridge.I26Flat: a flat typing context, by a test on the list of its sites (step I26)

doc/TASK-LEAN-AFTER-476.md, I26; results in doc/reports/REPORT-I26.md. **An experiment: no generator uses this.**

For a query `q` the generator proves `q.ctx_flat : FlatCtx q.ctx`: no root of `q` has a product type. The context is
`q.ctx p := q.ctxR p.reverse`, and `q.ctxR` is one `match` with an alternative for each site. Production proves the
theorem by cases on that match, for which Lean derives a splitter; its cost grows faster than the number of sites.

Here the kernel computes instead, and there is no case split over sites:

* a table is a list of numbered sites (`Sites`), read by its first entry for a number (`Sites.read`);
* `Sites.flat` is the test. With distinct numbers it holds exactly when the table has no product (`flat_iff`);
* `Reads f t n` says that the function `f` is the table `t`, with numbers below `n`, neither more nor less
  (`Reads.iff`), in five statements that the kernel proves by evaluating both;
* `flatCtx_of_sites` puts them together.

`flatCtx_of_values` does without the list: the same computations, with the test applied to the function's own values.

The list and the bound come from a reader that isn't trusted (`Cleap.Bridge.I26Emit.readTable`): a wrong one makes a proof the kernel refuses.
-/

open KicsLean (Path Site TypeCode TypingCtx FlatCtx)

namespace Cleap.Bridge.I26Flat

/-! ## The table and its test -/

/-- The sites of a table with their numbers, in the order of its alternatives. -/
abbrev Sites := List (Nat × Site)

/-- What the table says of the site `m`: its first entry for `m`. -/
def Sites.lookup : Sites → Nat → Option Site
  | [], _ => none
  | (k, s) :: t, m => bif Nat.beq m k then some s else lookup t m

/-- The function that the table describes. A path of any other length than one has no site. -/
def Sites.read (t : Sites) : List Nat → Option Site
  | [] => none
  | [m] => t.lookup m
  | _ :: _ :: _ => none

/-- Neither a number nor a Boolean: a product. The only type code that `FlatCtx` forbids. -/
def flatSite : Site → Bool
  | .branch => true
  | .data .nat => true
  | .data .bool => true
  | .data (.prod _ _) => false

def flatRead : Option Site → Bool
  | some s => flatSite s
  | none => true

/-- **The test**: every entry is flat. -/
def Sites.flat (t : Sites) : Bool := t.all fun e => flatSite e.2

/-- No number occurs twice. A separate test: `Sites.flat` doesn't need it to be sound. -/
def Sites.distinct : Sites → Bool
  | [] => true
  | (k, _) :: t => t.all (fun e => !Nat.beq e.1 k) && distinct t

theorem flatRead_iff : ∀ {r : Option Site}, flatRead r = true ↔ ∀ a b, r ≠ some (.data (.prod a b))
  | none => ⟨fun _ _ _ => nofun, fun _ => rfl⟩
  | some .branch => ⟨fun _ _ _ => nofun, fun _ => rfl⟩
  | some (.data .nat) => ⟨fun _ _ _ => nofun, fun _ => rfl⟩
  | some (.data .bool) => ⟨fun _ _ _ => nofun, fun _ => rfl⟩
  | some (.data (.prod a b)) => ⟨nofun, fun h => absurd rfl (h a b)⟩

/-! `Bool.and_eq_true` and `List.all_eq_true` as implications, which need no axiom: `flatCtx_of_sites` then has none, and a query's
proof has no more than production's. -/

theorem and_true : ∀ {a b : Bool}, (a && b) = true → a = true ∧ b = true
  | true, true, _ => ⟨rfl, rfl⟩

theorem true_and : ∀ {a b : Bool}, a = true ∧ b = true → (a && b) = true
  | true, true, _ => rfl

theorem of_all {α : Type} {p : α → Bool} : ∀ {l : List α}, l.all p = true → ∀ {a : α}, a ∈ l → p a = true
  | _ :: _, h, _, .head _ => (and_true h).1
  | _ :: _, h, _, .tail _ ha => of_all (and_true h).2 ha

theorem all_of {α : Type} {p : α → Bool} : ∀ {l : List α}, (∀ a, a ∈ l → p a = true) → l.all p = true
  | [], _ => rfl
  | a :: _, h => true_and ⟨h a (.head _), all_of fun b hb => h b (.tail _ hb)⟩

/-- What is read is an entry. -/
theorem mem_of_lookup : ∀ {t : Sites} {m : Nat} {s : Site}, t.lookup m = some s → (m, s) ∈ t
  | (k, s') :: t, m, s, h => by
    unfold Sites.lookup at h
    cases hb : Nat.beq m k with
    | true =>
      rw [hb] at h
      cases Nat.eq_of_beq_eq_true hb
      cases h
      exact .head _
    | false =>
      rw [hb] at h
      exact .tail _ (mem_of_lookup h)

theorem beq_self : ∀ n, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

/-- With distinct numbers every entry is read. -/
theorem lookup_of_mem : ∀ {t : Sites} {m : Nat} {s : Site}, t.distinct = true → (m, s) ∈ t → t.lookup m = some s
  | (k, s') :: t, m, s, hd, h => by
    have ⟨hk, ht⟩ := and_true hd
    unfold Sites.lookup
    cases h with
    | head => rw [beq_self]; rfl
    | tail _ h =>
      have := of_all hk h
      cases hb : Nat.beq m k with
      | true => rw [show Nat.beq (m, s).1 k = true from hb] at this; cases this
      | false => exact lookup_of_mem ht h

/-- **The test is sound**, whatever the order and whether or not a number occurs twice. -/
theorem flatRead_of_flat {t : Sites} (h : t.flat = true) : ∀ p, flatRead (t.read p) = true
  | [] => rfl
  | _ :: _ :: _ => rfl
  | [m] => by
    show flatRead (t.lookup m) = true
    cases hs : t.lookup m with
    | none => rfl
    | some s => exact of_all h (mem_of_lookup hs)

/-- **With distinct numbers the test is exact.** Without, it may refuse a table for an entry that is never read
(`shadowed` in the tests). -/
theorem flat_iff {t : Sites} (hd : t.distinct = true) : t.flat = true ↔ ∀ p, flatRead (t.read p) = true :=
  ⟨flatRead_of_flat, fun h => all_of fun (m, s) hm => by
    have := h [m]
    rwa [show t.read [m] = some s from lookup_of_mem hd hm] at this⟩

/-! ## The function that was generated -/

/-- `p` holds of every number below `n`. -/
def below (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => p n && below p n

theorem below_iff {p : Nat → Bool} : ∀ {n : Nat}, below p n = true ↔ ∀ m, m < n → p m = true
  | 0 => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
  | n + 1 => ⟨fun h m hm => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm)).elim (below_iff.mp (and_true h).2 m) fun e => e ▸ (and_true h).1,
    fun h => true_and ⟨h n (Nat.lt_succ_self n), below_iff.mpr fun m hm => h m (Nat.lt_succ_of_lt hm)⟩⟩

/-- Equality of what two tables say, computed. -/
def same (a b : Option Site) : Bool := decide (a = b)

/-- **`f` is the table `t`, whose numbers are below `n`.** For a generated `f` each field is proved by `rfl`: the kernel
evaluates `f` at each number below `n`, and once at a number that is `n` or more. -/
structure Reads (f : List Nat → Option Site) (t : Sites) (n : Nat) : Prop where
  /-- The numbers of the list are below `n`. -/
  bound : (t.all fun e => Nat.blt e.1 n) = true
  /-- The empty path has no site. -/
  nil : f [] = none
  /-- The path of one number: the same site. -/
  one : below (fun m => same (f [m]) (t.lookup m)) n = true
  /-- A longer path has no site. (A call would have one: such a function isn't a table.) -/
  more : ∀ x r, below (fun m => (f (m :: x :: r)).isNone) n = true
  /-- The default: a number that isn't below `n` has no site. -/
  beyond : ∀ k r, f ((k + n) :: r) = none

theorem lookup_beyond {t : Sites} {n m : Nat} (h : (t.all fun e => Nat.blt e.1 n) = true) (hm : n ≤ m) :
    t.lookup m = none := by
  cases hs : t.lookup m with
  | none => rfl
  | some s =>
    have := of_all h (mem_of_lookup hs)
    exact absurd (Nat.le_of_ble_eq_true this) (Nat.not_succ_le_of_le hm)
where
  Nat.not_succ_le_of_le {n m : Nat} (h : n ≤ m) : ¬ m + 1 ≤ n := fun h' => Nat.lt_irrefl m (Nat.lt_of_lt_of_le h' h)

/-- `Nat.sub_add_cancel` would bring `propext`. -/
theorem exists_add {n m : Nat} (h : n ≤ m) : ∃ k, m = k + n :=
  (Nat.le.dest h).elim fun k hk => ⟨k, hk ▸ Nat.add_comm n k⟩

theorem eq_none_of_isNone : ∀ {r : Option Site}, r.isNone = true → r = none
  | none, _ => rfl

theorem Reads.eq {f : List Nat → Option Site} {t : Sites} {n : Nat} (h : Reads f t n) : ∀ p, f p = t.read p
  | [] => h.nil
  | m :: r => by
    cases Nat.lt_or_ge m n with
    | inl hm =>
      match r with
      | [] => exact of_decide_eq_true (below_iff.mp h.one m hm)
      | x :: r => exact eq_none_of_isNone (below_iff.mp (h.more x r) m hm)
    | inr hm =>
      have hf : f (m :: r) = none := by
        obtain ⟨k, rfl⟩ := exists_add hm
        exact h.beyond k r
      rw [hf]
      match r with
      | [] => exact (lookup_beyond h.bound hm).symm
      | _ :: _ => rfl

/-- **`Reads` says neither more nor less** than that `f` is the table and the numbers are below `n`. -/
theorem Reads.iff {f : List Nat → Option Site} {t : Sites} {n : Nat} :
    Reads f t n ↔ (t.all fun e => Nat.blt e.1 n) = true ∧ ∀ p, f p = t.read p := by
  refine ⟨fun h => ⟨h.bound, h.eq⟩, fun ⟨hb, h⟩ => ⟨hb, h [], ?_, ?_, ?_⟩⟩
  · exact below_iff.mpr fun m _ => decide_eq_true (h [m])
  · exact fun x r => below_iff.mpr fun m _ => by rw [h]; rfl
  · intro k r
    rw [h]
    match r with
    | [] => exact lookup_beyond hb (Nat.le_add_left n k)
    | _ :: _ => rfl

/-! ## The context -/

/-- The proposition that production proves, for a context made from `f` as the generator makes it. This direction needs no axiom. -/
theorem flatCtx_of {f : List Nat → Option Site} (h : ∀ p, flatRead (f p) = true) : FlatCtx (fun p => f p.reverse) :=
  fun p a b => flatRead_iff.mp (h p.reverse) a b

theorem flatCtx_iff {f : List Nat → Option Site} : FlatCtx (fun p => f p.reverse) ↔ ∀ p, flatRead (f p) = true :=
  ⟨fun h p => flatRead_iff.mpr fun a b hp => h p.reverse a b (by
      show f p.reverse.reverse = _; rw [List.reverse_reverse]; exact hp), flatCtx_of⟩

/-- **The trial's proof of `q.ctx_flat`**: `f` is the table, and the table passes the test. -/
theorem flatCtx_of_sites {f : List Nat → Option Site} (t : Sites) (n : Nat) (h : Reads f t n) (ht : t.flat = true) :
    FlatCtx (fun p => f p.reverse) :=
  flatCtx_of fun p => by rw [h.eq p]; exact flatRead_of_flat ht p

/-- For a function that is a table with distinct numbers, the test decides the proposition. -/
theorem Reads.flatCtx_iff {f : List Nat → Option Site} {t : Sites} {n : Nat} (h : Reads f t n)
    (hd : t.distinct = true) : FlatCtx (fun p => f p.reverse) ↔ t.flat = true := by
  rw [I26Flat.flatCtx_iff, flat_iff hd]
  exact ⟨fun hf p => h.eq p ▸ hf p, fun hf p => (h.eq p).symm ▸ hf p⟩

/-- **Without the list**: the test on `f`'s own values. Only the bound has to be found. -/
theorem flatCtx_of_values {f : List Nat → Option Site} (n : Nat) (nil : flatRead (f []) = true)
    (one : below (fun m => flatRead (f [m])) n = true)
    (more : ∀ x r, below (fun m => flatRead (f (m :: x :: r))) n = true)
    (beyond : ∀ k r, flatRead (f ((k + n) :: r)) = true) : FlatCtx (fun p => f p.reverse) :=
  flatCtx_of fun
    | [] => nil
    | m :: r => by
      cases Nat.lt_or_ge m n with
      | inl hm =>
        match r with
        | [] => exact below_iff.mp one m hm
        | x :: r => exact below_iff.mp (more x r) m hm
      | inr hm =>
        obtain ⟨k, rfl⟩ := exists_add hm
        exact beyond k r

end Cleap.Bridge.I26Flat
