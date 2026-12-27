import Cleap.Bridge.REP56Nested
import Cleap.Bridge.REP76Text

/-!
# Cleap.Bridge.REP106Calls: a query that calls others, and its text with the calls written out (step REP106)

doc/TASK-LEAN-AFTER-1017.md (#1033), "REP106"; doc/DESIGN.md D12, D23, D24, Q22; doc/reports/REPORT-REP106.md. The
reader `source%` writes the calls of a query out. The generator doesn't: a call takes one number `k` of the caller, and
the definition draws at the places `0 :: k :: s`, `1 :: k :: s`, and so on. So the names aren't those of the longer
text. Here a caller is a `Body` of step REP56 over closed texts `raw f`, and `called` runs a call as the generator does.
The definitions make no calls themselves: this is one layer.

* `Body.paths`: the place of each draw and equality, in the order of the text with the calls written out. It is computed
  from the texts. **`names`**: these places as names, for a program at the place `s`. No two are equal.
* **`called_inline`**: the caller is the translation of the longer text with these names, at every fuel.
* **`trans_fuel`**: without recursion, every positive fuel gives the same term. **`called_enough`**: so if a call takes
  `c` units of the caller's fuel, `1 + c` units are enough. The generator's calls take none.
* **`Called.count`**: for a generated query, the count of its search in the world with these names is the number of ways
  of the text. The result has to be read, as before.
* `kept`: the names are those of the longer text itself if the paths are `[0]`, `[1]`, and so on.

**No command, rule or table reads this module, and the generator is unchanged.**
-/

namespace Cleap.REP106

open KicsLean Cleap.REP24 Cleap.REP31 Cleap.REP35 Cleap.REP56 Cleap.REP67

/-! ## Names at places of a list -/

/-- The names from `j` on are the places of the list, below `s`. -/
def Fits (ι : Names) (s : Supply) : Nat → List Supply → Prop
  | _, [] => True
  | j, q :: l => ι.site j = q ++ s ∧ Fits ι s (j + 1) l

theorem fits_append {ι : Names} {s : Supply} : ∀ {l l' : List Supply} {j : Nat},
    Fits ι s j (l ++ l') ↔ Fits ι s j l ∧ Fits ι s (j + l.length) l'
  | [], _, _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | q :: l, l', j => by
    show (_ ∧ Fits ι s (j + 1) (l ++ l')) ↔ (_ ∧ Fits ι s (j + 1) l) ∧ Fits ι s (j + (l.length + 1)) l'
    rw [fits_append, and_assoc, Nat.add_assoc j 1, Nat.add_comm 1]

/-- The places of the draws in a definition that is called at the number `k`. -/
def inner (k m : Nat) : List Supply := (List.range' 0 m).map fun i => [i, k]

theorem fits_inner {ι : Names} {s : Supply} {k : Nat} : ∀ {m i j : Nat},
    Fits ι s j ((List.range' i m).map fun i => [i, k]) → ∀ x < m, ι.site (j + x) = (i + x) :: k :: s
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, _, h, 0, _ => h.1
  | m + 1, i, j, h, x + 1, hx => by
    have := fits_inner h.2 x (Nat.lt_of_succ_lt_succ hx)
    rwa [Nat.add_assoc, Nat.add_comm 1, Nat.add_assoc, Nat.add_comm 1] at this

/-! ## One text under two namings -/

/-- **Only the names of its own numbers matter to a text.** -/
theorem trans_names {ι ι' : Names} (n : Nat) {Γ : Nat} (r : Raw Γ) : ∀ (env : Fin Γ → KicsLean.Bool.L) (j j' : Nat),
    (∀ x < r.labels, ι.site (j + x) = ι'.site (j' + x)) → (r.trans ι n env j).1 = (r.trans ι' n env j').1 := by
  have left : ∀ {j j' a b : Nat}, (∀ x < a + b, ι.site (j + x) = ι'.site (j' + x)) →
      ∀ x < a, ι.site (j + x) = ι'.site (j' + x) := fun h x hx => h x (Nat.lt_of_lt_of_le hx (Nat.le_add_right ..))
  have right : ∀ {j j' a b : Nat}, (∀ x < a + b, ι.site (j + x) = ι'.site (j' + x)) →
      ∀ x < b, ι.site (j + a + x) = ι'.site (j' + a + x) := fun h x hx => by
    rw [Nat.add_assoc, Nat.add_assoc]; exact h _ (Nat.add_lt_add_left hx _)
  have zero : ∀ {j j' b : Nat}, (∀ x < 1 + b, ι.site (j + x) = ι'.site (j' + x)) → ι.site j = ι'.site j' :=
    fun h => h 0 (Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_add_right ..))
  induction r with
  | lit | var => exact fun _ _ _ _ => rfl
  | free => intro _ j j' h; exact congrArg (fun p => KicsLean.Bool.L.hole (Supply.id p)) (h 0 Nat.one_pos)
  | pick b bs => intro _ j j' h; exact congrArg (fun p => bits (Supply.id p) (b :: bs)) (h 0 Nat.one_pos)
  | or a b iha ihb =>
    intro env j j' h
    simp only [Raw.trans, Raw.trans_next]
    rw [iha env (j + 1) (j' + 1) (left (right h)), ihb env (j + 1 + a.labels) (j' + 1 + a.labels) (right (right h)),
      show ι.id j = ι'.id j' from congrArg Supply.id (zero h)]
  | eq a b iha ihb =>
    intro env j j' h
    simp only [Raw.trans, Raw.trans_next]
    rw [iha env (j + 1) (j' + 1) (left (right h)), ihb env (j + 1 + a.labels) (j' + 1 + a.labels) (right (right h)),
      zero h]
  | bind a b iha ihb =>
    intro env j j' h
    simp only [Raw.trans, Raw.trans_next]
    rw [iha env j j' (left h), ihb _ (j + a.labels) (j' + a.labels) (right h)]
  | post a b iha ihb =>
    intro env j j' h
    simp only [Raw.trans, Raw.trans_next]
    rw [iha env j j' (left h), ihb _ (j + a.labels) (j' + a.labels) (right h)]
  | test e t f ihe iht ihf =>
    intro env j j' h
    simp only [Raw.trans, Raw.trans_next]
    rw [ihe env j j' (left h), iht env (j + e.labels) (j' + e.labels) (left (right h)),
      ihf env (j + e.labels + t.labels) (j' + e.labels + t.labels) (right (right h))]

/-! ## A call as the generator makes it -/

variable {m : Nat}

/-- **A call at the number `k`**: the definition runs at `k :: s` with its own numbers, and the caller goes on at
`k + 1`. The definition has the fuel `n`. A definition without a draw takes no number: the generator gives it
no place. -/
def called (raw : Fin m → Raw 0) (n : Nat) (s : Supply) (f : Fin m) (k : Nat) : KicsLean.Bool.L × Nat :=
  (((raw f).trans (.at (k :: s)) n nobody 0).1, k + min 1 (raw f).labels)

/-- **The caller at the place `s`**, with the fuel `n`, and `n'` for the definitions. -/
def outer (raw : Fin m → Raw 0) (n n' : Nat) (p : Body m 0) (s : Supply) : KicsLean.Bool.L :=
  (p.trans (.at s) n (called raw n' s) nobody 0).1

end Cleap.REP106

namespace Cleap.REP56.Body

variable {m : Nat}

/-- **The places of the draws and equalities, in the order of the text with the calls written out**, with the caller's
next number. A definition `f` has `size f` of them. -/
def paths (size : Fin m → Nat) : {Γ : Nat} → Body m Γ → Nat → List KicsLean.Supply × Nat
  | _, lit _, k | _, var _, k => ([], k)
  | _, free, k | _, pick .., k => ([[k]], k + 1)
  | _, or a b, k | _, eq a b, k =>
    let a' := paths size a (k + 1)
    let b' := paths size b a'.2
    ([k] :: (a'.1 ++ b'.1), b'.2)
  | _, bind a b, k | _, post a b, k =>
    let a' := paths size a k
    let b' := paths size b a'.2
    (a'.1 ++ b'.1, b'.2)
  | _, test e t f, k =>
    let e' := paths size e k
    let t' := paths size t e'.2
    let f' := paths size f t'.2
    (e'.1 ++ (t'.1 ++ f'.1), f'.2)
  | _, call f, k => (REP106.inner k (size f), k + min 1 (size f))

end Cleap.REP56.Body

namespace Cleap.REP106

open KicsLean Cleap.REP24 Cleap.REP31 Cleap.REP35 Cleap.REP56 Cleap.REP67

variable {m : Nat} {raw : Fin m → Raw 0}

/-- The number of names of each definition. -/
abbrev sizes (raw : Fin m → Raw 0) (f : Fin m) : Nat := (raw f).labels

theorem rename_labels {Γ : Nat} (p : Raw Γ) : ∀ {Δ : Nat} (r : Fin Γ → Fin Δ), (p.rename r).labels = p.labels := by
  induction p with
  | lit | var | free | pick => exact fun _ => rfl
  | or _ _ iha ihb | eq _ _ iha ihb | bind _ _ iha ihb | post _ _ iha ihb =>
    intro _ r; simp only [Raw.rename, Raw.labels, iha, ihb]
  | test _ _ _ ihe iht ihf => intro _ r; simp only [Raw.rename, Raw.labels, ihe, iht, ihf]

/-- One place for each number of the longer text. -/
theorem paths_length {Γ : Nat} (p : Body m Γ) : ∀ k, (p.paths (sizes raw) k).1.length = (p.inline raw).labels := by
  induction p with
  | lit | var | free | pick => exact fun _ => rfl
  | or _ _ iha ihb | eq _ _ iha ihb =>
    intro k; simp only [Body.paths, Body.inline, Raw.labels, List.length_cons, List.length_append, iha, ihb,
      Nat.add_comm]
  | bind _ _ iha ihb | post _ _ iha ihb =>
    intro k; simp only [Body.paths, Body.inline, Raw.labels, List.length_append, iha, ihb]
  | test _ _ _ ihe iht ihf =>
    intro k; simp only [Body.paths, Body.inline, Raw.labels, List.length_append, ihe, iht, ihf]
  | call f =>
    intro k
    show (inner k _).length = ((raw f).rename _).labels
    rw [rename_labels, inner, List.length_map, List.length_range']

/-- **The caller is the translation of the longer text**, under any names that have these places, at one fuel. -/
theorem called_trans {ι : Names} (n : Nat) (s : Supply) {Γ : Nat} (p : Body m Γ) :
    ∀ (env : Fin Γ → KicsLean.Bool.L) (k j : Nat),
    Fits ι s j (p.paths (sizes raw) k).1 →
    p.trans (.at s) n (called raw n s) env k = (((p.inline raw).trans ι n env j).1, (p.paths (sizes raw) k).2) := by
  induction p with
  | lit | var => exact fun _ _ _ _ => rfl
  | free => intro _ k j h; exact congrArg (fun p => (KicsLean.Bool.L.hole (Supply.id p), k + 1)) h.1.symm
  | pick b bs => intro _ k j h; exact congrArg (fun p => (bits (Supply.id p) (b :: bs), k + 1)) h.1.symm
  | or a b iha ihb =>
    intro env k j h
    obtain ⟨h₀, h⟩ := h
    obtain ⟨ha, hb⟩ := fits_append.mp h
    rw [paths_length] at hb
    simp only [Body.trans, Body.inline, Raw.trans, Raw.trans_next, Body.paths, iha env _ _ ha, ihb env _ _ hb]
    rw [show ι.id j = (Names.at s).id k from congrArg Supply.id h₀]
    rfl
  | eq a b iha ihb =>
    intro env k j h
    obtain ⟨h₀, h⟩ := h
    obtain ⟨ha, hb⟩ := fits_append.mp h
    rw [paths_length] at hb
    simp only [Body.trans, Body.inline, Raw.trans, Raw.trans_next, Body.paths, iha env _ _ ha, ihb env _ _ hb]
    rw [show ι.site j = (Names.at s).site k from h₀]
  | bind a b iha ihb | post a b iha ihb =>
    intro env k j h
    obtain ⟨ha, hb⟩ := fits_append.mp h
    rw [paths_length] at hb
    simp only [Body.trans, Body.inline, Raw.trans, Raw.trans_next, Body.paths, iha env _ _ ha, ihb _ _ _ hb]
  | test e t f ihe iht ihf =>
    intro env k j h
    obtain ⟨he, h⟩ := fits_append.mp h
    obtain ⟨ht, hf⟩ := fits_append.mp h
    rw [paths_length] at ht hf
    rw [paths_length] at hf
    simp only [Body.trans, Body.inline, Raw.trans, Raw.trans_next, Body.paths, ihe env _ _ he, iht env _ _ ht,
      ihf env _ _ hf]
  | call f =>
    intro env k j h
    refine Prod.ext ?_ rfl
    show ((raw f).trans (.at (k :: s)) n nobody 0).1 = (((raw f).rename _).trans ι n env j).1
    rw [Raw.rename_trans, Raw.nobody_eq (fun x : Fin 0 => env x.elim0)]
    refine (trans_names n (raw f) nobody j 0 fun x hx => ?_).symm
    exact fits_inner h x hx

/-! ## The places are different -/

/-- Each place ends in a number of the caller, from `k` up to the next one. -/
def Between (k k' : Nat) (l : List Supply) : Prop := ∀ q ∈ l, ∃ a x, q = a ++ [x] ∧ k ≤ x ∧ x < k'

theorem last_inj {a b : List Nat} {x y : Nat} (h : a ++ [x] = b ++ [y]) : x = y := by
  have := congrArg List.reverse h
  rw [List.reverse_append, List.reverse_append] at this
  exact (List.cons.inj this).1

theorem apart_append {l l' : List Supply} {k k₁ k₂ : Nat} (h : l.Nodup ∧ k ≤ k₁ ∧ Between k k₁ l)
    (h' : l'.Nodup ∧ k₁ ≤ k₂ ∧ Between k₁ k₂ l') : (l ++ l').Nodup ∧ k ≤ k₂ ∧ Between k k₂ (l ++ l') := by
  refine ⟨List.nodup_append.mpr ⟨h.1, h'.1, fun q hq q' hq' e => ?_⟩, Nat.le_trans h.2.1 h'.2.1, fun q hq => ?_⟩
  · obtain ⟨a, x, rfl, _, hx⟩ := h.2.2 q hq
    obtain ⟨b, y, rfl, hy, _⟩ := h'.2.2 q' hq'
    exact Nat.lt_irrefl x (Nat.lt_of_lt_of_le hx (last_inj e ▸ hy))
  · rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨a, x, e, hx, hx'⟩ := h.2.2 q hq
      exact ⟨a, x, e, hx, Nat.lt_of_lt_of_le hx' h'.2.1⟩
    · obtain ⟨a, x, e, hx, hx'⟩ := h'.2.2 q hq
      exact ⟨a, x, e, Nat.le_trans h.2.1 hx, hx'⟩

theorem apart_one (k : Nat) : [[k]].Nodup ∧ k ≤ k + 1 ∧ Between k (k + 1) [[k]] :=
  ⟨List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩, Nat.le_succ k, fun _ hq =>
    ⟨[], k, List.mem_singleton.mp hq, Nat.le_refl k, Nat.lt_succ_self k⟩⟩

/-- **No place twice**, in every text. -/
theorem paths_apart (size : Fin m → Nat) {Γ : Nat} (p : Body m Γ) : ∀ k,
    (p.paths size k).1.Nodup ∧ k ≤ (p.paths size k).2 ∧ Between k (p.paths size k).2 (p.paths size k).1 := by
  induction p with
  | lit | var => exact fun k => ⟨.nil, Nat.le_refl k, fun _ h => nomatch h⟩
  | free | pick => exact apart_one
  | or a b iha ihb | eq a b iha ihb => exact fun k => apart_append (apart_one k) (apart_append (iha _) (ihb _))
  | bind a b iha ihb | post a b iha ihb => exact fun k => apart_append (iha _) (ihb _)
  | test e t f ihe iht ihf => exact fun k => apart_append (ihe _) (apart_append (iht _) (ihf _))
  | call f =>
    refine fun k => ⟨?_, Nat.le_add_right k _, fun q hq => ?_⟩
    · exact List.pairwise_map.mpr ((Raw.range_nodup 0 (size f)).imp fun ne e => ne (List.cons.inj e).1)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi : 0 < size f := Nat.lt_of_le_of_lt (Nat.zero_le i) (Nat.zero_add (size f) ▸ (List.mem_range'_1.mp hi).2)
      refine ⟨[i], k, rfl, Nat.le_refl k, ?_⟩
      show k < k + min 1 (size f)
      omega

/-! ## The names of a caller -/

/-- The place at a number, below `s`. Numbers beyond the list get places that aren't in it. -/
def siteOf (s : Supply) (top : Nat) : List Supply → Nat → Supply
  | [], j => (top + j) :: s
  | q :: _, 0 => q ++ s
  | _ :: l, j + 1 => siteOf s top l j

theorem siteOf_cases (s : Supply) (top : Nat) : ∀ (l : List Supply) (j : Nat),
    (∃ q ∈ l, siteOf s top l j = q ++ s ∧ j < l.length) ∨ ∃ x, siteOf s top l j = (top + x) :: s ∧ j = l.length + x
  | [], j => .inr ⟨j, rfl, (Nat.zero_add j).symm⟩
  | q :: _, 0 => .inl ⟨q, List.mem_cons_self, rfl, Nat.succ_pos _⟩
  | _ :: l, j + 1 => (siteOf_cases s top l j).elim
      (fun ⟨q, hq, e, h⟩ => .inl ⟨q, List.mem_cons_of_mem _ hq, e, Nat.succ_lt_succ h⟩)
      fun ⟨x, e, h⟩ => .inr ⟨x, e, by rw [h, List.length_cons, Nat.succ_add]⟩

theorem not_new {s : Supply} {top x : Nat} {l : List Supply} (hl : Between 0 top l) {q : Supply} (hq : q ∈ l) :
    q ++ s ≠ (top + x) :: s := fun e => by
  obtain ⟨a, y, rfl, _, hy⟩ := hl q hq
  have e : a ++ [y] = [] ++ [top + x] := List.append_cancel_right (e : (a ++ [y]) ++ s = [top + x] ++ s)
  exact Nat.lt_irrefl y (Nat.lt_of_lt_of_le hy (last_inj e ▸ Nat.le_add_right top x))

theorem siteOf_inj {s : Supply} {top : Nat} : ∀ {l : List Supply}, l.Nodup → Between 0 top l → ∀ {j j' : Nat},
    siteOf s top l j = siteOf s top l j' → j = j'
  | [], _, _, _, _, e => Nat.add_left_cancel (List.cons.inj e).1
  | _ :: _, _, _, 0, 0, _ => rfl
  | q :: l, hd, hl, 0, j' + 1, e => by
    rcases siteOf_cases s top l j' with ⟨q', hq', e', _⟩ | ⟨x, e', _⟩
    · exact absurd (List.append_cancel_right (e.trans e') ▸ hq') (List.nodup_cons.mp hd).1
    · exact absurd (e.trans e') (not_new hl List.mem_cons_self)
  | _ :: l, hd, hl, j + 1, 0, e => by
    rcases siteOf_cases s top l j with ⟨q', hq', e', _⟩ | ⟨x, e', _⟩
    · exact absurd (List.append_cancel_right (e.symm.trans e') ▸ hq') (List.nodup_cons.mp hd).1
    · exact absurd (e.symm.trans e') (not_new hl List.mem_cons_self)
  | _ :: _, hd, hl, _ + 1, _ + 1, e =>
    congrArg (· + 1) (siteOf_inj (List.nodup_cons.mp hd).2 (fun q hq => hl q (List.mem_cons_of_mem _ hq)) e)

/-- **The names that the caller gives to the longer text**, at the place `s`. -/
def names (size : Fin m → Nat) (p : Body m 0) (s : Supply) : Names where
  site := siteOf s (p.paths size 0).2 (p.paths size 0).1
  inj := siteOf_inj (paths_apart size p 0).1 (paths_apart size p 0).2.2

theorem fits_names (size : Fin m → Nat) (p : Body m 0) (s : Supply) : Fits (names size p s) s 0 (p.paths size 0).1 := by
  have go : ∀ (ι : Names) (l : List Supply) (j : Nat), (∀ x, ι.site (j + x) = siteOf s (p.paths size 0).2 l x) →
      Fits ι s j l := by
    intro ι l
    induction l with
    | nil => exact fun _ _ => trivial
    | cons q l ih => exact fun j h => ⟨h 0, ih (j + 1) fun x => by rw [Nat.add_assoc, Nat.add_comm 1]; exact h (x + 1)⟩
  exact go _ _ 0 fun x => congrArg _ (Nat.zero_add x)

/-- **The transport**: the caller is its longer text with those names, at every fuel and place. -/
theorem called_inline (p : Body m 0) (n : Nat) (s : Supply) :
    outer raw n n p s = ((p.inline raw).trans (names (sizes raw) p s) n nobody 0).1 :=
  (Prod.ext_iff.mp (called_trans n s p nobody 0 0 (fits_names (sizes raw) p s))).1

/-- **When the names are kept.** If the places are `[0]`, `[1]`, and so on, the caller is the longer text itself. -/
theorem kept {p : Body m 0} (h : (p.paths (sizes raw) 0).1 = (List.range' 0 (p.inline raw).labels).map fun i => [i])
    (n : Nat) (s : Supply) : outer raw n n p s = ((p.inline raw).trans (.at s) n nobody 0).1 := by
  refine (Prod.ext_iff.mp (called_trans n s p nobody 0 0 ?_)).1
  have go : ∀ c j, Fits (.at s) s j ((List.range' j c).map fun i => [i]) := by
    intro c
    induction c with
    | zero => exact fun _ => trivial
    | succ c ih => exact fun j => ⟨rfl, ih (j + 1)⟩
  rw [h]; exact go _ 0

/-! ## Fuel -/

theorem test_fuel (t f : KicsLean.Bool.L) (n : Nat) (x : KicsLean.Bool.L) : test t f (n + 1) x = test t f 1 x := by
  induction x with
  | choice i ars alts ih => exact congrArg (KicsLean.Bool.L.choice i ars) (funext ih)
  | guard g c b ih => exact congrArg (KicsLean.Bool.L.guard g c) ih
  | hole i => cases n <;> rfl
  | _ => rfl

theorem ensure_fuel (t : KicsLean.Bool.L) (n : Nat) (x : KicsLean.Bool.L) : ensure.L (n + 1) x t = ensure.L 1 x t := by
  induction x with
  | choice i ars alts ih => exact congrArg (KicsLean.Bool.L.choice i ars) (funext ih)
  | guard g c b ih => exact congrArg (KicsLean.Bool.L.guard g c) ih
  | hole i => cases n <;> rfl
  | _ => rfl

/-- **Without recursion every positive fuel gives the same term.** -/
theorem trans_fuel (ι : Names) (n : Nat) {Γ : Nat} (r : Raw Γ) : ∀ (env : Fin Γ → KicsLean.Bool.L) (k : Nat),
    r.trans ι (n + 1) env k = r.trans ι 1 env k := by
  induction r with
  | lit | var | free | pick => exact fun _ _ => rfl
  | or _ _ iha ihb | eq _ _ iha ihb | bind _ _ iha ihb => intro env k; simp only [Raw.trans, iha, ihb]
  | post _ _ iha ihb => intro env k; simp only [Raw.trans, iha, ihb, ensure_fuel _ n]
  | test _ _ _ ihe iht ihf => intro env k; simp only [Raw.trans, ihe, iht, ihf, test_fuel _ _ n]

/-- **A sufficient fuel.** If a call takes `c` units of the caller's fuel, then from `1 + c` units on the caller is its
longer text at any positive fuel `n'`. -/
theorem called_enough (p : Body m 0) (s : Supply) {c n : Nat} (hn : 1 + c ≤ n) (n' : Nat) :
    outer raw n (n - c) p s = ((p.inline raw).trans (names (sizes raw) p s) (n' + 1) nobody 0).1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  have e : 1 + c + d = (c + d) + 1 := by omega
  have e' : 1 + c + d - c = d + 1 := by omega
  have same : called raw (d + 1) s = called raw (c + d + 1) s := funext fun f => funext fun k => by
    unfold called; rw [trans_fuel _ d, trans_fuel _ (c + d)]
  rw [e', e, trans_fuel _ n', ← trans_fuel _ (c + d), ← called_inline]
  unfold outer; rw [same]

/-! ## A generated query -/

/-- **The generated program calls as `p` does**, with definitions whose texts are `raw`, at every fuel and place. -/
def Called (q : Program _root_.Bool.L) (raw : Fin m → Raw 0) (p : Body m 0) : Prop :=
  ∀ (n : Nat) (s : Supply), (q n s).toRef = outer raw n n p s

/-- What a call of a generated query gives, from the agreement of that query with its own text (step REP76). -/
theorem call_ref {q : Program _root_.Bool.L} {o : Option (Raw 0)} (h : REP76.Follows q o) {r : Raw 0}
    (e : o.map Raw.given = some r) (n k : Nat) (s : Supply) :
    (q n (Supply.site k s)).toRef = (r.trans (.at (k :: s)) n nobody 0).1 := by
  obtain ⟨r', rfl, h⟩ := h
  cases e
  exact h n (k :: s)

/-- The draws of the longer text with the caller's names. -/
def world (raw : Fin m → Raw 0) (p : Body m 0) (s : Supply) : World :=
  (p.inline raw).worldFrom (names (sizes raw) p s) 0

/-- **The count of a query with calls.** `o` is its text as `source%` reads it, with the calls written out. After the
generator's substitution it is `p` with the texts `raw`. The result has to be read. The world has the caller's names. -/
theorem Called.count {q : Program _root_.Bool.L} {p : Body m 0} (h : Called q raw p) {o : Option (Raw 0)}
    (ho : o.map Raw.given = some (p.inline raw)) (hS : REP76.reads o = true) (s : Supply) (n : Nat) {budget : Nat}
    (hb : REP76.nodes o ≤ budget) (v : Bool) :
    total _root_.Bool.L.refIso (world raw p s) (started q s) (n + 1) budget v = REP76.ways o v := by
  match o, ho, hS, hb with
  | some r, ho, hS, hb =>
    have ho : r.given = p.inline raw := Option.some.inj ho
    have hS : (p.inline raw).settled = true := ho ▸ hS
    have hb : (p.inline raw).nodes ≤ budget := by rw [← ho, r.given_nodes]; exact hb
    show _ = r.ways v
    rw [← r.given_ways, ho, REP35.Raw.count_from (names (sizes raw) p s) 0 hS n hb v]
    unfold total
    rw [searchAt_ref]
    refine (shares_back _ _ v _).trans ?_
    rw [show (fun n s' => _root_.Bool.L.refMaps.toRef (started q s n s')) =
      (p.inline raw).runFrom (names (sizes raw) p s) 0 from funext fun n => funext fun _ =>
        (h n s).trans (called_inline p n s)]
    rfl

end Cleap.REP106
