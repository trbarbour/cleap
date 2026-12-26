import Cleap.Bridge.REP31Linked

/-!
# Cleap.Bridge.REP37World: worlds whose choices can carry bits, and their product formula (step REP37)

doc/TASK-LEAN-AFTER-654.md, "REP37"; doc/DESIGN.md D24, Q22. Steps REP24, REP28 and REP31 count the assignments of a finite
world of choices by the paths of a search. There no alternative of a choice has an argument. Here each alternative has a number
of arguments, and each argument is a bit. An unknown of the type `none | two (a b : Bool)` is a choice with the arities
`[0, 2]`.

* **An assignment gives each choice a whole value** (`vals`): a constructor together with its bits. So the bits of a
  constructor that wasn't taken don't exist in it, and can't multiply a count. `vals [0, 2]` has five elements.
* `val ρ` reads an assignment as a valuation of the library. An argument that isn't there reads as `0`. `restrict_val`: any
  coherent valuation agrees with its restriction on every argument that is there.
* **The product formula** (`region_share`): the completions of a path are a product over the choices. A choice without an entry
  has the factor `size ars`, the sum of `2 ^ a` over its constructors. One that is equal to another has 1. One whose constructor
  is known has a factor 2 for each of its bits without an entry, and nothing for the bits of the other constructors.
* `share_split`: the factor of an unread choice is the sum of the factors of the runtime's branches.
-/

namespace Cleap.REP37

open KicsLean Cleap.REP24 Cleap.REP28

/-! ## Values -/

/-- A bit as a ground term. -/
def bitT (k : Nat) : GTerm := .app k []

/-- The lists of `a` bits. -/
def bitLists : Nat → List (List GTerm)
  | 0 => [[]]
  | a + 1 => (bitLists a).map (bitT 0 :: ·) ++ (bitLists a).map (bitT 1 :: ·)

/-- The values of a type whose constructors `k, k + 1, …` have the numbers of bits `ars`. -/
def valsFrom : Nat → List Nat → List GTerm
  | _, [] => []
  | k, a :: ars => (bitLists a).map (.app k) ++ valsFrom (k + 1) ars

/-- **The values of a choice**: a constructor with its bits. -/
def vals (ars : List Nat) : List GTerm := valsFrom 0 ars

/-- How many there are: `2 ^ a` for each constructor with `a` bits. -/
def size : List Nat → Nat
  | [] => 0
  | a :: ars => 2 ^ a + size ars

theorem bitLists_length : ∀ a, (bitLists a).length = 2 ^ a
  | 0 => rfl
  | a + 1 => by
    simp only [bitLists, List.length_append, List.length_map, bitLists_length a]
    rw [Nat.pow_succ, Nat.mul_two]

theorem valsFrom_length : ∀ k ars, (valsFrom k ars).length = size ars
  | _, [] => rfl
  | k, a :: ars => by
    simp only [valsFrom, size, List.length_append, List.length_map, bitLists_length, valsFrom_length (k + 1) ars]

theorem vals_length (ars : List Nat) : (vals ars).length = size ars := valsFrom_length 0 ars

theorem size_pos : ∀ {ars : List Nat}, ars ≠ [] → 0 < size ars
  | [], h => absurd rfl h
  | a :: ars, _ => Nat.lt_of_lt_of_le (Nat.two_pow_pos a) (Nat.le_add_right _ (size ars))

theorem bitLists_mem {a : Nat} : ∀ {l : List GTerm}, l ∈ bitLists a → l.length = a ∧ ∀ x ∈ l, x = bitT 0 ∨ x = bitT 1 := by
  induction a with
  | zero => intro l h; cases List.mem_singleton.mp h; exact ⟨rfl, fun _ h => nomatch h⟩
  | succ a ih =>
    intro l h
    rcases List.mem_append.mp h with h | h <;> obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h <;> obtain ⟨h₁, h₂⟩ := ih hl <;>
      refine ⟨congrArg Nat.succ h₁, fun x hx => (List.mem_cons.mp hx).elim (fun e => ?_) (h₂ x)⟩
    · exact .inl e
    · exact .inr e

theorem bitLists_nodup : ∀ a, (bitLists a).Nodup
  | 0 => List.pairwise_singleton _ _
  | a + 1 => by
    refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
    · exact List.pairwise_map.mpr ((bitLists_nodup a).imp fun h e => h (List.cons.inj e).2)
    · exact List.pairwise_map.mpr ((bitLists_nodup a).imp fun h e => h (List.cons.inj e).2)
    · intro x hx y hy e
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      cases (GTerm.app.inj (List.cons.inj e).1).1

theorem valsFrom_mem : ∀ {ars : List Nat} {k : Nat} {g : GTerm}, g ∈ valsFrom k ars →
    ∃ q a l, nth ars q = some a ∧ l ∈ bitLists a ∧ g = .app (k + q) l
  | [], _, _, h => nomatch h
  | a :: ars, k, g, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
      exact ⟨0, a, l, rfl, hl, rfl⟩
    · obtain ⟨q, a', l, h₁, h₂, rfl⟩ := valsFrom_mem h
      exact ⟨q + 1, a', l, h₁, h₂, by rw [Nat.add_right_comm, Nat.add_assoc]⟩

theorem vals_mem {ars : List Nat} {g : GTerm} (h : g ∈ vals ars) :
    ∃ k a l, nth ars k = some a ∧ l ∈ bitLists a ∧ g = .app k l := by
  obtain ⟨k, a, l, h₁, h₂, rfl⟩ := valsFrom_mem h
  exact ⟨k, a, l, h₁, h₂, by rw [Nat.zero_add]⟩

theorem valsFrom_nodup : ∀ (ars : List Nat) (k : Nat), (valsFrom k ars).Nodup
  | [], _ => List.Pairwise.nil
  | a :: ars, k => by
    refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr ((bitLists_nodup a).imp fun h e => h (GTerm.app.inj e).2),
      valsFrom_nodup ars (k + 1), fun x hx y hy e => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q, _, _, _, _, rfl⟩ := valsFrom_mem hy
    have := (GTerm.app.inj e).1
    omega

/-- The values with one constructor. -/
theorem valsFrom_count : ∀ {ars : List Nat} {q a : Nat} (k : Nat), nth ars q = some a →
    ((valsFrom k ars).map fun g => (g.ctorIs (k + q) a).toNat).sum = 2 ^ a
  | [], _, _, _, h => nomatch h
  | a :: ars, 0, _, k, h => by
    cases h
    show (List.map _ (_ ++ _)).sum = _
    rw [List.map_append, List.sum_append]
    have h₁ : ∀ g ∈ (bitLists a).map (GTerm.app k), (g.ctorIs (k + 0) a).toNat = 1 := fun g hg => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hg
      exact congrArg Bool.toNat (GTerm.ctorIs_iff.mpr ⟨l, rfl, (bitLists_mem hl).1⟩)
    have h₂ : ∀ g ∈ valsFrom (k + 1) ars, (g.ctorIs (k + 0) a).toNat = 0 := fun g hg => by
      obtain ⟨q, _, l, _, _, rfl⟩ := valsFrom_mem hg
      cases hb : (GTerm.app (k + 1 + q) l).ctorIs (k + 0) a with
      | false => rfl
      | true =>
        obtain ⟨_, e, _⟩ := GTerm.ctorIs_iff.mp hb
        have := (GTerm.app.inj e).1
        omega
    rw [List.map_congr_left h₁, List.map_congr_left h₂, sum_const, sum_const, List.length_map, bitLists_length,
      Nat.mul_one, Nat.mul_zero, Nat.add_zero]
  | a' :: ars, q + 1, a, k, h => by
    show (List.map _ (_ ++ _)).sum = _
    rw [List.map_append, List.sum_append]
    have h₁ : ∀ g ∈ (bitLists a').map (GTerm.app k), (g.ctorIs (k + (q + 1)) a).toNat = 0 := fun g hg => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hg
      cases hb : (GTerm.app k l).ctorIs (k + (q + 1)) a with
      | false => rfl
      | true =>
        obtain ⟨_, e, _⟩ := GTerm.ctorIs_iff.mp hb
        have := (GTerm.app.inj e).1
        omega
    rw [List.map_congr_left h₁, sum_const, Nat.mul_zero, Nat.zero_add, ← valsFrom_count (k + 1) (show nth ars q = some a from h),
      Nat.add_assoc, Nat.add_comm q 1]

theorem vals_count {ars : List Nat} {k a : Nat} (h : nth ars k = some a) :
    ((vals ars).map fun g => (g.ctorIs k a).toNat).sum = 2 ^ a := by
  have := valsFrom_count 0 h
  rwa [Nat.zero_add] at this

/-- Exactly one value is equal to a given one. -/
theorem sum_one {g : GTerm} : ∀ {l : List GTerm}, l.Nodup → g ∈ l → (l.map fun x => (decide (x = g)).toNat).sum = 1
  | [], _, h => nomatch h
  | x :: l, hl, h => by
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons]
    by_cases e : x = g
    · subst e
      rw [decide_eq_true rfl, List.map_congr_left (g := fun _ => 0) fun y hy => by
        rw [decide_eq_false fun e : y = x => hl.1 (e ▸ hy)]; rfl, sum_zero]
      rfl
    · rw [decide_eq_false e, sum_one hl.2 ((List.mem_cons.mp h).resolve_left fun h => e h.symm)]; rfl

/-! ## The other value of a bit -/

/-- The other bit. -/
def flipBit : GTerm → GTerm
  | .app 0 as => .app 1 as
  | .app 1 as => .app 0 as
  | g => g

/-- The other value of the bit at `t`. -/
def flipAt : Nat → List GTerm → List GTerm
  | _, [] => []
  | 0, x :: l => flipBit x :: l
  | t + 1, x :: l => x :: flipAt t l

def flipT (t : Nat) : GTerm → GTerm
  | .app k l => .app k (flipAt t l)

theorem flipAt_length : ∀ (t : Nat) (l : List GTerm), (flipAt t l).length = l.length
  | _, [] => by cases ‹Nat› <;> rfl
  | 0, _ :: _ => rfl
  | t + 1, _ :: l => congrArg Nat.succ (flipAt_length t l)

theorem flipAt_nth : ∀ {t : Nat} {l : List GTerm} {x : GTerm}, nth l t = some x → nth (flipAt t l) t = some (flipBit x)
  | _, [], _, h => nomatch h
  | 0, _ :: _, _, h => by cases h; rfl
  | t + 1, _ :: l, _, h => flipAt_nth (t := t) (l := l) h

theorem flipAt_other : ∀ {t t' : Nat} (l : List GTerm), t' ≠ t → nth (flipAt t l) t' = nth l t'
  | t, _, [], _ => by cases t <;> rfl
  | 0, 0, _ :: _, h => absurd rfl h
  | 0, _ + 1, _ :: _, _ => rfl
  | _ + 1, 0, _ :: _, _ => rfl
  | t + 1, t' + 1, _ :: l, h => flipAt_other (t := t) (t' := t') l fun e => h (congrArg Nat.succ e)

/-- Flipping permutes the lists of bits. -/
theorem bitLists_flip : ∀ (t a : Nat) (f : List GTerm → Nat),
    ((bitLists a).map fun l => f (flipAt t l)).sum = ((bitLists a).map f).sum
  | t, 0, f => by cases t <;> rfl
  | 0, a + 1, f => by
    simp only [bitLists, List.map_append, List.sum_append, List.map_map]
    exact Nat.add_comm _ _
  | t + 1, a + 1, f => by
    simp only [bitLists, List.map_append, List.sum_append, List.map_map]
    exact congr (congrArg _ (bitLists_flip t a fun l => f (bitT 0 :: l))) (bitLists_flip t a fun l => f (bitT 1 :: l))

theorem valsFrom_flip (t : Nat) (f : GTerm → Nat) : ∀ (ars : List Nat) (k : Nat),
    ((valsFrom k ars).map fun g => f (flipT t g)).sum = ((valsFrom k ars).map f).sum
  | [], _ => rfl
  | a :: ars, k => by
    simp only [valsFrom, List.map_append, List.sum_append, List.map_map]
    exact congr (congrArg _ (bitLists_flip t a fun l => f (.app k l))) (valsFrom_flip t f ars (k + 1))

/-! ## Worlds and assignments -/

/-- The choices, by their places in the program, each with the numbers of bits of its constructors. -/
abbrev World := List (Supply × List Nat)

/-- **An assignment**: a value for each place. -/
abbrev Assign := Supply → GTerm

/-- `ρ` with the value `g` at `p`. -/
def set (p : Supply) (g : GTerm) (ρ : Assign) : Assign := fun q => if q = p then g else ρ q

theorem set_same (p : Supply) (g : GTerm) (ρ : Assign) : set p g ρ p = g := ite_eq_left rfl
theorem set_other {p q : Supply} (h : q ≠ p) (g : GTerm) (ρ : Assign) : set p g ρ q = ρ q := ite_eq_right h

theorem set_set (p : Supply) (g g' : GTerm) (ρ : Assign) : set p g (set p g' ρ) = set p g ρ := funext fun q => by
  unfold set; split <;> rfl

theorem set_comm {p q : Supply} (h : p ≠ q) (g g' : GTerm) (ρ : Assign) : set p g (set q g' ρ) = set q g' (set p g ρ) :=
  funext fun r => by
    by_cases e : r = p
    · subst e; rw [set_same, set_other h, set_same]
    · rw [set_other e]
      by_cases e' : r = q
      · subst e'; rw [set_same, set_same]
      · rw [set_other e', set_other e', set_other e]

/-- **The assignments of a world**: each choice takes each of its values once, independently of the others. A place outside the
world has `0`. -/
def all : World → List Assign
  | [] => [fun _ => bitT 0]
  | (p, ars) :: W => (vals ars).flatMap fun g => (all W).map (set p g)

/-- Their number: the product of the sizes. -/
def worldSize : World → Nat
  | [] => 1
  | (_, ars) :: W => size ars * worldSize W

theorem all_length : ∀ W : World, (all W).length = worldSize W
  | [] => rfl
  | (_, ars) :: W => by
    simp only [all, worldSize, List.length_flatMap, List.length_map, all_length W, sum_const, vals_length]

theorem key_mem {p : Supply} {ars : List Nat} {W : World} (h : (p, ars) ∈ W) : p ∈ W.map Prod.fst :=
  List.mem_map_of_mem (f := Prod.fst) h

/-- An assignment gives each choice one of its values. -/
theorem all_mem : ∀ {W : World}, (W.map Prod.fst).Nodup → ∀ {ρ : Assign}, ρ ∈ all W → ∀ {p : Supply} {ars : List Nat},
    (p, ars) ∈ W → ρ p ∈ vals ars
  | [], _, _, _, _, _, h => nomatch h
  | (q, ars') :: W, hW, ρ, hρ, p, ars, h => by
    rw [List.map_cons, List.nodup_cons] at hW
    obtain ⟨g, hg, hρ⟩ := List.mem_flatMap.mp hρ
    obtain ⟨ρ, hρ₀, rfl⟩ := List.mem_map.mp hρ
    rcases List.mem_cons.mp h with e | h
    · cases e; rw [set_same]; exact hg
    · rw [set_other fun e : p = q => hW.1 (e ▸ key_mem h)]; exact all_mem hW.2 hρ₀ h

/-! ## Sums over the assignments -/

/-- The sum of `f` over the assignments. -/
def total (W : World) (f : Assign → Nat) : Nat := ((all W).map f).sum

theorem total_congr {W : World} {f f' : Assign → Nat} (h : ∀ ρ ∈ all W, f ρ = f' ρ) : total W f = total W f' :=
  congrArg List.sum (List.map_congr_left h)

theorem total_cons (p : Supply) (ars : List Nat) (W : World) (f : Assign → Nat) :
    total ((p, ars) :: W) f = ((vals ars).map fun g => total W fun ρ => f (set p g ρ)).sum := by
  have : ∀ l : List GTerm, ((l.flatMap fun g => (all W).map (set p g)).map f).sum =
      (l.map fun g => ((all W).map fun ρ => f (set p g ρ)).sum).sum := fun l => by
    induction l with
    | nil => rfl
    | cons g l ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_map]; rfl
  exact this _

theorem total_mul (W : World) (n : Nat) (f : Assign → Nat) : (total W fun ρ => n * f ρ) = n * total W f :=
  sum_mul n f (all W)

theorem total_add (W : World) (f f' : Assign → Nat) : (total W fun ρ => f ρ + f' ρ) = total W f + total W f' :=
  sum_add f f' (all W)

theorem sum_swap {γ δ : Type} (f : γ → δ → Nat) (xs : List γ) : ∀ ys : List δ,
    (ys.map fun y => (xs.map fun x => f x y).sum).sum = (xs.map fun x => (ys.map (f x)).sum).sum
  | [] => (sum_zero xs).symm
  | y :: ys => by
    rw [List.map_cons, List.sum_cons, sum_swap f xs ys, ← sum_add]; rfl

/-- **One choice can be drawn anew**: that repeats each assignment once for every value of the choice. -/
theorem total_draw {p : Supply} {ars : List Nat} : ∀ {W : World}, (W.map Prod.fst).Nodup → (p, ars) ∈ W → ∀ f : Assign → Nat,
    (total W fun ρ => ((vals ars).map fun g => f (set p g ρ)).sum) = size ars * total W f
  | [], _, h, _ => nomatch h
  | (q, ars') :: W, hW, h, f => by
    rw [List.map_cons, List.nodup_cons] at hW
    rw [total_cons, total_cons]
    rcases List.mem_cons.mp h with e | h
    · cases e
      rw [List.map_congr_left (g := fun _ => ((vals ars).map fun g => total W fun ρ => f (set p g ρ)).sum) fun g _ => ?_,
        sum_const, vals_length]
      refine (total_congr (f' := fun ρ => ((vals ars).map fun g => f (set p g ρ)).sum) fun ρ _ => ?_).trans
        (sum_swap (fun ρ g => f (set p g ρ)) (all W) (vals ars)).symm
      exact congrArg List.sum (List.map_congr_left fun g' _ => by rw [set_set])
    · have hq : p ≠ q := fun e => hW.1 (e ▸ key_mem h)
      rw [← sum_mul]
      refine congrArg List.sum (List.map_congr_left fun g _ => ?_)
      rw [← total_draw hW.2 h]
      exact total_congr fun ρ _ => congrArg List.sum (List.map_congr_left fun g' _ => by rw [set_comm hq])

/-- `ρ` with the other value of the bit `t` at `p`. -/
def flip (p : Supply) (t : Nat) (ρ : Assign) : Assign := set p (flipT t (ρ p)) ρ

/-- **Flipping a bit permutes the assignments.** If the constructor at `p` has no such bit, nothing changes. -/
theorem total_flip (p : Supply) (t : Nat) : ∀ {W : World}, (W.map Prod.fst).Nodup → ∀ f : Assign → Nat,
    (total W fun ρ => f (flip p t ρ)) = total W f
  | [], _, f => by
    show f _ + 0 = f _ + 0
    refine congrArg (f · + 0) (funext fun q => ?_)
    unfold flip set
    split
    · show flipT t (.app 0 []) = _
      unfold flipT; cases t <;> rfl
    · rfl
  | (q, ars) :: W, hW, f => by
    rw [List.map_cons, List.nodup_cons] at hW
    rw [total_cons, total_cons]
    by_cases h : p = q
    · subst h
      refine Eq.trans (congrArg List.sum (List.map_congr_left fun g _ => total_congr fun ρ _ => ?_))
        (valsFrom_flip t (fun g => total W fun ρ => f (set p g ρ)) ars 0)
      unfold flip; rw [set_same, set_set]
    · refine congrArg List.sum (List.map_congr_left fun g _ => ?_)
      refine Eq.trans (total_congr fun ρ _ => ?_) (total_flip p t hW.2 fun ρ => f (set q g ρ))
      show f (set p (flipT t (set q g ρ p)) (set q g ρ)) = f (set q g (set p (flipT t (ρ p)) ρ))
      rw [set_other h, set_comm h]

/-! ## Assignments as valuations -/

/-- **The library's reading of an assignment.** An argument that isn't there reads as `0`. -/
def val (ρ : Assign) : Valuation
  | .prog p => ρ p
  | .arg t i => (nth (val ρ i).args t).getD (bitT 0)

theorem nth_get {γ : Type} : ∀ {l : List γ} {t : Nat} (h : t < l.length), nth l t = some l[t]
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: l, _ + 1, h => nth_get (l := l) (Nat.lt_of_succ_lt_succ h)

theorem val_coherent (ρ : Assign) : Coherent (val ρ) := fun _ _ h => by
  show _ = (nth (val ρ _).args _).getD (bitT 0)
  rw [nth_get h]; rfl

/-- **The restriction to what is there.** Any coherent valuation, whatever it says about the arguments of constructors that
weren't taken, agrees with the assignment of its values on every ID that is defined. -/
theorem restrict_val {σ : Valuation} (hσ : Coherent σ) : ∀ {i : ID}, Defined σ i → val (fun p => σ (.prog p)) i = σ i
  | .prog _, _ => rfl
  | .arg _ _, ⟨hi, ht⟩ => by
    show (nth (val _ _).args _).getD (bitT 0) = _
    rw [restrict_val hσ hi, nth_get ht]; exact hσ _ _ ht

/-! ## IDs of a world -/

/-- **The choices that a world lists, and the bits below them**, each with the arities of its constructors. -/
inductive At (W : World) : ID → List Nat → Prop
  | root {p : Supply} {ars : List Nat} : (p, ars) ∈ W → At W (.prog p) ars
  | field {p : Supply} {ars : List Nat} {t k a : Nat} : (p, ars) ∈ W → nth ars k = some a → t < a →
      At W (.arg t (.prog p)) [0, 0]

/-- A choice whose constructors have no arguments. -/
def Flat (ars : List Nat) : Prop := ∀ k a, nth ars k = some a → a = 0

theorem flat_bit : Flat [0, 0]
  | 0, _, h => by cases h; rfl
  | 1, _, h => by cases h; rfl

theorem shape_unique {p : Supply} {ars ars' : List Nat} : ∀ {W : World}, (W.map Prod.fst).Nodup → (p, ars) ∈ W →
    (p, ars') ∈ W → ars = ars'
  | [], _, h, _ => nomatch h
  | e :: W, hW, h, h' => by
    rw [List.map_cons, List.nodup_cons] at hW
    rcases List.mem_cons.mp h with e₁ | h₁ <;> rcases List.mem_cons.mp h' with e₂ | h₂
    · exact congrArg Prod.snd (e₁.trans e₂.symm)
    · exact (hW.1 (e₁ ▸ List.mem_map_of_mem (f := Prod.fst) (a := (p, ars')) h₂)).elim
    · exact (hW.1 (e₂ ▸ List.mem_map_of_mem (f := Prod.fst) (a := (p, ars)) h₁)).elim
    · exact shape_unique hW.2 h₁ h₂

/-- The arities of an ID are those of the world. -/
theorem At.unique {W : World} (hW : (W.map Prod.fst).Nodup) {i : ID} {ars ars' : List Nat} (h : At W i ars) (h' : At W i ars') :
    ars = ars' := by
  cases h with
  | root h => cases h' with | root h' => exact shape_unique hW h h'
  | field => cases h' with | field => rfl

/-- **An assignment is well-typed**: each ID of the world has one of its values. -/
theorem val_mem {W : World} (hW : (W.map Prod.fst).Nodup) {ρ : Assign} (hρ : ρ ∈ all W) {i : ID} {ars : List Nat}
    (h : At W i ars) : val ρ i ∈ vals ars := by
  cases h with
  | root h => exact all_mem hW hρ h
  | @field p ars t k a h =>
    obtain ⟨k, a, l, _, hl, e⟩ := vals_mem (all_mem hW hρ h)
    show (nth (ρ p).args t).getD (bitT 0) ∈ [bitT 0, bitT 1]
    rw [e]
    show (nth l t).getD (bitT 0) ∈ _
    cases hn : nth l t with
    | none => exact List.mem_cons_self
    | some x =>
      have : ∀ {l : List GTerm} {t : Nat}, nth l t = some x → x ∈ l := by
        intro l
        induction l with
        | nil => exact fun h => nomatch h
        | cons y l ih => exact fun {t} h => match t, h with
          | 0, h => by cases h; exact List.mem_cons_self
          | _ + 1, h => List.mem_cons_of_mem _ (ih h)
      rcases (bitLists_mem hl).2 x (this hn) with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

/-- The place of an ID, or of the ID that it is an argument of. -/
def place : ID → Supply
  | .prog p => p
  | .arg _ i => place i

theorem val_set {p : Supply} (g : GTerm) (ρ : Assign) : ∀ {i : ID}, place i ≠ p → val (set p g ρ) i = val ρ i
  | .prog _, h => set_other h _ _
  | .arg _ i, h => by
    show (nth (val _ i).args _).getD _ = _
    rw [val_set g ρ (i := i) h]; rfl

/-! ## Paths -/

/-- **A map over a world**: each entry decides a constructor that its ID has, or makes the ID equal to another one of the same
arities. The IDs are those of the world and the bits below them. -/
def Linked (W : World) (D : DecisionMap) : Prop := ∀ e ∈ D, ∃ ars, At W e.1 ars ∧
  ((∃ k a, e.2 = .ctor k a ∧ nth ars k = some a) ∨ ∃ j, e.2 = .alias j ∧ At W j ars)

/-- The completions of a path. -/
def region (W : World) (D : DecisionMap) : Nat := (all W).countP fun ρ => satB (val ρ) D

/-- A factor 2 for each of the first `a` bits below `p` without an entry. -/
def openBits (D : DecisionMap) (p : Supply) : Nat → Nat
  | 0 => 1
  | a + 1 => openBits D p a * if (D.lookup (.arg a (.prog p))).isSome then 1 else 2

/-- The factor of one choice. -/
def factor (D : DecisionMap) (p : Supply) (ars : List Nat) : Nat := match D.lookup (.prog p) with
  | none => size ars
  | some (.ctor _ a) => openBits D p a
  | some (.alias _) => 1

/-- **The share of a path**: a product over the choices of the world. -/
def share : World → DecisionMap → Nat
  | [], _ => 1
  | (p, ars) :: W, D => factor D p ars * share W D

theorem share_congr {D E : DecisionMap} : ∀ {W : World}, (∀ e ∈ W, factor D e.1 e.2 = factor E e.1 e.2) → share W D = share W E
  | [], _ => rfl
  | e :: W, h => by
    simp only [share]
    rw [h e List.mem_cons_self, share_congr fun e he => h e (List.mem_cons_of_mem _ he)]

/-- Two shares that differ in one factor. -/
theorem share_at {D E : DecisionMap} {p : Supply} {ars : List Nat} {x y : Nat} : ∀ {W : World}, (W.map Prod.fst).Nodup →
    (p, ars) ∈ W → (∀ q ars', q ≠ p → factor D q ars' = factor E q ars') → x * factor D p ars = y * factor E p ars →
    x * share W D = y * share W E
  | [], _, h, _, _ => nomatch h
  | (q, ars') :: W, hW, h, hs, hf => by
    rw [List.map_cons, List.nodup_cons] at hW
    simp only [share]
    rcases List.mem_cons.mp h with e | h
    · cases e
      rw [← Nat.mul_assoc, hf, Nat.mul_assoc]
      refine congrArg (fun z => y * (factor E p ars * z)) (share_congr fun e he => hs _ _ fun h => ?_)
      exact hW.1 (h ▸ key_mem (ars := e.2) he)
    · have hq : q ≠ p := fun e => hW.1 (e ▸ key_mem h)
      rw [hs q ars' hq, Nat.mul_left_comm, share_at hW.2 h hs hf, Nat.mul_left_comm]

theorem openBits_congr {D E : DecisionMap} {p : Supply} : ∀ {a : Nat},
    (∀ t, t < a → (D.lookup (.arg t (.prog p))).isSome = (E.lookup (.arg t (.prog p))).isSome) → openBits D p a = openBits E p a
  | 0, _ => rfl
  | a + 1, h => by
    simp only [openBits]
    rw [h a (Nat.lt_succ_self a), openBits_congr fun t ht => h t (Nat.lt_succ_of_lt ht)]

theorem openBits_none {D : DecisionMap} {p : Supply} (h : ∀ t, D.lookup (.arg t (.prog p)) = none) : ∀ a, openBits D p a = 2 ^ a
  | 0 => rfl
  | a + 1 => by simp only [openBits]; rw [openBits_none h a, h a, Nat.pow_succ]; rfl

/-- An entry for one bit halves the factor. -/
theorem openBits_entry {D E : DecisionMap} {p : Supply} {t : Nat} (h₁ : (D.lookup (.arg t (.prog p))).isSome = true)
    (h₂ : (E.lookup (.arg t (.prog p))).isSome = false)
    (hs : ∀ t', t' ≠ t → (D.lookup (.arg t' (.prog p))).isSome = (E.lookup (.arg t' (.prog p))).isSome) :
    ∀ {a : Nat}, t < a → 2 * openBits D p a = openBits E p a
  | 0, h => absurd h (Nat.not_lt_zero _)
  | a + 1, h => by
    simp only [openBits]
    by_cases e : t = a
    · subst e
      rw [h₁, h₂, openBits_congr fun t' ht' => hs t' (Nat.ne_of_lt ht'), ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
        Nat.mul_one, Nat.mul_comm]
    · rw [hs a fun h => e h.symm, ← Nat.mul_assoc, openBits_entry h₁ h₂ hs (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) e)]

end Cleap.REP37
