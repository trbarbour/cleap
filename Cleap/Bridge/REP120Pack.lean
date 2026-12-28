import Cleap.Bridge.REP94Faces
import Cleap.Bridge.REP94Marks
import Cleap.Bridge.REP112Weigh

/-!
# Cleap.Bridge.REP120Pack: several sets of weights checked at once (step REP120)

doc/TASK-LEAN-AFTER-1147.md; doc/DESIGN.md D24, D33, Q22. Step REP112's pruning rule needs weights. Here many sets of
weights are packed in one number for each demand, a digit for each set, and all are added at once. The fields are the
numbers `0` to `6`.

* `dig`: a digit of a number to the base `2 ^ 32`. **`dig_sum`**: the digits of a sum are the sums of the digits, as long as
  these are small.
* `Trie`: a number for each word. One of them, `t`, is for the demands, where the word `m :: u` is the demand `u` of the field
  `m`. The other one, `u`, is for the tails.
* `pay`: the packed weights of all seven demands of a tail. **`pay_weigh`**: its digits are the weights of step REP112, with
  `229376` added. `packed`, **`packed_sum`**: the same for a list of tails. `burden`, **`burden_load`**: for all demands.
* **`tally_iff`**: one way through `t` finds the sum of its numbers, and that their digits are small.
* **`sync_iff`**: one way through `u`, with seven places in `t` moving along, finds that `u` has what each tail weighs.
* **`bounds_iff`**: one way through `u` finds that all tails with some fields weigh at most `0` and at least `- s`, for each set.
* **`Books`**, `books_of`, `Books.bound`, `Books.heavy`: these checks together, as the pruning rule needs them.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Rest.Pack

open Cleap.Trace.Obs.FieldsEnv.Absent (Word Upto upto era era_eq and_iff beq_iff)

/-! ## Digits -/

/-- The base. -/
def base : Nat := 4294967296

/-- The digit number `j`. -/
def dig (j n : Nat) : Nat := Nat.mod (Nat.div n (Nat.pow base j)) base

theorem dig_zero (n : Nat) : dig 0 n = n % base := congrArg (· % base) (Nat.div_one n)

theorem dig_succ (j n : Nat) : dig (j + 1) n = dig j (n / base) := by
  show n / base ^ (j + 1) % base = n / base / base ^ j % base
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

/-- **Digits add up**, if no digit up to this one gets too large. -/
theorem dig_add : ∀ {j a b : Nat}, (∀ i ≤ j, dig i a + dig i b < base) → dig j (a + b) = dig j a + dig j b
  | 0, a, b, h => by
    have := h 0 (Nat.le_refl 0)
    rw [dig_zero, dig_zero] at this ⊢
    rw [dig_zero, Nat.add_mod, Nat.mod_eq_of_lt this]
  | j + 1, a, b, h => by
    have h₀ := h 0 (Nat.zero_le _)
    rw [dig_zero, dig_zero] at h₀
    have e : (a + b) / base = a / base + b / base := by unfold base at h₀ ⊢; omega
    rw [dig_succ, dig_succ, dig_succ, e]
    exact dig_add fun i hi => by
      have := h (i + 1) (Nat.succ_le_succ hi)
      rwa [dig_succ, dig_succ] at this

/-! ## Sums of numbers -/

/-- The sum of `f` over a list. -/
def sum {β : Type} (f : β → Nat) : List β → Nat
  | [] => 0
  | x :: l => Nat.add (f x) (sum f l)

variable {β γ : Type}

theorem sum_le {f : β → Nat} {c : Nat} : ∀ {l : List β}, (∀ x ∈ l, f x ≤ c) → sum f l ≤ l.length * c
  | [], _ => Nat.zero_le _
  | x :: l, h => by
    show f x + sum f l ≤ (l.length + 1) * c
    rw [Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (sum_le fun y hy => h y (List.mem_cons_of_mem _ hy)) (h x List.mem_cons_self)

/-- **The digits of a sum**, if there are not too many terms with digits up to `c`. -/
theorem dig_sum {f : β → Nat} {c j : Nat} : ∀ {l : List β}, l.length * c < base → (∀ x ∈ l, ∀ i ≤ j, dig i (f x) ≤ c) →
    dig j (sum f l) = sum (fun x => dig j (f x)) l
  | [], _, _ => by
    show 0 / base ^ j % base = 0
    rw [Nat.zero_div, Nat.zero_mod]
  | x :: l, hl, h => by
    have hl' : l.length * c + c < base := Nat.succ_mul l.length c ▸ hl
    have ht : ∀ y ∈ l, ∀ i ≤ j, dig i (f y) ≤ c := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have ih : ∀ i ≤ j, dig i (sum f l) = sum (fun x => dig i (f x)) l := fun i hi =>
      dig_sum (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hl') fun y hy k hk => ht y hy k (Nat.le_trans hk hi)
    show dig j (f x + sum f l) = dig j (f x) + sum _ l
    rw [dig_add, ih j (Nat.le_refl j)]
    intro i hi
    rw [ih i hi, Nat.add_comm]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (sum_le fun y hy => ht y hy i hi) (h x List.mem_cons_self i hi)) hl'

theorem sum_int {f : β → Nat} {g : β → Int} {z : Int} : ∀ {l : List β}, (∀ x ∈ l, (f x : Int) = g x + z) →
    (sum f l : Int) = total g l + z * l.length
  | [], _ => by show (0 : Int) = 0 + z * 0; omega
  | x :: l, h => by
    have ih := sum_int fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    show ((f x + sum f l : Nat) : Int) = g x + total g l + z * ((l.length + 1 : Nat) : Int)
    rw [Int.natCast_add, Int.natCast_add, Int.mul_add]
    omega

/-! ## Bits of digits -/

theorem base_pow (j : Nat) : Nat.pow base j = 2 ^ (32 * j) := (Nat.pow_mul 2 32 j).symm

/-- The bits of a digit. -/
theorem bit_dig {j n i : Nat} (hi : i < 32) : (dig j n).testBit i = n.testBit (32 * j + i) := by
  show (n / Nat.pow base j % 2 ^ 32).testBit i = _
  rw [base_pow, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm]

theorem dig_lt (j n : Nat) : dig j n < 2 ^ 32 := Nat.mod_lt _ (by decide)

/-- A digit whose bits from `k` on are `0`. -/
theorem dig_small {j n k : Nat} (h : ∀ i < 32, k ≤ i → n.testBit (32 * j + i) = false) : dig j n < 2 ^ k :=
  Nat.lt_pow_two_of_testBit _ fun i hk => by
    by_cases hi : i < 32
    · rw [bit_dig hi]; exact h i hi hk
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (dig_lt j n) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))

/-! ## A number for each word -/

/-- A first letter with its number, the words that go on, and the other first letters. -/
inductive Trie where
  | nil : Trie
  | node : Nat → Nat → Trie → Trie → Trie
deriving Inhabited

namespace Trie

/-- The number of a word, or `d` if it has none. -/
def find (d : Nat) : Trie → Word → Nat
  | .nil, _ => d
  | .node _ _ _ _, [] => d
  | .node x n kids next, y :: w => bif Nat.beq x y then (match w with
      | [] => n
      | z :: w => kids.find d (z :: w)) else next.find d (y :: w)

/-- The words that go on after some letters. -/
def sub : Trie → Word → Trie
  | t, [] => t
  | .nil, _ :: _ => .nil
  | .node x _ kids next, y :: w => bif Nat.beq x y then kids.sub w else next.sub (y :: w)

variable {d x y n : Nat} {kids next : Trie} {w : Word}

theorem find_one : (node x n kids next).find d [x] = n := by
  unfold find; rw [beq_iff.mpr rfl]; rfl

theorem find_more : (node x n kids next).find d (x :: y :: w) = kids.find d (y :: w) := by
  show (bif Nat.beq x x then _ else _) = _
  rw [beq_iff.mpr rfl]; rfl

theorem find_next (h : x ≠ y) : (node x n kids next).find d (y :: w) = next.find d (y :: w) := by
  show (bif Nat.beq x y then _ else _) = _
  rw [Bool.eq_false_iff.mpr fun e => h (beq_iff.mp e)]; rfl

theorem find_nil : ∀ t : Trie, t.find d [] = d
  | .nil => rfl
  | .node .. => rfl

theorem sub_nil : ∀ p : Word, Trie.nil.sub p = .nil
  | [] => rfl
  | _ :: _ => rfl

/-- Words are looked up from the front. -/
theorem find_sub (d : Nat) : ∀ (t : Trie) (p : Word) (y : Nat) (w : Word), t.find d (p ++ y :: w) = (t.sub p).find d (y :: w)
  | t, [], _, _ => by unfold sub; cases t <;> rfl
  | .nil, _ :: _, _, _ => rfl
  | .node x n kids next, z :: p, y, w => by
    by_cases e : x = z
    · subst e
      rw [sub.eq_3, beq_iff.mpr rfl]
      show _ = (kids.sub p).find d (y :: w)
      rw [← find_sub d kids p y w]
      cases p <;> exact find_more
    · rw [sub.eq_3, (Bool.eq_false_iff.mpr fun e' => e (beq_iff.mp e'))]
      exact (find_next e).trans (find_sub d next (z :: p) y w)

end Trie

/-! ## Going through all words

The kernel is fast if there is always one next step and all numbers are worked out at once. So the checks below are given
what comes after them, `k`, and are written with recursors. -/

/-- Work out a number, and go on. -/
@[reducible] noncomputable def force {δ : Type} (n : Nat) (f : Nat → δ) : δ := Nat.casesOn n (f 0) fun n => f (Nat.succ n)

theorem force_eq {δ : Type} (n : Nat) (f : Nat → δ) : force n f = f n := by cases n <;> rfl

/-- All lists without repetitions, in the order of `seqs`. The kernel is faster with this one. -/
def lists : Nat → List Nat → List Word
  | 0, _ => [[]]
  | n + 1, xs => [] :: xs.flatMap fun x => (lists n (era x xs)).map (x :: ·)

/-- The words that begin with a letter of `R` and go on with others of `xs`. -/
def level (n : Nat) (xs R : Word) : List Word := R.flatMap fun x => (lists n (era x xs)).map (x :: ·)

theorem mem_level {n : Nat} {xs R z : Word} : z ∈ level n xs R ↔ ∃ x ∈ R, ∃ w ∈ lists n (era x xs), x :: w = z := by
  rw [level, List.mem_flatMap]
  exact exists_congr fun x => and_congr Iff.rfl List.mem_map

theorem era_less {x : Nat} {xs : Word} (hn : xs.Nodup) (hx : x ∈ xs) {n : Nat} (h : xs.length ≤ n + 1) :
    (era x xs).Nodup ∧ (era x xs).length ≤ n := by
  rw [era_eq]
  exact ⟨without_nodup hn, by have := without_length hn hx; omega⟩

/-- The words of a trie: each letter of `R` in turn, and after it the others of `xs`. All have digits below `2 ^ 16`, by
the number `mask`, and the sum `a` goes on to `k`. -/
noncomputable def tally (mask : Nat) (t : Trie) : Word → Word → Nat → (Nat → Bool) → Bool := Trie.rec
  (fun _ R a k => List.casesOn R (k a) fun _ _ => false)
  (fun x n _ _ ihk ihn xs R a k => List.casesOn R false fun y R => Bool.rec false (Bool.rec false
    (force (Nat.add a n) fun a => ihk (era x xs) (era x xs) a fun a => ihn xs R a k)
    (Nat.beq (Nat.land n mask) 0)) (Nat.beq x y)) t

/-- With enough steps `lists` has the empty word, and those that begin with one of the letters. -/
theorem lists_level : ∀ {n : Nat} {ys : Word}, ys.length ≤ n → lists n ys = [] :: level (n - 1) ys ys
  | 0, ys, h => by cases List.length_eq_zero_iff.mp (Nat.le_zero.mp h); rfl
  | _ + 1, _, _ => rfl

theorem sum_cons {β : Type} {f : β → Nat} {x : β} {l : List β} : sum f (x :: l) = f x + sum f l := rfl

theorem sum_append {β : Type} {f : β → Nat} : ∀ {l k : List β}, sum f (l ++ k) = sum f l + sum f k
  | [], _ => (Nat.zero_add _).symm
  | x :: l, k => by
    show f x + sum f (l ++ k) = f x + sum f l + sum f k
    rw [sum_append, Nat.add_assoc]

theorem sum_map {β γ : Type} {f : β → Nat} {h : γ → β} : ∀ {l : List γ}, sum f (l.map h) = sum (fun x => f (h x)) l
  | [] => rfl
  | x :: _ => congrArg (f (h x) + ·) sum_map

theorem sum_congr {β : Type} {f g : β → Nat} : ∀ {l : List β}, (∀ x ∈ l, f x = g x) → sum f l = sum g l
  | [], _ => rfl
  | x :: l, h => by
    show f x + sum f l = g x + sum g l
    rw [h x List.mem_cons_self, sum_congr fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- What a node of a trie stands for: its own word, those that go on, and those with another first letter. -/
theorem find_level {n x v : Nat} {xs R z : Word} {kids next : Trie} (hR : (x :: R).Nodup) (h : (era x xs).length ≤ n)
    (hz : z ∈ level n xs (x :: R)) : z = [x] ∨ (∃ y w, y :: w ∈ level (n - 1) (era x xs) (era x xs) ∧ z = x :: y :: w ∧
      ∀ d, (Trie.node x v kids next).find d z = kids.find d (y :: w)) ∨
      z ∈ level n xs R ∧ ∃ y w, z = y :: w ∧ x ≠ y ∧ ∀ d, (Trie.node x v kids next).find d z = next.find d z := by
  obtain ⟨y, hy, w, hw, rfl⟩ := mem_level.mp hz
  rcases List.mem_cons.mp hy with rfl | hy
  · rw [lists_level h] at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inl rfl
    · obtain ⟨u, _, w', _, rfl⟩ := mem_level.mp hw
      exact .inr (.inl ⟨u, w', hw, rfl, fun _ => Trie.find_more⟩)
  · have ne : x ≠ y := fun e => (List.nodup_cons.mp hR).1 (e ▸ hy)
    exact .inr (.inr ⟨mem_level.mpr ⟨y, hy, w, hw, rfl⟩, y, w, rfl, ne, fun _ => Trie.find_next ne⟩)

/-- **What `tally` finds**: small digits, and the sum over all words. -/
theorem tally_iff {mask : Nat} : ∀ {t : Trie} {n a : Nat} {xs R : Word} {k : Nat → Bool}, xs.Nodup → xs.length ≤ n + 1 →
    R.Nodup → (∀ x ∈ R, x ∈ xs) → tally mask t xs R a k = true →
      (∀ w, t.find 0 w = 0 ∨ Nat.land (t.find 0 w) mask = 0) ∧ k (a + sum (t.find 0) (level n xs R)) = true
  | .nil, _, _, _, [], _, _, _, _, _, h => ⟨fun _ => .inl rfl, h⟩
  | .nil, _, _, _, _ :: _, _, _, _, _, _, h => nomatch h
  | .node _ _ _ _, _, _, _, [], _, _, _, _, _, h => nomatch h
  | .node x v kids next, n, a, xs, y :: R, k, hn, hl, hR, hs, h => by
    replace h : (Bool.rec false (Bool.rec false (force (Nat.add a v) fun a => tally mask kids (era x xs) (era x xs) a fun a =>
      tally mask next xs R a k) (Nat.beq (Nat.land v mask) 0)) (Nat.beq x y) : Bool) = true := h
    cases e₁ : Nat.beq x y with
    | false => rw [e₁] at h; cases h
    | true =>
    cases e₂ : Nat.beq (Nat.land v mask) 0 with
    | false => rw [e₁, e₂] at h; cases h
    | true =>
    rw [e₁, e₂] at h
    replace h := (force_eq _ _).symm.trans h
    cases beq_iff.mp e₁
    obtain ⟨n₁, l₁⟩ := era_less hn (hs x List.mem_cons_self) hl
    obtain ⟨s₁, h⟩ := tally_iff (n := n - 1) n₁ (by omega) n₁ (fun _ h => h) h
    obtain ⟨s₂, h⟩ := tally_iff (n := n) hn hl (List.nodup_cons.mp hR).2 (fun z hz => hs z (List.mem_cons_of_mem _ hz)) h
    refine ⟨fun w => ?_, ?_⟩
    · match w with
      | [] => exact .inl rfl
      | z :: w =>
        by_cases e : x = z
        · subst e
          match w with
          | [] => rw [Trie.find_one]; exact .inr (beq_iff.mp e₂)
          | _ :: _ => rw [Trie.find_more]; exact s₁ _
        · rw [Trie.find_next e]; exact s₂ _
    · have e : sum ((Trie.node x v kids next).find 0) (level n xs (x :: R)) = v +
          sum (kids.find 0) (level (n - 1) (era x xs) (era x xs)) + sum (next.find 0) (level n xs R) := by
        show sum _ ((lists n (era x xs)).map (x :: ·) ++ level n xs R) = _
        rw [sum_append, lists_level l₁, List.map_cons, sum_cons, sum_map]
        refine congr (congrArg _ (congr (congrArg _ Trie.find_one) (sum_congr fun w hw => ?_))) (sum_congr fun w hw => ?_)
        · obtain ⟨_, _, _, _, rfl⟩ := mem_level.mp hw
          exact Trie.find_more
        · obtain ⟨z, hz, _, _, rfl⟩ := mem_level.mp hw
          exact Trie.find_next fun e => (List.nodup_cons.mp hR).1 (e ▸ hz)
      rw [e, ← Nat.add_assoc, ← Nat.add_assoc]
      exact h

/-! ## Packed weights -/

/-- What is added to each weight. -/
def zero : Nat := 32768

/-- The weight number `j` of a demand. -/
def weight (y : Word → Nat) (j m : Nat) (u : Word) : Int := (dig j (y (m :: u)) : Int) - 32768

/-- All demands of a tail, packed. -/
def pay (y : Word → Nat) (v : Word) : Nat := sum (fun m => y (m :: era m v)) (Upto 6)

/-- The digits are small. -/
def Small (y : Word → Nat) (c : Nat) : Prop := ∀ m ∈ Upto 6, ∀ u, ∀ j < c, dig j (y (m :: u)) ≤ 65535

theorem small_of {t : Trie} {mask c : Nat} (hm : ∀ j < c, ∀ i < 32, 16 ≤ i → mask.testBit (32 * j + i) = true)
    (h : ∀ m ∈ Upto 6, ∀ u, t.find 0 (m :: u) = 0 ∨ Nat.land (t.find 0 (m :: u)) mask = 0) :
    Small (t.find 0) c := fun m hm₆ u j hj => by
  refine Nat.le_of_lt_succ (dig_small (k := 16) fun i hi hk => ?_)
  rcases h m hm₆ u with h | h
  · rw [h, Nat.zero_testBit]
  · have := congrArg (Nat.testBit · (32 * j + i)) h
    have e : (t.find 0 (m :: u) &&& mask).testBit (32 * j + i) = false := this.trans (Nat.zero_testBit _)
    rwa [Nat.testBit_and, hm j hj i hi hk, Bool.and_true] at e

variable {y : Word → Nat} {c j : Nat}

/-- One tail: at most seven digits are added. -/
theorem pay_dig (S : Small y c) (hj : j < c) (v : Word) :
    dig j (pay y v) = sum (fun m => dig j (y (m :: era m v))) (Upto 6) :=
  dig_sum (c := 65535) (by decide) fun m hm i hi => S m hm _ i (Nat.lt_of_le_of_lt hi hj)

/-- **A digit of a tail** is its weight for this set, with `7 * zero` added. -/
theorem pay_weigh (S : Small y c) (hj : j < c) (v : Word) :
    (dig j (pay y v) : Int) = weigh (weight y j) (Upto 6) v + 229376 := by
  rw [pay_dig S hj]
  refine (sum_int (g := fun m => weight y j m (without m v)) (z := 32768) fun m _ => ?_).trans rfl
  show (dig j (y (m :: era m v)) : Int) = dig j (y (m :: without m v)) - 32768 + 32768
  rw [era_eq]; omega

theorem pay_small (S : Small y c) (hj : j < c) (v : Word) : dig j (pay y v) ≤ 458745 := by
  rw [pay_dig S hj]
  exact sum_le (l := Upto 6) (c := 65535) fun m hm => S m hm _ j hj

/-- Some tails. -/
def packed (y : Word → Nat) (l : List Word) : Nat := sum (pay y) l

theorem packed_sum (S : Small y c) (hj : j < c) {l : List Word} (hl : l.length ≤ 9000) :
    (dig j (packed y l) : Int) = total (weigh (weight y j) (Upto 6)) l + 229376 * l.length := by
  rw [packed, dig_sum (c := 458745) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hl) (by decide)) fun v _ i hi =>
    pay_small S (Nat.lt_of_le_of_lt hi hj) v]
  exact sum_int fun v _ => pay_weigh S hj v

theorem seqs_filter (x : Nat) (xs : List Nat) : ∀ n : Nat, (seqs xs n).filter (fun l => !decide (x ∈ l)) = seqs (without x xs) n
  | 0 => rfl
  | n + 1 => by
    unfold seqs
    rw [List.filter_cons]
    refine congrArg ([] :: ·) ?_
    rw [List.filter_flatMap]
    generalize hF : (fun z : Nat => (((seqs xs n).filter fun l => !decide (z ∈ l)).map (z :: ·)).filter fun l => !decide (x ∈ l)) = F
    have go : ∀ l : List Nat, l.flatMap F = (without x l).flatMap fun z =>
        ((seqs (without x xs) n).filter fun l => !decide (z ∈ l)).map (z :: ·) := by
      intro l
      induction l with
      | nil => rfl
      | cons z l ih =>
        rw [List.flatMap_cons, ih, ← hF]
        by_cases e : z = x
        · subst e
          rw [without_same]
          refine congrArg (· ++ _) (Extra.filter_no fun v hv => ?_)
          obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
          rw [decide_eq_true (List.mem_cons_self : z ∈ z :: u)]; decide
        · rw [without_other e, List.flatMap_cons]
          refine congrArg (· ++ _) ?_
          show (List.map _ _).filter _ = _
          rw [List.filter_map, ← seqs_filter x xs n, List.filter_filter, List.filter_filter]
          refine congrArg (List.map _) (List.filter_congr fun u _ => ?_)
          have : decide (x ∈ z :: u) = decide (x ∈ u) := decide_eq_decide.mpr
            ⟨fun h => (List.mem_cons.mp h).resolve_left (Ne.symm e), List.mem_cons_of_mem _⟩
          show (!decide (x ∈ z :: u) && _) = _
          rw [this, Bool.and_comm]
    exact go xs

theorem lists_eq : ∀ (n : Nat) (xs : List Nat), lists n xs = seqs xs n
  | 0, _ => rfl
  | n + 1, xs => by
    unfold lists seqs
    refine congrArg ([] :: ·) (congrArg (List.flatMap · xs) (funext fun x => ?_))
    rw [era_eq, lists_eq n, ← seqs_filter]

/-- The demands, listed. -/
def every : List Word := level 7 (Upto 6) (Upto 6)

theorem every_eq : every = (Upto 6).flatMap fun m => (Extra.targets (Upto 6) m).map (m :: ·) := by
  unfold every level
  refine congrArg (List.flatMap · (Upto 6)) (funext fun m => ?_)
  rw [lists_eq, era_eq]; rfl

/-- All demands, packed. -/
def burden (y : Word → Nat) : Nat := sum y every

theorem total_flat {f : β → Int} {g : γ → List β} : ∀ {l : List γ}, total f (l.flatMap g) = total (fun x => total f (g x)) l
  | [] => rfl
  | x :: l => by
    rw [List.flatMap_cons, total_append, total_flat]; rfl

theorem every_length : every.length = 13699 := by decide +kernel

/-- **The digits of all demands**: what they weigh in this set. -/
theorem burden_load (S : Small y c) (hj : j < c) : (dig j (burden y) : Int) = load (weight y j) (Upto 6) + 448888832 := by
  rw [burden, dig_sum (c := 65535) (by rw [every_length]; decide) fun w hw i hi => by
    obtain ⟨m, hm, _, _, rfl⟩ := mem_level.mp hw
    exact S m hm _ i (Nat.lt_of_le_of_lt hi hj)]
  have h : ∀ w ∈ every, (dig j (y w) : Int) = (match w with | [] => 0 | m :: u => weight y j m u) + 32768 := fun w hw => by
    obtain ⟨m, _, hw⟩ := List.mem_flatMap.mp (every_eq ▸ hw)
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
    show (dig j (y (m :: u)) : Int) = dig j (y (m :: u)) - 32768 + 32768
    omega
  rw [sum_int h, every_length]
  refine congrArg (· + (448888832 : Int)) ?_
  rw [every_eq]
  unfold load
  rw [total_flat]
  exact total_congr fun m _ => total_map

/-! ## All tails, added up -/

theorem era_in {m y : Nat} {w : Word} (e : Nat.beq y m = true) : era m (y :: w) = era m w := by
  show (bif Nat.beq y m then _ else _) = _
  rw [e]; rfl

theorem era_out {m y : Nat} {w : Word} (e : Nat.beq y m = false) : era m (y :: w) = y :: era m w := by
  show (bif Nat.beq y m then _ else _) = _
  rw [e]; rfl

/-- For one field `m`, with some letters read already: the number for no further letter, the words that can go on, and
those of them that don't begin with a letter that has been looked at. -/
inductive St where
  | mk : Nat → Nat → Trie → Trie → St

/-- The number of a word that goes on. -/
def St.at (d : Nat) : St → Word → Nat
  | .mk _ v _ _, [] => v
  | .mk m v start now, x :: z => bif Nat.beq x m then (match era m z with
      | [] => v
      | y :: w => start.find d (y :: w)) else now.find d (x :: era m z)

theorem St.at_cons {d m v x : Nat} {start now : Trie} {z : Word} : (St.mk m v start now).at d (x :: z) =
    bif Nat.beq x m then (match era m z with
      | [] => v
      | y :: w => start.find d (y :: w)) else now.find d (x :: era m z) := rfl

/-- One letter for all fields: the sum `a`, the states `ks` after it, and the states `ns` for the other letters. -/
noncomputable def pop (x : Nat) (S : List St) : Nat → List St → List St → (Nat → List St → List St → Bool) → Bool :=
  List.rec (fun a ks ns k => k a ks ns) (fun s _ ih a ks ns k => St.casesOn s fun m v start now => Bool.rec
    (Trie.casesOn now false fun y n kids next => Bool.rec false
      (force (Nat.add a n) fun a => ih a (.mk m n kids kids :: ks) (.mk m v start next :: ns) k) (Nat.beq y x))
    (force (Nat.add a v) fun a => ih a (.mk m v start start :: ks) (.mk m v start now :: ns) k) (Nat.beq x m)) S

/-- What a letter does to a state: `s₁` after it and `s₂` for the other letters. -/
def Goes (x : Nat) (s : St) (n : Nat) (s₁ s₂ : St) : Prop := (∀ d, s.at d [x] = n) ∧
  (∀ d y w, x ∉ y :: w → s₁.at d (y :: w) = s.at d (x :: y :: w)) ∧ ∀ d y w, x ≠ y → s₂.at d (y :: w) = s.at d (y :: w)

/-- What `pop` does: it goes on with the sum over all states, and with the states after `x` and for the other letters. -/
def Popped (x : Nat) (S : List St) (a : Nat) (ks ns : List St) (k : Nat → List St → List St → Bool) : Prop :=
  ∃ (b : Nat) (ks' ns' : List St), k (a + b) ks' ns' = true ∧ (∀ d, b = sum (St.at d · [x]) S) ∧
    (∀ d y w, x ∉ y :: w → sum (St.at d · (y :: w)) ks' = sum (St.at d · (x :: y :: w)) S + sum (St.at d · (y :: w)) ks) ∧
    ∀ d y w, x ≠ y → sum (St.at d · (y :: w)) ns' = sum (St.at d · (y :: w)) S + sum (St.at d · (y :: w)) ns

theorem pop_iff {x : Nat} : ∀ {S : List St} {a : Nat} {ks ns : List St} {k : Nat → List St → List St → Bool},
    pop x S a ks ns k = true → Popped x S a ks ns k
  | [], a, ks, ns, k, h => ⟨0, ks, ns, h, fun _ => rfl,
    fun _ _ _ _ => (Nat.zero_add _).symm, fun _ _ _ _ => (Nat.zero_add _).symm⟩
  | .mk m v start now :: S, a, ks, ns, k, h => by
    -- one state, whichever way it goes
    have one {n : Nat} {s₁ s₂ : St} (g : Goes x (.mk m v start now) n s₁ s₂)
        (h : pop x S (a + n) (s₁ :: ks) (s₂ :: ns) k = true) : Popped x (.mk m v start now :: S) a ks ns k := by
      obtain ⟨b, ks', ns', h, hb, h₁, h₂⟩ := pop_iff h
      refine ⟨n + b, ks', ns', by rwa [← Nat.add_assoc], fun d => ?_, fun d y w hx => ?_, fun d y w hx => ?_⟩
      · show n + b = St.at d _ [x] + sum _ S
        rw [g.1 d, hb d]
      · rw [h₁ d y w hx]
        show _ + (St.at d s₁ (y :: w) + _) = St.at d _ _ + sum _ S + _
        rw [g.2.1 d y w hx]; omega
      · rw [h₂ d y w hx]
        show _ + (St.at d s₂ (y :: w) + _) = St.at d _ _ + sum _ S + _
        rw [g.2.2 d y w hx]; omega
    replace h : (Bool.rec (Trie.casesOn now false fun y n kids next => Bool.rec false
      (force (Nat.add a n) fun a => pop x S a (.mk m n kids kids :: ks) (.mk m v start next :: ns) k) (Nat.beq y x))
      (force (Nat.add a v) fun a => pop x S a (.mk m v start start :: ks) (.mk m v start now :: ns) k)
        (Nat.beq x m) : Bool) = true := h
    cases e : Nat.beq x m with
    | true =>
      rw [e] at h
      cases beq_iff.mp e
      refine one ⟨fun d => ?_, fun d y w hx => ?_, fun _ _ _ _ => rfl⟩ ((force_eq _ _).symm.trans h)
      · rw [St.at_cons, e]; rfl
      · have hy : Nat.beq y x = false := Bool.eq_false_iff.mpr fun e => hx (beq_iff.mp e ▸ List.mem_cons_self)
        have hw : era x (y :: w) = y :: w := by rw [era_eq]; exact without_self hx
        have hw' : era x w = w := by rw [era_eq]; exact without_self fun h => hx (List.mem_cons_of_mem _ h)
        show (bif Nat.beq y x then _ else start.find d (y :: era x w)) = (bif Nat.beq x x then _ else _)
        rw [hy, e, hw, hw']; rfl
    | false =>
      rw [e] at h
      match now, h with
      | .nil, h => cases h
      | .node y n kids next, h =>
        replace h : (Bool.rec false (force (Nat.add a n) fun a => pop x S a (.mk m n kids kids :: ks)
          (.mk m v start next :: ns) k) (Nat.beq y x) : Bool) = true := h
        cases e' : Nat.beq y x with
        | false => rw [e'] at h; cases h
        | true =>
          rw [e'] at h
          cases beq_iff.mp e'
          refine one ⟨fun d => ?_, fun d z w hx => ?_, fun d z w hx => ?_⟩ ((force_eq _ _).symm.trans h)
          · rw [St.at_cons, e]; exact Trie.find_one (kids := kids)
          · show (bif Nat.beq z m then _ else kids.find d (z :: era m w)) =
              (bif Nat.beq x m then _ else (Trie.node x n kids next).find d (x :: era m (z :: w)))
            rw [e]
            cases e₃ : Nat.beq z m with
            | false =>
              rw [era_out e₃]
              exact (Trie.find_more (n := n) (next := next)).symm
            | true =>
              rw [era_in e₃]
              show _ = (Trie.node x n kids next).find d (x :: era m w)
              cases era m w with
              | nil => exact (Trie.find_one (kids := kids) (next := next)).symm
              | cons _ _ => exact (Trie.find_more (n := n) (next := next)).symm
          · rw [St.at_cons, St.at_cons, Trie.find_next hx]

/-- **All words of `t`, checked against the sums over the states.** -/
noncomputable def sync (t : Trie) : Word → Word → List St → Bool → Bool := Trie.rec
  (fun _ R _ k => List.casesOn R k fun _ _ => false)
  (fun x n _ _ ihk ihn xs R S k => List.casesOn R false fun y R => Bool.rec false (pop x S 0 [] [] fun a ks ns =>
    Bool.rec false (ihk (era x xs) (era x xs) ks (ihn xs R ns k)) (Nat.beq n a)) (Nat.beq x y)) t

theorem sync_iff : ∀ {t : Trie} {n : Nat} {xs R : Word} {S : List St} {k : Bool}, xs.Nodup → xs.length ≤ n + 1 → R.Nodup →
    (∀ x ∈ R, x ∈ xs) → sync t xs R S k = true →
      k = true ∧ ∀ z ∈ level n xs R, ∀ d, t.find d z = sum (St.at 0 · z) S
  | .nil, _, _, [], _, _, _, _, _, _, h => ⟨h, nofun⟩
  | .nil, _, _, _ :: _, _, _, _, _, _, _, h => nomatch h
  | .node _ _ _ _, _, _, [], _, _, _, _, _, _, h => nomatch h
  | .node x v kids next, n, xs, y :: R, S, k, hn, hl, hR, hs, h => by
    replace h : (Bool.rec false (pop x S 0 [] [] fun a ks ns => Bool.rec false (sync kids (era x xs) (era x xs) ks
      (sync next xs R ns k)) (Nat.beq v a)) (Nat.beq x y) : Bool) = true := h
    cases e₁ : Nat.beq x y with
    | false => rw [e₁] at h; cases h
    | true =>
    rw [e₁] at h
    cases beq_iff.mp e₁
    obtain ⟨b, ks, ns, h, hb, h₁, h₂⟩ := pop_iff h
    rw [Nat.zero_add] at h
    replace h : (Bool.rec false (sync kids (era x xs) (era x xs) ks (sync next xs R ns k)) (Nat.beq v b) : Bool) = true := h
    cases e₂ : Nat.beq v b with
    | false => rw [e₂] at h; cases h
    | true =>
    rw [e₂] at h
    cases beq_iff.mp e₂
    obtain ⟨n₁, l₁⟩ := era_less hn (hs x List.mem_cons_self) hl
    obtain ⟨h, H₁⟩ := sync_iff (n := n - 1) n₁ (by omega) n₁ (fun _ h => h) h
    obtain ⟨h, H₂⟩ := sync_iff (n := n) hn hl (List.nodup_cons.mp hR).2 (fun z hz => hs z (List.mem_cons_of_mem _ hz)) h
    refine ⟨h, fun z hz d => ?_⟩
    rcases find_level (v := v) (kids := kids) (next := next) hR l₁ hz with rfl | ⟨y, w, hw, rfl, e⟩ | ⟨hz, y, w, rfl, ne, e⟩
    · rw [Trie.find_one]; exact hb 0
    · have hx : x ∉ y :: w := by
        have : y :: w ∈ lists (n - 1 + 1) (era x xs) := List.mem_cons_of_mem _ hw
        rw [lists_eq] at this
        intro hx
        have := of_mem_seqs this x hx
        rw [era_eq] at this
        exact (mem_without.mp this).2 rfl
      rw [e, H₁ _ hw d, h₁ 0 y w hx]; rfl
    · rw [e, H₂ _ hz d, h₂ 0 y w ne]; rfl

/-- The states after the letters `p`. -/
def after (t : Trie) (p : Word) : List St :=
  (Upto 6).map fun m => .mk m (t.find 0 (m :: era m p)) (t.sub (m :: era m p)) (t.sub (m :: era m p))

theorem era_append {m : Nat} {p q : Word} : era m (p ++ q) = era m p ++ era m q := by
  rw [era_eq, era_eq, era_eq]; exact List.filter_append ..

/-- These states give what the tails weigh. -/
theorem after_pay (t : Trie) (p : Word) (y : Nat) (w : Word) :
    sum (St.at 0 · (y :: w)) (after t p) = pay (t.find 0) (p ++ y :: w) := by
  rw [after, sum_map]
  refine sum_congr fun m _ => ?_
  rw [St.at_cons, era_append]
  cases e : Nat.beq y m with
  | false =>
    rw [era_out e]
    exact (Trie.find_sub 0 t (m :: era m p) y (era m w)).symm
  | true =>
    rw [era_in e]
    show (match era m w with | [] => _ | y :: w => _) = _
    cases era m w with
    | nil => rw [List.append_nil]
    | cons z v => exact (Trie.find_sub 0 t (m :: era m p) z v).symm

/-- The check of the tails that begin with `x`. `u` has what each tail weighs. -/
noncomputable def part (d : Nat) (t u : Trie) (x : Nat) : Bool := Nat.beq (u.find d [x]) (pay (t.find 0) [x]) &&
  sync (u.sub [x]) (era x (Upto 6)) (era x (Upto 6)) (after t [x]) true

/-- **What each tail weighs**, looked up once. -/
theorem part_iff {d : Nat} {t u : Trie} (h : ∀ x ∈ Upto 6, part d t u x = true) {x : Nat} {w : Word} (hn : (x :: w).Nodup)
    (ho : ∀ y ∈ x :: w, y ∈ Upto 6) : u.find d (x :: w) = pay (t.find 0) (x :: w) := by
  have hx := ho x List.mem_cons_self
  obtain ⟨h₁, h₂⟩ := and_iff.mp (h x hx)
  match w with
  | [] => exact beq_iff.mp h₁
  | y :: w =>
    obtain ⟨hx', hn⟩ := List.nodup_cons.mp hn
    obtain ⟨n₁, l₁⟩ := era_less (n := 6) (Absent.range_nodup 7) hx (by decide)
    have hz : y :: w ∈ level 5 (era x (Upto 6)) (era x (Upto 6)) := by
      have : y :: w ∈ lists 6 (era x (Upto 6)) := by
        rw [lists_eq]
        have ho' : ∀ z ∈ y :: w, z ∈ era x (Upto 6) := fun z hz => by
          rw [era_eq]; exact mem_without.mpr ⟨ho z (List.mem_cons_of_mem _ hz), fun e => hx' (e ▸ hz)⟩
        exact mem_seqs_of hn ho' (Nat.le_trans (length_le_of_nodup hn ho') l₁)
      rcases List.mem_cons.mp this with e | h
      · cases e
      · exact h
    refine (Trie.find_sub d u [x] y w).trans (((sync_iff n₁ l₁ n₁ (fun _ h => h) h₂).2 _ hz d).trans ?_)
    exact after_pay t [x] y w

/-! ## Bounds for all digits at once -/

/-- Whether adding `lo` brings each digit to `2 ^ 31`, and adding `hi` none. `high` has the bit `31` of each digit. -/
@[reducible] def Inside (lo hi high n : Nat) : Prop := Nat.land (Nat.add n lo) high = high ∧ Nat.land (Nat.add n hi) high = 0

theorem high_iff {j n : Nat} : n.testBit (32 * j + 31) = true ↔ 2 ^ 31 ≤ dig j n := by
  rw [← bit_dig (by decide : 31 < 32)]
  constructor
  · exact Nat.ge_two_pow_of_testBit
  · intro h
    have := dig_lt j n
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
    omega

theorem inside_iff {lo hi high n c : Nat} (S : ∀ i < c, dig i n ≤ 458745) (hl : ∀ i < c, dig i lo ≤ 2147483648)
    (hh : ∀ i < c, dig i hi ≤ 2147483648) (h : Inside lo hi high n) {j : Nat} (hj : j < c)
    (hb : high.testBit (32 * j + 31) = true) : 2147483648 ≤ dig j n + dig j lo ∧ dig j n + dig j hi < 2147483648 := by
  have add {k : Nat} (hk : ∀ i < c, dig i k ≤ 2147483648) : dig j (n + k) = dig j n + dig j k := dig_add fun i hi => by
    have := S i (Nat.lt_of_le_of_lt hi hj)
    have := hk i (Nat.lt_of_le_of_lt hi hj)
    unfold base; omega
  have h₁ := congrArg (Nat.testBit · (32 * j + 31)) h.1
  have h₂ := congrArg (Nat.testBit · (32 * j + 31)) h.2
  replace h₁ : ((n + lo) &&& high).testBit _ = _ := h₁
  replace h₂ : ((n + hi) &&& high).testBit _ = Nat.testBit 0 _ := h₂
  rw [Nat.testBit_and, hb, Bool.and_true] at h₁ h₂
  rw [Nat.zero_testBit] at h₂
  refine ⟨add hl ▸ high_iff.mp h₁, Nat.lt_of_not_le fun h => ?_⟩
  rw [← add hh] at h
  rw [high_iff.mpr h] at h₂; cases h₂

/-- **All tails with the fields `ms`** are inside. -/
noncomputable def bounds (lo hi high : Nat) (t : Trie) : Word → Bool → Bool := Trie.rec (fun _ k => k)
  (fun x n _ _ ihk ihn ms k => List.casesOn (era x ms)
    (Bool.rec false (Bool.rec false (ihk [] (ihn ms k)) (Nat.beq (Nat.land (Nat.add n hi) high) 0))
      (Nat.beq (Nat.land (Nat.add n lo) high) high))
    fun m ns => ihk (m :: ns) (ihn ms k)) t

theorem bounds_iff {lo hi high d : Nat} (hd : Inside lo hi high d) : ∀ {t : Trie} {ms : Word} {k : Bool},
    bounds lo hi high t ms k = true → k = true ∧ ∀ y w, (∀ m ∈ ms, m ∈ y :: w) → Inside lo hi high (t.find d (y :: w))
  | .nil, _, _, h => ⟨h, fun _ _ _ => hd⟩
  | .node x n kids next, ms, k, h => by
    have both : bounds lo hi high kids (era x ms) (bounds lo hi high next ms k) = true ∧
        (era x ms = [] → Inside lo hi high n) := by
      replace h : (List.casesOn (era x ms) (Bool.rec false (Bool.rec false (bounds lo hi high kids [] (bounds lo hi high next ms k))
        (Nat.beq (Nat.land (Nat.add n hi) high) 0)) (Nat.beq (Nat.land (Nat.add n lo) high) high))
        fun m ns => bounds lo hi high kids (m :: ns) (bounds lo hi high next ms k) : Bool) = true := h
      cases e : era x ms with
      | cons m ns => rw [e] at h; exact ⟨h, nofun⟩
      | nil =>
        rw [e] at h
        cases e₁ : Nat.beq (Nat.land (Nat.add n lo) high) high with
        | false => rw [e₁] at h; cases h
        | true =>
        cases e₂ : Nat.beq (Nat.land (Nat.add n hi) high) 0 with
        | false => rw [e₁, e₂] at h; cases h
        | true => rw [e₁, e₂] at h; exact ⟨h, fun _ => ⟨beq_iff.mp e₁, beq_iff.mp e₂⟩⟩
    obtain ⟨h, h₁⟩ := bounds_iff hd both.1
    obtain ⟨h, h₂⟩ := bounds_iff hd h
    refine ⟨h, fun y w hm => ?_⟩
    by_cases e : x = y
    · subst e
      have left : ∀ m ∈ era x ms, m ∈ w := fun m h => by
        rw [era_eq] at h
        obtain ⟨h, ne⟩ := mem_without.mp h
        exact (List.mem_cons.mp (hm m h)).resolve_left ne
      match w with
      | [] =>
        rw [Trie.find_one]
        refine both.2 ?_
        match e : era x ms with
        | [] => rfl
        | m :: _ => exact nomatch left m (e ▸ List.mem_cons_self)
      | z :: w => rw [Trie.find_more]; exact h₁ z w left
    · rw [Trie.find_next e]; exact h₂ y w hm

/-! ## What the pruning rule needs -/

/-- Seven cases. -/
theorem each {P : Nat → Prop} (h : P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6) : ∀ x ∈ Upto 6, P x := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  intro x hx
  match x, upto.mp hx with
  | 0, _ => exact h₀
  | 1, _ => exact h₁
  | 2, _ => exact h₂
  | 3, _ => exact h₃
  | 4, _ => exact h₄
  | 5, _ => exact h₅
  | 6, _ => exact h₆

/-- `t` has a number for each demand and `u` for each tail, and `B` is the number of all demands. -/
structure Books (t u : Trie) (d c B : Nat) : Prop where
  small : Small (t.find 0) c
  all : burden (t.find 0) = B
  tail : ∀ x w, (x :: w).Nodup → (∀ y ∈ x :: w, y ∈ Upto 6) → u.find d (x :: w) = pay (t.find 0) (x :: w)

/-- The check of the demands that begin with `x`. Together they have the number `n`. -/
noncomputable def block (mask : Nat) (t : Trie) (x n : Nat) : Bool := Nat.beq (Nat.land (t.find 0 [x]) mask) 0 &&
  tally mask (t.sub [x]) (era x (Upto 6)) (era x (Upto 6)) (t.find 0 [x]) (Nat.beq n)

theorem block_iff {mask x n : Nat} {t : Trie} (hx : x ∈ Upto 6) (h : block mask t x n = true) :
    (∀ u, t.find 0 (x :: u) = 0 ∨ Nat.land (t.find 0 (x :: u)) mask = 0) ∧
      sum (t.find 0) ((lists 7 (era x (Upto 6))).map (x :: ·)) = n := by
  obtain ⟨h₁, h₂⟩ := and_iff.mp h
  obtain ⟨n₁, l₁⟩ := era_less (n := 6) (Absent.range_nodup 7) hx (by decide)
  obtain ⟨h₂, e⟩ := tally_iff (n := 6) n₁ (Nat.le_succ_of_le l₁) n₁ (fun _ h => h) h₂
  refine ⟨fun u => ?_, ?_⟩
  · match u with
    | [] => exact .inr (beq_iff.mp h₁)
    | y :: u => exact Trie.find_sub 0 t [x] y u ▸ h₂ (y :: u)
  · rw [sum_map]
    refine Eq.trans ?_ (beq_iff.mp e).symm
    refine congrArg (t.find 0 [x] + ·) (sum_congr fun w hw => ?_)
    obtain ⟨y, _, w, _, rfl⟩ := mem_level.mp hw
    exact Trie.find_sub 0 t [x] y w

theorem sum_flat {β γ : Type} {f : β → Nat} {g : γ → List β} : ∀ {l : List γ}, sum f (l.flatMap g) = sum (fun x => sum f (g x)) l
  | [] => rfl
  | x :: l => by rw [List.flatMap_cons, sum_append, sum_flat]; rfl

/-- **The two tables are right**, if each of their parts is. -/
theorem books_of {t u : Trie} {d c mask : Nat} {s : Nat → Nat} (hm : ∀ j < c, ∀ i < 32, 16 ≤ i → mask.testBit (32 * j + i) = true)
    (h₁ : ∀ x ∈ Upto 6, block mask t x (s x) = true) (h₂ : ∀ x ∈ Upto 6, part d t u x = true) :
    Books t u d c (sum s (Upto 6)) :=
  ⟨small_of hm fun x hx => (block_iff hx (h₁ x hx)).1, sum_flat.trans (sum_congr fun x hx => (block_iff hx (h₁ x hx)).2),
    fun _ _ => part_iff h₂⟩

/-- The number of a tail, looked up. The empty tail isn't in `u`. -/
def look (t u : Trie) (d : Nat) : Word → Nat
  | [] => pay (t.find 0) []
  | x :: w => u.find d (x :: w)

variable {t u : Trie} {d B : Nat}

theorem Books.looks (h : Books t u d c B) {v : Word} (hn : v.Nodup) (ho : ∀ y ∈ v, y ∈ Upto 6) :
    look t u d v = pay (t.find 0) v := match v with
  | [] => rfl
  | x :: w => h.tail x w hn ho

/-- **The tails with the fields `ms` weigh at most `0` and at least `- s`** in the set number `j`. -/
theorem Books.bound (h : Books t u d c B) {lo hi high s : Nat} {ms : Word} (h₂ : ∀ x, ∃ m ∈ ms, m ≠ x) (hd : Inside lo hi high d)
    (hl : ∀ i < c, dig i lo ≤ 2147483648) (hh : ∀ i < c, dig i hi ≤ 2147483648)
    (hb : ∀ x ∈ Upto 6, bounds lo hi high (u.sub [x]) (era x ms) true = true)
    (hj : j < c) (b₁ : high.testBit (32 * j + 31) = true) (b₂ : dig j lo = 2147254272 + s) (b₃ : dig j hi = 2147254271)
    {v : Word} (hn : v.Nodup) (ho : ∀ y ∈ v, y ∈ Upto 6) (hm : ∀ m ∈ ms, m ∈ v) :
    -(s : Int) ≤ weigh (weight (t.find 0) j) (Upto 6) v ∧ weigh (weight (t.find 0) j) (Upto 6) v ≤ 0 := by
  match v with
  | [] => obtain ⟨m, h, _⟩ := h₂ 0; exact nomatch hm m h
  | [x] => obtain ⟨m, h, ne⟩ := h₂ x; exact (ne (List.mem_singleton.mp (hm m h))).elim
  | x :: y :: w =>
    have i := (bounds_iff hd (hb x (ho x List.mem_cons_self))).2 y w fun m h => by
      rw [era_eq] at h
      obtain ⟨h, ne⟩ := mem_without.mp h
      exact (List.mem_cons.mp (hm m h)).resolve_left ne
    rw [← Trie.find_sub d u [x] y w] at i
    replace i : Inside lo hi high (u.find d (x :: y :: w)) := i
    rw [h.tail x (y :: w) hn ho] at i
    have g := inside_iff (fun i hi => pay_small h.small hi _) hl hh i hj b₁
    have e := pay_weigh h.small hj (x :: y :: w)
    rw [b₂, b₃] at g
    exact ⟨by omega, by omega⟩

/-- **All demands weigh more than the tails `W` and two lists together.** -/
theorem Books.heavy (h : Books t u d c B) (hj : j < c) {W : List Word} {s : Nat} (hW : ∀ v ∈ W, v.Nodup ∧ ∀ y ∈ v, y ∈ Upto 6)
    (hl : W.length ≤ 9000) (w : dig j (sum (look t u d) W) + 448888832 + 2 * s < dig j B + 229376 * W.length) :
    total (weigh (weight (t.find 0) j) (Upto 6)) W + s * 2 < load (weight (t.find 0) j) (Upto 6) := by
  have e₁ := packed_sum h.small hj hl
  have e₂ := burden_load h.small hj
  rw [h.all] at e₂
  have e : sum (look t u d) W = packed (t.find 0) W := sum_congr fun v hv => h.looks (hW v hv).1 (hW v hv).2
  rw [← e] at e₁
  omega

end Cleap.Trace.Obs.FieldsEnv.Rest.Pack
