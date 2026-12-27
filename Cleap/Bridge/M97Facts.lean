import Cleap.Bridge.M87Run

/-!
# Cleap.Bridge.M97Facts: where the numbers of a new fact come from (step M97)

doc/TASK-LEAN-AFTER-867.md M97; doc/reports/REPORT-M97.md. A round of the finders of steps M30 and M41 ends with new facts, and the next round's first table is
made from the facts alone. Here is what one new fact is, and how large it can be.

* `vec`: a row as a vector, its constant first. `total_vec`: a sum of rows is the sum of the vectors.
* `Told`: each fact is the row that its name stands for. `add_facts`: also the new ones. `Told.rebuild`: so a first table can be made again from the names.
* `add_facts`: a new fact is a sum of rows, or such a sum divided. A division makes no number larger (`divide_le`). So **only the sum can**.
* `cuts_facts`: after a cut's division, no number is larger than in the fact that was cut, although the sum before the division can be.

**Nothing here is trusted**, and no rule, table or command reads this module.
-/

namespace Cleap.Bridge.M97Facts

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound
open Cleap.Bridge.M87Exact (Vec)
open Cleap.Bridge.M87Run (Even find_even push_even total_even)
open Cleap.Bridge.AbsCases (unit lin2)

variable {n : Nat} {gs : List Con}

/-! ## Rows as vectors -/

/-- The constant at the place 0, and then the coefficients. -/
def vec (r : Row) : Vec := fun i => (r.2 :: r.1).getD i 0

/-- No number of the row is above `M`. -/
def Below (M : Nat) (r : Row) : Prop := ∀ i, (vec r i).natAbs ≤ M

theorem getD_zip (f : Int → Int → Int) (h0 : f 0 0 = 0) : ∀ (xs ys : List Int) (i : Nat), xs.length = ys.length → (List.zipWith f xs ys).getD i 0 = f (xs.getD i 0) (ys.getD i 0)
  | [], [], _, _ => h0.symm
  | _ :: _, _ :: _, 0, _ => rfl
  | _ :: xs, _ :: ys, i + 1, h => getD_zip f h0 xs ys i (Nat.succ.inj h)

theorem getD_map (f : Int → Int) (h0 : f 0 = 0) : ∀ (xs : List Int) (i : Nat), (xs.map f).getD i 0 = f (xs.getD i 0)
  | [], _ => h0.symm
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => getD_map f h0 xs i

theorem plus_vec {m : Int} {r t : Row} (h : r.1.length = t.1.length) (i : Nat) : vec (plus m r t) i = m * vec r i + vec t i := by
  cases i with
  | zero => rfl
  | succ i =>
    show (List.zipWith (fun x y => m * x + 1 * y) r.1 t.1).getD i 0 = _
    rw [getD_zip _ (by rw [Int.mul_zero, Int.mul_zero]; rfl) _ _ _ h, Int.one_mul]; rfl

/-- The sum of the vectors of names, each as often as the list says. -/
def combine (ρ : Src → Vec) (ps : List (Int × Src)) : Vec := fun i => (ps.map fun (m, s) => m * ρ s i).sum

/-- **What a sum of rows says**, if each name stands for its row. -/
theorem total_vec {ρ : Src → Vec} {look : Src → Except Why Row} (hl : ∀ s r, look s = .ok r → r.1.length = n) : ∀ {ps : List (Int × Src)} {t : Row},
    (∀ p ∈ ps, ∀ r, look p.2 = .ok r → vec r = ρ p.2) → total n look ps = .ok t → ∀ i, vec t i = combine ρ ps i
  | [], t, _, e, i => by
    cases e
    cases i with
    | zero => rfl
    | succ i =>
      show (List.replicate n (0 : Int)).getD i 0 = 0
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  | (m, s) :: ps, t, h, e, i => by
    unfold total at e
    split at e
    · cases e
    · split at e
      · next r u h1 h2 =>
        cases e
        rw [plus_vec ((hl _ _ h1).trans (total_even hl h2).symm), total_vec hl (fun p hp => h p (.tail _ hp)) h2 i, h (m, s) (.head _) r h1]; rfl
      · cases e
      · cases e

/-! ## Divisions -/

/-- **A division makes no number larger.** -/
theorem divide_le (d : Nat) (r : Row) (i : Nat) : (vec (divide d r) i).natAbs ≤ (vec r i).natAbs := by
  cases i with
  | zero =>
    show (-((-r.2) / (d : Int))).natAbs ≤ r.2.natAbs
    rw [Int.natAbs_neg]; exact Nat.le_trans (Int.natAbs_ediv_le_natAbs ..) (Nat.le_of_eq (Int.natAbs_neg _))
  | succ i =>
    show ((r.1.map (· / (d : Int))).getD i 0).natAbs ≤ _
    rw [getD_map (· / (d : Int)) (Int.zero_ediv _)]; exact Int.natAbs_ediv_le_natAbs ..

/-! ## Names and the rows they stand for -/

/-- What a name stands for after the lines `ls`. -/
def say (n : Nat) (gs : List Con) (ls : List Line) (s : Src) : Except Why Row := M23Round.find n gs ls ls.length s

/-- **More lines change no name.** -/
theorem say_more {ls : List Line} {s : Src} {r : Row} (h : say n gs ls s = .ok r) (xs : List Line) : say n gs (ls ++ xs) s = .ok r := by
  unfold say at h ⊢
  cases s with
  | row i => exact h
  | unknown j => exact h
  | line i =>
    dsimp only [M23Round.find] at h ⊢
    split at h
    · next l hl =>
      split at h
      · next hi => rw [List.getElem?_append_left hi, hl]; dsimp only; rw [ite_eq_left (by rw [List.length_append]; omega)]; exact h
      · cases h
    · cases h

/-- The lines of `st'` begin with those of `st`. -/
def Longer (st st' : State) : Prop := ∃ xs, st'.lines = st.lines ++ xs

theorem Longer.refl (st : State) : Longer st st := ⟨[], (List.append_nil _).symm⟩
theorem Longer.trans {a b c : State} (h : Longer a b) (h' : Longer b c) : Longer a c := by
  obtain ⟨xs, h⟩ := h; obtain ⟨ys, h'⟩ := h'
  exact ⟨xs ++ ys, by rw [h', h, List.append_assoc]⟩

theorem Longer.say {st st' : State} (h : Longer st st') {s : Src} {r : Row} (hs : say n gs st.lines s = .ok r) : say n gs st'.lines s = .ok r := by
  obtain ⟨xs, h⟩ := h
  rw [h]; exact say_more hs xs

/-- **Each fact is the row that its name stands for**, and has one coefficient for each unknown. -/
structure Told (n : Nat) (gs : List Con) (st : State) : Prop where
  even : Even n st
  facts : ∀ f ∈ st.facts, say n gs st.lines f.1 = .ok f.2

theorem say_even {st : State} (h : Even n st) {s : Src} {r : Row} (e : say n gs st.lines s = .ok r) : r.1.length = n := find_even h.lines e

theorem push_say {ls ls' : List Line} {how : Rule} {s : Src} {r : Row} (e : push n gs ls how = some (ls', s, r)) :
    derive n (say n gs ls) how = .ok r ∧ (∃ xs, ls' = ls ++ xs) ∧ say n gs ls' s = .ok r := by
  unfold push at e
  split at e
  · next r' h1 =>
    cases e
    refine ⟨h1, ⟨_, rfl⟩, ?_⟩
    unfold say
    dsimp only [M23Round.find]
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    dsimp only [List.getElem?_cons_zero]
    rw [ite_eq_left (by rw [List.length_append]; exact Nat.lt_succ_self _)]
  · cases e

/-- **What a new fact is.** `sum` is a sum of rows that the parts name, and the fact is that sum or the sum divided. -/
def Made (n : Nat) (gs : List Con) (ls : List Line) (parts : List (Int × Src)) (divisor : Row → Nat) (r : Row) : Prop :=
  ∃ sum : Row, (total n (say n gs ls) parts = .ok sum ∨ ∃ s, parts = [(1, s)] ∧ say n gs ls s = .ok sum) ∧
    ((divisor sum ≤ 1 ∧ r = sum) ∨ r = divide (divisor sum) sum)

/-- **One more fact at most**, and it is a sum of rows, or one divided. The names keep what they stand for. -/
theorem add_facts {st : State} (h : Told n gs st) (limit : Nat) (parts : List (Int × Src)) (divisor : Row → Nat) :
    Told n gs (st.add n gs limit parts divisor) ∧ Longer st (st.add n gs limit parts divisor) ∧
      ∀ f ∈ (st.add n gs limit parts divisor).facts, f ∈ st.facts ∨ Made n gs st.lines parts divisor f.2 := by
  let P : Option (List Line × Src × Row) → Prop := fun o => ∀ ls s r, o = some (ls, s, r) → (∃ xs, ls = st.lines ++ xs) ∧ say n gs ls s = .ok r ∧
    (total n (say n gs st.lines) parts = .ok r ∨ ∃ s, parts = [(1, s)] ∧ say n gs st.lines s = .ok r)
  let G : State → Prop := fun st' => Even n st' → Told n gs st' ∧ Longer st st' ∧ ∀ f ∈ st'.facts, f ∈ st.facts ∨ Made n gs st.lines parts divisor f.2
  refine (?_ : G (st.add n gs limit parts divisor)) (h.even.add limit parts divisor)
  unfold State.add
  dsimp only
  have h1 : P (match parts with
    | [(1, s)] => match M23Round.find n gs st.lines st.lines.length s with
      | .ok r => some (st.lines, s, r)
      | .error _ => none
    | _ => push n gs st.lines (.sum parts)) := by
    split
    · split
      · next h2 => intro _ _ _ e; cases e; exact ⟨⟨[], (List.append_nil _).symm⟩, h2, .inr ⟨_, rfl, h2⟩⟩
      · exact fun _ _ _ e => nomatch e
    · intro ls s r e
      obtain ⟨a, b, c⟩ := push_say e
      exact ⟨b, c, .inl a⟩
  suffices ∀ summed, P summed → G (match summed.bind fun (lines, s, r) => if divisor r ≤ 1 then some (lines, s, r) else push n gs lines (.div (divisor r) s) with
      | none => st
      | some (lines, s, r) =>
        if st.facts.any (implied r ·.2) then st
        else if limit ≤ st.facts.length then { st with full := true }
        else { st with lines, facts := st.facts ++ [(s, r)] }) from this _ h1
  clear h1
  intro summed h1
  have h2 : ∀ ls s r, (summed.bind fun (lines, s, r) => if divisor r ≤ 1 then some (lines, s, r) else push n gs lines (.div (divisor r) s)) = some (ls, s, r) →
      (∃ xs, ls = st.lines ++ xs) ∧ say n gs ls s = .ok r ∧ Made n gs st.lines parts divisor r := by
    cases summed with
    | none => exact fun _ _ _ e => nomatch e
    | some x =>
      obtain ⟨ls, s, r⟩ := x
      obtain ⟨a, b, c⟩ := h1 ls s r rfl
      intro ls' s' r' e
      have e : (if divisor r ≤ 1 then some (ls, s, r) else push n gs ls (.div (divisor r) s)) = some (ls', s', r') := e
      split at e
      · next hd => cases e; exact ⟨a, b, r, c, .inl ⟨hd, rfl⟩⟩
      · obtain ⟨a', ⟨ys, b'⟩, c'⟩ := push_say e
        obtain ⟨xs, a⟩ := a
        refine ⟨⟨xs ++ ys, by rw [b', a, List.append_assoc]⟩, c', r, c, .inr ?_⟩
        dsimp only [derive] at a'
        split at a'
        · cases a'
        · rw [b] at a'
          dsimp only at a'
          split at a'
          · cases a'
          · cases a'; rfl
  revert h2
  generalize summed.bind _ = fact
  intro h2
  cases fact with
  | none => exact fun _ => ⟨h, .refl _, fun f hf => .inl hf⟩
  | some x =>
    obtain ⟨ls, s, r⟩ := x
    obtain ⟨⟨xs, h3⟩, h4, h5⟩ := h2 ls s r rfl
    dsimp only
    split
    · exact fun _ => ⟨h, .refl _, fun f hf => .inl hf⟩
    · split
      · exact fun hev => ⟨⟨hev, h.facts⟩, ⟨[], (List.append_nil _).symm⟩, fun f hf => .inl hf⟩
      · refine fun hev => ⟨⟨hev, fun f hf => ?_⟩, ⟨xs, h3⟩, fun f hf => ?_⟩
        · rcases List.mem_append.mp hf with hf | hf
          · show say n gs ls f.1 = _
            rw [h3]; exact say_more (h.facts f hf) xs
          · rw [List.mem_singleton.mp hf]; exact h4
        · rcases List.mem_append.mp hf with hf | hf
          · exact .inl hf
          · rw [List.mem_singleton.mp hf]; exact .inr h5

/-- The facts that names stand for. -/
def byName (n : Nat) (gs : List Con) (ls : List Line) (names : List Src) : List (Src × Row) :=
  names.filterMap fun s => match say n gs ls s with
    | .ok r => some (s, r)
    | .error _ => none

/-- **A round's first table, made again** from the lines and the names of the facts. -/
theorem Told.rebuild {st : State} (h : Told n gs st) : start n (byName n gs st.lines (st.facts.map (·.1))) = start n st.facts := by
  suffices ∀ fs : List (Src × Row), (∀ f ∈ fs, say n gs st.lines f.1 = .ok f.2) → byName n gs st.lines (fs.map (·.1)) = fs by rw [this _ h.facts]
  intro fs
  induction fs with
  | nil => intro _; rfl
  | cons f fs ih =>
    intro h
    show List.filterMap _ (f.1 :: fs.map (·.1)) = _
    rw [List.filterMap_cons, h f (.head _)]
    exact congrArg (f :: ·) (ih fun g hg => h g (.tail _ hg))

/-! ## Bounds for a new fact -/

/-- The sum as a vector, whichever way it was found. -/
theorem sum_vec {st : State} (h : Told n gs st) {ρ : Src → Vec} {parts : List (Int × Src)} {sum : Row}
    (hp : ∀ p ∈ parts, ∀ r, say n gs st.lines p.2 = .ok r → vec r = ρ p.2)
    (e : total n (say n gs st.lines) parts = .ok sum ∨ ∃ s, parts = [(1, s)] ∧ say n gs st.lines s = .ok sum) (i : Nat) : vec sum i = combine ρ parts i := by
  rcases e with e | ⟨s, rfl, e⟩
  · exact total_vec (fun _ _ => say_even h.even) hp e i
  · rw [hp (1, s) (.head _) sum e]
    show ρ s i = 1 * ρ s i + 0
    omega

/-- **From the sizes of the rows and the multipliers**: `Σ |m| · |row|` at each place, whatever the divisor is. -/
theorem made_below {st : State} (h : Told n gs st) {parts : List (Int × Src)} {divisor : Row → Nat} {r : Row} (hm : Made n gs st.lines parts divisor r)
    {size : Src → Nat} (hs : ∀ p ∈ parts, ∀ r, say n gs st.lines p.2 = .ok r → Below (size p.2) r) : Below ((parts.map fun (m, s) => m.natAbs * size s).sum) r := by
  let ρ : Src → Vec := fun s => match say n gs st.lines s with
    | .ok r => vec r
    | .error _ => fun _ => 0
  have hρ : ∀ s r, say n gs st.lines s = .ok r → vec r = ρ s := fun s r e => by
    show _ = match say n gs st.lines s with | .ok r => vec r | .error _ => fun _ => 0
    rw [e]
  have small : ∀ p ∈ parts, ∀ i, (ρ p.2 i).natAbs ≤ size p.2 := by
    intro p hp i
    cases e : say n gs st.lines p.2 with
    | ok r => rw [← hρ _ r e]; exact hs p hp r e i
    | error _ =>
      have e' : ρ p.2 = fun _ => 0 := by
        show (match say n gs st.lines p.2 with | .ok r => vec r | .error _ => fun _ => 0) = _
        rw [e]
      rw [e']; exact Nat.zero_le _
  obtain ⟨sum, h1, h2⟩ := hm
  intro i
  have h3 : (vec sum i).natAbs ≤ (parts.map fun (m, s) => m.natAbs * size s).sum := by
    rw [sum_vec h (ρ := ρ) (fun p _ r e => hρ _ r e) h1 i]
    clear h1 hs
    induction parts with
    | nil => exact Nat.le_refl 0
    | cons p parts ih =>
      show (p.1 * ρ p.2 i + combine ρ parts i).natAbs ≤ p.1.natAbs * size p.2 + _
      refine Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add ?_ (ih fun q hq => small q (.tail _ hq)))
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (small p (.head _) i)
  rcases h2 with ⟨_, rfl⟩ | rfl
  · exact h3
  · exact Nat.le_trans (divide_le ..) h3

/-- One bound for the sum serves the fact. -/
theorem made_of_sum {ls : List Line} {parts : List (Int × Src)} {divisor : Row → Nat} {r : Row} {M : Nat} (hm : Made n gs ls parts divisor r)
    (h : ∀ sum, (total n (say n gs ls) parts = .ok sum ∨ ∃ s, parts = [(1, s)] ∧ say n gs ls s = .ok sum) → Below M sum) : Below M r := by
  obtain ⟨sum, h1, h2⟩ := hm
  rcases h2 with ⟨_, rfl⟩ | rfl
  · exact h _ h1
  · exact fun i => Nat.le_trans (divide_le ..) (h _ h1 i)

/-! ## Cuts -/

theorem unit_vec (n j : Nat) : ∀ i, vec (unit n j (-1), 0) i = if i = j + 1 ∧ j < n then -1 else 0 := by
  have key : ∀ (n j i : Nat), (unit n j (-1)).getD i 0 = if i = j ∧ j < n then (-1 : Int) else 0 := by
    intro n
    induction n with
    | zero => intro j i; rw [ite_eq_right fun h => Nat.not_lt_zero _ h.2]; rfl
    | succ n ih =>
      intro j i
      cases j with
      | zero => cases i with
        | zero => rfl
        | succ i =>
          show (List.replicate n (0 : Int)).getD i 0 = _
          rw [ite_eq_right fun h => Nat.succ_ne_zero _ h.1, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
      | succ j => cases i with
        | zero => rw [ite_eq_right fun h => Nat.succ_ne_zero _ h.1.symm]; rfl
        | succ i => show (unit n j (-1)).getD i 0 = _; rw [ih]; simp only [Nat.succ_inj, Nat.succ_lt_succ_iff]
  intro i
  cases i with
  | zero => rw [ite_eq_right fun h => Nat.succ_ne_zero _ h.1.symm]; rfl
  | succ i => show (unit n j (-1)).getD i 0 = _; rw [key]; simp only [Nat.succ_inj]

/-- The remainders as multiples of `0 ≤ y`, as `cuts` makes them. -/
def remainders (d : Int) (cs : List Int) (k : Nat) : List (Int × Src) :=
  (cs.zipIdx k).filterMap fun (c, j) => if c % d = 0 then none else some (c % d, .unknown j)

theorem remainders_vec (d : Int) (i : Nat) : ∀ (cs : List Int) (k : Nat), k + cs.length ≤ n →
    combine (fun s => match s with | .unknown j => vec (unit n j (-1), 0) | _ => fun _ => 0) (remainders d cs k) i = if k < i then -(cs.getD (i - k - 1) 0 % d) else 0
  | [], k, _ => by show 0 = _; split <;> exact (by show (0 : Int) = -(0 % d); rw [Int.zero_emod]; rfl) <;> rfl
  | c :: cs, k, h => by
    have h : k + (cs.length + 1) ≤ n := h
    have ih := remainders_vec d i cs (k + 1) (by omega)
    have one : combine (fun s => match s with | .unknown j => vec (unit n j (-1), 0) | _ => fun _ => 0) (remainders d (c :: cs) k) i =
        c % d * vec (unit n k (-1), 0) i + combine (fun s => match s with | .unknown j => vec (unit n j (-1), 0) | _ => fun _ => 0) (remainders d cs (k + 1)) i := by
      unfold remainders
      rw [List.zipIdx_cons, List.filterMap_cons]
      dsimp only
      split
      · next e =>
        split at e
        · next z => rw [z, Int.zero_mul, Int.zero_add]
        · cases e
      · next e =>
        split at e
        · cases e
        · cases e; rfl
    rw [one, ih, unit_vec]
    rcases Nat.lt_trichotomy i (k + 1) with h1 | h1 | h1
    · rw [ite_eq_right fun h => by omega, ite_eq_right (by omega), ite_eq_right (by omega), Int.mul_zero]; rfl
    · rw [ite_eq_left ⟨h1, by omega⟩, ite_eq_right (by omega), ite_eq_left (by omega), show i - k - 1 = 0 by omega, List.getD_cons_zero]; omega
    · rw [ite_eq_right fun h => by omega, ite_eq_left h1, ite_eq_left (by omega), show i - k - 1 = (i - (k + 1) - 1) + 1 by omega, List.getD_cons_succ, Int.mul_zero, Int.zero_add]

/-- **A cut makes no number larger.** The sum before the division can be larger, by less than the divisor. -/
theorem cut_below {st : State} (h : Told n gs st) {f : Src × Row} (hf : f ∈ st.facts) {d : Nat} (hd : 1 < d) {r : Row}
    (hm : Made n gs st.lines ((1, f.1) :: remainders d f.2.1 0) (fun _ => d) r) (i : Nat) : (vec r i).natAbs ≤ (vec f.2 i).natAbs := by
  let ρ : Src → Vec := fun s => match s with | .unknown j => vec (unit n j (-1), 0) | _ => fun _ => 0
  obtain ⟨sum, h1, h2⟩ := hm
  have hn : f.2.1.length = n := h.even.facts f hf
  -- The first part is the fact, whatever its name is.
  have key : vec sum i = vec f.2 i + combine ρ (remainders d f.2.1 0) i := by
    rcases h1 with h1 | ⟨s, e, h1⟩
    · unfold total at h1
      split at h1
      · cases h1
      · split at h1
        · next r u h3 h4 =>
          cases h1
          rw [h.facts f hf] at h3
          cases h3
          rw [plus_vec (hn.trans (total_even (fun _ _ => say_even h.even) h4).symm), Int.one_mul]
          refine congrArg (vec f.2 i + ·) (total_vec (ρ := ρ) (fun _ _ => say_even h.even) (fun p hp r e => ?_) h4 i)
          obtain ⟨⟨c, j⟩, _, e'⟩ := List.mem_filterMap.mp hp
          dsimp only at e'
          split at e'
          · cases e'
          · cases e'
            dsimp only [say, M23Round.find] at e
            split at e
            · cases e; rfl
            · cases e
        · cases h1
        · cases h1
    · have e1 : f.1 = s := by injection e with e; injection e
      have e2 : remainders d f.2.1 0 = [] := by injection e
      rw [← e1, h.facts f hf] at h1
      cases h1
      rw [e2]; exact (Int.add_zero _).symm
  rcases h2 with ⟨h2, _⟩ | rfl
  · exact absurd h2 (Nat.not_le.mpr hd)
  have hd' : (d : Int) ≠ 0 := by omega
  cases i with
  | zero =>
    have e : combine ρ (remainders d f.2.1 0) 0 = 0 := (remainders_vec d 0 f.2.1 0 (by omega)).trans (ite_eq_right (Nat.lt_irrefl 0))
    rw [e, Int.add_zero] at key
    rw [← key]; exact divide_le d sum 0
  | succ i =>
    have e : combine ρ (remainders d f.2.1 0) (i + 1) = -(vec f.2 (i + 1) % d) := (remainders_vec d (i + 1) f.2.1 0 (by omega)).trans (ite_eq_left (Nat.succ_pos i))
    rw [e] at key
    show ((sum.1.map (· / (d : Int))).getD i 0).natAbs ≤ _
    rw [getD_map (· / (d : Int)) (Int.zero_ediv _), show sum.1.getD i 0 = vec sum (i + 1) from rfl, key]
    generalize vec f.2 (i + 1) = c
    have e : c + -(c % d) = (d : Int) * (c / d) := by have := Int.mul_ediv_add_emod c d; omega
    rw [e, Int.mul_ediv_cancel_left _ hd']
    exact Int.natAbs_ediv_le_natAbs ..

/-- No fact is taken away. -/
theorem add_keeps {st : State} (limit : Nat) (parts : List (Int × Src)) (divisor : Row → Nat) : ∀ f ∈ st.facts, f ∈ (st.add n gs limit parts divisor).facts := by
  intro f hf
  unfold State.add
  dsimp only
  split
  · exact hf
  · split
    · exact hf
    · split
      · exact hf
      · exact List.mem_append_left _ hf

/-- **All cuts together**: each fact is an old one, or is nowhere larger than one of the facts that are cut. -/
theorem cuts_facts (limit : Nat) {st₀ : State} : ∀ (cs : List (List (Int × Src) × Nat)) {st : State}, Told n gs st →
    (∀ c ∈ cs, ∃ f ∈ st₀.facts, f ∈ st.facts ∧ 1 < c.2 ∧ c.1 = (1, f.1) :: remainders c.2 f.2.1 0) →
    Told n gs (cs.foldl (fun st (parts, d) => st.add n gs limit parts fun _ => d) st) ∧
      ∀ f ∈ (cs.foldl (fun st (parts, d) => st.add n gs limit parts fun _ => d) st).facts, f ∈ st.facts ∨ ∃ g ∈ st₀.facts, ∀ i, (vec f.2 i).natAbs ≤ (vec g.2 i).natAbs
  | [], _, h, _ => ⟨h, fun _ hf => .inl hf⟩
  | (parts, d) :: cs, st, h, hc => by
    obtain ⟨g, hg, hg', hd, e⟩ := hc _ (.head _)
    dsimp only at hd e
    subst e
    obtain ⟨h1, _, h3⟩ := add_facts h limit ((1, g.1) :: remainders d g.2.1 0) fun _ => d
    obtain ⟨h4, h5⟩ := cuts_facts limit cs h1 fun c hc' => by
      obtain ⟨f, a, b, c⟩ := hc c (.tail _ hc'); exact ⟨f, a, add_keeps limit _ _ f b, c⟩
    refine ⟨h4, fun f hf => ?_⟩
    rcases h5 f hf with hf | hf
    · rcases h3 f hf with hf | hf
      · exact .inl hf
      · exact .inr ⟨g, hg, cut_below h hg' hd hf⟩
    · exact .inr hf

end Cleap.Bridge.M97Facts
