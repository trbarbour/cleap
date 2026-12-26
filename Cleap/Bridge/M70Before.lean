import Cleap.Bridge.M23Round
import Cleap.Bridge.M53Mixed

/-!
# Cleap.Bridge.M70Before: a contradiction that is there after an elimination was there before it (step M70, an experiment)

doc/TASK-LEAN-AFTER-726.md M70; doc/reports/REPORT-M70.md. Step M53 takes hidden unknowns out of the rows, one after another, for as long as only rows are left.
A derivation of step M23 can then show that the last rows have no solution. Here: **the original rows have such a derivation too**. So a search for a
contradiction may come before every elimination, and what an elimination does for it is at most to make it shorter.

* `Follows`: what step M23's rules can derive from some rows, without the lines. `derivation_iff`: **some derivation is accepted exactly if a row that can't
  hold follows**.
* `put`: a row with a coefficient more. `Follows.back`: what follows from the needed rows follows from the original ones, with 0 for the hidden unknown.
* `chain_back`: this through a whole chain, and `derivation_back`: for derivations.
* `nothing_left`: an accepted derivation leaves no point in any outcome of step M53, whatever its order, limit and end.
-/

namespace Cleap.Bridge.M70Before

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round
open Cleap.Bridge.AbsCases (lin2 unit)
open Cleap.Bridge.M29Range (without Parts map_ok)
open Cleap.Bridge.M36Even (Need At splitBy even join needs)
open Cleap.Bridge.M44Scale (common common_pos dvd_common factor factor_pos scaled scaleRow scale Left takeOutAny takeOutAny_ok)
open Cleap.Bridge.M53Mixed (Chain Outcome rowsOnly rowsOnly_some)

/-! ## What follows from rows -/

/-- The row that says `0 ≤ 0`. -/
def blank (n : Nat) : Row := (List.replicate n 0, 0)

/-- **What step M23's rules derive**, about `n` unknowns. -/
inductive Follows (n : Nat) (rows : List Row) : Row → Prop where
  | row {r : Row} (h : r ∈ rows) (hn : r.1.length = n) : Follows n rows r
  | unknown {j : Nat} (h : j < n) : Follows n rows (unit n j (-1), 0)
  | nothing : Follows n rows (blank n)
  | adds {m : Int} {r t : Row} (hm : 0 ≤ m) (hr : Follows n rows r) (ht : Follows n rows t) : Follows n rows (plus m r t)
  | div {d : Nat} {r : Row} (hd : d ≠ 0) (h : ∀ c ∈ r.1, c % (d : Int) = 0) (hr : Follows n rows r) : Follows n rows (divide d r)

variable {n : Nat} {rows : List Row}

theorem blank_length : (blank n).1.length = n := List.length_replicate

theorem Follows.length {r : Row} (h : Follows n rows r) : r.1.length = n := by
  induction h with
  | row _ hn => exact hn
  | unknown _ => exact unit_length ..
  | nothing => exact blank_length
  | adds _ _ _ hr ht => exact plus_length hr ht
  | div _ _ _ hr => exact (List.length_map _).trans hr

theorem Follows.mono {rows' : List Row} (hs : ∀ r ∈ rows, Follows n rows' r) {r : Row} (h : Follows n rows r) : Follows n rows' r := by
  induction h with
  | row h _ => exact hs _ h
  | unknown h => exact .unknown h
  | nothing => exact .nothing
  | adds hm _ _ hr ht => exact .adds hm hr ht
  | div hd h _ hr => exact .div hd h hr

/-- A row that no natural numbers satisfy. -/
def Never (r : Row) : Prop := (∀ c ∈ r.1, 0 ≤ c) ∧ 0 < r.2

theorem ends_iff {r : Row} : ends r = none ↔ Never r := by
  unfold ends
  constructor
  · intro h
    split at h
    · cases h
    · rename_i hf
      split at h
      · rename_i hk; exact ⟨M15Sum.firstNeg_none.mp hf, hk⟩
      · cases h
  · rintro ⟨h, hk⟩
    rw [M15Sum.firstNeg_none.mpr h]; exact ite_eq_left hk

/-! ## Derivations -/

/-- The rows of a system, as pairs. -/
abbrev pairs (gs : List Con) : List Row := M25Box.rowsOf gs

variable {gs : List Con}

theorem total_follows {look : Src → Except Why Row} (h : ∀ s r, look s = .ok r → Follows n rows r) :
    ∀ {ps : List (Int × Src)} {r : Row}, total n look ps = .ok r → Follows n rows r
  | [], _, e => by cases e; exact .nothing
  | (m, s) :: ps, r, e => by
    dsimp only [total] at e
    split at e
    · cases e
    · rename_i hm
      split at e
      · rename_i r' t hr ht
        cases e
        exact .adds (Int.not_lt.mp hm) (h _ _ hr) (total_follows h ht)
      · cases e
      · cases e

theorem derive_follows {look : Src → Except Why Row} (h : ∀ s r, look s = .ok r → Follows n rows r) :
    ∀ {R : Rule} {r : Row}, derive n look R = .ok r → Follows n rows r
  | .sum _, _, e => total_follows h e
  | .div d s, r, e => by
    dsimp only [derive] at e
    split at e
    · cases e
    · rename_i hd
      split at e
      · cases e
      · rename_i r' hr
        split at e
        · cases e
        · rename_i hl
          cases e
          exact .div hd (firstLeft_none hl) (h _ _ hr)

theorem find_follows {ls : List Line} {before : Nat} (h : ∀ (i : Nat) (l : Line), i < before → ls[i]? = some l → Follows n (pairs gs) l.says)
    (s : Src) (r : Row) (e : find n gs ls before s = .ok r) : Follows n (pairs gs) r := by
  cases s with
  | row i =>
    dsimp only [find] at e
    split at e
    · rename_i c hc
      split at e
      · rename_i hl
        cases e
        exact .row (List.mem_map.mpr ⟨c, List.mem_of_getElem? hc, rfl⟩) hl
      · cases e
    · cases e
  | line i =>
    dsimp only [find] at e
    split at e
    · rename_i l hl
      split at e
      · rename_i hi; cases e; exact h i l hi hl
      · cases e
    · cases e
  | unknown j =>
    dsimp only [find] at e
    split at e
    · rename_i hj; cases e; exact .unknown hj
    · cases e

theorem lines_follow {ls : List Line} (h : firstWrong n gs ls 0 ls = none) :
    ∀ (b i : Nat) (l : Line), i < b → ls[i]? = some l → Follows n (pairs gs) l.says
  | 0, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | b + 1, i, l, hi, e => by
    have hl := wrong_none (firstWrong_none h i l e)
    rw [Nat.zero_add] at hl
    exact derive_follows (find_follows fun j l' hj e' => lines_follow h b j l' (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ hi)) e') hl

/-- The lines `ls` are right, one by one. -/
def Right (n : Nat) (gs : List Con) (ls : List Line) : Prop := ∀ (i : Nat) (l : Line), ls[i]? = some l → derive n (find n gs ls i) l.how = .ok l.says

theorem firstWrong_of_right {all : List Line} : ∀ {ls : List Line} {i : Nat},
    (∀ (k : Nat) (l : Line), ls[k]? = some l → derive n (find n gs all (i + k)) l.how = .ok l.says) → firstWrong n gs all i ls = none
  | [], _, _ => rfl
  | l :: ls, i, h => by
    have h0 : derive n (find n gs all i) l.how = .ok l.says := h 0 l rfl
    unfold firstWrong wrong
    rw [h0]
    dsimp only
    rw [ite_eq_left rfl]
    exact firstWrong_of_right fun k l' hk => by
      have := h (k + 1) l' hk
      rwa [show i + 1 + k = i + (k + 1) by omega]

/-- A source keeps its row when lines are added at the end. -/
theorem find_more {ls more : List Line} {b b' : Nat} {s : Src} {r : Row} (hb : b ≤ b') (h : find n gs ls b s = .ok r) : find n gs (ls ++ more) b' s = .ok r := by
  cases s with
  | row | unknown => exact h
  | line i =>
    dsimp only [find] at h ⊢
    split at h
    · rename_i l hl
      split at h
      · rename_i hi
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hl).1, hl]
        dsimp only
        rw [ite_eq_left (Nat.lt_of_lt_of_le hi hb)]; exact h
      · cases h
    · cases h

theorem total_more {f g : Src → Except Why Row} (h : ∀ s r, f s = .ok r → g s = .ok r) :
    ∀ {ps : List (Int × Src)} {r : Row}, total n f ps = .ok r → total n g ps = .ok r
  | [], _, e => e
  | (m, s) :: ps, r, e => by
    unfold total at e ⊢
    split at e
    · cases e
    · rename_i hm
      rw [ite_eq_right hm]
      split at e
      · rename_i r' t hr ht
        rw [h _ _ hr, total_more h ht]; exact e
      · cases e
      · cases e

theorem derive_more {f g : Src → Except Why Row} (h : ∀ s r, f s = .ok r → g s = .ok r) : ∀ {R : Rule} {r : Row}, derive n f R = .ok r → derive n g R = .ok r
  | .sum _, _, e => total_more h e
  | .div d s, r, e => by
    dsimp only [derive] at e ⊢
    split at e
    · cases e
    · rename_i hd
      rw [ite_eq_right hd]
      split at e
      · cases e
      · rename_i r' hr; rw [h _ _ hr]; exact e

/-- One more line. -/
theorem Right.push {ls : List Line} (h : Right n gs ls) {how : Rule} {r : Row} (hr : derive n (find n gs ls ls.length) how = .ok r) :
    Right n gs (ls ++ [(⟨how, r⟩ : Line)]) ∧ find n gs (ls ++ [(⟨how, r⟩ : Line)]) (ls ++ [(⟨how, r⟩ : Line)]).length (.line ls.length) = .ok r := by
  have hlast : (ls ++ [(⟨how, r⟩ : Line)])[ls.length]? = some ⟨how, r⟩ := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  constructor
  · intro i l hl
    rcases Nat.lt_or_ge i ls.length with hi | hi
    · rw [List.getElem?_append_left hi] at hl
      exact derive_more (fun s r => find_more (Nat.le_refl _)) (h i l hl)
    · have hlen := (List.getElem?_eq_some_iff.mp hl).1
      rw [List.length_append] at hlen
      have hi' : i = ls.length := Nat.le_antisymm (Nat.le_of_lt_succ hlen) hi
      subst hi'
      rw [hlast] at hl; cases hl
      exact derive_more (fun s r => find_more (Nat.le_refl _)) hr
  · dsimp only [find]
    rw [hlast]
    dsimp only
    rw [ite_eq_left (by rw [List.length_append]; exact Nat.lt_succ_self _)]

theorem firstLeft_of {d : Nat} : ∀ {cs : List Int} {i : Nat}, (∀ c ∈ cs, c % (d : Int) = 0) → firstLeft d cs i = none
  | [], _, _ => rfl
  | c :: cs, i, h => by
    unfold firstLeft
    rw [ite_eq_left (h c (.head _))]; exact firstLeft_of fun b hb => h b (.tail _ hb)

theorem lin2_zero_right (m : Int) : ∀ {n : Nat} {xs : List Int}, xs.length = n → lin2 m xs 1 (List.replicate n 0) = xs.map (m * ·)
  | 0, [], _ => rfl
  | n + 1, x :: xs, h => by
    show (m * x + 1 * 0) :: lin2 m xs 1 (List.replicate n 0) = m * x :: xs.map (m * ·)
    rw [lin2_zero_right m (Nat.succ.inj h), Int.mul_zero, Int.add_zero]

theorem plus_blank {t : Row} (h : t.1.length = n) : plus 1 t (blank n) = t := by
  show (lin2 1 t.1 1 (List.replicate n 0), 1 * t.2 + 0) = t
  rw [lin2_zero_right 1 h, Int.one_mul, Int.add_zero]
  exact Prod.ext ((List.map_congr_left fun c _ => Int.one_mul c).trans (List.map_id _)) rfl

/-- **Each row that follows has lines that derive it**, after any right lines. -/
theorem Follows.lines {r : Row} (h : Follows n (pairs gs) r) : ∀ {ls : List Line}, Right n gs ls →
    ∃ more s, Right n gs (ls ++ more) ∧ find n gs (ls ++ more) (ls ++ more).length s = .ok r := by
  induction h with
  | @row r h hn =>
    intro ls hls
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
    refine ⟨[], .row i, by rwa [List.append_nil], ?_⟩
    dsimp only [find]
    rw [hi]; exact ite_eq_left hn
  | @unknown j h =>
    intro ls hls
    exact ⟨[], .unknown j, by rwa [List.append_nil], ite_eq_left h⟩
  | nothing =>
    intro ls hls
    obtain ⟨h1, h2⟩ := hls.push (how := .sum []) (r := blank n) rfl
    exact ⟨_, _, h1, h2⟩
  | @adds m r t hm _ ht0 hr ht =>
    intro ls hls
    obtain ⟨m1, s1, h1, f1⟩ := hr hls
    obtain ⟨m2, s2, h2, f2⟩ := ht h1
    have f1'' : find n gs (ls ++ m1 ++ m2) (ls ++ m1 ++ m2).length s1 = .ok r := find_more (by rw [List.length_append (as := ls ++ m1)]; exact Nat.le_add_right ..) f1
    obtain ⟨h3, f3⟩ := h2.push (how := .sum [(m, s1), (1, s2)]) (r := plus m r t) (by
      show total n _ [(m, s1), (1, s2)] = _
      unfold total total total
      rw [ite_eq_right (Int.not_lt.mpr hm), f1'', f2]
      show Except.ok (plus m r (plus 1 t (blank n))) = _
      rw [plus_blank ht0.length])
    refine ⟨m1 ++ m2 ++ [⟨.sum [(m, s1), (1, s2)], plus m r t⟩], .line (ls ++ m1 ++ m2).length, ?_, ?_⟩
    · rw [← List.append_assoc, ← List.append_assoc]; exact h3
    · rw [← List.append_assoc, ← List.append_assoc]; exact f3
  | @div d r hd h _ hr =>
    intro ls hls
    obtain ⟨m1, s1, h1, f1⟩ := hr hls
    obtain ⟨h2, f2⟩ := h1.push (how := .div d s1) (r := divide d r) (by
      show derive n _ (.div d s1) = _
      dsimp only [derive]
      rw [ite_eq_right hd, f1]
      dsimp only
      rw [firstLeft_of h])
    exact ⟨m1 ++ [⟨.div d s1, divide d r⟩], .line (ls ++ m1).length, by rw [← List.append_assoc]; exact h2, by rw [← List.append_assoc]; exact f2⟩

/-- **Some derivation is accepted exactly if a row follows that can't hold.** -/
theorem derivation_iff : (∃ D, check n gs D = none) ↔ ∃ r, Follows n (pairs gs) r ∧ Never r := by
  constructor
  · rintro ⟨D, h⟩
    unfold check at h
    split at h
    · cases h
    · rename_i hl
      split at h
      · cases h
      · rename_i r hr
        exact ⟨r, find_follows (fun i l hi => lines_follow hl _ i l hi) _ _ hr, ends_iff.mp (Option.map_eq_none_iff.mp h)⟩
  · rintro ⟨r, h, hn⟩
    obtain ⟨ls, s, h1, h2⟩ := h.lines (ls := []) nofun
    rw [List.nil_append] at h1 h2
    refine ⟨⟨ls, s⟩, ?_⟩
    unfold check
    dsimp only
    rw [firstWrong_of_right (all := ls) (i := 0) fun k l hk => by rw [Nat.zero_add]; exact h1 k l hk]
    dsimp only
    rw [h2]
    dsimp only
    rw [ends_iff.mpr hn]; rfl

/-! ## A coefficient more -/

/-- The coefficients with one more, `c`, at the place `i`. -/
def put : Nat → Int → List Int → List Int
  | 0, c, xs => c :: xs
  | i + 1, c, x :: xs => x :: put i c xs
  | _ + 1, c, [] => [c]

theorem put_length : ∀ (i : Nat) (c : Int) (xs : List Int), (put i c xs).length = xs.length + 1
  | 0, _, _ => rfl
  | i + 1, c, _ :: xs => congrArg (· + 1) (put_length i c xs)
  | _ + 1, _, [] => rfl

theorem mem_put : ∀ {i : Nat} {c x : Int} {xs : List Int}, x ∈ put i c xs → x = c ∨ x ∈ xs
  | 0, _, _, _, h => List.mem_cons.mp h
  | _ + 1, _, _, _ :: _, h => by
    cases h with
    | head => exact .inr (.head _)
    | tail _ h => exact (mem_put h).imp id (.tail _)
  | _ + 1, _, _, [], h => .inl (List.mem_singleton.mp h)

/-- A row is what is left without the unknown at `i`, with its coefficient put back. -/
theorem put_without : ∀ {i : Nat} {cs : List Int}, i < cs.length → put i (cAt cs i) (without i cs) = cs
  | _, [], h => absurd h (Nat.not_lt_zero _)
  | 0, _ :: _, _ => rfl
  | _ + 1, x :: _, h => congrArg (x :: ·) (put_without (Nat.lt_of_succ_lt_succ h))

theorem lin2_put (m l a b : Int) : ∀ (i : Nat) {xs ys : List Int}, xs.length = ys.length →
    lin2 m (put i a xs) l (put i b ys) = put i (m * a + l * b) (lin2 m xs l ys)
  | 0, _, _, _ => rfl
  | _ + 1, [], [], _ => rfl
  | i + 1, x :: _, y :: _, h => congrArg ((m * x + l * y) :: ·) (lin2_put m l a b i (Nat.succ.inj h))

theorem map_put (f : Int → Int) (c : Int) : ∀ (i : Nat) (xs : List Int), (put i c xs).map f = put i (f c) (xs.map f)
  | 0, _ => rfl
  | i + 1, x :: xs => congrArg (f x :: ·) (map_put f c i xs)
  | _ + 1, [] => rfl

theorem put_zeros : ∀ {i n : Nat}, i ≤ n → put i 0 (List.replicate n 0) = List.replicate (n + 1) 0
  | 0, _, _ => rfl
  | _ + 1, _ + 1, h => congrArg (0 :: ·) (put_zeros (Nat.le_of_succ_le_succ h))

/-- The unknown itself. -/
theorem unit_self (l : Int) : ∀ {i n : Nat}, i ≤ n → unit (n + 1) i l = put i l (List.replicate n 0)
  | 0, _, _ => rfl
  | _ + 1, _ + 1, h => congrArg (0 :: ·) (unit_self l (Nat.le_of_succ_le_succ h))

/-- Another one, which has a new place where it comes after `i`. -/
theorem unit_other (l : Int) : ∀ {i j n : Nat}, i ≤ n → j < n → unit (n + 1) (if j < i then j else j + 1) l = put i 0 (unit n j l)
  | 0, _, _ + 1, _, _ => rfl
  | i + 1, 0, n + 1, h, _ => congrArg (l :: ·) (put_zeros (Nat.le_of_succ_le_succ h)).symm
  | i + 1, j + 1, n + 1, h, hj => by
    have ih := unit_other l (Nat.le_of_succ_le_succ h) (Nat.lt_of_succ_lt_succ hj)
    show _ = 0 :: put i 0 (unit n j l)
    rw [← ih]
    by_cases hc : j < i
    · rw [ite_eq_left hc, ite_eq_left (Nat.succ_lt_succ hc)]; rfl
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc (Nat.lt_of_succ_lt_succ h))]; rfl

/-- A row of the others, as one that doesn't name the hidden unknown. -/
def putRow (i : Nat) (r : Row) : Row := (put i 0 r.1, r.2)

/-- **What follows from the needed rows follows from the original ones**, if the needed rows do. -/
theorem Follows.back {n i : Nat} (hi : i ≤ n) {next : List Row} (hs : ∀ s ∈ next, Follows (n + 1) rows (putRow i s)) {r : Row} (h : Follows n next r) :
    Follows (n + 1) rows (putRow i r) := by
  induction h with
  | row h _ => exact hs _ h
  | @unknown j h =>
    have hj : (if j < i then j else j + 1) < n + 1 := by split <;> omega
    have := Follows.unknown (rows := rows) hj
    rw [unit_other (-1) hi h] at this; exact this
  | nothing =>
    have := Follows.nothing (n := n + 1) (rows := rows)
    unfold blank at this
    rw [← put_zeros hi] at this; exact this
  | @adds m r t hm hr0 ht0 hr ht =>
    have := Follows.adds hm hr ht
    unfold plus putRow at this
    dsimp only at this
    rw [lin2_put m 1 0 0 i (hr0.length.trans ht0.length.symm), Int.mul_zero, Int.mul_zero, Int.add_zero] at this; exact this
  | @div d r hd h _ hr =>
    have := Follows.div hd (fun c hc => (mem_put hc).elim (fun e => by rw [e]; exact Int.zero_emod _) (h c)) hr
    unfold divide putRow at this
    dsimp only at this
    rw [map_put, Int.zero_ediv] at this; exact this

theorem Never.putRow {i : Nat} {r : Row} (h : Never r) : Never (putRow i r) :=
  ⟨fun c hc => (mem_put hc).elim (fun e => by rw [e]; exact Int.le_refl _) (h.1 c), h.2⟩

/-! ## One elimination -/

/-- The rows of the three kinds, each with its coefficient put back, are among the rows. -/
theorem splitBy_from {d i n : Nat} (hi : i < n) : ∀ {rows : List Row} {j : Nat} {p : Parts}, (∀ r ∈ rows, r.1.length = n) → splitBy d i j rows = .ok p →
    (∀ s ∈ p.free, (put i 0 s.1, s.2) ∈ rows) ∧ (∀ s ∈ p.lowers, (put i (-d) s.1, s.2) ∈ rows) ∧ (∀ s ∈ p.uppers, (put i d s.1, s.2) ∈ rows)
  | [], _, _, _, h => by cases h; exact ⟨nofun, nofun, nofun⟩
  | r :: rows, j, p, hn, h => by
    have hr : ∀ {c : Int}, cAt r.1 i = c → (put i c (without i r.1), r.2) = r := fun hc => by
      rw [← hc, put_without (hn r (.head _) ▸ hi)]
    have ih := fun {q : Parts} (hq : splitBy d i (j + 1) rows = .ok q) => splitBy_from hi (fun r hr => hn r (.tail _ hr)) hq
    have tail : ∀ {c : Int} {ss : List Row}, (∀ s ∈ ss, (put i c s.1, s.2) ∈ rows) → ∀ s ∈ ss, (put i c s.1, s.2) ∈ r :: rows := fun h s hs => .tail _ (h s hs)
    have cons : ∀ {c : Int} {ss : List Row}, cAt r.1 i = c → (∀ s ∈ ss, (put i c s.1, s.2) ∈ rows) →
        ∀ s ∈ ((without i r.1, r.2) : Row) :: ss, (put i c s.1, s.2) ∈ r :: rows := fun hc h s hs => by
      cases hs with
      | head => rw [show (put i _ (without i r.1), r.2) = r from hr hc]; exact .head _
      | tail _ hs => exact .tail _ (h s hs)
    unfold splitBy at h
    dsimp only at h
    split at h
    · rename_i hc
      obtain ⟨q, hq, rfl⟩ := map_ok h
      obtain ⟨h1, h2, h3⟩ := ih hq
      exact ⟨cons hc h1, tail h2, tail h3⟩
    · split at h
      · rename_i hc
        obtain ⟨q, hq, rfl⟩ := map_ok h
        obtain ⟨h1, h2, h3⟩ := ih hq
        exact ⟨tail h1, cons hc h2, tail h3⟩
      · split at h
        · rename_i hc
          obtain ⟨q, hq, rfl⟩ := map_ok h
          obtain ⟨h1, h2, h3⟩ := ih hq
          exact ⟨tail h1, tail h2, cons hc h3⟩
        · cases h

/-- A row times a natural number. -/
theorem Follows.scale {r : Row} (h : Follows n rows r) (f : Nat) : Follows n rows (scale f r) := by
  have := Follows.adds (Int.natCast_nonneg f) h .nothing
  unfold plus blank at this
  dsimp only at this
  rw [lin2_zero_right _ h.length, Int.add_zero] at this; exact this

theorem scaled_follows {d i : Nat} (hn : ∀ r ∈ rows, r.1.length = n) : ∀ s ∈ scaled d i rows, Follows n rows s := fun s hs => by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
  exact (Follows.row hr (hn r hr)).scale _

theorem scaled_length {d i : Nat} (hn : ∀ r ∈ rows, r.1.length = n) : ∀ s ∈ scaled d i rows, s.1.length = n := fun _ hs => (scaled_follows hn _ hs).length

theorem lin2_divided {d : Nat} : ∀ {xs ys : List Int}, xs.length = ys.length → (∀ c ∈ xs, c % (d : Int) = 0) →
    lin2 d (xs.map (· / (d : Int))) 1 ys = M29Range.plus xs ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, h, hd => by
    show ((d : Int) * (x / d) + 1 * y) :: lin2 d (xs.map (· / (d : Int))) 1 ys = (x + y) :: M29Range.plus xs ys
    rw [lin2_divided (Nat.succ.inj h) fun c hc => hd c (.tail _ hc), Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (hd x (.head _))), Int.one_mul]

theorem plus_comm : ∀ (xs ys : List Int), M29Range.plus xs ys = M29Range.plus ys xs
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | x :: xs, y :: ys => by show (x + y) :: _ = (y + x) :: _; rw [plus_comm xs ys, Int.add_comm]

theorem lin2_zero_left (m : Int) : ∀ {n : Nat} {ys : List Int}, ys.length = n → lin2 m (List.replicate n 0) 1 ys = ys
  | 0, [], _ => rfl
  | n + 1, y :: ys, h => by
    show (m * 0 + 1 * y) :: lin2 m (List.replicate n 0) 1 ys = _
    rw [lin2_zero_left m (Nat.succ.inj h), Int.mul_zero, Int.one_mul, Int.zero_add]

/-- **A divided bound and one of the other kind**, with the hidden unknown gone. `c` is its coefficient in the bound that is divided. -/
theorem Follows.joined {d i : Nat} (hd : 0 < d) {c : Int} (hc : c = d ∨ c = -d) {a b : Row} (ha : Follows (n + 1) rows (put i c a.1, a.2))
    (hb : Follows (n + 1) rows (put i (-c) b.1, b.2)) (he : even d a = true) :
    Follows (n + 1) rows (putRow i (M29Range.plus a.1 b.1, d * M36Even.ceil d a.2 + b.2)) := by
  have ha1 : ∀ x ∈ a.1, x % (d : Int) = 0 := fun x hx => beq_iff_eq.mp (List.all_eq_true.mp he x hx)
  have hcd : c % (d : Int) = 0 := by
    rcases hc with rfl | rfl
    · exact Int.emod_self
    · exact Int.emod_eq_zero_of_dvd (Int.dvd_neg.mpr (Int.dvd_refl _))
  have hl : a.1.length = b.1.length := by
    have h1 := ha.length
    have h2 := hb.length
    rw [put_length] at h1 h2
    exact Nat.succ.inj (h1.trans h2.symm)
  have := Follows.adds (Int.natCast_nonneg d) (Follows.div (Nat.ne_of_gt hd) (fun x hx => (mem_put hx).elim (fun e => by rw [e]; exact hcd) (ha1 x)) ha) hb
  unfold plus divide at this
  dsimp only at this
  rw [map_put, lin2_put _ _ _ _ i (by rw [List.length_map]; exact hl), lin2_divided hl ha1, Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hcd), Int.one_mul,
    Int.add_right_neg] at this
  exact this

/-- **Each row that an elimination leaves follows from the rows before it.** The rounding in step M36's `join` is a division of step M23. -/
theorem needs_follow {i : Nat} {l : Left} (hn : ∀ r ∈ rows, r.1.length = n + 1) (h : takeOutAny (n + 1) i rows = .ok l) {r : Row} (hr : Need.row r ∈ l.needs) :
    Follows (n + 1) rows (putRow i r) := by
  obtain ⟨hd, hi, hs⟩ := takeOutAny_ok h
  have hp : 0 < l.magnitude := hd ▸ common_pos i rows
  rw [← hd] at hs
  obtain ⟨h1, h2, h3⟩ := splitBy_from hi (scaled_length hn) hs
  have from_ : ∀ {s : Row}, s ∈ scaled l.magnitude i rows → Follows (n + 1) rows s := fun hs => scaled_follows hn _ hs
  unfold Left.needs needs at hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨s, hs, he⟩ := List.mem_map.mp hr
    cases he
    rcases List.mem_append.mp hs with hs | hs
    · exact from_ (h1 _ hs)
    · have hu := from_ (h3 _ hs)
      have hl := hu.length
      rw [put_length] at hl
      have := Follows.adds (Int.natCast_nonneg l.magnitude) (.unknown hi) hu
      unfold plus at this
      dsimp only at this
      rw [unit_self (-1) (Nat.le_of_lt_succ hi), lin2_put _ _ _ _ i (by rw [List.length_replicate]; exact (Nat.succ.inj hl).symm), lin2_zero_left _ (Nat.succ.inj hl),
        Int.mul_neg, Int.mul_one, Int.one_mul, Int.add_left_neg, Int.mul_zero, Int.zero_add] at this
      exact this
  · obtain ⟨a, ha, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hr
    have hl := from_ (h2 _ ha)
    have hu := from_ (h3 _ hb)
    unfold join at he
    split at he
    · rename_i hev
      cases he
      exact Follows.joined hp (.inr rfl) hl (by rw [Int.neg_neg]; exact hu) hev
    · split at he
      · rename_i hev
        cases he
        rw [plus_comm, Int.add_comm]
        exact Follows.joined hp (.inl rfl) hu hl hev
      · cases he

/-! ## A whole chain -/

/-- A row of the last unknowns among the first ones, with 0 for each that is out. -/
def back : {n m : Nat} → {rows out : List Row} → Chain n rows m out → Row → Row
  | _, _, _, _, .done, r => r
  | _, _, _, _, .take i _ _ _ rest, r => putRow i (back rest r)

theorem back_never : ∀ {n m : Nat} {rows out : List Row} (c : Chain n rows m out) {r : Row}, Never r → Never (back c r)
  | _, _, _, _, .done, _, h => h
  | _, _, _, _, .take _ _ _ _ rest, _, h => (back_never rest h).putRow

/-- **What follows from the last rows of a chain follows from the first ones.** -/
theorem chain_back : ∀ {n m : Nat} {rows out : List Row} (c : Chain n rows m out), (∀ r ∈ rows, r.1.length = n) → ∀ {r : Row},
    Follows m out r → Follows n rows (back c r)
  | _, _, _, _, .done, _, _, h => h
  | _, _, _, _, .take (n := n) (next := next) i l ok suffice rest, hn, r, h => by
    have hi : i ≤ n := Nat.le_of_lt_succ (takeOutAny_ok ok).2.1
    have hs : ∀ s ∈ next, Follows (n + 1) _ (putRow i s) := fun s hs => needs_follow hn ok (by rw [rowsOnly_some suffice]; exact List.mem_map.mpr ⟨s, hs, rfl⟩)
    refine Follows.back hi hs (chain_back rest (fun s hm => ?_) h)
    have := (hs s hm).length
    unfold putRow at this
    rw [put_length] at this; exact Nat.succ.inj this

theorem pairs_consOf (rs : List Row) : pairs (M29Range.consOf rs) = rs := by
  show (rs.map _).map _ = rs
  rw [List.map_map]; exact List.map_id rs

/-- **A derivation for the last rows of a chain means that there is one for the original rows**, whatever the unknowns that went and their order. So a
search that comes before the eliminations loses no contradiction for which step M23 has a derivation. -/
theorem derivation_back {m : Nat} {out : List Row} (hn : ∀ g ∈ gs, g.cs.length = n) (c : Chain n (pairs gs) m out)
    (h : ∃ D, check m (M29Range.consOf out) D = none) : ∃ D, check n gs D = none := by
  obtain ⟨r, h, hr⟩ := derivation_iff.mp h
  rw [pairs_consOf] at h
  exact derivation_iff.mpr ⟨_, chain_back c (fun r hr => by obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr; exact hn g hg) h, back_never c hr⟩

/-- **The other direction, about points**: with a derivation for the original rows, no outcome of step M53 leaves a point. A chain that has come to its end, in any order
and with any limit, then says of each list of numbers that it is no visible part of a solution. It doesn't say so by itself: this has to be found in its rows. -/
theorem nothing_left {D : Derivation} (h : check n gs D = none) (o : Outcome n (pairs gs)) (y : List Nat) (hy : y.length = o.size) : ¬ o.Holds y := fun hh => by
  obtain ⟨z, -, hz⟩ := (M53Mixed.empty_iff o).mp ⟨y, hy, hh⟩
  exact check_sound h (M25Box.rowsOf_holds.mp hz)

end Cleap.Bridge.M70Before
