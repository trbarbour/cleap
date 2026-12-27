import Cleap.Bridge.M23Round

/-!
# Cleap.Bridge.M101Prune: a derivation without the lines that nothing needs (step M101, an experiment)

doc/TASK-LEAN-AFTER-867.md M101; doc/reports/REPORT-M101.md. Step M23's check works out every line of a derivation, also one that no later line and not the end names. **Here such lines are left
out, and the others get new numbers.** No rule, no table and no finder reads this module, and what the check accepts is unchanged.

* `rank keep i`: how many kept lines come before line `i`. It is the new number of a kept line. **It is monotone and defined for every number**, so a line that names itself, a later line or
  no line does so afterwards.
* `prune keep D`: the kept lines, renumbered. The rows they say are untouched.
* `Closed keep D`: a kept line names only kept ones before it, and so does the end.
* `check_kept`: what the check says of `prune keep D`, from the lines of `D`. `prune_check`: an accepted derivation stays accepted, `prune_end`: with the same end row.
* `report`: the check of `D` that looks at the kept lines only, with the numbers of `D`. `prune_line`, `oldLine`: **a refusal of the pruned derivation, read back** as a
  line of `D`, with the reason that is given there.
* `needed D`: the least such set of lines (`needed_closed`, `needed_least`). `compact D` keeps just these.
-/

namespace Cleap.Bridge.M101Prune

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round

/-! ## New numbers -/

/-- The kept lines before line `i`. -/
def rank (keep : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => rank keep i + if keep i then 1 else 0

def renumber (keep : Nat → Bool) : Src → Src
  | .line i => .line (rank keep i)
  | s => s

def renumberRule (keep : Nat → Bool) : Rule → Rule
  | .sum ps => .sum (ps.map fun p => (p.1, renumber keep p.2))
  | .div d s => .div d (renumber keep s)

/-- The kept lines, from number `i` on. -/
def pick (keep : Nat → Bool) : Nat → List Line → List Line
  | _, [] => []
  | i, l :: ls => if keep i then ⟨renumberRule keep l.how, l.says⟩ :: pick keep (i + 1) ls else pick keep (i + 1) ls

def prune (keep : Nat → Bool) (D : Derivation) : Derivation := ⟨pick keep 0 D.lines, renumber keep D.last⟩

/-- The line that a source names. -/
def lineOf : Src → List Nat
  | .line i => [i]
  | _ => []

def ruleLines : Rule → List Nat
  | .sum ps => ps.flatMap fun p => lineOf p.2
  | .div _ s => lineOf s

/-- **Nothing that is kept needs a line that isn't.** What names itself or a later line is wrong anyway, and isn't asked for. -/
structure Closed (keep : Nat → Bool) (D : Derivation) : Prop where
  lines : ∀ (i : Nat) (l : Line), D.lines[i]? = some l → keep i = true → ∀ j ∈ ruleLines l.how, j < i → keep j = true
  last : ∀ j ∈ lineOf D.last, j < D.lines.length → keep j = true

section Rank

variable {keep : Nat → Bool}

theorem rank_succ_of {i : Nat} (h : keep i = true) : rank keep (i + 1) = rank keep i + 1 := by
  show rank keep i + (if keep i then 1 else 0) = _
  rw [ite_eq_left h]
theorem rank_succ_not {i : Nat} (h : keep i = false) : rank keep (i + 1) = rank keep i := by
  show rank keep i + (if keep i then 1 else 0) = _
  rw [h]; rfl

/-- **The order stays.** -/
theorem rank_mono {i j : Nat} (h : i ≤ j) : rank keep i ≤ rank keep j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem rank_lt {i j : Nat} (hk : keep i = true) (h : i < j) : rank keep i < rank keep j :=
  Nat.lt_of_lt_of_le (by rw [rank_succ_of hk]; exact Nat.lt_succ_self _) (rank_mono (Nat.succ_le_of_lt h))

/-- A line gets no larger number. -/
theorem rank_le : ∀ i, rank keep i ≤ i
  | 0 => Nat.le_refl _
  | i + 1 => by
    have := rank_le i
    unfold rank
    split <;> omega

theorem pick_yes {i : Nat} {l : Line} {ls : List Line} (h : keep i = true) : pick keep i (l :: ls) = ⟨renumberRule keep l.how, l.says⟩ :: pick keep (i + 1) ls :=
  ite_eq_left h

theorem pick_no {i : Nat} {l : Line} {ls : List Line} (h : keep i = false) : pick keep i (l :: ls) = pick keep (i + 1) ls := ite_eq_right (by rw [h]; exact nofun)

theorem pick_length : ∀ {ls : List Line} {i : Nat}, rank keep i + (pick keep i ls).length = rank keep (i + ls.length)
  | [], _ => rfl
  | l :: ls, i => by
    have ih := pick_length (ls := ls) (i := i + 1)
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm i, ← ih]
    cases hk : keep i with
    | true => rw [pick_yes hk, List.length_cons, rank_succ_of hk]; omega
    | false => rw [pick_no hk, rank_succ_not hk]

/-- **A kept line is where its new number says.** -/
theorem pick_at : ∀ {ls : List Line} {i k : Nat} {l : Line}, ls[k]? = some l → keep (i + k) = true →
    ∃ m, rank keep i + m = rank keep (i + k) ∧ (pick keep i ls)[m]? = some ⟨renumberRule keep l.how, l.says⟩
  | [], _, _, _, h, _ => nomatch h
  | a :: ls, i, 0, l, h, hk => by
    cases h
    exact ⟨0, rfl, by rw [pick_yes (i := i) hk]; rfl⟩
  | a :: ls, i, k + 1, l, h, hk => by
    have e : i + (k + 1) = i + 1 + k := by omega
    rw [e] at hk ⊢
    obtain ⟨m, h1, h2⟩ := pick_at (ls := ls) h hk
    cases hi : keep i with
    | true =>
      rw [rank_succ_of hi] at h1
      exact ⟨m + 1, by omega, by rw [pick_yes hi]; exact h2⟩
    | false =>
      rw [rank_succ_not hi] at h1
      exact ⟨m, h1, by rw [pick_no hi]; exact h2⟩

end Rank

/-! ## What the check says of the kept lines -/

/-- The only reason that names a line. -/
def renumberWhy (keep : Nat → Bool) : Why → Why
  | .notEarlier i => .notEarlier (rank keep i)
  | w => w

/-- The same row, or the same reason with the new number. -/
def Same (keep : Nat → Bool) : Except Why Row → Except Why Row → Prop
  | .ok r, .ok r' => r' = r
  | .error w, .error w' => w' = renumberWhy keep w
  | _, _ => False

variable {keep : Nat → Bool} {n : Nat} {gs : List Con} {D : Derivation}

/-- **A source has the same row**, for a line `i` of `D` and its new place. -/
theorem find_kept {i : Nat} (hi : i ≤ D.lines.length) {s : Src} (h : ∀ j ∈ lineOf s, j < i → keep j = true) :
    Same keep (find n gs D.lines i s) (find n gs (prune keep D).lines (rank keep i) (renumber keep s)) := by
  cases s with
  | row k =>
    show Same keep (find n gs D.lines i (.row k)) (find n gs D.lines i (.row k))
    dsimp only [find]
    split
    · split
      · exact rfl
      · exact rfl
    · exact rfl
  | unknown j =>
    show Same keep (find n gs D.lines i (.unknown j)) (find n gs D.lines i (.unknown j))
    dsimp only [find]
    split
    · exact rfl
    · exact rfl
  | line j =>
    by_cases hj : j < i
    · obtain ⟨l, hl⟩ : ∃ l, D.lines[j]? = some l := ⟨_, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hj hi)⟩
      have hk := h j (.head _) hj
      obtain ⟨m, h1, h2⟩ := pick_at (keep := keep) (i := 0) hl (by rw [Nat.zero_add]; exact hk)
      rw [Nat.zero_add] at h1
      have e : m = rank keep j := by rw [← h1]; exact (Nat.zero_add m).symm
      subst e
      have hm : (prune keep D).lines[rank keep j]? = some ⟨renumberRule keep l.how, l.says⟩ := h2
      dsimp only [find, renumber]
      rw [hl, hm]
      dsimp only
      rw [ite_eq_left hj, ite_eq_left (rank_lt hk hj)]
      exact rfl
    · have hr : ¬ rank keep j < rank keep i := Nat.not_lt.mpr (rank_mono (Nat.not_lt.mp hj))
      have e : ∀ (ls : List Line) (b k : Nat), ¬ k < b → find n gs ls b (.line k) = .error (.notEarlier k) := fun ls b k hk => by
        dsimp only [find]
        split
        · rw [ite_eq_right hk]
        · rfl
      show Same keep _ (find n gs _ _ (.line (rank keep j)))
      rw [e _ _ _ hj, e _ _ _ hr]; exact rfl

theorem total_kept {f g : Src → Except Why Row} : ∀ {ps : List (Int × Src)}, (∀ p ∈ ps, Same keep (f p.2) (g (renumber keep p.2))) →
    Same keep (total n f ps) (total n g (ps.map fun p => (p.1, renumber keep p.2)))
  | [], _ => rfl
  | (m, s) :: ps, h => by
    have h1 := h _ (.head _)
    have h2 := total_kept (ps := ps) fun p hp => h p (.tail _ hp)
    dsimp only at h1
    rw [List.map_cons]
    unfold total
    split
    · exact rfl
    · generalize f s = a at h1 ⊢
      generalize g (renumber keep s) = a' at h1 ⊢
      generalize total n f ps = b at h2 ⊢
      generalize total n g (ps.map fun p => (p.1, renumber keep p.2)) = b' at h2 ⊢
      cases a <;> cases a' <;> first | exact h1.elim | skip
      · exact h1
      · cases b <;> cases b' <;> first | exact h2.elim | skip
        · exact h2
        · cases h1; cases h2; exact rfl

theorem derive_kept {f g : Src → Except Why Row} : ∀ {R : Rule}, (∀ s, (∀ j ∈ lineOf s, j ∈ ruleLines R) → Same keep (f s) (g (renumber keep s))) →
    Same keep (derive n f R) (derive n g (renumberRule keep R))
  | .sum _, h => total_kept fun p hp => h _ fun _ hj => List.mem_flatMap.mpr ⟨p, hp, hj⟩
  | .div d s, h => by
    have h1 := h s fun _ hj => hj
    dsimp only [derive, renumberRule]
    split
    · exact rfl
    · generalize f s = a at h1 ⊢
      generalize g (renumber keep s) = a' at h1 ⊢
      cases a <;> cases a' <;> first | exact h1.elim | skip
      · exact h1
      · cases h1
        dsimp only
        split <;> exact rfl

/-- **A kept line is right or wrong as it was**, for the same reason. -/
theorem wrong_kept (hc : Closed keep D) {i : Nat} {l : Line} (hl : D.lines[i]? = some l) (hk : keep i = true) :
    wrong n (find n gs (prune keep D).lines (rank keep i)) ⟨renumberRule keep l.how, l.says⟩ = (wrong n (find n gs D.lines i) l).map (renumberWhy keep) := by
  have hi : i ≤ D.lines.length := Nat.le_of_lt (List.getElem?_eq_some_iff.mp hl).1
  have h : Same keep (derive n (find n gs D.lines i) l.how) (derive n (find n gs (prune keep D).lines (rank keep i)) (renumberRule keep l.how)) :=
    derive_kept fun s hs => find_kept hi fun j hj hlt => hc.lines i l hl hk j (hs j hj) hlt
  unfold wrong
  dsimp only
  generalize derive n (find n gs D.lines i) l.how = a at h ⊢
  generalize derive n (find n gs (prune keep D).lines (rank keep i)) (renumberRule keep l.how) = a' at h ⊢
  cases a <;> cases a' <;> first | exact h.elim | skip
  · cases h; rfl
  · cases h
    dsimp only
    split <;> rfl

/-- The first wrong one among the kept lines from number `i` on, with its number and reason in `D`. -/
def firstKept (n : Nat) (gs : List Con) (keep : Nat → Bool) (all : List Line) : Nat → List Line → Option (Nat × Why)
  | _, [] => none
  | i, l :: ls => if keep i then
      match wrong n (find n gs all i) l with
      | some w => some (i, w)
      | none => firstKept n gs keep all (i + 1) ls
    else firstKept n gs keep all (i + 1) ls

def Refused.renumber (keep : Nat → Bool) : Refused → Refused
  | .line i w => .line (rank keep i) (renumberWhy keep w)
  | .last w => .last (renumberWhy keep w)

theorem firstWrong_kept (hc : Closed keep D) : ∀ {ls : List Line} {i : Nat}, (∀ k l, ls[k]? = some l → D.lines[i + k]? = some l) →
    firstWrong n gs (prune keep D).lines (rank keep i) (pick keep i ls) = (firstKept n gs keep D.lines i ls).map fun p => .line (rank keep p.1) (renumberWhy keep p.2)
  | [], _, _ => rfl
  | l :: ls, i, h => by
    have ih := firstWrong_kept hc (ls := ls) (i := i + 1) fun k l' hk => by
      rw [Nat.add_assoc, Nat.add_comm 1 k]; exact h (k + 1) l' hk
    have h0 : D.lines[i]? = some l := h 0 l rfl
    unfold firstKept
    cases hk : keep i with
    | false =>
      rw [rank_succ_not hk] at ih
      rw [pick_no hk, ite_eq_right nofun]; exact ih
    | true =>
      rw [rank_succ_of hk] at ih
      rw [pick_yes hk, ite_eq_left rfl]
      unfold firstWrong
      rw [wrong_kept hc h0 hk]
      cases wrong n (find n gs D.lines i) l with
      | some w => rfl
      | none => exact ih

/-- What is wrong with the end alone. -/
def endWrong (n : Nat) (gs : List Con) (D : Derivation) : Option Why := match find n gs D.lines D.lines.length D.last with
  | .error w => some w
  | .ok r => ends r

theorem ends_named {r : Row} {w : Why} (h : ends r = some w) : renumberWhy keep w = w := by
  unfold ends at h
  split at h
  · cases h; rfl
  · split at h
    · cases h
    · cases h; rfl

/-- The end has the same row, or is wrong for the same reason. -/
theorem prune_end (hc : Closed keep D) :
    Same keep (find n gs D.lines D.lines.length D.last) (find n gs (prune keep D).lines (prune keep D).lines.length (prune keep D).last) := by
  have hl : (prune keep D).lines.length = rank keep D.lines.length := by
    have := pick_length (keep := keep) (ls := D.lines) (i := 0)
    rw [Nat.zero_add] at this
    exact (Nat.zero_add _).symm.trans this
  rw [hl]
  exact find_kept (Nat.le_refl _) hc.last

/-- **The check of `D` that looks at the kept lines only.** Its lines and reasons are those of `D`. -/
def report (n : Nat) (gs : List Con) (keep : Nat → Bool) (D : Derivation) : Option Refused :=
  match firstKept n gs keep D.lines 0 D.lines with
  | some (i, w) => some (.line i w)
  | none => (endWrong n gs D).map .last

/-- **What the check says of the pruned derivation is that report**, with the new numbers. -/
theorem check_kept (hc : Closed keep D) : check n gs (prune keep D) = (report n gs keep D).map (Refused.renumber keep) := by
  have h1 := firstWrong_kept (n := n) (gs := gs) hc (ls := D.lines) (i := 0) fun k l hk => by rw [Nat.zero_add]; exact hk
  have h2 := prune_end (n := n) (gs := gs) hc
  unfold check report endWrong
  rw [show firstWrong n gs (prune keep D).lines 0 (prune keep D).lines = _ from h1]
  cases firstKept n gs keep D.lines 0 D.lines with
  | some p => rfl
  | none =>
    generalize find n gs D.lines D.lines.length D.last = a at h2 ⊢
    generalize find n gs (prune keep D).lines (prune keep D).lines.length (prune keep D).last = a' at h2 ⊢
    cases a <;> cases a' <;> first | exact h2.elim | skip
    · cases h2; rfl
    · rename_i r _
      cases h2
      show (ends r).map Refused.last = ((ends r).map Refused.last).map _
      cases he : ends r with
      | none => rfl
      | some w => exact congrArg (fun w => some (Refused.last w)) (ends_named he).symm

/-- **An accepted derivation stays accepted**, for any closed set of lines. -/
theorem prune_check (hc : Closed keep D) (h : check n gs D = none) : check n gs (prune keep D) = none := by
  unfold check at h
  split at h
  · cases h
  · rename_i hw
    have h1 : firstKept n gs keep D.lines 0 D.lines = none := by
      have hr : ∀ {ls : List Line} {i : Nat}, firstWrong n gs D.lines i ls = none → firstKept n gs keep D.lines i ls = none := by
        intro ls
        induction ls with
        | nil => exact fun _ => rfl
        | cons l ls ih =>
          intro i h
          unfold firstWrong at h
          split at h
          · cases h
          · rename_i hl
            unfold firstKept
            rw [hl, ih h]
            split <;> rfl
      exact hr hw
    have h2 : endWrong n gs D = none := by
      unfold endWrong
      split at h
      · cases h
      · rename_i hr
        rw [hr]; exact Option.map_eq_none_iff.mp h
    rw [check_kept hc]
    unfold report
    rw [h1, h2]; rfl

/-! ## Refusals, read back -/

theorem firstKept_iff {all : List Line} : ∀ {ls : List Line} {i j : Nat} {w : Why}, firstKept n gs keep all i ls = some (j, w) ↔
    ∃ k l, j = i + k ∧ ls[k]? = some l ∧ keep j = true ∧ wrong n (find n gs all j) l = some w ∧
      ∀ k' l', k' < k → ls[k']? = some l' → keep (i + k') = true → wrong n (find n gs all (i + k')) l' = none
  | [], _, _, _ => ⟨nofun, fun ⟨_, _, _, h, _⟩ => nomatch h⟩
  | a :: ls, i, j, w => by
    have ih := firstKept_iff (all := all) (ls := ls) (i := i + 1) (j := j) (w := w)
    have shift : ∀ k, i + (k + 1) = i + 1 + k := fun k => by omega
    -- the tail alone, where line `i` isn't wrong or isn't kept
    have tail : (keep i = true → wrong n (find n gs all i) a = none) → (firstKept n gs keep all (i + 1) ls = some (j, w) ↔
        ∃ k l, j = i + k ∧ (a :: ls)[k]? = some l ∧ keep j = true ∧ wrong n (find n gs all j) l = some w ∧
          ∀ k' l', k' < k → (a :: ls)[k']? = some l' → keep (i + k') = true → wrong n (find n gs all (i + k')) l' = none) := fun ha => by
      rw [ih]
      constructor
      · rintro ⟨k, l, h1, h2, h3, h4, h5⟩
        refine ⟨k + 1, l, h1.trans (shift k).symm, h2, h3, h4, fun k' l' hk hl' hkeep => ?_⟩
        cases k' with
        | zero => cases hl'; exact ha hkeep
        | succ k' => rw [shift] at hkeep ⊢; exact h5 k' l' (Nat.lt_of_succ_lt_succ hk) hl' hkeep
      · rintro ⟨k, l, h1, h2, h3, h4, h5⟩
        cases k with
        | zero =>
          cases h2
          rw [Nat.add_zero] at h1
          subst h1
          rw [ha h3] at h4; cases h4
        | succ k =>
          refine ⟨k, l, h1.trans (shift k), h2, h3, h4, fun k' l' hk hl' hkeep => ?_⟩
          rw [← shift] at hkeep ⊢
          exact h5 (k' + 1) l' (Nat.succ_lt_succ hk) hl' hkeep
    unfold firstKept
    split
    · rename_i hk
      split
      · rename_i w' hw
        constructor
        · intro h
          cases h
          exact ⟨0, a, rfl, rfl, hk, hw, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
        · rintro ⟨k, l, h1, h2, -, h4, h5⟩
          cases k with
          | zero =>
            cases h2
            rw [Nat.add_zero] at h1
            subst h1
            rw [hw] at h4; cases h4; rfl
          | succ k =>
            have := h5 0 a (Nat.succ_pos _) rfl hk
            rw [Nat.add_zero, hw] at this; cases this
      · rename_i hw
        exact tail fun _ => hw
    · rename_i hk
      exact tail fun h => absurd h hk

/-- **A wrong line of the pruned derivation is a wrong line of `D`**, the first one among the kept, and `D`'s own reason is the one that is reported, but for the number of a line that isn't
earlier. A line that was left out may be wrong as well, and before it. -/
theorem prune_line (hc : Closed keep D) {j : Nat} {w' : Why} : check n gs (prune keep D) = some (.line j w') ↔
    ∃ i l w, D.lines[i]? = some l ∧ keep i = true ∧ rank keep i = j ∧ wrong n (find n gs D.lines i) l = some w ∧ renumberWhy keep w = w' ∧
      ∀ k l', k < i → D.lines[k]? = some l' → keep k = true → wrong n (find n gs D.lines k) l' = none := by
  rw [check_kept hc]
  unfold report
  constructor
  · intro h
    cases hf : firstKept n gs keep D.lines 0 D.lines with
    | none =>
      rw [hf] at h
      cases he : endWrong n gs D <;> rw [he] at h <;> cases h
    | some p =>
      obtain ⟨i, w⟩ := p
      rw [hf] at h
      cases h
      obtain ⟨k, l, h1, h2, h3, h4, h5⟩ := firstKept_iff.mp hf
      rw [Nat.zero_add] at h1
      subst h1
      exact ⟨i, l, w, h2, h3, rfl, h4, rfl, fun k l' hk hl' hkeep => by have := h5 k l' hk hl'; rw [Nat.zero_add] at this; exact this hkeep⟩
  · rintro ⟨i, l, w, h2, h3, rfl, h4, rfl, h5⟩
    rw [firstKept_iff.mpr ⟨i, l, (Nat.zero_add i).symm, h2, h3, h4, fun k l' hk hl' => by rw [Nat.zero_add]; exact h5 k l' hk hl'⟩]; rfl

/-- **If the first wrong line of `D` is kept, it is the first wrong one afterwards.** -/
theorem prune_first (hc : Closed keep D) {i : Nat} {w : Why} (h : check n gs D = some (.line i w)) (hk : keep i = true) :
    check n gs (prune keep D) = some (.line (rank keep i) (renumberWhy keep w)) := by
  have hw : firstWrong n gs D.lines 0 D.lines = some (.line i w) := by
    unfold check at h
    split at h
    · rename_i hw; exact hw.trans h
    · split at h
      · cases h
      · rename_i r _
        cases he : ends r <;> rw [he] at h <;> cases h
  have spec : ∀ {ls : List Line} {j : Nat}, firstWrong n gs D.lines j ls = some (.line i w) → firstKept n gs keep D.lines j ls = some (i, w) := by
    intro ls
    induction ls with
    | nil => exact nofun
    | cons l ls ih =>
      intro j h
      unfold firstWrong at h
      unfold firstKept
      split at h
      · rename_i hl
        cases h
        rw [ite_eq_left hk, hl]
      · rename_i hl
        rw [hl, ih h]
        split <;> rfl
  rw [check_kept hc]
  unfold report
  rw [spec hw]; rfl

/-- The number in `D` of line `j` of the pruned derivation. -/
def oldLine (keep : Nat → Bool) (D : Derivation) (j : Nat) : Option Nat := ((List.range D.lines.length).filter keep)[j]?

/-- **`oldLine` undoes the new numbers.** -/
theorem oldLine_rank {i : Nat} (hi : i < D.lines.length) (hk : keep i = true) : oldLine keep D (rank keep i) = some i := by
  unfold oldLine
  generalize D.lines.length = m at hi
  have hl : ∀ m, ((List.range m).filter keep).length = rank keep m := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih]
      cases hm : keep m with
      | true => rw [rank_succ_of hm, List.filter_cons_of_pos hm]; rfl
      | false => rw [rank_succ_not hm, List.filter_cons_of_neg (by rw [hm]; exact nofun)]; rfl
  induction m with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    rw [List.range_succ, List.filter_append]
    by_cases h : i < m
    · rw [List.getElem?_append_left (by rw [hl]; exact rank_lt hk h)]; exact ih h
    · have e : i = m := by omega
      subst e
      rw [List.getElem?_append_right (by rw [hl]; exact Nat.le_refl _), hl, Nat.sub_self, List.filter_cons_of_pos hk]; rfl

/-! ## The lines that are needed -/

/-- From the last line to the first: a line that is needed asks for the earlier ones that it names. -/
def collect : Nat → List Line → List Nat → List Nat
  | _, [], acc => acc
  | i, l :: ls, acc =>
    let later := collect (i + 1) ls acc
    if i ∈ later then (ruleLines l.how).filter (· < i) ++ later else later

def needed (D : Derivation) (i : Nat) : Bool := decide (i ∈ collect 0 D.lines (lineOf D.last))

/-- **The derivation with the needed lines only.** -/
def compact (D : Derivation) : Derivation :=
  let ks := collect 0 D.lines (lineOf D.last)
  prune (fun i => decide (i ∈ ks)) D

theorem collect_mono {acc : List Nat} {x : Nat} (h : x ∈ acc) : ∀ {ls : List Line} {i : Nat}, x ∈ collect i ls acc
  | [], _ => h
  | l :: ls, i => by
    have ih := collect_mono h (ls := ls) (i := i + 1)
    unfold collect
    dsimp only
    split
    · exact List.mem_append_right _ ih
    · exact ih

/-- What a line asks for comes before it. -/
theorem collect_later {acc : List Nat} {l : Line} {ls : List Line} {i x : Nat} (hx : i ≤ x) (h : x ∈ collect i (l :: ls) acc) : x ∈ collect (i + 1) ls acc := by
  unfold collect at h
  dsimp only at h
  split at h
  · rcases List.mem_append.mp h with h | h
    · have := of_decide_eq_true (List.mem_filter.mp h).2
      omega
    · exact h
  · exact h

theorem collect_closed {acc : List Nat} : ∀ {ls : List Line} {i k : Nat} {l : Line}, ls[k]? = some l → i + k ∈ collect i ls acc →
    ∀ j ∈ ruleLines l.how, j < i + k → j ∈ collect i ls acc
  | [], _, _, _, h, _, _, _, _ => nomatch h
  | a :: ls, i, k, l, h, hk, j, hj, hlt => by
    have hk' := collect_later (Nat.le_add_right i k) hk
    unfold collect
    dsimp only
    cases k with
    | zero =>
      cases h
      rw [ite_eq_left (show i ∈ collect (i + 1) ls acc from hk')]
      exact List.mem_append_left _ (List.mem_filter.mpr ⟨hj, decide_eq_true hlt⟩)
    | succ k =>
      have e : i + (k + 1) = i + 1 + k := by omega
      rw [e] at hk' hlt
      have := collect_closed (ls := ls) h hk' j hj hlt
      split
      · exact List.mem_append_right _ this
      · exact this

/-- **The needed lines are closed**, for any derivation, also a wrong one. -/
theorem needed_closed : Closed (needed D) D where
  lines i l hl hk j hj hlt := decide_eq_true (by
    have := collect_closed (i := 0) hl (by rw [Nat.zero_add]; exact of_decide_eq_true hk) j hj (by rw [Nat.zero_add]; exact hlt)
    exact this)
  last j hj _ := decide_eq_true (collect_mono hj)

/-- **They are in every closed set.** So none of them can go. -/
theorem needed_least (hc : Closed keep D) {i : Nat} (hi : i < D.lines.length) (h : needed D i = true) : keep i = true := by
  have key : ∀ {ls : List Line} {s : Nat}, (∀ k l, ls[k]? = some l → D.lines[s + k]? = some l) → ∀ x ∈ collect s ls (lineOf D.last), x < D.lines.length → keep x = true := by
    intro ls
    induction ls with
    | nil => exact fun _ x hx => hc.last x hx
    | cons l ls ih =>
      intro s hs x hx hlt
      have ih := ih (s := s + 1) fun k l' hk => by rw [Nat.add_assoc, Nat.add_comm 1 k]; exact hs (k + 1) l' hk
      have h0 : D.lines[s]? = some l := hs 0 l rfl
      unfold collect at hx
      dsimp only at hx
      split at hx
      · rename_i hm
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
          exact hc.lines s l h0 (ih s hm (List.getElem?_eq_some_iff.mp h0).1) x h1 (of_decide_eq_true h2)
        · exact ih x hx hlt
      · exact ih x hx hlt
  exact key (s := 0) (fun k l hk => by rw [Nat.zero_add]; exact hk) i (of_decide_eq_true h) hi

theorem rank_of_subset {keep' : Nat → Bool} : ∀ {m : Nat}, (∀ i, i < m → keep i = true → keep' i = true) → rank keep m ≤ rank keep' m
  | 0, _ => Nat.le_refl _
  | m + 1, h => by
    have ih := rank_of_subset (m := m) fun i hi => h i (Nat.lt_succ_of_lt hi)
    unfold rank
    cases hk : keep m with
    | true => rw [h m (Nat.lt_succ_self m) hk]; exact Nat.add_le_add_right ih _
    | false => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem prune_length : (prune keep D).lines.length = rank keep D.lines.length := by
  have := pick_length (keep := keep) (ls := D.lines) (i := 0)
  rw [Nat.zero_add] at this
  exact (Nat.zero_add _).symm.trans this

/-- **No closed set gives fewer lines.** -/
theorem compact_shortest (hc : Closed keep D) : (compact D).lines.length ≤ (prune keep D).lines.length := by
  show (prune (needed D) D).lines.length ≤ _
  rw [prune_length, prune_length]
  exact rank_of_subset fun _ hi h => needed_least hc hi h

/-- **An accepted derivation stays accepted.** -/
theorem compact_check (h : check n gs D = none) : check n gs (compact D) = none := prune_check needed_closed h

/-- **The row at the end is the same.** -/
theorem compact_end {r : Row} (h : find n gs D.lines D.lines.length D.last = .ok r) :
    find n gs (compact D).lines (compact D).lines.length (compact D).last = .ok r := by
  have := prune_end (n := n) (gs := gs) (needed_closed (D := D))
  rw [h] at this
  show find n gs (prune (needed D) D).lines (prune (needed D) D).lines.length (prune (needed D) D).last = _
  generalize find n gs (prune (needed D) D).lines (prune (needed D) D).lines.length (prune (needed D) D).last = a at this ⊢
  cases a with
  | error _ => exact this.elim
  | ok _ => exact congrArg _ this

end Cleap.Bridge.M101Prune
