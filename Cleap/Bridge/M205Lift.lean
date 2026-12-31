import Cleap.Bridge.M101Prune
import Cleap.Bridge.M196Round

/-!
# Cleap.Bridge.M205Lift: evidence about the divided guards, turned into evidence about the written ones (step M205, an experiment)

doc/TASK-LEAN-AFTER-1508.md M205; doc/reports/REPORT-M205.md. The finder divides each guard by the common divisor of its coefficients and searches the divided ones. `M174Divide.lift` turns a derivation from them into one from the guards as written: the
divisions are its first lines, and lines that nothing needs are left out. Until now only the kernel's check of each single result said that this works.

* `pruned_prune`: `M30Bound.pruned` is step M101's `prune` for the lines that it keeps, if each of them names earlier lines only.
* `lift_check`: **what the ordinary check accepts for the divided rows, it accepts for the written ones after `lift`.** There is no other premise: not on the width of the rows, not on the size of the numbers, and not on the round that found it.
* `look_accepted`: **so each "no" of the first search has evidence that the check accepts**, and `command_accepted` for both searches. `Room.accepted`: with step M196, where no fractions satisfy the divided guards and the request has room.

This is about the check as a function. How long the kernel takes for it, and which limits stop it, is another question (report §3). The command doesn't read this module.
-/

namespace Cleap.Bridge.M205Lift

open Cleap.Bridge.LeastPoint (Con Sol)
open Cleap.Bridge.M20Linear (gcds)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (pruned)
open Cleap.Bridge.M101Prune
open Cleap.Bridge.M174Divide (tight divisions source lifted lift)
open Cleap.Bridge.NegFind (Found)

/-! ## Lines that are left out -/

/-- The lines that `pruned` keeps, from number `i` on. -/
def uses : Nat → List Line → List Nat → List Nat
  | _, [], acc => acc
  | i, l :: ls, acc => let used := uses (i + 1) ls acc; if used.contains i then ruleLines l.how ++ used else used

/-- Whether `pruned` keeps a line. -/
def kept (D : Derivation) (i : Nat) : Bool := (uses 0 D.lines (lineOf D.last)).contains i

theorem named_lineOf (s : Src) : M30Bound.named s = lineOf s := by cases s <;> rfl

theorem named_ruleLines : ∀ R : Rule, M30Bound.Rule.named R = ruleLines R
  | .div _ s => named_lineOf s
  | .sum _ => congrArg (List.flatMap · _) (funext fun _ => named_lineOf _)

theorem uses_foldr {acc : List Nat} : ∀ (ls : List Line) (i : Nat),
    (ls.zipIdx i).foldr (init := acc) (fun (l, i) used => if used.contains i then M30Bound.Rule.named l.how ++ used else used) = uses i ls acc
  | [], _ => rfl
  | l :: ls, i => by
    rw [List.zipIdx_cons, List.foldr_cons, uses_foldr ls (i + 1)]
    dsimp only
    rw [named_ruleLines]; rfl

theorem uses_mono {acc : List Nat} {x : Nat} (h : x ∈ acc) : ∀ {ls : List Line} {i : Nat}, x ∈ uses i ls acc
  | [], _ => h
  | l :: ls, i => by
    unfold uses
    dsimp only
    split
    · exact List.mem_append_right _ (uses_mono h)
    · exact uses_mono h

/-- **Why a line is kept**: the end names it, or a line that is kept. -/
theorem uses_why {acc : List Nat} {x : Nat} : ∀ {ls : List Line} {i : Nat}, x ∈ uses i ls acc → x ∈ acc ∨ ∃ (k : Nat) (l : Line), ls[k]? = some l ∧ x ∈ ruleLines l.how
  | [], _, h => .inl h
  | l :: ls, i, h => by
    have more (h : x ∈ uses (i + 1) ls acc) : x ∈ acc ∨ ∃ (k : Nat) (l' : Line), (l :: ls)[k]? = some l' ∧ x ∈ ruleLines l'.how := (uses_why h).imp_right fun ⟨k, l', h1, h2⟩ => ⟨k + 1, l', h1, h2⟩
    unfold uses at h
    dsimp only at h
    split at h
    · rcases List.mem_append.mp h with h | h
      · exact .inr ⟨0, l, rfl, h⟩
      · exact more h
    · exact more h

/-- A kept line names kept ones, if each line names earlier ones only. -/
theorem uses_closed {acc : List Nat} : ∀ {ls : List Line} {i : Nat}, (∀ k l, ls[k]? = some l → ∀ j ∈ ruleLines l.how, j < i + k) →
    ∀ {k : Nat} {l : Line}, ls[k]? = some l → i + k ∈ uses i ls acc → ∀ j ∈ ruleLines l.how, j ∈ uses i ls acc
  | [], _, _, _, _, h, _, _, _ => nomatch h
  | a :: ls, i, early, k, l, h, hk, j, hj => by
    have later : i + k ∈ uses (i + 1) ls acc := by
      unfold uses at hk
      dsimp only at hk
      split at hk
      · rcases List.mem_append.mp hk with hk | hk
        · exact absurd (early 0 a rfl _ hk) (by omega)
        · exact hk
      · exact hk
    unfold uses
    dsimp only
    cases k with
    | zero =>
      cases h
      rw [ite_eq_left (show (uses (i + 1) ls acc).contains i = true from List.contains_iff_mem.mpr later)]
      exact List.mem_append_left _ hj
    | succ k =>
      have e : i + (k + 1) = i + 1 + k := by omega
      have := uses_closed (ls := ls) (i := i + 1) (fun k l h j hj => by have := early (k + 1) l h j hj; omega) h (e ▸ later) j hj
      split
      · exact List.mem_append_right _ this
      · exact this

/-- Each line names earlier ones only, and the end one of the lines. -/
structure Early (D : Derivation) : Prop where
  lines : ∀ (k : Nat) (l : Line), D.lines[k]? = some l → ∀ j ∈ ruleLines l.how, j < k
  last : ∀ j ∈ lineOf D.last, j < D.lines.length

variable {n : Nat} {gs : List Con} {D : Derivation}

theorem kept_closed (h : Early D) : Closed (kept D) D where
  lines i l hl hk j hj _ := List.contains_iff_mem.mpr (uses_closed (fun k l h' j hj => by rw [Nat.zero_add]; exact h.lines k l h' j hj) hl (by rw [Nat.zero_add]; exact List.contains_iff_mem.mp hk) j hj)
  last j hj _ := List.contains_iff_mem.mpr (uses_mono hj)

/-- **The new number of a kept line** is step M101's. -/
theorem place {keep : Nat → Bool} : ∀ {ls : List Line} {i j : Nat}, i ≤ j → j < i + ls.length → keep j = true →
    ∃ m, ((ls.zipIdx i).filter (keep ·.2)).findIdx? (·.2 = j) = some m ∧ rank keep i + m = rank keep j
  | [], i, j, h1, h2, _ => absurd h2 (Nat.not_lt.mpr h1)
  | l :: ls, i, j, h1, h2, hk => by
    rw [List.zipIdx_cons]
    by_cases e : i = j
    · subst e
      rw [List.filter_cons_of_pos (p := fun p : Line × Nat => keep p.2) (a := (l, i)) hk, List.findIdx?_cons, ite_eq_left (decide_eq_true rfl)]
      exact ⟨0, rfl, rfl⟩
    · obtain ⟨m, h3, h4⟩ := place (keep := keep) (ls := ls) (i := i + 1) (j := j) (by omega) (by rw [List.length_cons] at h2; omega) hk
      cases hi : keep i with
      | true =>
        rw [List.filter_cons_of_pos (p := fun p : Line × Nat => keep p.2) (a := (l, i)) hi, List.findIdx?_cons, ite_eq_right (by exact fun h => e (of_decide_eq_true h)), h3]
        rw [rank_succ_of hi] at h4
        exact ⟨m + 1, rfl, by omega⟩
      | false =>
        rw [List.filter_cons_of_neg (p := fun p : Line × Nat => keep p.2) (a := (l, i)) (by rw [hi]; exact nofun), h3]
        rw [rank_succ_not hi] at h4
        exact ⟨m, rfl, h4⟩

/-- `pruned`'s new numbers. -/
def fresh (ks : List (Line × Nat)) : Src → Src
  | .line i => .line ((ks.findIdx? (·.2 = i)).getD 0)
  | s => s

def freshRule (ks : List (Line × Nat)) : Rule → Rule
  | .sum ps => .sum (ps.map fun (m, s) => (m, fresh ks s))
  | .div d s => .div d (fresh ks s)

theorem freshRule_eq {keep : Nat → Bool} {ks : List (Line × Nat)} : ∀ {R : Rule}, (∀ s, (∀ j ∈ lineOf s, j ∈ ruleLines R) → fresh ks s = renumber keep s) → freshRule ks R = renumberRule keep R
  | .sum _, h => congrArg Rule.sum (List.map_congr_left fun p hp => congrArg (Prod.mk p.1) (h p.2 fun _ hj => List.mem_flatMap.mpr ⟨p, hp, hj⟩))
  | .div d s, h => congrArg (Rule.div d) (h s fun _ hj => hj)

/-- **`pruned` is step M101's `prune`.** -/
theorem pruned_prune (h : Early D) : pruned D = prune (kept D) D := by
  have closed := kept_closed h
  let ks := D.lines.zipIdx.filter fun p => kept D p.2
  have e : pruned D = ⟨ks.map fun p => { p.1 with how := freshRule ks p.1.how }, fresh ks D.last⟩ := by
    unfold pruned
    dsimp only
    rw [uses_foldr, named_lineOf]
    have (s : Src) : (match s with | .line i => Src.line ((ks.findIdx? (·.2 = i)).getD 0) | s => s) = fresh ks s := by cases s <;> rfl
    refine congr (congrArg Derivation.mk (List.map_congr_left fun p _ => ?_)) (this _)
    refine congrArg (Line.mk · p.1.says) ?_
    cases p.1.how with
    | sum ps => exact congrArg Rule.sum (List.map_congr_left fun q _ => congrArg (Prod.mk q.1) (this _))
    | div d s => exact congrArg (Rule.div d) (this _)
  have same (s : Src) (hs : ∀ j ∈ lineOf s, j < D.lines.length ∧ kept D j = true) : fresh ks s = renumber (kept D) s := by
    cases s with
    | row | unknown => rfl
    | line j =>
      obtain ⟨h1, h2⟩ := hs j (.head _)
      obtain ⟨m, h3, h4⟩ := place (keep := kept D) (ls := D.lines) (i := 0) (Nat.zero_le j) (by omega) h2
      show Src.line ((ks.findIdx? _).getD 0) = Src.line _
      rw [show ks.findIdx? _ = some m from h3, ← h4]
      exact congrArg Src.line (Nat.zero_add m).symm
  have lines : ∀ (ls : List Line) (i : Nat), (∀ k l, ls[k]? = some l → D.lines[i + k]? = some l) →
      ((ls.zipIdx i).filter fun p => kept D p.2).map (fun p => ({ p.1 with how := freshRule ks p.1.how } : Line)) = pick (kept D) i ls := by
    intro ls
    induction ls with
    | nil => exact fun _ _ => rfl
    | cons l ls ih =>
      intro i hs
      have ih := ih (i + 1) fun k l' hk => by rw [Nat.add_assoc, Nat.add_comm 1 k]; exact hs (k + 1) l' hk
      have h0 : D.lines[i]? = some l := hs 0 l rfl
      rw [List.zipIdx_cons]
      cases hk : kept D i with
      | false => rw [List.filter_cons_of_neg (p := fun p : Line × Nat => kept D p.2) (a := (l, i)) (by rw [hk]; exact nofun), pick_no hk, ih]
      | true =>
        rw [List.filter_cons_of_pos (p := fun p : Line × Nat => kept D p.2) (a := (l, i)) hk, List.map_cons, pick_yes hk, ih]
        refine congrArg (· :: _) (congrArg (Line.mk · l.says) (freshRule_eq fun s hs => same s fun j hj => ?_))
        have := h.lines i l h0 j (hs j hj)
        exact ⟨Nat.lt_trans this (List.getElem?_eq_some_iff.mp h0).1, closed.lines i l h0 hk j (hs j hj) this⟩
  rw [e]
  exact congr (congrArg Derivation.mk (lines D.lines 0 fun k l hk => by rw [Nat.zero_add]; exact hk)) (same _ fun j hj => ⟨h.last j hj, closed.last j hj (h.last j hj)⟩)

/-- **What `pruned` needs**: the kept lines are right, and the end is. The others may be wrong. -/
theorem pruned_check (h : Early D) (right : ∀ (i : Nat) (l : Line), D.lines[i]? = some l → kept D i = true → derive n (find n gs D.lines i) l.how = .ok l.says) {r : Row}
    (last : find n gs D.lines D.lines.length D.last = .ok r) (never : ends r = none) : check n gs (pruned D) = none := by
  rw [pruned_prune h, check_kept (kept_closed h)]
  have h1 : firstKept n gs (kept D) D.lines 0 D.lines = none := by
    cases e : firstKept n gs (kept D) D.lines 0 D.lines with
    | none => rfl
    | some p =>
      obtain ⟨j, w⟩ := p
      obtain ⟨k, l, rfl, h2, h3, h4, -⟩ := firstKept_iff.mp e
      rw [Nat.zero_add] at h3 h4
      unfold wrong at h4
      rw [right k l h2 h3] at h4
      dsimp only at h4
      rw [ite_eq_left rfl] at h4; cases h4
  unfold report endWrong
  rw [h1, last]
  dsimp only
  rw [never]; rfl

/-! ## The divisions -/

/-- The line that divides row `i`. -/
def divided (c : Con) (i : Nat) : Line := ⟨.div (gcds c.cs) (.row i), ((tight c).cs, (tight c).k)⟩

theorem divisions_mem {p : Nat × Line} (h : p ∈ divisions gs) : ∃ c, gs[p.1]? = some c ∧ ¬ gcds c.cs ≤ 1 ∧ p.2 = divided c p.1 := by
  obtain ⟨⟨c, i⟩, hc, e⟩ := List.mem_filterMap.mp h
  dsimp only at e
  split at e
  · cases e
  · next hg => cases e; exact ⟨c, List.mem_zipIdx_iff_getElem?.mp hc, hg, rfl⟩

theorem divisions_has {i : Nat} {c : Con} (h : gs[i]? = some c) (hg : ¬ gcds c.cs ≤ 1) : (i, divided c i) ∈ divisions gs :=
  List.mem_filterMap.mpr ⟨(c, i), List.mem_zipIdx_iff_getElem?.mpr h, ite_eq_right hg⟩

/-- **The divided row follows from the written one**, if that has a coefficient for each unknown. -/
theorem divided_right {i : Nat} {c : Con} (h : gs[i]? = some c) (hw : c.cs.length = n) (hg : ¬ gcds c.cs ≤ 1) (ls : List Line) (b : Nat) :
    derive n (find n gs ls b) (divided c i).how = .ok (divided c i).says := by
  have all : ∀ (cs : List Int) (j : Nat), (∀ x ∈ cs, (gcds c.cs : Int) ∣ x) → firstLeft (gcds c.cs) cs j = none := by
    intro cs
    induction cs with
    | nil => exact fun _ _ => rfl
    | cons x cs ih =>
      intro j hx
      unfold firstLeft
      rw [ite_eq_left (Int.emod_eq_zero_of_dvd (hx x (.head _)))]
      exact ih _ fun y hy => hx y (.tail _ hy)
  unfold divided
  dsimp only [derive, find]
  rw [ite_eq_right (by omega), h]
  dsimp only
  rw [ite_eq_left hw]
  dsimp only
  rw [all _ 0 M174Divide.gcds_each]
  unfold tight
  rw [ite_eq_right hg]; rfl

/-! ## The derivation from the written rows -/

/-- The derivation before unneeded lines are left out. -/
def whole (gs : List Con) (D : Derivation) : Derivation :=
  ⟨(divisions gs).map (·.2) ++ D.lines.map fun l => { l with how := lifted (divisions gs) l.how }, source (divisions gs) D.last⟩

theorem lift_eq : lift gs D = pruned (whole gs D) := rfl

theorem whole_old {j : Nat} (h : j < (divisions gs).length) : ∃ p, (divisions gs)[j]? = some p ∧ (whole gs D).lines[j]? = some p.2 := by
  refine ⟨_, List.getElem?_eq_getElem h, ?_⟩
  show ((divisions gs).map (·.2) ++ _)[j]? = _
  rw [List.getElem?_append_left (by rw [List.length_map]; exact h), List.getElem?_map, List.getElem?_eq_getElem h]; rfl

theorem whole_new (k : Nat) : (whole gs D).lines[(divisions gs).length + k]? = (D.lines[k]?).map fun l => { l with how := lifted (divisions gs) l.how } := by
  show ((divisions gs).map (·.2) ++ _)[_]? = _
  rw [List.getElem?_append_right (by rw [List.length_map]; exact Nat.le_add_right ..), List.length_map, Nat.add_sub_cancel_left, List.getElem?_map]

theorem whole_length : (whole gs D).lines.length = (divisions gs).length + D.lines.length := by
  show ((divisions gs).map (·.2) ++ _).length = _
  rw [List.length_append, List.length_map, List.length_map]

/-- The library's `List.findIdx?_eq_some_iff_getElem` uses the axiom of choice. -/
theorem findIdx_at {α : Type} {p : α → Bool} : ∀ {ls : List α} {j : Nat}, ls.findIdx? p = some j → ∃ a, ls[j]? = some a ∧ p a = true
  | [], _, h => nomatch h
  | a :: ls, j, h => by
    rw [List.findIdx?_cons] at h
    split at h
    · next ha => cases h; exact ⟨a, rfl, ha⟩
    · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨b, hb, hp⟩ := findIdx_at (ls := ls) hk
      exact ⟨b, hb, hp⟩

/-- **Each source finds the same row**: a row that was divided is a line now. -/
theorem find_source {b : Nat} {s : Src} {r : Row} (h : find n (gs.map tight) D.lines b s = .ok r) : find n gs (whole gs D).lines ((divisions gs).length + b) (source (divisions gs) s) = .ok r := by
  cases s with
  | unknown j => exact h
  | line i =>
    dsimp only [find, source] at h ⊢
    rw [whole_new]
    split at h
    · next l hl =>
      split at h
      · next hi => cases h; rw [hl]; exact ite_eq_left (Nat.add_lt_add_left hi _)
      · cases h
    · cases h
  | row i =>
    dsimp only [find] at h
    rw [List.getElem?_map] at h
    cases hc : gs[i]? with
    | none => rw [hc] at h; cases h
    | some c =>
      rw [hc] at h
      dsimp only [Option.map_some] at h
      split at h
      · next hw =>
        cases h
        unfold source
        dsimp only
        split
        · next j hj =>
          obtain ⟨a, h0, h2⟩ := findIdx_at hj
          have h1 := (List.getElem?_eq_some_iff.mp h0).1
          obtain ⟨p, h3, h4⟩ := whole_old (D := D) h1
          have h5 : p.1 = i := by rw [h0] at h3; cases h3; exact of_decide_eq_true h2
          obtain ⟨c', h6, -, h8⟩ := divisions_mem (List.mem_of_getElem? h3)
          rw [h5, hc] at h6
          cases h6
          dsimp only [find]
          rw [h4]
          dsimp only
          rw [ite_eq_left (Nat.lt_of_lt_of_le h1 (Nat.le_add_right ..)), h8]; rfl
        · next hj =>
          have hg : gcds c.cs ≤ 1 := Decidable.byContradiction fun hg => by
            have := List.findIdx?_eq_none_iff.mp hj _ (divisions_has hc hg)
            exact absurd (decide_eq_true rfl) (by rw [this]; exact Bool.false_ne_true)
          have e : tight c = c := ite_eq_left hg
          rw [e] at hw ⊢
          dsimp only [find]
          rw [hc]; exact ite_eq_left hw
      · cases h

theorem total_source {f g : Src → Except Why Row} {t : Src → Src} (h : ∀ s r, f s = .ok r → g (t s) = .ok r) : ∀ {ps : List (Int × Src)} {r : Row}, total n f ps = .ok r →
    total n g (ps.map fun (m, s) => (m, t s)) = .ok r
  | [], _, e => e
  | (m, s) :: ps, r, e => by
    rw [List.map_cons]
    unfold total at e ⊢
    split at e
    · cases e
    · next hm =>
      rw [ite_eq_right hm]
      split at e
      · next r' u hr hu => rw [h s r' hr, total_source h hu]; exact e
      · cases e
      · cases e

/-- **So each line stays right.** -/
theorem derive_source {b : Nat} : ∀ {R : Rule} {r : Row}, derive n (find n (gs.map tight) D.lines b) R = .ok r →
    derive n (find n gs (whole gs D).lines ((divisions gs).length + b)) (lifted (divisions gs) R) = .ok r
  | .sum _, _, e => total_source (fun _ _ h => find_source h) e
  | .div d s, r, e => by
    dsimp only [derive, lifted] at e ⊢
    split at e
    · cases e
    · next hd =>
      rw [ite_eq_right hd]
      cases h : find n (gs.map tight) D.lines b s with
      | error w => rw [h] at e; cases e
      | ok r' => rw [h] at e; rw [find_source h]; exact e

/-! ## Which sources a right line has -/

/-- The sources that a rule names. -/
def sources : Rule → List Src
  | .sum ps => ps.map (·.2)
  | .div _ s => [s]

theorem derive_finds {f : Src → Except Why Row} : ∀ {R : Rule} {r : Row}, derive n f R = .ok r → ∀ s ∈ sources R, ∃ r, f s = .ok r
  | .sum ps, _, e => fun s hs => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
    exact M196Round.total_known e p hp
  | .div d s, _, e => fun s' hs => by
    cases List.mem_singleton.mp hs
    dsimp only [derive] at e
    split at e
    · cases e
    · cases h : f s with
      | error w => rw [h] at e; cases e
      | ok r => exact ⟨r, rfl⟩

/-- A line that the lifted rule names comes from a source of the rule. -/
theorem lifted_names {ds : List (Nat × Line)} {j : Nat} : ∀ {R : Rule}, j ∈ ruleLines (lifted ds R) → ∃ s ∈ sources R, j ∈ lineOf (source ds s)
  | .sum ps, h => by
    obtain ⟨q, hq, hj⟩ := List.mem_flatMap.mp h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact ⟨p.2, List.mem_map_of_mem hp, hj⟩
  | .div _ s, h => ⟨s, .head _, h⟩

/-- **A named line comes earlier, and a named division is one of a row with a coefficient for each unknown.** -/
theorem source_names {b j : Nat} {s : Src} {r : Row} (h : find n (gs.map tight) D.lines b s = .ok r) (hj : j ∈ lineOf (source (divisions gs) s)) :
    j < (divisions gs).length + b ∧ ∀ p, (divisions gs)[j]? = some p → ∃ c, gs[p.1]? = some c ∧ c.cs.length = n := by
  cases s with
  | unknown => cases hj
  | line i =>
    cases List.mem_singleton.mp hj
    dsimp only [find] at h
    split at h
    · split at h
      · next hi => exact ⟨Nat.add_lt_add_left hi _, fun p hp => absurd (List.getElem?_eq_some_iff.mp hp).1 (by omega)⟩
      · cases h
    · cases h
  | row i =>
    unfold source at hj
    dsimp only at hj
    split at hj
    · next j' hj' =>
      cases List.mem_singleton.mp hj
      obtain ⟨a, h0, h2⟩ := findIdx_at hj'
      refine ⟨Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp h0).1 (Nat.le_add_right ..), fun p hp => ?_⟩
      rw [h0] at hp
      cases hp
      rw [of_decide_eq_true h2]
      dsimp only [find] at h
      rw [List.getElem?_map] at h
      cases hc : gs[i]? with
      | none => rw [hc] at h; cases h
      | some c =>
        rw [hc] at h
        dsimp only [Option.map_some] at h
        split at h
        · next hw =>
          refine ⟨c, rfl, ?_⟩
          unfold tight at hw
          split at hw
          · exact hw
          · exact (List.length_map _).symm.trans hw
        · cases h
    · cases hj

/-! ## The theorem -/

/-- **Lifting keeps the check.** The premise is the ordinary check of the derivation from the divided rows, and that is all. A row that is too long or too short may be there: then no accepted line names it, and its division is left out. -/
theorem lift_check (h : check n (gs.map tight) D = none) : check n gs (lift gs D) = none := by
  have right : ∀ (k : Nat) (l : Line), D.lines[k]? = some l → derive n (find n (gs.map tight) D.lines k) l.how = .ok l.says := by
    intro k l hl
    unfold check at h
    split at h
    · cases h
    · next hw => have := wrong_none (firstWrong_none hw k l hl); rwa [Nat.zero_add] at this
  obtain ⟨r, last, never⟩ : ∃ r, find n (gs.map tight) D.lines D.lines.length D.last = .ok r ∧ ends r = none := by
    unfold check at h
    split at h
    · cases h
    · split at h
      · cases h
      · next r hr => exact ⟨r, hr, Option.map_eq_none_iff.mp h⟩
  have names (k : Nat) (l : Line) (hl : D.lines[k]? = some l) (j : Nat) (hj : j ∈ ruleLines (lifted (divisions gs) l.how)) :
      j < (divisions gs).length + k ∧ ∀ p, (divisions gs)[j]? = some p → ∃ c, gs[p.1]? = some c ∧ c.cs.length = n := by
    obtain ⟨s, hs, hj⟩ := lifted_names hj
    obtain ⟨r, hr⟩ := derive_finds (right k l hl) s hs
    exact source_names hr hj
  -- a line is a division, or one of `D`'s
  have split_ {i : Nat} {l : Line} (hl : (whole gs D).lines[i]? = some l) : (∃ p, (divisions gs)[i]? = some p ∧ l = p.2) ∨
      ∃ k l', i = (divisions gs).length + k ∧ D.lines[k]? = some l' ∧ l = { l' with how := lifted (divisions gs) l'.how } := by
    by_cases hi : i < (divisions gs).length
    · obtain ⟨p, h1, h2⟩ := whole_old (D := D) hi
      rw [h2] at hl; cases hl
      exact .inl ⟨p, h1, rfl⟩
    · obtain ⟨k, rfl⟩ : ∃ k, i = (divisions gs).length + k := ⟨i - (divisions gs).length, by omega⟩
      rw [whole_new] at hl
      obtain ⟨l', h1, h2⟩ := Option.map_eq_some_iff.mp hl
      exact .inr ⟨k, l', rfl, h1, h2.symm⟩
  have divides {i : Nat} {p : Nat × Line} (hp : (divisions gs)[i]? = some p) : ruleLines p.2.how = [] := by
    obtain ⟨c, -, -, e⟩ := divisions_mem (List.mem_of_getElem? hp)
    rw [e]; rfl
  have early : Early (whole gs D) := by
    refine ⟨fun i l hl j hj => ?_, fun j hj => by rw [whole_length]; exact (source_names last hj).1⟩
    rcases split_ hl with ⟨p, hp, rfl⟩ | ⟨k, l', rfl, h1, rfl⟩
    · rw [divides hp] at hj; cases hj
    · exact (names k l' h1 j hj).1
  rw [lift_eq]
  refine pruned_check early (fun i l hl hk => ?_) (r := r) (by rw [whole_length]; exact find_source last) never
  rcases split_ hl with ⟨p, hp, rfl⟩ | ⟨k, l', rfl, h1, rfl⟩
  · obtain ⟨c, h1, hg, e⟩ := divisions_mem (List.mem_of_getElem? hp)
    have wide : ∃ c, gs[p.1]? = some c ∧ c.cs.length = n := by
      rcases uses_why (List.contains_iff_mem.mp hk) with hj | ⟨k, l, hl', hj⟩
      · exact (source_names last hj).2 p hp
      · rcases split_ hl' with ⟨q, hq, rfl⟩ | ⟨k, l', rfl, h2, rfl⟩
        · rw [divides hq] at hj; cases hj
        · exact (names k l' h2 i hj).2 p hp
    obtain ⟨c', h2, hw⟩ := wide
    rw [h1] at h2; cases h2
    rw [e]; exact divided_right h1 hw hg _ _
  · exact derive_source (right k l' h1)

/-! ## The command's searches -/

open Cleap.Bridge.M92Joint (Limits)

/-- What a finder says, checked on these rows: the evidence is accepted, or the numbers satisfy them. A stop claims nothing. -/
def Accepted (n : Nat) (gs : List Con) : Found → Prop
  | .no D => check n gs D = none
  | .yes y => y.length = n ∧ Sol gs y
  | .stopped _ => True

theorem foundOf_accepted (r : M92Joint.Result n gs Unit Unit) : Accepted n gs (M144Stops.foundOf r) := by
  unfold M144Stops.foundOf
  split
  · next D h _ => exact M108Support.trim_check h
  · next y h1 h2 _ => exact ⟨h1, h2⟩
  all_goals trivial

/-- **The search with the divisions**: what it finds in the divided rows is accepted for the written ones. -/
theorem look_accepted (n : Nat) (gs : List Con) (lim : Limits) : Accepted n gs (M174Divide.look n gs lim ()).1 := by
  have h : Accepted n (gs.map tight) (M144Stops.look n (gs.map tight) lim ()).1 := foundOf_accepted _
  unfold M174Divide.look
  generalize M144Stops.look n (gs.map tight) lim () = r at h ⊢
  obtain ⟨f, bs⟩ := r
  cases f with
  | stopped => trivial
  | yes y => exact ⟨h.1, M174Divide.sol_tight.mp h.2⟩
  | no D =>
    dsimp only
    split
    · next all =>
      have e : gs.map tight = gs := (List.map_congr_left fun c hc => ite_eq_left (of_decide_eq_true (List.all_eq_true.mp all c hc))).trans (List.map_id' gs)
      rw [e] at h; exact h
    · exact lift_check h

/-- **Both searches of the command.** So if `check` on these rows ends, it accepts. Time and the limits on heartbeats are outside this statement. -/
theorem command_accepted (n : Nat) (gs : List Con) (lim : Limits) : Accepted n gs (M182Retry.look n gs lim ()).1 := by
  rcases M182Retry.look_cases n gs lim with e | ⟨e, -⟩
  · rw [e]; exact look_accepted n gs lim
  · rw [e]; exact foundOf_accepted _

/-- **Where no fractions of 0 or more satisfy the divided guards**, and the request has room (step M196), the command has evidence about the written guards that the check accepts. -/
theorem _root_.Cleap.Bridge.M196Round.Room.accepted {lim : Limits} (R : M196Round.Room n gs lim) (a : M162Corner.Against (M25Box.rowsOf (gs.map tight))) :
    ∃ D, (M182Retry.look n gs lim ()).1 = .no D ∧ check n gs D = none := by
  obtain ⟨D, h⟩ := R.command a
  have := command_accepted n gs lim
  rw [h] at this
  exact ⟨D, h, this⟩

end Cleap.Bridge.M205Lift
