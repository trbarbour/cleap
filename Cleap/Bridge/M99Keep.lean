import Cleap.Bridge.M88Plan

/-!
# Cleap.Bridge.M99Keep: a contradiction carried along while the guards change (step M99, an experiment)

doc/TASK-LEAN-AFTER-867.md M99; doc/reports/REPORT-M99.md. Step M94 proves that contradictions stay when rows are added, and that failed searches for an order don't. **Here a derivation of step M23 is taken from one
system to another by a map of its rows.** No rule, no table and no finder reads this module.

* `Tighter r r'`: the same coefficients and a constant that is no smaller. So `r'` says at least as much.
* `replay n gs' f D`: `D` with its rows renumbered by `f`, and every line worked out again for the rows `gs'`. **`replay_check`: it is accepted if each row that `D` names went to a tighter one.**
* `Kept`: a system with an accepted derivation. **A failed search has none, so it can't be kept here.** `narrow`: only the rows that the derivation names, once each.
* `Fits m rows gs'`: `m` is a map of the kept rows into `gs'`. `keeps`: then `gs'` has no solution, by the old check alone.
* `Edit`: a row put in, taken out, moved or changed, with its map `Edit.place`. `follow`: the maps of a stream of edits, one after the other.
* `places`: a map found by looking the rows up. `places_best`: it finds a fitting one if there is one. `reuse`: looked up, replayed and checked.
-/

namespace Cleap.Bridge.M99Keep

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round
open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.M88Plan (named ruleRows rowOf distinct mem_distinct)

/-! ## Tighter rows -/

/-- `r'` says at least what `r` says: `c · y + k ≤ 0` with a larger `k`. -/
def Tighter (r r' : Row) : Prop := r'.1 = r.1 ∧ r.2 ≤ r'.2

theorem Tighter.refl (r : Row) : Tighter r r := ⟨rfl, Int.le_refl _⟩
theorem Tighter.trans {r s t : Row} (h : Tighter r s) (h' : Tighter s t) : Tighter r t := ⟨h'.1.trans h.1, Int.le_trans h.2 h'.2⟩

theorem ceil_mono {a b : Int} {d : Nat} (hd : d ≠ 0) (h : a ≤ b) : ceil a d ≤ ceil b d := by
  unfold ceil Diff.ceilDiv
  exact Int.neg_le_neg (Int.ediv_le_ediv (Int.natCast_pos.mpr (Nat.pos_of_ne_zero hd)) (Int.neg_le_neg h))

theorem Tighter.plus {m : Int} {r r' t t' : Row} (hm : 0 ≤ m) (h : Tighter r r') (h' : Tighter t t') : Tighter (plus m r t) (plus m r' t') := by
  refine ⟨?_, Int.add_le_add (Int.mul_le_mul_of_nonneg_left h.2 hm) h'.2⟩
  show AbsCases.lin2 m r'.1 1 t'.1 = AbsCases.lin2 m r.1 1 t.1
  rw [h.1, h'.1]

theorem Tighter.divide {d : Nat} {r r' : Row} (hd : d ≠ 0) (h : Tighter r r') : Tighter (divide d r) (divide d r') :=
  ⟨congrArg (List.map (· / (d : Int))) h.1, ceil_mono hd h.2⟩

/-- **A row that can't hold can't hold when it is tighter.** -/
theorem Tighter.ends {r r' : Row} (h : Tighter r r') (he : ends r = none) : ends r' = none := by
  unfold M23Round.ends at he ⊢
  rw [h.1]
  split at he
  · cases he
  · split at he
    · rename_i hk
      exact ite_eq_left (Int.lt_of_lt_of_le hk h.2)
    · cases he

/-! ## The derivation for other rows -/

def moveSrc (f : Nat → Nat) : Src → Src
  | .row i => .row (f i)
  | s => s

def moveRule (f : Nat → Nat) : Rule → Rule
  | .sum ps => .sum (ps.map fun p => (p.1, moveSrc f p.2))
  | .div d s => .div d (moveSrc f s)

/-- The lines `ls` for the rows `gs`, after the lines `done`. Where a rule can't be used, the line keeps its row, and the check refuses it. -/
def again (n : Nat) (gs : List Con) (f : Nat → Nat) : List Line → List Line → List Line
  | done, [] => done
  | done, l :: ls =>
    let how := moveRule f l.how
    again n gs f (done ++ [⟨how, match derive n (find n gs done done.length) how with
      | .ok r => r
      | .error _ => l.says⟩]) ls

/-- **`D` for the rows `gs`**, where the old row `i` is number `f i`. What the lines say is worked out again. -/
def replay (n : Nat) (gs : List Con) (f : Nat → Nat) (D : Derivation) : Derivation := ⟨again n gs f [] D.lines, moveSrc f D.last⟩

/-- The row at `j` in `gs'` is at least as tight as the one at `i` in `gs`. -/
def Over (gs gs' : List Con) (i j : Nat) : Prop := ∀ c, gs[i]? = some c → ∃ c', gs'[j]? = some c' ∧ Tighter (c.cs, c.k) (c'.cs, c'.k)

variable {n : Nat} {gs gs' : List Con} {f : Nat → Nat} {D : Derivation}

/-- The first `b` lines, old and new. -/
def Beside (b : Nat) (all new : List Line) : Prop := ∀ j, j < b → ∀ l, all[j]? = some l → ∃ l', new[j]? = some l' ∧ Tighter l.says l'.says

theorem find_tight {all new : List Line} {b : Nat} (hb : Beside b all new) {s : Src} (hs : ∀ i ∈ rowOf s, Over gs gs' i (f i)) {r : Row} (h : find n gs all b s = .ok r) :
    ∃ r', find n gs' new b (moveSrc f s) = .ok r' ∧ Tighter r r' := by
  cases s with
  | row i =>
    dsimp only [find] at h
    split at h
    · rename_i c hc
      split at h
      · rename_i hl
        cases h
        obtain ⟨c', hc', ht⟩ := hs i (.head _) c hc
        refine ⟨_, ?_, ht⟩
        dsimp only [moveSrc, find]
        rw [hc']
        exact ite_eq_left ((congrArg List.length ht.1).trans hl)
      · cases h
    · cases h
  | line j =>
    dsimp only [find] at h
    split at h
    · rename_i l hl
      split at h
      · rename_i hj
        cases h
        obtain ⟨l', hl', ht⟩ := hb j hj l hl
        refine ⟨_, ?_, ht⟩
        dsimp only [moveSrc, find]
        rw [hl']
        exact ite_eq_left hj
      · cases h
    · cases h
  | unknown j => exact ⟨r, h, .refl r⟩

theorem total_tight {g g' : Src → Except Why Row} : ∀ {ps : List (Int × Src)} {r : Row}, (∀ p ∈ ps, ∀ r, g p.2 = .ok r → ∃ r', g' (moveSrc f p.2) = .ok r' ∧ Tighter r r') →
    total n g ps = .ok r → ∃ r', total n g' (ps.map fun p => (p.1, moveSrc f p.2)) = .ok r' ∧ Tighter r r'
  | [], r, _, h => ⟨r, h, .refl r⟩
  | (m, s) :: ps, r, hp, h => by
    dsimp only [total] at h
    split at h
    · cases h
    · rename_i hm
      split at h
      · rename_i a t ha ht
        cases h
        obtain ⟨a', ha', h1⟩ := hp _ (.head _) a ha
        obtain ⟨t', ht', h2⟩ := total_tight (fun p hq => hp p (.tail _ hq)) ht
        refine ⟨_, ?_, h1.plus (Int.not_lt.mp hm) h2⟩
        rw [List.map_cons]
        dsimp only [total] at ha' ⊢
        rw [ite_eq_right hm, ha', ht']
      · cases h
      · cases h

theorem derive_tight {g g' : Src → Except Why Row} {R : Rule} {r : Row} (hg : ∀ s, (∀ i ∈ rowOf s, i ∈ ruleRows R) → ∀ r, g s = .ok r → ∃ r', g' (moveSrc f s) = .ok r' ∧ Tighter r r')
    (h : derive n g R = .ok r) : ∃ r', derive n g' (moveRule f R) = .ok r' ∧ Tighter r r' := by
  cases R with
  | sum ps => exact total_tight (fun p hp => hg p.2 fun i hi => List.mem_flatMap.mpr ⟨p, hp, hi⟩) h
  | div d s =>
    dsimp only [derive, moveRule] at h ⊢
    split at h
    · cases h
    · rename_i hd
      split at h
      · cases h
      · rename_i a ha
        split at h
        · cases h
        · rename_i hl
          cases h
          obtain ⟨a', ha', ht⟩ := hg s (fun i hi => hi) a ha
          refine ⟨_, ?_, ht.divide hd⟩
          rw [ite_eq_right hd, ha']
          dsimp only
          rw [ht.1, hl]

/-- Lines after the first `b` don't matter for line `b`. -/
theorem find_more {done more : List Line} {b : Nat} (hb : b ≤ done.length) (s : Src) : find n gs (done ++ more) b s = find n gs done b s := by
  cases s with
  | row _ => rfl
  | unknown _ => rfl
  | line j =>
    dsimp only [find]
    by_cases hj : j < done.length
    · rw [List.getElem?_append_left hj]
    · have hn : ¬ j < b := fun h => hj (Nat.lt_of_lt_of_le h hb)
      rw [List.getElem?_eq_none (Nat.not_lt.mp hj)]
      cases (done ++ more)[j]? with
      | none => rfl
      | some l => exact ite_eq_right hn

/-- The lines `ls` follow, each from those before it. -/
def Right (n : Nat) (gs : List Con) (ls : List Line) : Prop := ∀ i l, ls[i]? = some l → derive n (find n gs ls i) l.how = .ok l.says

theorem right_iff {ls : List Line} : firstWrong n gs ls 0 ls = none ↔ Right n gs ls := by
  constructor
  · intro h i l hl
    have := wrong_none (firstWrong_none h i l hl)
    rwa [Nat.zero_add] at this
  · intro h
    have key : ∀ (xs : List Line) (i : Nat), (∀ k l, xs[k]? = some l → ls[i + k]? = some l) → firstWrong n gs ls i xs = none := by
      intro xs
      induction xs with
      | nil => exact fun _ _ => rfl
      | cons x xs ih =>
        intro i hx
        have hw : wrong n (find n gs ls i) x = none := by
          unfold wrong
          rw [h i x (hx 0 x rfl)]
          exact ite_eq_left rfl
        unfold firstWrong
        rw [hw]
        exact ih (i + 1) fun k l hk => by rw [Nat.add_assoc, Nat.add_comm 1 k]; exact hx (k + 1) l hk
    exact key ls 0 fun k l hk => by rw [Nat.zero_add]; exact hk

theorem Right.snoc {done : List Line} {l : Line} (h : Right n gs done) (hl : derive n (find n gs done done.length) l.how = .ok l.says) : Right n gs (done ++ [l]) := by
  intro i x hx
  have hf : ∀ {b}, b ≤ done.length → find n gs (done ++ [l]) b = find n gs done b := fun hb => funext (find_more hb)
  by_cases hi : i < done.length
  · rw [List.getElem?_append_left hi] at hx
    rw [hf (Nat.le_of_lt hi)]; exact h i x hx
  · obtain ⟨hlen, -⟩ := List.getElem?_eq_some_iff.mp hx
    rw [List.length_append, List.length_singleton] at hlen
    have e : i = done.length := by omega
    subst e
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hx
    cases hx
    rw [hf (Nat.le_refl _)]; exact hl

/-- **The lines follow again**, and each is at least as tight as before. -/
theorem again_right {all : List Line} (ha : Right n gs all) (hr : ∀ l ∈ all, ∀ i ∈ ruleRows l.how, Over gs gs' i (f i)) :
    ∀ {ls done pre : List Line}, all = pre ++ ls → pre.length = done.length → Right n gs' done → Beside done.length all done →
      Right n gs' (again n gs' f done ls) ∧ (again n gs' f done ls).length = all.length ∧ Beside all.length all (again n gs' f done ls)
  | [], done, pre, e, hl, h1, h2 => by
    rw [List.append_nil] at e
    subst e
    exact ⟨h1, hl.symm, hl ▸ h2⟩
  | l :: ls, done, pre, e, hl, h1, h2 => by
    have h0 : all[done.length]? = some l := by rw [e, ← hl, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    obtain ⟨r', hr', ht⟩ := derive_tight (g' := find n gs' done done.length) (fun s hs r h => find_tight h2 (fun i hi => hr l (List.mem_of_getElem? h0) i (hs i hi)) h) (ha _ l h0)
    unfold again
    dsimp only
    rw [hr']
    dsimp only
    refine again_right ha hr (pre := pre ++ [l]) (by rw [e, List.append_assoc]; rfl) (by rw [List.length_append, List.length_append, hl]; rfl) (h1.snoc hr') fun j hj x hx => ?_
    rw [List.length_append, List.length_singleton] at hj
    by_cases hj' : j < done.length
    · obtain ⟨l', hl', ht'⟩ := h2 j hj' x hx
      exact ⟨l', (List.getElem?_append_left hj').trans hl', ht'⟩
    · have : j = done.length := by omega
      subst this
      rw [h0] at hx
      cases hx
      exact ⟨_, by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl, ht⟩

/-- **An accepted derivation is accepted for the other rows**, if each row that it names went to one that is at least as tight. -/
theorem replay_check (h : check n gs D = none) (hr : ∀ i ∈ named D, Over gs gs' i (f i)) : check n gs' (replay n gs' f D) = none := by
  unfold check at h
  split at h
  · cases h
  · rename_i hw
    obtain ⟨h1, h2, h3⟩ := again_right (right_iff.mp hw) (fun l hl i hi => hr i (List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, hl, hi⟩))) (f := f) (gs' := gs') (ls := D.lines) (done := [])
      (pre := []) rfl rfl nofun (fun _ hj => absurd hj (Nat.not_lt_zero _))
    split at h
    · cases h
    · rename_i r hf
      obtain ⟨r', hf', ht⟩ := find_tight h3 (fun i hi => hr i (List.mem_append_right _ hi)) hf
      unfold check replay
      dsimp only
      rw [right_iff.mpr h1]
      dsimp only
      rw [h2, hf']
      exact Option.map_eq_none_iff.mpr (ht.ends (Option.map_eq_none_iff.mp h))

/-! ## What is kept -/

/-- **A system and an accepted derivation for it.** The proof is part of it, so only a contradiction can be kept, and not a search that ended without an answer. -/
structure Kept (n : Nat) where
  rows : List Con
  how : Derivation
  ok : check n rows how = none

def keep? (n : Nat) (gs : List Con) (D : Derivation) : Option (Kept n) := if h : check n gs D = none then some ⟨gs, D, h⟩ else none

/-- The kept row number `i` is number `m[i]` of `gs`, or a tighter one is there. **This is all there is to check for a map.** -/
def fits : List Nat → List Con → List Con → Bool
  | [], [], _ => true
  | j :: m, c :: rows, gs => (match gs[j]? with
      | some c' => decide (c'.cs = c.cs ∧ c.k ≤ c'.k)
      | none => false) && fits m rows gs
  | _, _, _ => false

theorem fits_iff {gs : List Con} : ∀ {m : List Nat} {rows : List Con}, fits m rows gs = true ↔
    m.length = rows.length ∧ ∀ (i j : Nat) (c : Con), m[i]? = some j → rows[i]? = some c → ∃ c', gs[j]? = some c' ∧ Tighter (c.cs, c.k) (c'.cs, c'.k)
  | [], [] => ⟨fun _ => ⟨rfl, fun _ _ _ h => nomatch h⟩, fun _ => rfl⟩
  | [], _ :: _ => ⟨nofun, fun h => nomatch h.1⟩
  | _ :: _, [] => ⟨nofun, fun h => nomatch h.1⟩
  | j :: m, c :: rows => by
    have ih := fits_iff (gs := gs) (m := m) (rows := rows)
    unfold fits
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨congrArg (· + 1) h1, fun i j' c'' hi hc => ?_⟩
      cases i with
      | zero =>
        cases hi; cases hc
        split at h0
        · rename_i c' hc'
          exact ⟨c', hc', of_decide_eq_true (p := c'.cs = c.cs ∧ c.k ≤ c'.k) h0⟩
        · cases h0
      | succ i => exact h2 i j' c'' hi hc
    · rintro ⟨h1, h2⟩
      refine ⟨?_, Nat.succ.inj h1, fun i j' c'' hi hc => h2 (i + 1) j' c'' hi hc⟩
      obtain ⟨c', hc', ht⟩ := h2 0 j c rfl rfl
      rw [hc']
      exact decide_eq_true (show _ ∧ _ from ht)

/-- A map as a function. A number that it doesn't have is no row of the kept ones. -/
def at_ (m : List Nat) (i : Nat) : Nat := (m[i]?).getD 0

theorem fits_over {m : List Nat} {rows gs : List Con} (h : fits m rows gs = true) (i : Nat) : Over rows gs i (at_ m i) := fun c hc => by
  obtain ⟨h1, h2⟩ := fits_iff.mp h
  have hi : i < m.length := h1 ▸ (List.getElem?_eq_some_iff.mp hc).1
  have e : m[i]? = some m[i] := List.getElem?_eq_getElem hi
  unfold at_
  rw [e]
  exact h2 i _ c e hc

/-- **The derivation for the new system is accepted.** -/
theorem carry_check (K : Kept n) {m : List Nat} (h : fits m K.rows gs = true) : check n gs (replay n gs (at_ m) K.how) = none := replay_check K.ok fun i _ => fits_over h i

/-- **The new system has no solution**, by the old check and the comparison of the rows. No derivation is checked again. -/
theorem keeps (K : Kept n) {m : List Nat} (h : fits m K.rows gs = true) {y : List Nat} : ¬ Sol gs y := fun hy => by
  refine check_sound K.ok (y := y) fun c hc => ?_
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
  obtain ⟨c', hc', h1, h2⟩ := fits_over h i c hi
  have hs : dot c'.cs y + c'.k ≤ 0 := of_decide_eq_true (hy c' (List.mem_of_getElem? hc'))
  dsimp only at h1 h2
  rw [h1] at hs
  refine decide_eq_true (show dot c.cs y + c.k ≤ 0 from ?_)
  omega

/-! ## The rows that are needed -/

theorem map_idxOf {α : Type} {g : Nat → α} {i : Nat} {s : List Nat} (h : i ∈ s) : (s.map g)[s.idxOf i]? = some (g i) := by
  induction s with
  | nil => cases h
  | cons x s ih =>
    rw [List.idxOf_cons]
    cases e : x == i with
    | true => cases eq_of_beq e; rfl
    | false =>
      rcases List.mem_cons.mp h with h | h
      · subst h; exact absurd (Nat.beq_refl i ▸ e : true = false) (by decide)
      · exact ih h

/-- **Only the rows that the derivation names**, once each. -/
def Kept.narrow (K : Kept n) : Kept n :=
  let s := distinct (named K.how)
  let rows := s.map fun i => (K.rows[i]?).getD ⟨0, [], 0⟩
  ⟨rows, replay n rows (s.idxOf ·) K.how, replay_check K.ok fun i hi c hc => by
    have hs : i ∈ s := mem_distinct.mpr hi
    refine ⟨c, ?_, .refl _⟩
    refine (map_idxOf hs).trans ?_
    rw [hc]; rfl⟩

theorem distinct_fits {rows gs : List Con} {m : List Nat} (h : fits m rows gs = true) : ∀ {s : List Nat}, (∀ i ∈ s, i < rows.length) →
    fits (s.map (at_ m)) (s.map fun i => (rows[i]?).getD ⟨0, [], 0⟩) gs = true
  | [], _ => rfl
  | i :: s, hs => by
    have hi' := hs i (.head _)
    have hi : rows[i]? = some rows[i] := List.getElem?_eq_getElem hi'
    obtain ⟨c', hc', ht⟩ := fits_over h i _ hi
    rw [List.map_cons, List.map_cons]
    unfold fits
    rw [Bool.and_eq_true]
    refine ⟨?_, distinct_fits h fun j hj => hs j (.tail _ hj)⟩
    rw [hc', hi]
    exact decide_eq_true (show _ ∧ _ from ht)

theorem named_row {i : Nat} (h : check n gs D = none) (hi : i ∈ named D) : i < gs.length := by
  have key : ∀ {ls : List Line} {b : Nat} {s : Src} {r : Row}, find n gs ls b s = .ok r → i ∈ rowOf s → i < gs.length := fun {ls b s r} hf hs => by
    cases s with
    | row k =>
      cases hs with
      | head =>
        dsimp only [find] at hf
        split at hf
        · rename_i hc; exact (List.getElem?_eq_some_iff.mp hc).1
        · cases hf
      | tail _ h => cases h
    | line _ => cases hs
    | unknown _ => cases hs
  have sums : ∀ {ls : List Line} {b : Nat} {ps : List (Int × Src)} {r : Row}, total n (find n gs ls b) ps = .ok r → ∀ p ∈ ps, i ∈ rowOf p.2 → i < gs.length := by
    intro ls b ps
    induction ps with
    | nil => exact fun _ _ h => nomatch h
    | cons q ps ih =>
      obtain ⟨m, s⟩ := q
      intro r h p hp hs
      dsimp only [total] at h
      split at h
      · cases h
      · split at h
        · rename_i ha ht
          cases hp with
          | head => exact key ha hs
          | tail _ hp => exact ih ht p hp hs
        · cases h
        · cases h
  unfold check at h
  split at h
  · cases h
  · rename_i hw
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨l, hl, hi⟩ := List.mem_flatMap.mp hi
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hl
      have hd := right_iff.mp hw k l hk
      revert hd hi
      cases l.how with
      | sum ps =>
        intro hi hd
        obtain ⟨p, hp, hs⟩ := List.mem_flatMap.mp hi
        exact sums hd p hp hs
      | div d s =>
        intro hi hd
        dsimp only [derive] at hd
        split at hd
        · cases hd
        · split at hd
          · cases hd
          · rename_i ha; exact key ha hi
    · split at h
      · cases h
      · rename_i hf; exact key hf hi

/-- **With fewer rows nothing is lost**: where the whole system fits, the narrow one does. -/
theorem narrow_fits (K : Kept n) {m : List Nat} (h : fits m K.rows gs = true) : ∃ m', fits m' K.narrow.rows gs = true :=
  ⟨_, distinct_fits h fun _ hi => named_row K.ok (mem_distinct.mp hi)⟩

/-! ## Edits, with their maps -/

/-- **One change of a system.** Exchanges give every order. -/
inductive Edit where
  | insert (k : Nat) (c : Con)
  | delete (k : Nat)
  | swap (i j : Nat)
  | change (k : Nat) (c : Con)
  deriving DecidableEq, Repr

/-- The changed system, or nothing if there is no such place. -/
def Edit.apply (gs : List Con) : Edit → Option (List Con)
  | .insert k c => if k ≤ gs.length then some (gs.take k ++ c :: gs.drop k) else none
  | .delete k => if k < gs.length then some (gs.take k ++ gs.drop (k + 1)) else none
  | .swap i j => match gs[i]?, gs[j]? with
    | some a, some b => some ((gs.set i b).set j a)
    | _, _ => none
  | .change k c => if k < gs.length then some (gs.set k c) else none

/-- **Where the row `i` is afterwards.** A changed row stays where it is. -/
def Edit.place (i : Nat) : Edit → Option Nat
  | .insert k _ => some (if i < k then i else i + 1)
  | .delete k => if i < k then some i else if i = k then none else some (i - 1)
  | .swap a b => some (if i = a then b else if i = b then a else i)
  | .change _ _ => some i

/-- The row `i` isn't replaced by one that says less. -/
def Edit.Holds (gs : List Con) (i : Nat) : Edit → Prop
  | .change k c => i = k → ∀ c', gs[k]? = some c' → Tighter (c'.cs, c'.k) (c.cs, c.k)
  | _ => True

/-- **The map is right.** -/
theorem place_over {e : Edit} {i j : Nat} (h : e.apply gs = some gs') (hp : e.place i = some j) (hk : e.Holds gs i) : Over gs gs' i j := fun c hc => by
  have hi : i < gs.length := (List.getElem?_eq_some_iff.mp hc).1
  cases e with
  | insert k x =>
    dsimp only [Edit.apply, Edit.place] at h hp
    split at h
    · rename_i hle
      cases h; cases hp
      have ht : (gs.take k).length = k := by rw [List.length_take]; exact Nat.min_eq_left hle
      refine ⟨c, ?_, .refl _⟩
      split
      · rename_i hlt
        rw [List.getElem?_append_left (by rw [ht]; exact hlt), List.getElem?_take_of_lt hlt]; exact hc
      · rename_i hge
        rw [List.getElem?_append_right (by rw [ht]; omega), ht, show i + 1 - k = (i - k) + 1 by omega]
        show (gs.drop k)[i - k]? = _
        rw [List.getElem?_drop, show k + (i - k) = i by omega]; exact hc
    · cases h
  | delete k =>
    dsimp only [Edit.apply, Edit.place] at h hp
    split at h
    · rename_i hle
      cases h
      have ht : (gs.take k).length = k := by rw [List.length_take]; exact Nat.min_eq_left (Nat.le_of_lt hle)
      refine ⟨c, ?_, .refl _⟩
      split at hp
      · rename_i hlt
        cases hp
        rw [List.getElem?_append_left (by rw [ht]; exact hlt), List.getElem?_take_of_lt hlt]; exact hc
      · split at hp
        · cases hp
        · cases hp
          rw [List.getElem?_append_right (by rw [ht]; omega), ht, List.getElem?_drop, show k + 1 + (i - 1 - k) = i by omega]; exact hc
    · cases h
  | swap a b =>
    dsimp only [Edit.apply, Edit.place] at h hp
    split at h
    · rename_i x y hx hy
      cases h; cases hp
      have ha : a < gs.length := (List.getElem?_eq_some_iff.mp hx).1
      have hb : b < gs.length := (List.getElem?_eq_some_iff.mp hy).1
      refine ⟨c, ?_, .refl _⟩
      split
      · rename_i e
        subst e
        rw [List.getElem?_set_self (by rw [List.length_set]; exact hb), ← hx, hc]
      · rename_i ne
        split
        · rename_i e
          subst e
          rw [List.getElem?_set_ne ne, List.getElem?_set_self ha, ← hy, hc]
        · rename_i ne'
          rw [List.getElem?_set_ne (Ne.symm ne'), List.getElem?_set_ne (Ne.symm ne)]; exact hc
    · cases h
  | change k x =>
    dsimp only [Edit.apply, Edit.place] at h hp
    split at h
    · rename_i hlt
      cases h; cases hp
      by_cases e : i = k
      · subst e
        exact ⟨x, List.getElem?_set_self hlt, hk rfl c hc⟩
      · exact ⟨c, by rw [List.getElem?_set_ne (Ne.symm e)]; exact hc, .refl _⟩
    · cases h

/-- The map after an edit, or nothing if a row of it was taken out. -/
def step (e : Edit) : List Nat → Option (List Nat)
  | [] => some []
  | i :: m => match e.place i, step e m with
    | some j, some m' => some (j :: m')
    | _, _ => none

theorem step_at {e : Edit} : ∀ {m m' : List Nat}, step e m = some m' → m'.length = m.length ∧ ∀ (i j : Nat), m'[i]? = some j → ∃ x : Nat, m[i]? = some x ∧ e.place x = some j
  | [], _, h => by cases h; exact ⟨rfl, fun _ _ h => nomatch h⟩
  | x :: m, m', h => by
    dsimp only [step] at h
    split at h
    · rename_i j m'' hj hm
      cases h
      obtain ⟨h1, h2⟩ := step_at hm
      refine ⟨congrArg (· + 1) h1, fun i j' hi => ?_⟩
      cases i with
      | zero => cases hi; exact ⟨x, rfl, hj⟩
      | succ i => exact h2 i j' hi
    · cases h

/-- **A map that fits still fits after an edit**, without a look at the rows, unless a kept one was taken out or replaced by one that says less. -/
theorem step_fits {e : Edit} {m m' : List Nat} {rows : List Con} (h : fits m rows gs = true) (he : e.apply gs = some gs') (hm : step e m = some m') (hk : ∀ i ∈ m, e.Holds gs i) :
    fits m' rows gs' = true := by
  obtain ⟨h1, h2⟩ := fits_iff.mp h
  obtain ⟨h3, h4⟩ := step_at hm
  refine fits_iff.mpr ⟨h3.trans h1, fun i j c hj hc => ?_⟩
  obtain ⟨x, hx, hp⟩ := h4 i j hj
  obtain ⟨c1, hc1, ht1⟩ := h2 i x c hx hc
  obtain ⟨c2, hc2, ht2⟩ := place_over he hp (hk x (List.mem_of_getElem? hx)) c1 hc1
  exact ⟨c2, hc2, ht1.trans ht2⟩

/-- **A stream of edits**: the systems, and the map as long as there is one. -/
def follow : List Edit → List Con → List Nat → Option (List Con × List Nat)
  | [], gs, m => some (gs, m)
  | e :: es, gs, m => match e.apply gs, step e m with
    | some gs', some m' => follow es gs' m'
    | _, _ => none

/-- **At the end of the stream the first check still counts**, if the last map fits. That is a comparison of the kept rows only. -/
theorem follow_keeps (K : Kept n) {es : List Edit} {m m' : List Nat} (_ : follow es gs m = some (gs', m')) (h : fits m' K.rows gs' = true) {y : List Nat} : ¬ Sol gs' y := keeps K h

/-- Insertions, deletions and exchanges. -/
def Edit.plain : Edit → Bool
  | .change _ _ => false
  | _ => true

/-- **With these alone the last map always fits.** -/
theorem follow_fits {rows : List Con} : ∀ {es : List Edit} {gs : List Con} {m : List Nat}, (∀ e ∈ es, e.plain = true) → fits m rows gs = true →
    ∀ {gs' : List Con} {m' : List Nat}, follow es gs m = some (gs', m') → fits m' rows gs' = true
  | [], _, _, _, h, _, _, hf => by cases hf; exact h
  | e :: es, gs, m, hp, h, gs', m', hf => by
    unfold follow at hf
    split at hf
    · rename_i g1 m1 he hm
      refine follow_fits (fun e he => hp e (.tail _ he)) (step_fits h he hm fun i _ => ?_) hf
      have := hp e (.head _)
      cases e with
      | change _ _ => cases this
      | _ => trivial
    · cases hf

/-! ## Rows looked up -/

/-- The place and the constant of the tightest row with these coefficients. -/
def best (cs : List Int) : List Con → Option (Nat × Int)
  | [] => none
  | c :: gs => match best cs gs with
    | some (j, k) => if c.cs = cs ∧ k ≤ c.k then some (0, c.k) else some (j + 1, k)
    | none => if c.cs = cs then some (0, c.k) else none

theorem best_spec {cs : List Int} : ∀ {gs : List Con}, match best cs gs with
    | some (j, k) => (∃ c, gs[j]? = some c ∧ c.cs = cs ∧ c.k = k) ∧ ∀ c ∈ gs, c.cs = cs → c.k ≤ k
    | none => ∀ c ∈ gs, c.cs ≠ cs
  | [] => nofun
  | c :: gs => by
    have ih := best_spec (cs := cs) (gs := gs)
    unfold best
    cases hb : best cs gs with
    | none =>
      rw [hb] at ih
      dsimp only at ih ⊢
      by_cases hc : c.cs = cs
      · rw [ite_eq_left hc]
        refine ⟨⟨c, rfl, hc, rfl⟩, fun x hx hs => ?_⟩
        cases hx with
        | head => exact Int.le_refl _
        | tail _ hx => exact absurd hs (ih x hx)
      · rw [ite_eq_right hc]
        intro x hx
        cases hx with
        | head => exact hc
        | tail _ hx => exact ih x hx
    | some p =>
      obtain ⟨j, k⟩ := p
      rw [hb] at ih
      dsimp only at ih ⊢
      obtain ⟨h1, h2⟩ := ih
      by_cases hc : c.cs = cs ∧ k ≤ c.k
      · rw [ite_eq_left hc]
        refine ⟨⟨c, rfl, hc.1, rfl⟩, fun x hx hs => ?_⟩
        cases hx with
        | head => exact Int.le_refl _
        | tail _ hx => exact Int.le_trans (h2 x hx hs) hc.2
      · rw [ite_eq_right hc]
        refine ⟨h1, fun x hx hs => ?_⟩
        cases hx with
        | head => exact Int.le_of_lt (Int.not_le.mp fun h => hc ⟨hs, h⟩)
        | tail _ hx => exact h2 x hx hs

/-- **A map found by looking up each kept row.** -/
def places : List Con → List Con → Option (List Nat)
  | [], _ => some []
  | c :: rows, gs => match best c.cs gs, places rows gs with
    | some (j, _), some m => some (j :: m)
    | _, _ => none

/-- **If any map fits, the one that is looked up does.** So a contradiction isn't lost because rows are doubled or in another order. -/
theorem places_best : ∀ {rows : List Con} {m : List Nat}, fits m rows gs = true → ∃ m', places rows gs = some m' ∧ fits m' rows gs = true
  | [], [], _ => ⟨[], rfl, rfl⟩
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | c :: rows, j :: m, h => by
    unfold fits at h
    obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨m', hm, hf⟩ := places_best h1
    split at h0
    · rename_i c' hc'
      obtain ⟨hs, hk⟩ := of_decide_eq_true h0
      have hb := best_spec (cs := c.cs) (gs := gs)
      cases e : best c.cs gs with
      | none => rw [e] at hb; exact absurd hs (hb c' (List.mem_of_getElem? hc'))
      | some p =>
        obtain ⟨j', k'⟩ := p
        rw [e] at hb
        obtain ⟨⟨c1, hc1, h2, h3⟩, h4⟩ := hb
        refine ⟨j' :: m', by unfold places; rw [e, hm], ?_⟩
        unfold fits
        rw [hc1, hf, Bool.and_true]
        exact decide_eq_true ⟨h2, h3 ▸ Int.le_trans hk (h4 c' (List.mem_of_getElem? hc') hs)⟩
    · cases h0

/-- **Looked up, worked out again and checked.** Constants may have become smaller as well, if the end still can't hold. -/
def Kept.reuse (K : Kept n) (gs : List Con) : Option Derivation := match places K.rows gs with
  | none => none
  | some m => let E := replay n gs (at_ m) K.how; if check n gs E = none then some E else none

/-- What is returned is accepted. -/
theorem reuse_check {K : Kept n} {E : Derivation} (h : K.reuse gs = some E) : check n gs E = none := by
  unfold Kept.reuse at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · rename_i hc; cases h; exact hc
    · cases h

/-- **It finds every use that a map allows.** -/
theorem reuse_fits (K : Kept n) {m : List Nat} (h : fits m K.rows gs = true) : ∃ E, K.reuse gs = some E := by
  obtain ⟨m', hm, hf⟩ := places_best h
  exact ⟨_, by unfold Kept.reuse; rw [hm]; exact ite_eq_left (carry_check K hf)⟩

/-- Looking for the named rows only never finds less, where the whole system fits. -/
theorem narrow_reuse (K : Kept n) {m : List Nat} (h : fits m K.rows gs = true) : ∃ E, K.narrow.reuse gs = some E :=
  let ⟨_, h'⟩ := narrow_fits K h
  reuse_fits K.narrow h'

/-! ## Terms -/

section Request

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a}

/-- **The term with the changed guards excludes every value.** -/
theorem reuse_excl {K : Kept (system (SumFibre.numIx ρ) 0 e).1} {E : Derivation} (h : K.reuse (system (SumFibre.numIx ρ) 0 e).2 = some E) : AbsRules.Excl ρ e :=
  guards_excl (reuse_check h)

/-- The same for one value, whose equation is among the rows. -/
theorem reuse_value {v : Val a} (hv : Total v) {K : Kept (valueSystem ρ e v).1} {E : Derivation} (h : K.reuse (valueSystem ρ e v).2 = some E) : ¬ Derives ρ e v :=
  value_excl (reuse_check h) hv

end Request

end Cleap.Bridge.M99Keep
