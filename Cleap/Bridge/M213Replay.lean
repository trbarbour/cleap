import Cleap.Bridge.M205Lift

/-!
# Cleap.Bridge.M213Replay: the last check of a derivation never meets a sum that is too wide, if the search met none (step M213, an experiment)

doc/TASK-LEAN-AFTER-1570.md M213; doc/reports/REPORT-M213.md. When a round ends in a contradiction, `M83Sums.finish` leaves out the lines that nothing needs, gives the others new numbers, and checks them again with a limit on the width of each sum.
Until now nothing said that this last check can't stop at its limit, once there are lines. (Step M196 has it for a derivation of one line.)

* `Narrow`: each line of a state is right, and each sum among them is within a limit. `Narrow.add`: **step M83's check before a sum keeps this**, for bounds and for cuts.
* `narrow_check`: then the check of the lines that are left accepts, with the same limit.
* `closes_lines`: **so a contradiction whose last sum is within its limit always becomes evidence**, whatever was derived before it.

**Nothing here is trusted**, and no rule, limit or command reads this module.
-/

namespace Cleap.Bridge.M213Replay

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (State push pruned)
open Cleap.Bridge.M66Width
open Cleap.Bridge.M101Prune
open Cleap.Bridge.M205Lift (kept Early kept_closed pruned_prune)
open Cleap.Bridge.M83Sums (Place estimate cutBits)

variable {n limit : Nat} {gs : List Con}

/-! ## A rule with its limit -/

/-- The rule gives this row, and its sum is within the limit. -/
def Gives (limit n : Nat) (look : Src → Except Why Row) (R : Rule) (r : Row) : Prop := deriveWithin limit n look R = .made (.ok r)

theorem Gives.derive {look : Src → Except Why Row} {R : Rule} {r : Row} (h : Gives limit n look R r) : M23Round.derive n look R = .ok r := (deriveWithin_made h).symm

theorem gives_sum {look : Src → Except Why Row} {ps : List (Int × Src)} {r : Row} : Gives limit n look (.sum ps) r ↔ ∃ l, loads n look ps = .ok l ∧ l.bits ≤ limit ∧ total n look ps = .ok r := by
  show sumWithin limit n look ps = _ ↔ _
  unfold sumWithin
  constructor
  · intro h
    split at h
    · cases h
    · next l hl =>
      split at h
      · next hb => exact ⟨l, hl, hb, Within.made.inj h⟩
      · cases h
  · rintro ⟨l, hl, hb, ht⟩
    rw [hl, ht]; exact ite_eq_left hb

theorem Gives.wider {look : Src → Except Why Row} {limit' : Nat} (hl : limit ≤ limit') : ∀ {R : Rule} {r : Row}, Gives limit n look R r → Gives limit' n look R r
  | .sum _, _, h => let ⟨l, h1, h2, h3⟩ := gives_sum.mp h; gives_sum.mpr ⟨l, h1, Nat.le_trans h2 hl, h3⟩
  | .div .., _, h => h

/-- The estimate and the sum read nothing but the rows. -/
theorem sum_map {f g : Src → Except Why Row} {t : Src → Src} : ∀ {ps : List (Int × Src)}, (∀ p ∈ ps, ∀ r, f p.2 = .ok r → g (t p.2) = .ok r) →
    (∀ l, loads n f ps = .ok l → loads n g (ps.map fun p => (p.1, t p.2)) = .ok l) ∧ ∀ r, total n f ps = .ok r → total n g (ps.map fun p => (p.1, t p.2)) = .ok r
  | [], _ => ⟨fun _ h => h, fun _ h => h⟩
  | (m, s) :: ps, h => by
    obtain ⟨h1, h2⟩ := sum_map (ps := ps) fun p hp => h p (.tail _ hp)
    have h0 := h _ (.head _)
    rw [List.map_cons]
    constructor
    · intro l e
      unfold loads at e ⊢
      split at e
      · cases e
      · next hm =>
        rw [ite_eq_right hm]
        split at e
        · next r l' hr hl => rw [h0 _ hr, h1 _ hl]; exact e
        · cases e
        · cases e
    · intro l e
      unfold total at e ⊢
      split at e
      · cases e
      · next hm =>
        rw [ite_eq_right hm]
        split at e
        · next r l' hr hl => rw [h0 _ hr, h2 _ hl]; exact e
        · cases e
        · cases e

theorem Gives.more {f g : Src → Except Why Row} (h : ∀ s r, f s = .ok r → g s = .ok r) : ∀ {R : Rule} {r : Row}, Gives limit n f R r → Gives limit n g R r
  | .sum ps, r, e => by
    obtain ⟨l, h1, h2, h3⟩ := gives_sum.mp e
    have m := sum_map (n := n) (f := f) (g := g) (t := id) (ps := ps) fun p _ => h p.2
    rw [show (ps.map fun p => (p.1, id p.2)) = ps from List.map_id' ps] at m
    exact gives_sum.mpr ⟨l, m.1 l h1, h2, m.2 r h3⟩
  | .div d s, r, e => congrArg Within.made (M70Before.derive_more h e.derive)

/-- New numbers for the lines change neither the row nor the width. -/
theorem Gives.renumber {keep : Nat → Bool} {f g : Src → Except Why Row} : ∀ {R : Rule} {r : Row}, (∀ s, (∀ j ∈ lineOf s, j ∈ ruleLines R) → Same keep (f s) (g (renumber keep s))) →
    Gives limit n f R r → Gives limit n g (renumberRule keep R) r
  | .sum ps, r, h, e => by
    obtain ⟨l, h1, h2, h3⟩ := gives_sum.mp e
    have m := sum_map (n := n) (f := f) (g := g) (t := M101Prune.renumber keep) (ps := ps) fun p hp r' hr => by
      have := h p.2 fun _ hj => List.mem_flatMap.mpr ⟨p, hp, hj⟩
      rw [hr] at this
      revert this
      cases g (M101Prune.renumber keep p.2) with
      | ok r => exact fun e => congrArg _ e
      | error => exact False.elim
    exact gives_sum.mpr ⟨l, m.1 l h1, h2, m.2 r h3⟩
  | .div d s, r, h, e => by
    have := derive_kept (n := n) (R := .div d s) h
    rw [e.derive] at this
    show Within.made (M23Round.derive n g (renumberRule keep (.div d s))) = _
    revert this
    cases M23Round.derive n g (renumberRule keep (.div d s)) with
    | ok r => exact fun e => congrArg _ (congrArg _ e)
    | error => exact False.elim

/-! ## The lines of a state -/

/-- **Each line is what its rule gives**, and each sum among them is within the limit. -/
def Narrow (limit n : Nat) (gs : List Con) (ls : List Line) : Prop := ∀ (i : Nat) (l : Line), ls[i]? = some l → Gives limit n (find n gs ls i) l.how l.says

theorem Narrow.nil : Narrow limit n gs [] := nofun

theorem Narrow.right {ls : List Line} (h : Narrow limit n gs ls) : M70Before.Right n gs ls := fun i l hl => (h i l hl).derive

theorem Narrow.wider {limit' : Nat} (hl : limit ≤ limit') {ls : List Line} (h : Narrow limit n gs ls) : Narrow limit' n gs ls := fun i l e => (h i l e).wider hl

theorem Narrow.grow {ls : List Line} (h : Narrow limit n gs ls) {how : Rule} {r : Row} (hr : Gives limit n (find n gs ls ls.length) how r) : Narrow limit n gs (ls ++ [(⟨how, r⟩ : Line)]) := by
  intro i l hl
  rcases Nat.lt_or_ge i ls.length with hi | hi
  · rw [List.getElem?_append_left hi] at hl
    exact (h i l hl).more fun s r => M70Before.find_more (Nat.le_refl _)
  · have hlen := (List.getElem?_eq_some_iff.mp hl).1
    rw [List.length_append] at hlen
    obtain rfl : i = ls.length := Nat.le_antisymm (Nat.le_of_lt_succ hlen) hi
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hl
    cases hl
    exact hr.more fun s r => M70Before.find_more (Nat.le_refl _)

/-- What a right line names comes before it. -/
theorem names_before {ls : List Line} {i : Nat} : ∀ {R : Rule} {r : Row}, M23Round.derive n (find n gs ls i) R = .ok r → ∀ j ∈ ruleLines R, j < i := by
  have one : ∀ {s : Src} {r : Row}, find n gs ls i s = .ok r → ∀ j ∈ lineOf s, j < i := by
    intro s r h j hj
    cases s with
    | row | unknown => cases hj
    | line k =>
      obtain rfl := List.mem_singleton.mp hj
      dsimp only [find] at h
      split at h
      · split at h
        · assumption
        · cases h
      · cases h
  intro R r h j hj
  cases R with
  | sum ps =>
    obtain ⟨p, hp, hj⟩ := List.mem_flatMap.mp hj
    obtain ⟨r', h'⟩ := M196Round.total_known h p hp
    exact one h' j hj
  | div d s =>
    dsimp only [M23Round.derive] at h
    split at h
    · cases h
    · split at h
      · cases h
      · next h' => exact one h' j hj

theorem Narrow.early {ls : List Line} (h : Narrow limit n gs ls) {s : Src} {r : Row} (last : find n gs ls ls.length s = .ok r) : Early ⟨ls, s⟩ where
  lines k l hl := names_before (h k l hl).derive
  last := names_before (n := n) (gs := gs) (ls := ls) (R := .sum [(1, s)]) (r := M23Round.plus 1 r (List.replicate n 0, 0)) (by
    show total n _ [(1, s)] = _
    unfold total total
    rw [ite_eq_right (by decide), last]) |> fun h j hj => h j (List.mem_flatMap.mpr ⟨(1, s), .head _, hj⟩)

/-! ## The check of the lines that are left -/

/-- `firstWrongWithin` finds nothing where each line is right and narrow. -/
theorem none_wrong {all : List Line} : ∀ {ls : List Line} {i : Nat}, (∀ (k : Nat) (l : Line), ls[k]? = some l → Gives limit n (find n gs all (i + k)) l.how l.says) →
    firstWrongWithin limit n gs all i ls = .made none
  | [], _, _ => rfl
  | l :: ls, i, h => by
    have h0 : deriveWithin limit n (find n gs all i) l.how = .made (.ok l.says) := h 0 l rfl
    unfold firstWrongWithin
    rw [h0]
    dsimp only
    rw [ite_eq_left rfl]
    exact none_wrong fun k l' hk => by
      have := h (k + 1) l' hk
      rwa [show i + 1 + k = i + (k + 1) by omega]

/-- Each line that is kept is an old one with new numbers. -/
theorem pick_from {keep : Nat → Bool} : ∀ {ls : List Line} {i m : Nat} {l : Line}, (pick keep i ls)[m]? = some l →
    ∃ k l', ls[k]? = some l' ∧ keep (i + k) = true ∧ rank keep i + m = rank keep (i + k) ∧ l = ⟨renumberRule keep l'.how, l'.says⟩
  | [], _, _, _, h => nomatch h
  | a :: ls, i, m, l, h => by
    cases hk : keep i with
    | true =>
      rw [pick_yes hk] at h
      cases m with
      | zero => cases h; exact ⟨0, a, rfl, hk, rfl, rfl⟩
      | succ m =>
        obtain ⟨k, l', h1, h2, h3, h4⟩ := pick_from (i := i + 1) (m := m) h
        rw [rank_succ_of hk] at h3
        exact ⟨k + 1, l', h1, by rwa [show i + (k + 1) = i + 1 + k by omega], by rw [show i + (k + 1) = i + 1 + k by omega, ← h3]; omega, h4⟩
    | false =>
      rw [pick_no hk] at h
      obtain ⟨k, l', h1, h2, h3, h4⟩ := pick_from (i := i + 1) h
      rw [rank_succ_not hk] at h3
      exact ⟨k + 1, l', h1, by rwa [show i + (k + 1) = i + 1 + k by omega], by rw [show i + (k + 1) = i + 1 + k by omega, ← h3], h4⟩

/-- **The check of the lines that are left never meets a wide sum**, and accepts. -/
theorem narrow_check {ls : List Line} {s : Src} (h : Narrow limit n gs ls) {r : Row} (last : find n gs ls ls.length s = .ok r) (never : M70Before.Never r) :
    checkWithin limit n gs (pruned ⟨ls, s⟩) = .made none := by
  have early := h.early last
  have closed := kept_closed early
  rw [pruned_prune early]
  generalize e : checkWithin limit n gs _ = c
  have full : firstWrongWithin limit n gs (prune (kept ⟨ls, s⟩) ⟨ls, s⟩).lines 0 (prune (kept ⟨ls, s⟩) ⟨ls, s⟩).lines = .made none := none_wrong fun m l hl => by
    obtain ⟨k, l', h1, h2, h3, rfl⟩ := pick_from (keep := kept ⟨ls, s⟩) (i := 0) hl
    rw [Nat.zero_add] at h2 h3
    have h3 : 0 + m = rank (kept ⟨ls, s⟩) k := h3
    rw [h3]
    exact (h k l' h1).renumber fun s' hs => find_kept (D := ⟨ls, s⟩) (Nat.le_of_lt (List.getElem?_eq_some_iff.mp h1).1) fun j hj hlt => closed.lines k l' h1 h2 j (hs j hj) hlt
  have made : ∃ a, c = .made a := by
    rw [← e]; unfold checkWithin; rw [full]; exact ⟨_, rfl⟩
  obtain ⟨a, rfl⟩ := made
  rw [checkWithin_made e, ← pruned_prune early]
  exact congrArg _ (M205Lift.pruned_check early (fun i l hl _ => (h i l hl).derive) last (M70Before.ends_iff.mpr never))

/-- **A contradiction whose last sum is within its limit always becomes evidence.** -/
theorem closes_lines {ls : List Line} {parts : List (Int × Src)} {row : Row} {c f : Nat} (h : Narrow c n gs ls) (sum : total n (find n gs ls ls.length) parts = .ok row) (never : M70Before.Never row)
    (hf : M66Find.needSum n gs ls parts ≤ f) : ∃ D e, M83Sums.finish (some c) (some f) ls (.clash parts) = .said (.replied (.excluded (n := n) (gs := gs) D e)) := by
  have hp : push n gs ls (.sum parts) = some (ls ++ [⟨.sum parts, row⟩], .line ls.length, row) := by
    unfold push; rw [show derive n (find n gs ls ls.length) (.sum parts) = .ok row from sum]
  have wide : Gives (max c f) n (find n gs ls ls.length) (.sum parts) row := by
    unfold M66Find.needSum at hf
    split at hf
    · next l hl => exact gives_sum.mpr ⟨l, hl, Nat.le_trans hf (Nat.le_max_right ..), sum⟩
    · next w hl => rw [loads_error.mp hl] at sum; cases sum
  have all := (h.wider (Nat.le_max_left c f)).grow wide
  have last := (M70Before.Right.push h.right (how := .sum parts) sum).2
  have made := narrow_check all last never
  have hc := (checkWithin_made made).symm
  refine ⟨_, hc, ?_⟩
  unfold M83Sums.finish
  dsimp only
  rw [ite_eq_left hf, hp]
  show M83Sums.acceptWithin n gs (max c f) _ = _
  unfold M83Sums.acceptWithin
  split
  · rfl
  · next h => rw [made] at h; cases h
  · next h => rw [made] at h; cases h

/-! ## New lines -/

/-- What `State.add` makes first: the row of one fact as it is, or a sum as a new line. -/
def summed (n : Nat) (gs : List Con) (ls : List Line) (parts : List (Int × Src)) : Option (List Line × Src × Row) := match parts with
  | [(1, s)] => match find n gs ls ls.length s with
    | .ok r => some (ls, s, r)
    | .error _ => none
  | _ => push n gs ls (.sum parts)

/-- And the row that it would add, after its division. -/
def fact (n : Nat) (gs : List Con) (ls : List Line) (parts : List (Int × Src)) (d : Row → Nat) : Option (List Line × Src × Row) :=
  (summed n gs ls parts).bind fun (lines, s, r) => if d r ≤ 1 then some (lines, s, r) else push n gs lines (.div (d r) s)

theorem add_eq (n : Nat) (gs : List Con) (limit : Nat) (st : State) (parts : List (Int × Src)) (d : Row → Nat) : st.add n gs limit parts d = match fact n gs st.lines parts d with
    | none => st
    | some (lines, s, r) => if st.facts.any (M30Bound.implied r ·.2) then st else if limit ≤ st.facts.length then { st with full := true } else { st with lines, facts := st.facts ++ [(s, r)] } := rfl

/-- **Step M83's check before a sum keeps the lines narrow**: whatever `State.add` makes, its sum had an estimate within the limit. -/
theorem Narrow.add {st : State} (h : Narrow limit n gs st.lines) (facts : Nat) {parts : List (Int × Src)} (hp : M66Find.need n gs st.lines parts ≤ limit) (d : Row → Nat) :
    Narrow limit n gs (st.add n gs facts parts d).lines := by
  -- One step at a time: the sum, and then the division.
  let P : Option (List Line × Src × Row) → Prop := fun o => ∀ ls s r, o = some (ls, s, r) → Narrow limit n gs ls
  have pushed : ∀ {ls : List Line} {how : Rule}, Narrow limit n gs ls → (∀ r, M23Round.derive n (find n gs ls ls.length) how = .ok r → Gives limit n (find n gs ls ls.length) how r) → P (push n gs ls how) := by
    intro ls how hn hg ls' s r e
    unfold push at e
    split at e
    · next hr => cases e; exact hn.grow (hg _ hr)
    · cases e
  have wide : (∀ s, parts ≠ [(1, s)]) → M66Find.needSum n gs st.lines parts ≤ limit := fun ne => by
    unfold M66Find.need at hp
    split at hp
    · exact absurd rfl (ne _)
    · exact hp
  clear hp
  have first : P (summed n gs st.lines parts) := by
    unfold summed
    split
    · split
      · intro ls s r e; cases e; exact h
      · exact nofun
    · next ne =>
      have hp := wide fun s e => ne s e
      refine pushed h fun r hr => ?_
      unfold M66Find.needSum at hp
      split at hp
      · next l hl => exact gives_sum.mpr ⟨l, hl, hp, hr⟩
      · next w hl => have hr : total n (find n gs st.lines st.lines.length) parts = .ok r := hr; rw [loads_error.mp hl] at hr; cases hr
  have second : P (fact n gs st.lines parts d) := by
    unfold fact
    generalize summed n gs st.lines parts = o at first
    cases o with
    | none => exact nofun
    | some o =>
      obtain ⟨ls, s, r⟩ := o
      show P (if d r ≤ 1 then _ else _)
      have hn := first ls s r rfl
      split
      · intro _ _ _ e; cases e; exact hn
      · exact pushed hn fun r' hr => congrArg Within.made hr
  rw [add_eq]
  generalize fact n gs st.lines parts d = o at second
  cases o with
  | none => exact h
  | some o =>
    obtain ⟨ls, s, r⟩ := o
    dsimp only
    split
    · exact h
    · split
      · exact h
      · exact second ls s r rfl

end Cleap.Bridge.M213Replay
