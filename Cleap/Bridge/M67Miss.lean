import Cleap.Bridge.M7Any

/-!
# Cleap.Bridge.M67Miss: evidence that every rule of a table failed (step M67, a study)

doc/TASK-LEAN-AFTER-726.md, M67; doc/reports/REPORT-M67.md. A reply "no certificate found" says that the table's search returned nothing, for each of
its rules. The kernel confirms that by running all of them again. Here a list of evidence takes the place of the runs, one entry for each rule of the
table, in the table's order.

* `Failure.sum`: for the rule that adds up the guards (`freeN`). Fractions that satisfy all guards, as whole numbers over a common divisor: then no sum of
  the guards is a contradiction, whatever its multipliers. They are no result, since they needn't be whole.
* `Failure.case`: for the rule that looks for a contradiction of the guards by cases (`guardsClash`). The way to **one** case that isn't closed: then the
  search has no complete tree, however many other cases it looks at. The way is a list of places, from zero.
* `Failure.search`: for the same rule, its search by cases again, but without the four trials for a witness that it makes today. They never give a
  tree of cases, so nothing is lost (`refuteOnly_eq`).
* `Failure.run`: the rule's own search again. That is what is still replayed, and it is written down as such.

`absent_none` and `check_none` are the claims: the checker of `#logic_neg_table` returns nothing for this table and this request. **That is no
exclusion**: it says nothing about results. `reason_first` says what the way to a case tells about the displayed reason, and what it doesn't.

No table reads this module. `#logic_neg_show` uses `sumOk` through `M81Shown` (step M81A).
-/

namespace Cleap.Bridge.M67Miss

open Cleap.Source (Ctx Ty Tm Val Env Var Rel)
open Cleap.Bridge.NegTable
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.AbsRules (leadAtoms Atom)
open Cleap.Bridge.AbsCases
open Cleap.Bridge.ValRule (libXV ValRoot libXVChecker guardsCert?)

/-! ## The search by cases: one open case is enough -/

/-- **The case at the end of a way**: at each place the point is split, and the way goes on at the case with that number. -/
def follow (gs : List Con) : List Nat → List Nat → Option (List Nat)
  | [], x => some x
  | i :: is, x => match look gs x with
    | .step _ ys => (ys[i]?).bind (follow gs is)
    | _ => none

/-- A case that a tree could go on from, or close. -/
def goes : Look → Bool
  | .step _ _ => true
  | _ => false

/-- **In a refuted search every case that can be reached is closed**, and none is deeper than the search's budget. -/
theorem refuted_follow {gs : List Con} : ∀ {k : Nat} {xs : List (List Nat)} {ss : List Step}, search gs k xs = .refuted ss →
    ∀ {x : List Nat}, x ∈ xs → ∀ {is : List Nat} {y : List Nat}, follow gs is x = some y → goes (look gs y) = true ∧ is.length < k
  | _, [], _, _, _, hx, _, _, _ => nomatch hx
  | 0, _ :: _, _, h, _, _, _, _, _ => by unfold search at h; cases h
  | k + 1, x' :: xs, ss, h, x, hx, is, y, hf => by
    unfold search at h
    cases hl : look gs x' with
    | found _ => rw [hl] at h; cases h
    | stuck w _ => rw [hl] at h; dsimp only at h; cases hr : search gs k xs <;> rw [hr] at h <;> cases h
    | step s ys =>
      rw [hl] at h; dsimp only at h
      cases hr : search gs k (ys ++ xs) with
      | found _ | undecided _ _ => rw [hr] at h; cases h
      | refuted ts =>
        cases hx with
        | tail _ hx =>
          have ih := refuted_follow hr (List.mem_append_right _ hx) hf
          exact ⟨ih.1, Nat.lt_succ_of_lt ih.2⟩
        | head =>
          cases is with
          | nil => cases hf; rw [hl]; exact ⟨rfl, Nat.succ_pos _⟩
          | cons i is =>
            unfold follow at hf
            rw [hl] at hf; dsimp only at hf
            obtain ⟨z, hz, hf⟩ := Option.bind_eq_some_iff.mp hf
            have ih := refuted_follow hr (List.mem_append_left _ (List.mem_of_getElem? hz)) hf
            exact ⟨ih.1, Nat.succ_lt_succ ih.2⟩

/-- **The way ends at a case that isn't closed, or it is longer than any that the search closes.** -/
def openAt (gs : List Con) (n : Nat) (way : List Nat) : Bool :=
  match follow gs way (List.replicate n 0) with
  | some y => !goes (look gs y) || Nat.ble points way.length
  | none => false

theorem openAt_search {gs : List Con} {n : Nat} {way : List Nat} (h : openAt gs n way = true) (ss : List Step) :
    search gs points [List.replicate n 0] ≠ .refuted ss := fun hs => by
  unfold openAt at h
  split at h
  · rename_i y hf
    have ⟨h1, h2⟩ := refuted_follow hs (.head _) hf
    rw [h1] at h
    exact absurd (Nat.le_of_ble_eq_true h) (Nat.not_le_of_lt h2)
  · cases h

/-- **No tree of cases**, without the trials that the search makes for a witness. -/
theorem openAt_refute {gs : List Con} {n : Nat} {way : List Nat} (h : openAt gs n way = true) : refute? n gs = none := by
  unfold refute?
  split
  · split
    · rename_i hs
      exact absurd (searchLast_refuted.mp hs) (openAt_search h _)
    · rfl
  · rfl

/-- **The rule `guardsClash` finds nothing.** Raising and the cycle are run again, which is a small part of its search; the cases aren't. -/
def caseOk {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) (way : List Nat) : Bool :=
  (clash? ρ e).isNone && ((Cleap.Bridge.Diff.cycle? ρ e).isNone && openAt (system (numIx ρ) 0 e).2 (system (numIx ρ) 0 e).1 way)

theorem caseOk_guards {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {way : List Nat} (h : caseOk ρ e way = true) : guardsCert? ρ e = none := by
  have ⟨h1, h⟩ := Bool.and_eq_true_iff.mp h
  have ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp h
  have ht : tree? ρ e = none := openAt_refute h3
  unfold guardsCert?
  rw [Option.isNone_iff_eq_none.mp h1, Option.isNone_iff_eq_none.mp h2, ht]; rfl

/-! ### The search without its trials -/

/-- The search for a tree of cases, without the four trials that it makes for a witness. They never give a tree (step M12). -/
def refuteOnly (n : Nat) (gs : List Con) : Option (List Step) :=
  if shares gs then
    match search gs points [List.replicate n 0] with
    | .refuted (.split i second :: ss) => some (.split i second :: ss)
    | _ => none
  else none

/-- **The same tree, or none.** -/
theorem refuteOnly_eq (n : Nat) (gs : List Con) : refuteOnly n gs = refute? n gs := by
  unfold refuteOnly refute?
  split
  · cases h : search gs points [List.replicate n 0] with
    | refuted ss =>
      rw [show searchFrom n gs = .refuted ss from searchLast_refuted.mpr h]
      cases ss with
      | nil => rfl
      | cons s _ => cases s <;> rfl
    | found _ | undecided _ _ =>
      dsimp only
      split
      · rename_i hs
        rw [show search gs points [List.replicate n 0] = _ from searchLast_refuted.mp hs] at h; cases h
      · rfl
  · rfl

/-- The rule `guardsClash`, run again without the trials. No evidence is needed. -/
def searchOk {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) : Bool :=
  (clash? ρ e).isNone && ((Cleap.Bridge.Diff.cycle? ρ e).isNone && (refuteOnly (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2).isNone)

theorem searchOk_guards {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} (h : searchOk ρ e = true) : guardsCert? ρ e = none := by
  have ⟨h1, h⟩ := Bool.and_eq_true_iff.mp h
  have ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp h
  have ht : tree? ρ e = none := (refuteOnly_eq _ _).symm.trans (Option.isNone_iff_eq_none.mp h3)
  unfold guardsCert?
  rw [Option.isNone_iff_eq_none.mp h1, Option.isNone_iff_eq_none.mp h2, ht]; rfl

/-! ### What the way says of the displayed reason -/

/-- **The way of first cases gives the reason that is displayed**, if it is within the budget: the search ends with this reason, or with numbers. The number
of cases that are left, which is displayed too, isn't known from it. -/
theorem first_search {gs : List Con} {w : Open} {stop : Option (Con × List Nat)} : ∀ {m k : Nat} {x y : List Nat} {xs : List (List Nat)},
    follow gs (List.replicate m 0) x = some y → look gs y = .stuck w stop → m < k →
      (∃ z, search gs k (x :: xs) = .found z) ∨ ∃ l, search gs k (x :: xs) = .undecided w l
  | _, 0, _, _, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | 0, k + 1, x, y, xs, hf, hl, _ => by
    cases hf
    unfold search; rw [hl]; dsimp only
    cases search gs k xs with
    | found z => exact .inl ⟨z, rfl⟩
    | refuted _ => exact .inr ⟨_, rfl⟩
    | undecided _ l => exact .inr ⟨_, rfl⟩
  | m + 1, k + 1, x, y, xs, hf, hl, hk => by
    change follow gs (0 :: List.replicate m 0) x = some y at hf
    unfold follow at hf
    unfold search
    cases hx : look gs x with
    | found _ | stuck _ _ => rw [hx] at hf; cases hf
    | step s ys =>
      rw [hx] at hf; dsimp only at hf ⊢
      cases ys with
      | nil => cases hf
      | cons z ys =>
        rcases first_search (k := k) (xs := ys ++ xs) hf hl (Nat.lt_of_succ_lt_succ hk) with ⟨r, hr⟩ | ⟨l, hr⟩
        · exact .inl ⟨r, by rw [List.cons_append, hr]; rfl⟩
        · exact .inr ⟨l, by rw [List.cons_append, hr]; rfl⟩

/-- **A way of first cases as long as the budget**: the search ends with the reason that its budget is spent, or with numbers. -/
theorem first_spent {gs : List Con} : ∀ {k : Nat} {x y : List Nat} {xs : List (List Nat)}, follow gs (List.replicate k 0) x = some y →
    (∃ z, search gs k (x :: xs) = .found z) ∨ ∃ l, search gs k (x :: xs) = .undecided .spent l
  | 0, _, _, _, _ => .inr ⟨_, rfl⟩
  | k + 1, x, y, xs, hf => by
    change follow gs (0 :: List.replicate k 0) x = some y at hf
    unfold follow at hf
    unfold search
    cases hx : look gs x with
    | found _ | stuck _ _ => rw [hx] at hf; cases hf
    | step s ys =>
      rw [hx] at hf; dsimp only at hf ⊢
      cases ys with
      | nil => cases hf
      | cons z ys =>
        rcases first_spent (xs := ys ++ xs) hf with ⟨r, hr⟩ | ⟨l, hr⟩
        · exact .inl ⟨r, by rw [List.cons_append, hr]; rfl⟩
        · exact .inr ⟨l, by rw [List.cons_append, hr]; rfl⟩

/-- A search that ended with this reason, or with numbers. -/
def Keeps (w : Open) (r : Shared) : Prop := (∃ z, r = .found z) ∨ ∃ l, r = .undecided w l

theorem Keeps.orTrial {w : Open} {r : Shared} {t : Unit → Option (List Nat)} (h : Keeps w r) : Keeps w (r.orTrial t) := by
  rcases h with ⟨z, rfl⟩ | ⟨l, rfl⟩
  · exact .inl ⟨z, rfl⟩
  · unfold Shared.orTrial; dsimp only
    split
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩

theorem Keeps.searchWith {w : Open} {k t n : Nat} {gs : List Con} (h : Keeps w (search gs k [List.replicate n 0])) : Keeps w (searchWith k t n gs) := by
  unfold LeastPoint.searchWith
  rcases h with ⟨z, h⟩ | ⟨l, h⟩ <;> rw [h] <;> dsimp only
  · exact .inl ⟨z, rfl⟩
  · split
    · exact .inr ⟨_, rfl⟩
    · split
      · exact .inl ⟨_, rfl⟩
      · exact .inr ⟨_, rfl⟩

theorem Keeps.searchMore {w : Open} {k t m n : Nat} {gs : List Con} (h : Keeps w (LeastPoint.searchWith k t n gs)) : Keeps w (searchMore k t m n gs) := by
  unfold LeastPoint.searchMore
  rcases h with ⟨z, h⟩ | ⟨l, h⟩ <;> rw [h] <;> dsimp only
  · exact .inl ⟨z, rfl⟩
  · split
    · split
      · exact .inl ⟨_, rfl⟩
      · exact .inr ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩

/-- **The same for the search with its trials**, which is where the displayed reason comes from (`shareOf`). -/
theorem reason_first {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {w : Open} {stop : Option (Con × List Nat)} {m : Nat} {y : List Nat}
    (hf : follow (system (numIx ρ) 0 e).2 (List.replicate m 0) (List.replicate (system (numIx ρ) 0 e).1 0) = some y)
    (hl : look (system (numIx ρ) 0 e).2 y = .stuck w stop) (hm : m < points) :
    Keeps w (shareOf ρ e) := by
  unfold shareOf searchFrom searchLast
  exact Keeps.orTrial (Keeps.orTrial (Keeps.searchMore (Keeps.searchWith (first_search (k := points) (xs := []) hf hl hm))))

theorem reason_spent {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {y : List Nat}
    (hf : follow (system (numIx ρ) 0 e).2 (List.replicate points 0) (List.replicate (system (numIx ρ) 0 e).1 0) = some y) :
    Keeps .spent (shareOf ρ e) := by
  unfold shareOf searchFrom searchLast
  exact Keeps.orTrial (Keeps.orTrial (Keeps.searchMore (Keeps.searchWith (first_spent (k := points) (xs := []) hf))))

/-! ## The sum of the guards: fractions that satisfy them all -/

/-- An atom at `ys / d`, multiplied by `d`. One with an outer operand that isn't a number is never used in a sum. -/
def dualAtom {Γ : Ctx} (n : Nat) (ρ : Env Γ) (d : Nat) (ys : Nat → Nat) (c : Atom (natCtx n Γ)) : Bool :=
  match (splitN n ρ c.ts).rest with
  | some r => c.rel.test (dot n (splitN n ρ c.ts).row ys + d * (r + c.k))
  | none => true

/-- **Any admitted sum of the atoms is `≤ 0` at the fractions.** -/
theorem combineN_dual {Γ : Ctx} {n : Nat} {ρ : Env Γ} {d : Nat} {ys : Nat → Nat} : ∀ {cs : List (Atom (natCtx n Γ))} {ls : List Int}
    {A : Nat → Int} {K : Int}, combineN n ρ cs ls = some (A, K) → cs.all (dualAtom n ρ d ys) = true → dot n A ys + d * K ≤ 0
  | [], [], A, K, h, _ => by cases h; rw [dot_zero]; simp
  | [], _ :: _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, h, _ => by cases h
  | c :: cs, l :: ls, A, K, h, hall => by
    have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp (List.all_cons ▸ hall)
    unfold combineN at h
    cases hc : combineN n ρ cs ls with
    | none => rw [hc] at h; cases h
    | some p =>
      obtain ⟨A', K'⟩ := p
      rw [hc] at h; dsimp only at h
      have ih := combineN_dual hc h2
      split at h
      · cases h; exact ih
      · split at h
        · rename_i ha
          split at h
          · rename_i r hr
            cases h
            unfold dualAtom at h1
            rw [hr] at h1
            have hm := admits_mul ha h1
            have hd : dot n (fun j => l * (splitN n ρ c.ts).row j + A' j) ys = l * dot n (splitN n ρ c.ts).row ys + dot n A' ys := dot_lin
            rw [hd]
            have : l * (dot n (splitN n ρ c.ts).row ys + d * (r + c.k)) = l * dot n (splitN n ρ c.ts).row ys + d * (l * (r + c.k)) := by
              rw [Int.mul_add, Int.mul_left_comm]
            rw [this] at hm
            rw [Int.mul_add]; omega
          · cases h
        · cases h

/-- **No multipliers make a contradiction** where fractions satisfy the atoms. -/
theorem dual_refutes {Γ : Ctx} {n : Nat} {ρ : Env Γ} {d : Nat} {ys : Nat → Nat} {cs : List (Atom (natCtx n Γ))} (hd : 0 < d)
    (h : cs.all (dualAtom n ρ d ys) = true) (ls : List Int) : refutesN n ρ cs ls = false := by
  cases hr : refutesN n ρ cs ls with
  | false => rfl
  | true =>
    unfold refutesN at hr
    split at hr
    · rename_i A K hc
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hr
      have h3 := combineN_dual hc h
      have h4 : 0 ≤ dot n A ys := dot_nonneg fun j hj => of_decide_eq_true (allBelow_spec h1 j hj)
      have h5 : (0 : Int) < d * K := Int.mul_pos (Int.ofNat_lt.mpr hd) (of_decide_eq_true h2)
      omega
    · cases hr

/-- **The rule `freeN` finds nothing**: fractions for each number of unknowns that it can peel off, `(1, [])` where none are given. -/
def sumOk {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (ps : List (Nat × List Nat)) : Bool :=
  (List.range (chainLen e + 1)).all fun n => match peel n e with
    | none => true
    | some body =>
      let p := ps.getD n (1, [])
      Nat.blt 0 p.1 && (leadAtoms body).all (dualAtom n ρ p.1 fun j => p.2.getD j 0)

theorem sumOk_cands {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {ps : List (Nat × List Nat)} (h : sumOk ρ e ps = true) (P : Proposer) :
    candsAt P .freeN ρ e = [] := by
  show (List.range (chainLen e + 1)).reverse.filterMap _ = []
  refine List.filterMap_eq_nil_iff.mpr fun n hn => ?_
  have hn := List.all_eq_true.mp h n (List.mem_reverse.mp hn)
  split
  · rename_i body hb
    rw [hb] at hn
    have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hn
    cases hr : findRefutN P n ρ (leadAtoms body) with
    | none => rfl
    | some ls =>
      have := findRefutN_spec hr
      rw [dual_refutes (Nat.blt_eq.mp h1) h2] at this; cases this
  · rfl

/-! ## A whole table -/

/-- **Why one rule found nothing.** -/
inductive Failure where
  /-- Fractions for each number of unknowns, `(divisor, numbers)`, innermost unknown first. -/
  | sum (points : List (Nat × List Nat))
  /-- The way to a case that isn't closed. -/
  | case (way : List Nat)
  /-- The search by cases, run again without its trials for a witness. -/
  | search
  /-- The rule's search, run again. -/
  | run
  deriving DecidableEq, Repr

/-- The check for a rule. Evidence for another rule doesn't pass. `run` is the rule's search. -/
def Failure.ok {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (run : libXV.Root → Bool) : libXV.Root → Failure → Bool
  | .inl .freeN, .sum ps => sumOk ρ e ps
  | .inr .guardsClash, .case way => caseOk ρ e way
  | .inr .guardsClash, .search => searchOk ρ e
  | r, .run => run r
  | _, _ => false

/-- **One entry for each rule, in the table's order.** -/
def allFail {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (run : libXV.Root → Bool) : List libXV.Root → List Failure → Bool
  | [], [] => true
  | r :: rs, w :: ws => w.ok ρ e run r && allFail ρ e run rs ws
  | _, _ => false

/-- The search of the command's checker, by rule. -/
abbrev searches : RootSearch libXV := ValRule.rsXV pairProposer [] pairTwo

def absentFails {Γ : Ctx} {a : Ty} (tbl : Table libXV.Root) (ρ : Env Γ) (e : Tm Γ a) (ws : List Failure) : Bool :=
  allFail ρ e (fun r => (searches.abs r ρ e).isNone) tbl.names ws

def checkFails {Γ : Ctx} {a : Ty} (tbl : Table libXV.Root) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (ws : List Failure) : Bool :=
  allFail ρ e (fun r => (searches.find r ρ e v).isNone) tbl.names ws

theorem allFail_none {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {f : libXV.Root → Option libXV.Cert}
    (hs : ∀ ps, sumOk ρ e ps = true → f (.inl .freeN) = none) (hc : ∀ way, caseOk ρ e way = true → f (.inr .guardsClash) = none)
    (ht : searchOk ρ e = true → f (.inr .guardsClash) = none) :
    ∀ {rs : List libXV.Root} {ws : List Failure}, allFail ρ e (fun r => (f r).isNone) rs ws = true → rs.findSome? f = none
  | [], _, _ => rfl
  | _ :: _, [], h => by cases h
  | r :: rs, w :: ws, h => by
    have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    have hr : f r = none := by
      unfold Failure.ok at h1
      split at h1
      · exact hs _ h1
      · exact hc _ h1
      · exact ht h1
      · exact Option.isNone_iff_eq_none.mp h1
      · cases h1
    rw [List.findSome?_cons, hr]
    exact allFail_none hs hc ht h2

theorem sum_find {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {ps : List (Nat × List Nat)} (h : sumOk ρ e ps = true) :
    findAtXS true pairProposer [] .freeN ρ e = none := by
  rw [findAtXS_eq]; unfold findAtX; rw [sumOk_cands h]; rfl

/-- **The table's search for "no result" returns nothing.** -/
theorem absent_none {Γ : Ctx} {a : Ty} {tbl : Table libXV.Root} {ρ : Env Γ} {e : Tm Γ a} {ws : List Failure}
    (h : absentFails tbl ρ e ws = true) : libXVChecker.absent tbl ρ e = none :=
  allFail_none (f := fun r => searches.abs r ρ e)
    (fun _ h => by show (findAtXS true pairProposer [] .freeN ρ e).map _ = none; rw [sum_find h]; rfl)
    (fun _ h => by show ((guardsCert? ρ e).map _).map _ = none; rw [caseOk_guards h]; rfl)
    (fun h => by show ((guardsCert? ρ e).map _).map _ = none; rw [searchOk_guards h]; rfl) h

/-- **The table's search for "this value is no result" returns nothing.** -/
theorem check_none {Γ : Ctx} {a : Ty} {tbl : Table libXV.Root} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {ws : List Failure}
    (h : checkFails tbl ρ e v ws = true) : libXVChecker.check tbl ρ e v = none :=
  allFail_none (f := fun r => searches.find r ρ e v)
    (fun _ h => by show (findAtXS true pairProposer [] .freeN ρ e).map _ = none; rw [sum_find h]; rfl)
    (fun _ h => by show ((guardsCert? ρ e).map _).map _ = none; rw [caseOk_guards h]; rfl)
    (fun h => by show ((guardsCert? ρ e).map _).map _ = none; rw [searchOk_guards h]; rfl) h

/-- **What is displayed then**, where no witness is at hand: "no rule applies" or "no certificate found". Which of the two, and the list of the inexact
searches, comes from another function of the table, `absentExact` and `absGaps`. -/
theorem absent_status {Γ : Ctx} {a : Ty} {tbl : Table libXV.Root} {ρ : Env Γ} {e : Tm Γ a} {ws : List Failure} (h : absentFails tbl ρ e ws = true) :
    anyStatusAt libXVChecker tbl ρ e none none =
      if libXVChecker.absentExact tbl ρ e then .noRule else .noCertificate ⟨libXVChecker.name, libXVChecker.absGaps tbl ρ e⟩ := by
  unfold anyStatusAt; dsimp only; rw [absent_none h]

end Cleap.Bridge.M67Miss
