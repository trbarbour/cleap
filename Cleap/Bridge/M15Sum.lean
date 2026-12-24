import Cleap.Bridge.M13Sum
import Cleap.Bridge.ValRule

/-!
# Cleap.Bridge.M15Sum: excluding a requested value with one sum (step M15, a prototype)

doc/TASK-LEAN-AFTER-451.md M15; doc/reports/REPORT-M15.md. The rule `valueClash` reads the equation of the requested value and
adds nothing up. The rule `freeN` adds guards up and doesn't read the equation. Here one sum has both: the guards and the
equation, each with a multiplier.

**No rule and no table reads this module.** It is an experiment, and the library has no import of it.

* `valueSumOk`: the check. It builds the rows again from the request itself (`valueSystem ρ e v`): the guards in order, then
  "the result is at most `v`" and "the result is at least `v`". A certificate is a list with one multiplier for each row.
* `valueSumOk_excl`: what it proves. For a total `v`, the term doesn't give **that value**. It says nothing about another.
* `why?`: the same decision with the reason of a refusal (`why?_none`).
* `SumCert ρ e v`: an accepted certificate. Its type names the request, so it can't be filed under the guards alone.
* `after`: the experiment beside a table. It runs only where the table's reply is open and the table has `valueClash`; every
  other reply is returned as it was (`after_old`, `after_off`).
* `noSum`: where the library's own search has numbers for the request, no list of multipliers is accepted (`noSum_exact`).
-/

namespace Cleap.Bridge.M15Sum

open Cleap.Bridge.LeastPoint
open Cleap.Bridge.M13Sum
open Cleap.Bridge.AbsCases (Proposer firstOk firstOk_spec admits)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.NegTable (Table Status)
open Cleap.Bridge.ValRule (libXV)
open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {ls : List Int}

/-! ## The rows of a request -/

/-- **What the last two rows say** (M15.1): where the equation is read, exactly that the result is the requested number. -/
theorem valueCons_rows (h : (valueCons ρ e v).isEmpty = false) : ∃ (cs : List Int) (k : Int) (m : Nat),
    equation (numIx ρ) 0 e = some (cs, k) ∧ v.num? = some m ∧
      valueCons ρ e v = [⟨0, cs, k - m⟩, ⟨0, cs.map (-·), m - k⟩] ∧
      ∀ y : List Nat, Sol (valueCons ρ e v) y ↔ dot cs y + k = m := by
  unfold valueCons at h ⊢
  split at h
  · rename_i cs k m he hm
    split at h
    · rename_i hc
      refine ⟨cs, k, m, he, hm, ite_eq_left hc, fun y => ?_⟩
      rw [ite_eq_left hc]
      constructor
      · intro hy
        have h1 : dot cs y + (k - m) ≤ 0 := of_decide_eq_true (hy _ (.head _))
        have h2 : dot (cs.map (-·)) y + (m - k) ≤ 0 := of_decide_eq_true (hy _ (.tail _ (.head _)))
        rw [dot_neg] at h2; omega
      · intro hy g hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact decide_eq_true (by show dot cs y + (k - m) ≤ 0; omega)
        · exact decide_eq_true (by show dot (cs.map (-·)) y + (m - k) ≤ 0; rw [dot_neg]; omega)
    · cases h
  · cases h

/-- **How many rows there are**: two more than guards. -/
theorem valueSystem_rows (h : (valueCons ρ e v).isEmpty = false) :
    (valueSystem ρ e v).2.length = (system (numIx ρ) 0 e).2.length + 2 := by
  obtain ⟨cs, k, m, -, -, hc, -⟩ := valueCons_rows h
  show (_ ++ valueCons ρ e v).length = _
  rw [List.length_append, hc]; rfl

/-! ## The check -/

/-- **The check** (M15.1): the equation is one that the rules read, and the sum of the rows, built here from the request, refutes
it for natural numbers. An equation that isn't read leaves the guards alone, and those are for `freeN`. -/
def valueSumOk (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (ls : List Int) : Bool :=
  let s := valueSystem ρ e v
  !(valueCons ρ e v).isEmpty && sumOk s.2 (List.replicate s.1 0) ls

/-- A tree of one sum at zero is that sum. -/
theorem refutesSum_one (n : Nat) (gs : List Con) (ls : List Int) :
    refutesSum n gs [.sum .start ls] = sumOk gs (List.replicate n 0) ls := by
  show (match (if sumOk gs (List.replicate n 0) ls then some [] else none : Option (List (List Nat))) with
    | some ys => nodesOk gs [] (ys ++ []) | none => false) = _
  cases sumOk gs (List.replicate n 0) ls <;> rfl

/-- **Soundness** (M15.1): an accepted sum excludes the requested value, where that is total. It is `valueSumTree_excl` at a tree
of one node. -/
theorem valueSumOk_excl (h : valueSumOk ρ e v ls = true) (hv : Total v) : ¬ Derives ρ e v :=
  valueSumTree_excl ((refutesSum_one ..).trans (Bool.and_eq_true_iff.mp h).2) hv

/-- **One witness of the value rules every certificate out.** -/
theorem valueSumOk_of_derives (hv : Total v) (hd : Derives ρ e v) (ls : List Int) : valueSumOk ρ e v ls = false :=
  Bool.eq_false_iff.mpr fun h => valueSumOk_excl h hv hd

/-! ## Why a certificate is refused -/

theorem combine_none_length {n : Nat} : ∀ {gs : List Con} {ls : List Int}, ls.length ≠ gs.length → combine n gs ls = none
  | [], [], h => absurd rfl h
  | [], _ :: _, _ | _ :: _, [], _ => rfl
  | c :: cs, l :: ls, h => by
    unfold combine
    rw [combine_none_length (gs := cs) (ls := ls) fun h' => h (congrArg (· + 1) h')]

theorem combine_none_negative {n : Nat} : ∀ {gs : List Con} {ls : List Int} {l : Int}, l ∈ ls → l < 0 → combine n gs ls = none
  | _, [], _, h, _ => nomatch h
  | [], _ :: _, _, _, _ => rfl
  | c :: cs, l' :: ls, l, h, hl => by
    unfold combine
    cases h with
    | tail _ h => rw [combine_none_negative (gs := cs) h hl]
    | head =>
      split
      · rfl
      · have h0 : l' ≠ 0 := by omega
        have hf : admits .le l' = false := decide_eq_false (by omega)
        rw [ite_eq_right h0, hf]; rfl

theorem combine_some {n : Nat} : ∀ {gs : List Con} {ls : List Int}, (∀ c ∈ gs, c.cs.length = n) → ls.length = gs.length →
    (∀ l ∈ ls, 0 ≤ l) → (combine n gs ls).isSome = true
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => nomatch h
  | c :: cs, l :: ls, hn, h, hp => by
    have ih := combine_some (fun d hd => hn d (.tail _ hd)) (Nat.succ.inj h) fun d hd => hp d (.tail _ hd)
    unfold combine
    split
    · rename_i hc; rw [hc] at ih; cases ih
    · have hg : (admits .le l && c.cs.length == n) = true :=
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true (hp l (.head _)), beq_iff_eq.mpr (hn c (.head _))⟩
      rw [hg]
      split <;> rfl

/-- The first negative number of a list, with its place. -/
def firstNeg : List Int → Nat → Option (Nat × Int)
  | [], _ => none
  | c :: cs, i => if c < 0 then some (i, c) else firstNeg cs (i + 1)

theorem firstNeg_none : ∀ {cs : List Int} {i : Nat}, firstNeg cs i = none ↔ ∀ c ∈ cs, 0 ≤ c
  | [], _ => ⟨fun _ _ h => (nomatch h), fun _ => rfl⟩
  | c :: cs, i => by
    unfold firstNeg
    split
    · rename_i hc
      exact ⟨fun h => (nomatch h), fun h => absurd (h c (.head _)) (by omega)⟩
    · rename_i hc
      rw [firstNeg_none]
      exact ⟨fun h d hd => by cases hd with | head => omega | tail _ hd => exact h d hd, fun h d hd => h d (.tail _ hd)⟩

theorem firstNeg_mem : ∀ {cs : List Int} {i j : Nat} {c : Int}, firstNeg cs i = some (j, c) → c ∈ cs ∧ c < 0
  | [], _, _, _, h => nomatch h
  | d :: cs, i, j, c, h => by
    unfold firstNeg at h
    split at h
    · rename_i hc; cases h; exact ⟨.head _, hc⟩
    · exact ⟨.tail _ (firstNeg_mem h).1, (firstNeg_mem h).2⟩

/-- **Why a list of multipliers proves nothing about a request.** Rows and unknowns are counted from 0, the unknowns in the
order of `system`: the innermost first. -/
inductive Refusal where
  /-- The result isn't read as one private number and a constant, or the value isn't a number. -/
  | unread
  /-- One multiplier for each row is needed. -/
  | length (needed supplied : Nat)
  /-- Every row is an inequality, so none may be turned round. -/
  | negative (row : Nat) (multiplier : Int)
  /-- The sum has an unknown with a negative coefficient, which a large number satisfies. -/
  | leftover (unknown : Nat) (coefficient : Int)
  /-- The sum holds where every unknown is 0: it says `value ≤ 0`. -/
  | holds (value : Int)
  deriving DecidableEq, Repr

/-- **The check with its reason**: nothing where the certificate is accepted (`why?_none`). -/
def why? (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (ls : List Int) : Option Refusal :=
  let s := valueSystem ρ e v
  if (valueCons ρ e v).isEmpty then some .unread
  else if ls.length ≠ s.2.length then some (.length s.2.length ls.length)
  else match firstNeg ls 0 with
    | some (i, l) => some (.negative i l)
    | none =>
      -- the rows are over the unknowns (`valueSystem_length`), so there is a sum (`combine_some`)
      let (A, K) := (combine s.1 s.2 ls).getD ([], 0)
      match firstNeg A 0 with
      | some (i, c) => some (.leftover i c)
      | none => if 0 < K then none else some (.holds K)

/-- **The reason and the check agree.** -/
theorem why?_none : why? ρ e v ls = none ↔ valueSumOk ρ e v ls = true := by
  unfold why? valueSumOk
  cases hr : (valueCons ρ e v).isEmpty with
  | true => exact ⟨fun h => (nomatch h), fun h => nomatch h⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and]
    unfold sumOk
    rw [List.length_replicate]
    split
    · rename_i hl
      rw [combine_none_length hl]
      exact ⟨fun h => (nomatch h), fun h => nomatch h⟩
    · rename_i hl
      cases hneg : firstNeg ls 0 with
      | some p =>
        obtain ⟨h1, h2⟩ := firstNeg_mem hneg
        rw [combine_none_negative h1 h2]
        exact ⟨fun h => (nomatch h), fun h => nomatch h⟩
      | none =>
        have hs := combine_some valueSystem_length (Decidable.not_not.mp hl) (firstNeg_none.mp hneg)
        obtain ⟨⟨A, K⟩, hc⟩ := Option.isSome_iff_exists.mp hs
        simp only [hc, Option.getD_some]
        rw [dot_at_zeros, Int.zero_add, Bool.and_eq_true_iff, decide_eq_true_iff]
        have hA : nonneg A = true ↔ firstNeg A 0 = none := by
          rw [firstNeg_none]; unfold nonneg; rw [List.all_eq_true]
          exact ⟨fun h c hc => of_decide_eq_true (h c hc), fun h c hc => decide_eq_true (h c hc)⟩
        rw [hA]
        cases hf : firstNeg A 0 with
        | some p => exact ⟨fun h => (nomatch h), fun h => nomatch h.1⟩
        | none =>
          show (if 0 < K then none else some (Refusal.holds K)) = none ↔ _
          by_cases hK : 0 < K
          · rw [ite_eq_left hK]; exact ⟨fun _ => ⟨rfl, hK⟩, fun _ => rfl⟩
          · rw [ite_eq_right hK]; exact ⟨fun h => (nomatch h), fun h => absurd h.2 hK⟩

/-! ## Certificates of a request -/

/-- **A checked certificate about one request**: the environment, the term and the value are in its type. So it can't be stored
where only the guards are the key, and it is used for another request only by checking it again (`SumCert.retry`). -/
structure SumCert (ρ : Env Γ) (e : Tm Γ a) (v : Val a) where
  multipliers : List Int
  ok : valueSumOk ρ e v multipliers = true

/-- Multipliers from anywhere, checked against this request, or the reason of the refusal. -/
def SumCert.make (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (ls : List Int) : Except Refusal (SumCert ρ e v) :=
  match h : why? ρ e v ls with
  | none => .ok ⟨ls, why?_none.mp h⟩
  | some r => .error r

/-- The multipliers of a certificate at another request, of the same type or not. **Where they check there too, that is a proof like any
other**: nothing asks where they came from. -/
def SumCert.retry (c : SumCert ρ e v) {Δ : Ctx} {b : Ty} (ρ' : Env Δ) (e' : Tm Δ b) (v' : Val b) :
    Except Refusal (SumCert ρ' e' v') := SumCert.make ρ' e' v' c.multipliers

/-- **What a certificate establishes**, and all it does. -/
theorem SumCert.excl (c : SumCert ρ e v) (hv : Total v) : ¬ Derives ρ e v := valueSumOk_excl c.ok hv

/-! ## A finder, and the experiment beside a table -/

/-- The first proposal that the check accepts: the proposers in their order, **the next one asked only where all before it had
nothing accepted**. -/
def find? (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : List Proposer → Option (SumCert ρ e v)
  | [] => none
  | P :: Ps =>
    let s := valueSystem ρ e v
    match h : firstOk (valueSumOk ρ e v) (P s.1 (rowsAt s.2 (List.replicate s.1 0))) with
    | some ls => some ⟨ls, firstOk_spec h⟩
    | none => find? ρ e v Ps

/-- A reply that neither excludes the value nor gives a member. A table may be exact and still leave the value open: that says that no
certificate **of its own** checks. -/
def isOpen {C R : Type} : Status C R → Bool
  | .noRule | .noCertificate _ => true
  | _ => false

/-- What the experiment returns: the table's own reply, or a certificate of the request. -/
inductive After (ρ : Env Γ) (e : Tm Γ a) (v : Val a) where
  | kept (s : Status libXV.Cert libXV.Root)
  | excluded (c : SumCert ρ e v)

/-- The multipliers, where the experiment has a certificate. -/
def After.multipliers? : After ρ e v → Option (List Int)
  | .kept _ => none
  | .excluded c => some c.multipliers

/-- The rule that the experiment would belong to. -/
def root : libXV.Root := .inr .valueClash

/-- **The experiment after a table's reply `s`** (M15.2): only where that is open, and only with `valueClash` in the table. -/
def after (Ps : List Proposer) (tbl : Table libXV.Root) (ρ : Env Γ) (e : Tm Γ a) (v : Val a)
    (s : Status libXV.Cert libXV.Root) : After ρ e v :=
  if isOpen s && decide (root ∈ tbl.names) then
    match find? ρ e v Ps with
    | some c => .excluded c
    | none => .kept s
  else .kept s

/-- **An answer of the table stays as it was**, with its tree or its member. -/
theorem after_old {Ps : List Proposer} {tbl : Table libXV.Root} {s : Status libXV.Cert libXV.Root} (h : isOpen s = false) :
    after Ps tbl ρ e v s = .kept s := by
  unfold after; rw [h]; rfl

/-- **Without the rule in the table nothing changes.** -/
theorem after_off {Ps : List Proposer} {tbl : Table libXV.Root} {s : Status libXV.Cert libXV.Root} (h : root ∉ tbl.names) :
    after Ps tbl ρ e v s = .kept s := by
  unfold after; rw [decide_eq_false h, Bool.and_false]; rfl

/-- **What is kept is the table's own reply**, whichever it was. -/
theorem after_kept {Ps : List Proposer} {tbl : Table libXV.Root} {s t : Status libXV.Cert libXV.Root}
    (h : after Ps tbl ρ e v s = .kept t) : t = s := by
  unfold after at h
  split at h
  · split at h <;> cases h
    rfl
  · cases h; rfl

/-- **A value with a derivation is never excluded**, whatever the proposers and the table say. -/
theorem after_of_derives {Ps : List Proposer} {tbl : Table libXV.Root} {s : Status libXV.Cert libXV.Root} (hv : Total v)
    (hd : Derives ρ e v) : after Ps tbl ρ e v s = .kept s := by
  cases h : after Ps tbl ρ e v s with
  | kept t => rw [after_kept h]
  | excluded c => exact absurd hd (c.excl hv)

/-! ## Where no sum can exist -/

/-- The library's search has numbers that satisfy the guards and the equation. -/
def noSum (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Bool :=
  let s := valueSystem ρ e v
  match searchFrom s.1 s.2 with
  | .found x => x.length == s.1
  | _ => false

/-- **There no list of multipliers is accepted.** What makes `valueClash` exact today, `valueTreeSettled`, isn't enough for this: it
holds too where no guard can be shared out, and there a sum may exist (`M15Tests.chased_exact`). -/
theorem noSum_exact (h : noSum ρ e v = true) (ls : List Int) : valueSumOk ρ e v ls = false := by
  cases hs : valueSumOk ρ e v ls with
  | false => rfl
  | true =>
    exfalso
    unfold noSum at h
    dsimp only at h
    split at h
    · rename_i x hx
      have hl : x.length = (valueSystem ρ e v).1 := eq_of_beq h
      exact sumOk_sound (Bool.and_eq_true_iff.mp hs).2 (searchLast_found hx) (hl ▸ LE.zeros x)
    · cases h

end Cleap.Bridge.M15Sum
