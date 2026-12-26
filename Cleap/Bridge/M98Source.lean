import Cleap.Bridge.M19Cert
import Cleap.Bridge.M46Allow
import Cleap.Bridge.M88Plan

/-!
# Cleap.Bridge.M98Source: a contradiction found after eliminations, in the user's own terms (step M98, an experiment)

doc/TASK-LEAN-AFTER-867.md M98; doc/reports/REPORT-M98.md. Step M88 writes a derivation for the last rows of a chain as one for the original rows. Step M48 lets
`#logic_neg_confirm` take such a derivation. **Here the two are joined, and each row is traced to the part of the term that it comes from.** No rule, no table and no command
reads this module.

* `origins`, `rowFrom`: for each row of a request, the guard or the side of the value's equation behind it, and how the row is made from it. `origin_row`: they are right.
* `account`: the origins of the rows that a derivation names, each once. **`value_met`, `guards_met`: whatever the private unknowns are, these parts of the term don't all hold.** The
  other guards play no part.
* `check_same`: a derivation says the same of any two systems that agree in the rows it names.
* `carryGuards`, `carryValue`: the evidence for the command, from a derivation about the last rows of a chain. `carryGuards_confirmed`, `carryValue_confirmed`: the command's
  check accepts it wherever the table has the entry.
* `afterAny?`, `afterValue?`: a private search: the chain, then step M46's finder on its last rows, then the translation.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M98Source

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx ixs sumIx sumIx_ixs sumView? sumView?_sound afterLead afterLead_derives)
open Cleap.Bridge.AbsRules (Atom leadAtoms leadAtoms_holds Excl)
open Cleap.Bridge.NegTable
open Cleap.Bridge.ValRule (libXV)
open Cleap.Bridge.M19Cert
open Cleap.Bridge.M23Round
open Cleap.Bridge.M53Mixed (Chain Outcome run)
open Cleap.Bridge.M70Before (pairs)
open Cleap.Bridge.M88Plan

/-! ## Where a row comes from -/

/-- An equation has two rows, `t ≤ 0` and then `0 ≤ t`. An inequality has the first only. -/
inductive Side where
  | atMost
  | atLeast
  deriving DecidableEq, Repr

/-- **The part of the term behind a row.** Guards are counted from 0. -/
inductive Origin where
  | guard (i : Nat) (side : Side)
  /-- The equation of the requested value with the result. -/
  | result (side : Side)
  deriving DecidableEq, Repr

def Side.row (g : Nat) (cs : List Int) (k : Int) : Side → Con
  | .atMost => ⟨g, cs, k⟩
  | .atLeast => ⟨g, cs.map (-·), -k⟩

/-- The rows of a guard: `atomCons` has one for an inequality and two for an equation. -/
def sides : Cleap.Source.Rel → List Side
  | .le => [.atMost]
  | .eq => [.atMost, .atLeast]

def atomOrigins {Δ : Ctx} : Nat → List (Atom Δ) → List Origin
  | _, [] => []
  | g, a :: as => (sides a.rel).map (.guard g) ++ atomOrigins (g + 1) as

/-- The guards' rows, in the order of `system`. -/
def guardOrigins : {Δ : Ctx} → {c : Ty} → Tm Δ c → List Origin
  | _, _, .let_ (a := .nat) .free body => guardOrigins body
  | _, _, e => atomOrigins 0 (leadAtoms e)

/-- The rows of the value's equation, from the equation: what `valueCons` does. -/
def equationRows {c : Ty} (v : Val c) : Option (List Int × Int) → List Con
  | some (cs, k) => match v.num? with
    | some m => if (Diff.edge? ⟨0, cs, k - m⟩).isSome then [⟨0, cs, k - m⟩, ⟨0, cs.map (-·), m - k⟩] else []
    | none => []
  | none => []

theorem valueCons_eq {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) (v : Val c) : valueCons ρ e v = equationRows v (equation (numIx ρ) 0 e) := by
  unfold valueCons equationRows
  generalize equation (numIx ρ) 0 e = q
  generalize v.num? = m
  cases q <;> cases m <;> rfl

/-- **The origins of all rows of a request for one value.** Where the equation isn't read it has no row. -/
def origins {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) (v : Val c) : List Origin :=
  guardOrigins e ++ ([Origin.result .atMost, .result .atLeast].take (valueCons ρ e v).length)

/-- **How a guard's row is made**: from the coefficients of the private unknowns in the guard, and its constant with the public numbers put in. -/
def rowFrom (pub : Nat → Int) (g : Nat) (s : Side) : Nat → {Δ : Ctx} → {c : Ty} → Tm Δ c → Option Con
  | n, _, _, .let_ (a := .nat) .free body => rowFrom pub g s (n + 1) body
  | n, _, _, e => (leadAtoms e)[g]?.map fun a => s.row (g + 1) (coefs n (ixs a.ts)) (pubSum n pub (ixs a.ts) + a.k)

theorem atomCons_sides {Δ : Ctx} (n : Nat) (pub : Nat → Int) (g : Nat) (a : Atom Δ) :
    atomCons n pub g a = (sides a.rel).map (Side.row g (coefs n (ixs a.ts)) (pubSum n pub (ixs a.ts) + a.k)) := by
  unfold atomCons sides
  cases a.rel <;> rfl

theorem atoms_at {Δ : Ctx} {n : Nat} {pub : Nat → Int} : ∀ {as : List (Atom Δ)} {g i : Nat} {c : Con}, (atomsCons n pub (g + 1) as)[i]? = some c →
    ∃ j s a, (atomOrigins g as)[i]? = some (.guard (g + j) s) ∧ as[j]? = some a ∧ c = s.row (g + j + 1) (coefs n (ixs a.ts)) (pubSum n pub (ixs a.ts) + a.k) ∧
      c ∈ atomCons n pub (g + j + 1) a
  | [], _, _, _, h => nomatch h
  | a :: as, g, i, c, h => by
    unfold atomsCons at h
    unfold atomOrigins
    rw [atomCons_sides, List.getElem?_append, List.length_map, ← atomCons_sides] at h
    rw [List.getElem?_append, List.length_map]
    split at h
    · rename_i hi
      rw [ite_eq_left hi]
      have hm := List.mem_of_getElem? h
      rw [atomCons_sides, List.getElem?_map] at h
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨0, s, a, by rw [List.getElem?_map, hs]; rfl, rfl, rfl, hm⟩
    · rename_i hi
      rw [ite_eq_right hi]
      obtain ⟨j, s, b, h1, h2, h3, h4⟩ := atoms_at h
      have e : g + 1 + j = g + (j + 1) := by omega
      rw [e] at h1 h3 h4
      exact ⟨j + 1, s, b, h1, h2, h3, h4⟩

theorem atoms_length {Δ : Ctx} {n : Nat} {pub : Nat → Int} : ∀ {as : List (Atom Δ)} {g : Nat}, (atomOrigins g as).length = (atomsCons n pub (g + 1) as).length
  | [], _ => rfl
  | a :: as, g => by
    unfold atomsCons atomOrigins
    rw [atomCons_sides, List.length_append, List.length_append, List.length_map, List.length_map, atoms_length]

/-- One origin for each row of a guard. -/
theorem guardOrigins_length {pub : Nat → Int} {n : Nat} {Δ : Ctx} {c : Ty} {e : Tm Δ c} : (guardOrigins e).length = (system pub n e).2.length := by
  fun_induction system pub n e with
  | case1 _ _ _ _ ih => exact ih
  | case2 n _ _ e hne =>
    unfold guardOrigins
    split
    · exact (hne _ rfl).elim
    · exact atoms_length

/-- **Each row of the guards is made from the guard that its origin names**, with the public numbers of this request. -/
theorem guard_row {pub : Nat → Int} {n : Nat} {Δ : Ctx} {c : Ty} {e : Tm Δ c} {i : Nat} {r : Con} : (system pub n e).2[i]? = some r →
    ∃ g s, (guardOrigins e)[i]? = some (.guard g s) ∧ rowFrom pub g s n e = some r := by
  fun_induction system pub n e with
  | case1 _ _ _ _ ih => exact ih
  | case2 n _ _ e hne =>
    intro h
    obtain ⟨j, s, a, h1, h2, h3, -⟩ := atoms_at h
    rw [Nat.zero_add] at h1 h3
    refine ⟨j, s, ?_, ?_⟩
    · unfold guardOrigins
      split
      · exact (hne _ rfl).elim
      · exact h1
    · unfold rowFrom
      split
      · exact (hne _ rfl).elim
      · rw [h2, h3]; rfl

/-! ## The rows that a derivation names -/

section Named

variable {n : Nat} {gs gs' : List Con} {D : Derivation}

theorem find_same {ls : List Line} {b : Nat} {s : Src} (h : ∀ i ∈ rowOf s, gs[i]? = gs'[i]?) : find n gs ls b s = find n gs' ls b s := by
  cases s with
  | row i => dsimp only [find]; rw [h i (.head _)]
  | line _ => rfl
  | unknown _ => rfl

theorem total_same {f g : Src → Except Why Row} : ∀ {ps : List (Int × Src)}, (∀ p ∈ ps, f p.2 = g p.2) → total n f ps = total n g ps
  | [], _ => rfl
  | (_, s) :: ps, h => by unfold total; rw [h _ (.head _), total_same (ps := ps) fun p hp => h p (.tail _ hp)]

theorem derive_same {ls : List Line} {b : Nat} : ∀ {R : Rule}, (∀ i ∈ ruleRows R, gs[i]? = gs'[i]?) → derive n (find n gs ls b) R = derive n (find n gs' ls b) R
  | .sum _, h => total_same fun p hp => find_same fun i hi => h i (List.mem_flatMap.mpr ⟨p, hp, hi⟩)
  | .div _ _, h => by dsimp only [derive]; rw [find_same h]

theorem firstWrong_same {all : List Line} : ∀ {ls : List Line} {i : Nat}, (∀ l ∈ ls, ∀ k ∈ ruleRows l.how, gs[k]? = gs'[k]?) →
    firstWrong n gs all i ls = firstWrong n gs' all i ls
  | [], _, _ => rfl
  | l :: ls, i, h => by
    unfold firstWrong wrong
    rw [derive_same (h l (.head _)), firstWrong_same fun k hk => h k (.tail _ hk)]

/-- **A derivation says the same of two systems that agree in the rows it names.** -/
theorem check_same (h : ∀ i ∈ named D, gs[i]? = gs'[i]?) : check n gs D = check n gs' D := by
  unfold check
  rw [firstWrong_same fun l hl k hk => h k (List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, hl, hk⟩)), find_same fun i hi => h i (List.mem_append_right _ hi)]

/-- **The named rows alone have no solution.** -/
theorem named_sound (h : check n gs D = none) {y : List Nat} (hy : ∀ i ∈ named D, ∀ c, gs[i]? = some c → c.holds y = true) : False := by
  -- every other row becomes `0 ≤ 0`
  let hs := gs.zipIdx.map fun (c, i) => if i ∈ named D then c else ⟨0, [], 0⟩
  have at_ : ∀ i, hs[i]? = gs[i]?.map fun c => if i ∈ named D then c else ⟨0, [], 0⟩ := fun i => by
    show (gs.zipIdx.map _)[i]? = _
    rw [List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Nat.zero_add]; rfl
  have same : check n gs D = check n hs D := check_same fun i hi => by
    rw [at_]
    cases gs[i]? with
    | none => rfl
    | some c => exact congrArg some (ite_eq_left hi).symm
  refine check_sound (y := y) (same ▸ h) fun c hc => ?_
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
  rw [at_] at hi
  obtain ⟨c', h1, rfl⟩ := Option.map_eq_some_iff.mp hi
  by_cases hm : i ∈ named D
  · rw [ite_eq_left hm]; exact hy i hm c' h1
  · rw [ite_eq_right hm]; exact decide_eq_true (by cases y <;> exact Int.le_refl 0)

end Named

/-! ## What a derivation says about the term -/

/-- The origins of the named rows, each once. A row that isn't there has none. -/
def account (os : List Origin) (D : Derivation) : List Origin := (distinct (named D)).filterMap fun i => os[i]?

/-- The part of the term behind an origin holds, at numbers for all unknowns. For the result: what stands after the guards gives the value. -/
def Met {Δ : Ctx} {c : Ty} (σ : Env Δ) (e : Tm Δ c) (v : Val c) : Origin → Prop
  | .guard g _ => ∀ a, (leadAtoms e)[g]? = some a → a.Holds σ
  | .result _ => Derives σ (afterLead e) v

/-- **Whatever the private unknowns are, not all of these parts hold.** -/
def NeverAll (os : List Origin) : {Δ : Ctx} → {c : Ty} → Env Δ → Tm Δ c → Val c → Prop
  | _, _, σ, .let_ (a := .nat) .free body, v => ∀ u : Val .nat, NeverAll os (.cons u σ) body v
  | _, _, σ, e, v => ¬ ∀ o ∈ os, Met σ e v o

/-- The rows of an equation that holds. -/
theorem equation_holds {c : Ty} {v : Val c} {cs : List Int} {k : Int} {m : Nat} {y : List Nat} (hm : v.num? = some m) (h : dot cs y + k = m) :
    Sol (equationRows v (some (cs, k))) y := by
  unfold equationRows
  rw [hm]
  dsimp only
  split
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact decide_eq_true (by show dot cs y + (k - m) ≤ 0; omega)
    · exact decide_eq_true (by show dot (cs.map (-·)) y + (m - k) ≤ 0; rw [dot_neg]; omega)
  · exact nofun

/-- The induction behind `value_met`: `os` has the origins of all rows in `ks`, and no numbers satisfy these rows. -/
theorem never_all {Γ : Ctx} {ρ : Env Γ} {os : List Origin} {ks : List Nat} {n : Nat} {Δ : Ctx} {c : Ty} {e : Tm Δ c} {ex : List Con} : ∀ {σ : Env Δ} {v : Val c}, Under n σ ρ → Total v → (ex = [] ∨ ex = equationRows v (equation (numIx ρ) n e)) →
    (∀ i ∈ ks, ∀ o, (guardOrigins e)[i]? = some o → o ∈ os) →
    ((∃ i ∈ ks, i < (system (numIx ρ) n e).2.length + ex.length ∧ (system (numIx ρ) n e).2.length ≤ i) → ∃ s, .result s ∈ os) →
    (∀ y, (∀ i ∈ ks, ∀ r, ((system (numIx ρ) n e).2 ++ ex)[i]? = some r → r.holds y = true) → False) →
    NeverAll os σ e v := by
  fun_induction system (numIx ρ) n e with
  | case1 n Δ c body ih => exact fun h hv hx h1 h2 h3 u => ih (h.cons u) hv hx h1 h2 h3
  | case2 n Δ c e hne =>
    intro σ v h hv hx h1 h2 h3
    have hg : guardOrigins e = atomOrigins 0 (leadAtoms e) := by
      unfold guardOrigins
      split
      · exact (hne _ rfl).elim
      · rfl
    have hq : equation (numIx ρ) n e = (sumView? (afterLead e)).map fun d => (coefs n (ixs d.ts), pubSum n (numIx ρ) (ixs d.ts) + d.k) := by
      unfold equation
      split
      · exact (hne _ rfl).elim
      · rfl
    rw [hg] at h1
    have goal : ¬ ∀ o ∈ os, Met σ e v o := fun hall => h3 (nums n σ) fun i hi r hr => by
      rw [List.getElem?_append] at hr
      split at hr
      · obtain ⟨j, s, a, a1, a2, -, a4⟩ := atoms_at hr
        exact atomCons_holds h (hall _ (h1 i hi _ a1) a (by rw [Nat.zero_add]; exact a2)) r a4
      · rename_i hlt
        obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.mp hr
        obtain ⟨s, hs⟩ := h2 ⟨i, hi, by omega, by omega⟩
        have hd : Derives σ (afterLead e) v := hall _ hs
        have hr := List.mem_of_getElem? hr
        rcases hx with rfl | rfl
        · cases hr
        rw [hq] at hr
        cases hw : sumView? (afterLead e) with
        | none => rw [hw] at hr; cases hr
        | some d =>
          rw [hw] at hr
          obtain ⟨t, m, b1, b2, b3⟩ := sumView?_sound _ v d hw hv hd
          have ht := sumIx_split h (ixs d.ts)
          rw [sumIx_ixs b1] at ht
          exact equation_holds b2 (by omega) r hr
    unfold NeverAll
    split
    · exact (hne _ rfl).elim
    · exact goal

section Request

variable {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c} {D : Derivation}

theorem mem_account {os : List Origin} {i : Nat} {o : Origin} (hi : i ∈ named D) (ho : os[i]? = some o) : o ∈ account os D :=
  List.mem_filterMap.mpr ⟨i, mem_distinct.mpr hi, ho⟩

/-- **What an accepted derivation about one value says of the term**: whatever numbers the private unknowns are, the guards it names don't all hold, or, where it names the equation,
what stands after the guards doesn't give the value. -/
theorem value_met (h : checkValue ρ e v D = none) (hv : Total v) : NeverAll (account (origins ρ e v) D) ρ e v := by
  have hl : (guardOrigins e).length = (system (numIx ρ) 0 e).2.length := guardOrigins_length
  refine never_all (ks := named D) (Under.zero ρ) hv (.inr (valueCons_eq ρ e v)) ?_ ?_ ?_
  · intro i hi o ho
    refine mem_account hi ?_
    unfold origins
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp ho).1, ho]
  · intro ⟨i, hi, h1, h2⟩
    have h3 : i - (guardOrigins e).length < ([Origin.result .atMost, .result .atLeast].take (valueCons ρ e v).length).length := by
      have : (valueCons ρ e v).length ≤ 2 := by
        unfold valueCons
        split
        · split
          · exact Nat.le_refl 2
          · exact Nat.zero_le 2
        · exact Nat.zero_le 2
      rw [List.length_take]; show _ < min _ 2; omega
    have ho : (origins ρ e v)[i]? = some ([Origin.result .atMost, .result .atLeast].take (valueCons ρ e v).length)[i - (guardOrigins e).length] := by
      unfold origins
      rw [List.getElem?_append_right (by omega), List.getElem?_eq_getElem h3]
    have hm := mem_account hi ho
    have hr := List.mem_of_mem_take (List.getElem_mem h3)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hr | hr <;> rw [hr] at hm <;> exact ⟨_, hm⟩
  · exact fun y hy => named_sound h (y := y) fun i hi r hr => hy i hi r hr

/-- **About every value**: the guards that the derivation names don't all hold, whatever the private unknowns are. The value plays no part. -/
theorem guards_met (h : checkGuards ρ e D = none) (hv : Total v) : NeverAll (account (guardOrigins e) D) ρ e v := by
  refine never_all (ks := named D) (ex := []) (Under.zero ρ) hv (.inl rfl) (fun i hi o ho => mem_account hi ho) (fun ⟨i, _, h1, h2⟩ => ?_)
    fun y hy => named_sound h (y := y) fun i hi r hr => hy i hi r (by rw [List.append_nil]; exact hr)
  exact absurd h2 (Nat.not_le.mpr h1)

/-- **What stands in an account excludes the value by itself**: a result satisfies every part of the term. So an account isn't only a list of names. -/
theorem never_excludes {os : List Origin} {Δ : Ctx} {c : Ty} {σ : Env Δ} {e : Tm Δ c} {v : Val c} (h : NeverAll os σ e v) (hv : Total v) : ¬ Derives σ e v := by
  fun_induction NeverAll os σ e v with
  | case1 _ _ σ body v ih =>
    intro hd
    obtain ⟨u, -, hd⟩ := Derives.let_iff.mp hd
    exact ih u (h u) hv hd
  | case2 _ _ σ e v _ =>
    intro hd
    refine h fun o _ => ?_
    cases o with
    | guard g s => exact fun a ha => leadAtoms_holds hv hd a (List.mem_of_getElem? ha)
    | result s => exact afterLead_derives hv hd

/-! ## Evidence for the command -/

variable {tbl : Table libXV.Root} {m : Nat} {out : List Row}

/-- **From a derivation about the last rows of a chain to evidence about every value.** -/
def carryGuards (share : Bool) (ρ : Env Γ) (e : Tm Γ c) (ch : Chain (system (numIx ρ) 0 e).1 (pairs (system (numIx ρ) 0 e).2) m out) (D : Derivation) : Evidence :=
  .guards (translate share ch D)

/-- The same about one value, whose equation is among the rows of the chain. -/
def carryValue (share : Bool) (ρ : Env Γ) (e : Tm Γ c) (v : Val c) (ch : Chain (valueSystem ρ e v).1 (pairs (valueSystem ρ e v).2) m out) (D : Derivation) : Evidence :=
  .value (translate share ch D)

/-- **The command's check accepts it**, where the table has the entry for this claim. -/
theorem carryGuards_confirmed {share : Bool} {ch : Chain (system (numIx ρ) 0 e).1 (pairs (system (numIx ρ) 0 e).2) m out} (hr : .inr .guardsClash ∈ tbl.names)
    (h : check m (M29Range.consOf out) D = none) : confirmAny tbl ρ e (carryGuards share ρ e ch D) = true :=
  Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr ⟨decide_eq_true hr, Option.isNone_iff_eq_none.mpr (translate_check system_length ch share h)⟩⟩

theorem carryValue_confirmed {share : Bool} {ch : Chain (valueSystem ρ e v).1 (pairs (valueSystem ρ e v).2) m out} (hr : .inr .valueClash ∈ tbl.names)
    (h : check m (M29Range.consOf out) D = none) : confirm tbl ρ e v (carryValue share ρ e v ch D) = true :=
  Bool.and_eq_true_iff.mpr ⟨decide_eq_true hr, Option.isNone_iff_eq_none.mpr (translate_check valueSystem_length ch share h)⟩

/-- **Evidence with the equation is never evidence about every value**, whatever it says and whatever the table has. -/
theorem value_never_any : confirmAny tbl ρ e (.value D) = false := rfl

/-- **But where it names no row of the equation, the same derivation is evidence about the guards.** The rows of the guards come first, so their numbers stay. -/
theorem value_to_any (hr : .inr .guardsClash ∈ tbl.names) (hb : D.below (system (numIx ρ) 0 e).2.length = true) (h : checkValue ρ e v D = none) :
    confirmAny tbl ρ e (.guards D) = true :=
  Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr ⟨decide_eq_true hr, Option.isNone_iff_eq_none.mpr ((check_append hb).symm.trans h)⟩⟩

/-- **Another public input, the same evidence**, if the rows that it names are the same there. -/
theorem same_rows {ρ' : Env Γ} (h : checkGuards ρ e D = none) (hn : (system (numIx ρ') 0 e).1 = (system (numIx ρ) 0 e).1)
    (hs : ∀ i ∈ named D, (system (numIx ρ') 0 e).2[i]? = (system (numIx ρ) 0 e).2[i]?) : checkGuards ρ' e D = none := by
  unfold checkGuards at h ⊢
  rw [hn, check_same hs]; exact h

/-! ## A private search -/

/-- The chain with at most `limit` rows, step M46's finder on its last rows, and the translation with shared rows. -/
def afterAny? (limit : Nat) (order : List Nat) (lim : M46Allow.Limits) (ρ : Env Γ) (e : Tm Γ c) : Option Evidence :=
  let o := run limit (system (numIx ρ) 0 e).1 order (pairs (system (numIx ρ) 0 e).2)
  match (M46Allow.find lim o.m (M29Range.consOf o.out)).1 with
  | .replied (.excluded D _) => some (carryGuards true ρ e o.chain D)
  | _ => none

/-- With the equation of the value. -/
def afterValue? (limit : Nat) (order : List Nat) (lim : M46Allow.Limits) (ρ : Env Γ) (e : Tm Γ c) (v : Val c) : Option Evidence :=
  let o := run limit (valueSystem ρ e v).1 order (pairs (valueSystem ρ e v).2)
  match (M46Allow.find lim o.m (M29Range.consOf o.out)).1 with
  | .replied (.excluded D _) => some (carryValue true ρ e v o.chain D)
  | _ => none

/-- **All that the search returns passes the command's check.** -/
theorem afterAny_confirmed {limit : Nat} {order : List Nat} {lim : M46Allow.Limits} {w : Evidence} (h : afterAny? limit order lim ρ e = some w)
    (hr : .inr .guardsClash ∈ tbl.names) : confirmAny tbl ρ e w = true := by
  unfold afterAny? at h
  dsimp only at h
  split at h
  · rename_i D ok _
    cases h; exact carryGuards_confirmed hr ok
  · cases h

theorem afterValue_confirmed {limit : Nat} {order : List Nat} {lim : M46Allow.Limits} {w : Evidence} (h : afterValue? limit order lim ρ e v = some w)
    (hr : .inr .valueClash ∈ tbl.names) : confirm tbl ρ e v w = true := by
  unfold afterValue? at h
  dsimp only at h
  split at h
  · rename_i D ok _
    cases h; exact carryValue_confirmed hr ok
  · cases h

end Request

end Cleap.Bridge.M98Source
