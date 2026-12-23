import Cleap.Bridge.AbsCheck

/-!
# Cleap.Bridge.AbsPropose: proposers and the search

A part of the library of absence rules; `Cleap.Bridge.AbsCases` describes the whole and imports every
part (split in step I14.2, with names and statements unchanged).

Untrusted proposers of refutations and the search that returns only what `checkX` accepts (K6, K7);
the same proposals on one summary of the leading atoms for each call (A5.5).
-/

open KicsLean (Valuation)
open KicsLean.NegProjection (Interface Public)
open KicsLean.Complement
open Cleap.Source (Ctx Ty Tm Env Val Derives Total linVal Var Rel)
open Cleap.Bridge.Graph (iface mem_iface_prog numGraph)
open Cleap.Bridge.PVal (gval)
open Cleap.Bridge.NEG4Absence (AbsRule AbsName AbsRuleN fstVal le_fstVal atomFalse atomFalse_spec
  atomFalse_of envAt srcSpec)
open Cleap.Bridge.NEG3Complement (Lin)
open Cleap.Bridge.NEG4Atom (Refusal)
open Cleap.Bridge.AbsRules (Excl Atom leadAtoms leadAtoms_holds Cert Root AbsRuleA AdmA split
  split_none split_some boundRelS boundRelS_holds srcLin srcLin_truth fail_excl choice_excl
  guardBody_excl letFree_excl caseZero_excl caseSucc_excl pairFst_excl pairSnd_excl guardHead?
  jointEmpty bounds)

namespace Cleap.Bridge.AbsCases

/-! ## Proposers and the search (K6, K7) -/

/-- What a proposer of multipliers sees of a leading atom at `ρ`: its coefficients on the unknowns
(by depth), its constant (the rest plus `k`, if the outer operands decode) and its relation. -/
structure Row where
  coeffs : List Int
  const : Option Int
  rel : Rel
  deriving Repr

/-- The rows of the leading atoms under `n` unknowns. -/
def rowsOf {Γ : Ctx} (n : Nat) (ρ : Env Γ) (cs : List (Atom (natCtx n Γ))) : List Row :=
  cs.map fun c => ⟨(List.range n).map (splitN n ρ c.ts).row, (splitN n ρ c.ts).rest.map (· + c.k), c.rel⟩

/-- **A proposer** (K7): from the number of unknowns and the rows, candidate multiplier lists, one
entry per atom. Untrusted: whatever it proposes is checked by `refutesN`. -/
abbrev Proposer : Type := Nat → List Row → List (List Int)

/-- `l` at `i`, `0` elsewhere, in a list of length `m`. -/
def unit : Nat → Nat → Int → List Int
  | 0, _, _ => []
  | m + 1, 0, l => l :: List.replicate m 0
  | m + 1, i + 1, l => 0 :: unit m i l

/-- The vector with `v` at `i`, `v'` at `j`, `0` elsewhere. -/
def vecAt (n i j : Nat) (v v' : Int) : List Int :=
  (List.range n).map fun k => if k = i then v else if k = j then v' else 0

/-- **The proposer of single atoms and pairs** (A2's candidates, over any number of unknowns): each
atom alone with either sign; each pair of atoms with multipliers that cancel one unknown (the
absolute values of the other atom's coefficients, or `1`), with every sign. A small fixed family,
not a solver. -/
def pairProposer : Proposer := fun _ rows =>
  let m := rows.length
  let idx := List.range m
  let singles := idx.flatMap fun i => [unit m i 1, unit m i (-1)]
  let pairs := idx.flatMap fun i => idx.flatMap fun j =>
    if i < j then
      let ri := rows.getD i ⟨[], none, .le⟩
      let rj := rows.getD j ⟨[], none, .le⟩
      let ai : List Int := 1 :: rj.coeffs.map fun c => (c.natAbs : Int)
      let aj : List Int := 1 :: ri.coeffs.map fun c => (c.natAbs : Int)
      ai.flatMap fun x => aj.flatMap fun y =>
        [vecAt m i j x y, vecAt m i j x (-y), vecAt m i j (-x) y, vecAt m i j (-x) (-y)]
    else []
  singles ++ pairs

/-- A row of Fourier–Motzkin elimination: `co · y + k ≤ 0`, obtained from the atoms with the
multipliers `mult`. -/
structure FMRow where
  co : List Int
  k : Int
  mult : List Int

/-- `a · x + b · y`, entrywise. -/
def lin2 (a : Int) (xs : List Int) (b : Int) (ys : List Int) : List Int :=
  List.zipWith (fun x y => a * x + b * y) xs ys

/-- One elimination step on the unknown at depth `j`: rows with a zero coefficient stay; each pair
of a positive and a negative coefficient is combined to cancel it. -/
def fmStep (j : Nat) (rows : List FMRow) : List FMRow :=
  let zero := rows.filter fun r => r.co.getD j 0 = 0
  let pos := rows.filter fun r => 0 < r.co.getD j 0
  let neg := rows.filter fun r => r.co.getD j 0 < 0
  zero ++ pos.flatMap fun p => neg.map fun q =>
    let a := p.co.getD j 0
    let b := (q.co.getD j 0).natAbs
    ⟨lin2 b p.co a q.co, b * p.k + a * q.k, lin2 b p.mult a q.mult⟩

/-- **Fourier–Motzkin elimination as a proposer** (K7). Each leading atom whose constant decodes is a
row (an equality two rows, of both signs); each unknown `y_j ≥ 0` a row with no multipliers. After
eliminating every unknown, a row `k ≤ 0` with `k > 0` proposes its multipliers. Untrusted; complete
in principle for the rational relaxation, which `refutesN`'s form decides, but not proved here. -/
def fmProposer : Proposer := fun n rows =>
  let m := rows.length
  let atomRows := (List.range m).flatMap fun i =>
    match rows.getD i ⟨[], none, .le⟩ with
    | ⟨co, some k, .le⟩ => [⟨co, k, unit m i 1⟩]
    | ⟨co, some k, .eq⟩ => [⟨co, k, unit m i 1⟩, ⟨co.map (- ·), -k, unit m i (-1)⟩]
    | _ => []
  let nonneg : List FMRow := (List.range n).map fun j => ⟨unit n j (-1), 0, List.replicate m 0⟩
  let final := (List.range n).foldl (fun rs j => fmStep j rs) (atomRows ++ nonneg)
  (final.filter fun r => 0 < r.k).map (·.mult)

/-- A supplied certificate as a proposer: one multiplier list. -/
def supplied (ls : List Int) : Proposer := fun _ _ => [ls]

/-- The proposers one after the other. -/
def Proposer.orElse (p q : Proposer) : Proposer := fun n rows => p n rows ++ q n rows

/-- A list's first element the check passes. -/
def firstOk (p : List Int → Bool) : List (List Int) → Option (List Int)
  | [] => none
  | l :: ls => if p l then some l else firstOk p ls

theorem firstOk_spec {p : List Int → Bool} :
    ∀ {ls : List (List Int)} {l : List Int}, firstOk p ls = some l → p l = true
  | [], _, h => by cases h
  | l' :: ls, l, h => by
    unfold firstOk at h
    cases hp : p l' with
    | true => rw [ite_eq_left hp] at h; cases h; exact hp
    | false => rw [ite_eq_right (by rw [hp]; exact Bool.false_ne_true)] at h; exact firstOk_spec h

theorem firstOk_isSome {p : List Int → Bool} :
    ∀ {ls : List (List Int)} {l : List Int}, l ∈ ls → p l = true → (firstOk p ls).isSome
  | [], _, hm, _ => nomatch hm
  | l' :: ls, l, hm, hp => by
    unfold firstOk
    cases hp' : p l' with
    | true => rfl
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      cases hm with
      | head => rw [hp'] at hp; cases hp
      | tail _ hm => exact firstOk_isSome hm hp

/-- The search for a refutation of `n` unknowns among a proposer's candidates. -/
def findRefutN {Γ : Ctx} (P : Proposer) (n : Nat) (ρ : Env Γ) (cs : List (Atom (natCtx n Γ))) :
    Option (List Int) :=
  firstOk (refutesN n ρ cs) (P n (rowsOf n ρ cs))

theorem findRefutN_spec {Γ : Ctx} {P : Proposer} {n : Nat} {ρ : Env Γ}
    {cs : List (Atom (natCtx n Γ))} {ls : List Int} (h : findRefutN P n ρ cs = some ls) :
    refutesN n ρ cs ls = true :=
  firstOk_spec h

/-- The divisor a leading equality proposes: the greatest common divisor of its coefficients on the
unknowns. -/
def gcdOf (cs : List Int) : Int := (cs.foldl (fun g c => Nat.gcd g c.natAbs) 0 : Nat)

/-- The search for a divisibility certificate: the first leading equality whose coefficients' common
divisor doesn't divide its constant. -/
def findParity {Γ : Ctx} (n : Nat) (ρ : Env Γ) (cs : List (Atom (natCtx n Γ))) :
    Option (Nat × Int) :=
  ((List.range cs.length).map fun i =>
      (i, gcdOf ((rowsOf n ρ cs).getD i ⟨[], none, .le⟩).coeffs)).find? fun (i, d) =>
    parityOk n ρ cs i d

/-- A certificate at every environment: failure and the structural rules (a proposer). -/
def indepP {Γ : Ctx} {a : Ty} : Tm Γ a → Option CertX
  | .failed => some .fail
  | .choice e₁ e₂ => match indepP e₁, indepP e₂ with
    | some c₁, some c₂ => some (.choice c₁ c₂)
    | _, _ => none
  | .guard _ e => (indepP e).map .guardBody
  | .pair e₁ e₂ => match indepP e₁ with
    | some c => some (.pairFst c)
    | none => (indepP e₂).map .pairSnd
  | _ => none

/-- A certificate at every value of the innermost binding (a proposer), over any context, with the
joint test `jt`. -/
def uniG {Δ : Ctx} {a : Ty} (jt : (b : Ty) → Tm Δ b → Bool) : Tm Δ a → Option CertX
  | .failed => some .fail
  | .choice e₁ e₂ => match uniG jt e₁, uniG jt e₂ with
    | some c₁, some c₂ => some (.choice c₁ c₂)
    | _, _ => none
  | .guard g e => if jt _ (.guard g e) then some .guardJoint else (uniG jt e).map .guardBody
  | .pair e₁ e₂ => match uniG jt e₁ with
    | some c => some (.pairFst c)
    | none => (uniG jt e₂).map .pairSnd
  | _ => none

/-- A certificate at every value of the innermost binding (a proposer). -/
def uniP {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm (.nat :: Γ) a) : Option CertX :=
  uniG (fun _ e => jointEmptyB ρ e) e

/-- The successor side of a case split (a proposer), over any context: a choice and a guard are
followed, anything else goes to `leaf`. -/
def succG {Δ : Ctx} {a : Ty} (leaf : (b : Ty) → Tm Δ b → Option CertX) : Tm Δ a → Option CertX
  | .choice e₁ e₂ => match succG leaf e₁, succG leaf e₂ with
    | some c₁, some c₂ => some (.choice c₁ c₂)
    | _, _ => none
  | .guard g e => match leaf _ (.guard g e) with
    | some c => some c
    | none => (succG leaf e).map .guardBody
  | e => leaf _ e

/-- A leaf of the successor side: a match on `y` selects its successor branch, which must then hold
at every environment; anything else needs a certificate for every value. -/
def succLeafP {Γ : Ctx} {a : Ty} (ρ : Env Γ) : Tm (.nat :: Γ) a → Option CertX
  | .caseNat (.var .here) _ f => (indepP f).map .caseSucc
  | e => uniP ρ e

/-- The successor side of A2.1 (a proposer). -/
def succP {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm (.nat :: Γ) a) : Option CertX :=
  succG (fun _ e => succLeafP ρ e) e

/-- The head rules on a guard's condition (a proposer): NEG4's two, then a chain of projections. -/
def headP {Γ : Ctx} {a : Ty} (ρ : Env Γ) (g : Tm Γ a) : Option CertX :=
  if atomHead ρ g then some .guardAtom
  else if projAtomHead ρ g then some .guardProjAtom
  else if projFalse ρ g then some .guardProj
  else none

/-- A refutation of the leading chain of private number bindings, when there are at least two:
linear (with the proposer), then divisibility. -/
def chainP {Γ : Ctx} {a : Ty} (P : Proposer) (ρ : Env Γ) (e : Tm Γ a) : Option CertX :=
  let n := chainLen e
  if n < 2 then none else
  match peel n e with
  | some body => match findRefutN P n ρ (leadAtoms body) with
    | some ls => some (.freeN n ls)
    | none => (findParity n ρ (leadAtoms body)).map fun (i, d) => .parity n i d
  | none => none

/-- **The proposal of a certificate** (untrusted): by the term's head, in A2's order. A private number
binding is tried, in order, by A1's bounds procedure, as a chain of unknowns (`freeN`, `parity`),
uniformly, and by cases. -/
def propose {Γ : Ctx} {a : Ty} (P : Proposer) (ρ : Env Γ) : Tm Γ a → Option CertX
  | .failed => some .fail
  | .choice e₁ e₂ => match propose P ρ e₁, propose P ρ e₂ with
    | some c₁, some c₂ => some (.choice c₁ c₂)
    | _, _ => none
  | .guard g e => match headP ρ g with
    | some c => some c
    | none => match propose P ρ e with
      | some c => some (.guardBody c)
      | none => if anyFalse ρ (leadAtoms (.guard g e)) then some .guardJoint else none
  | .let_ (a := .nat) .free body =>
    if jointEmpty ρ body then some (.letFree .guardJoint) else
    match chainP P ρ (.let_ .free body) with
    | some c => some c
    | none => match uniP ρ body with
      | some c => some (.letFree c)
      | none => match propose P (.cons .nzero ρ) body, succP ρ body with
        | some cz, some cs => some (.letCases cz cs)
        | _, _ => none
  | .caseNat (.var x) z f => match ρ.get x with
    | .nzero => (propose P ρ z).map .caseZero
    | .succ u => (propose P (.cons u ρ) f).map .caseSucc
    | _ => none
  | .pair e₁ e₂ => match propose P ρ e₁ with
    | some c => some (.pairFst c)
    | none => (propose P ρ e₂).map .pairSnd
  | _ => none

/-- **The search with a proposer**: the proposal, returned only if the checker accepts it. `none` is
*no certificate found* (P7), never *not absent*. -/
def absCertP? {Γ : Ctx} {a : Ty} (P : Proposer) (ρ : Env Γ) (e : Tm Γ a) : Option CertX :=
  match propose P ρ e with
  | some c => if checkX c ρ e then some c else none
  | none => none

theorem absCertP?_check {Γ : Ctx} {a : Ty} {P : Proposer} {ρ : Env Γ} {e : Tm Γ a} {c : CertX}
    (h : absCertP? P ρ e = some c) : checkX c ρ e = true := by
  unfold absCertP? at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

/-- **The search** (A2's proposer of single atoms and pairs). -/
def absCertX? {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) : Option CertX := absCertP? pairProposer ρ e

/-! ## A5.5: one leading-atom summary per proposal call (Z6)

`propose` decides, at each guard of a chain of leading atoms, the head rules (`headP`), then the
body, then whether any leading atom is false (`anyFalse`): on a chain of `n` atoms it rescans each
suffix, `n(n+1)/2` atom inspections for the fallback alone. `proposeS` computes the first false
leading atom of the chain once (`AbsRules.firstFalse`, step R4.5's summary) and carries it down the
chain (`some ff`: `ff` is the first false leading atom of the current term), where it inspects no
atom again. The summary lives within one proposal call: it starts empty (`none`) at every call and
at every subterm that isn't the rest of the chain (a choice, a pair, a binding, a case). The
checker's replay (`checkX`) never reads it: a candidate is checked from scratch, so a wrong summary
could lose a certificate and never let a wrong one through. `proposeS_eq`: with a summary that agrees with the
chain, `proposeS` returns what `propose` returns, certificate included; so the replies with sharing
on and off are equal (`findAtXS_eq`), and test T6 compares them as data. The root requests of one
listing share one summary (`listAtX`, step A6); a summary is not carried to another environment. -/

/-- **The proposal with one leading-atom summary per call** (Z6). `s = some ff`: `ff` is the index
of the first false leading atom of the term (`none`: every leading atom holds); `s = none`: not
computed. Same order of explanations as `propose`: head, body, joint. -/
def proposeS {Γ : Ctx} {a : Ty} (P : Proposer) (ρ : Env Γ) :
    Option (Option Nat) → Tm Γ a → Option CertX
  | _, .failed => some .fail
  | _, .choice e₁ e₂ => match proposeS P ρ none e₁, proposeS P ρ none e₂ with
    | some c₁, some c₂ => some (.choice c₁ c₂)
    | _, _ => none
  | s, .guard g e => match g with
    | .atom rel ts k =>
      let ff := match s with
        | some ff => ff
        | none => AbsRules.firstFalse ρ (leadAtoms (.guard (.atom rel ts k) e))
      match ff with
      | some 0 => some .guardAtom
      | some (j + 1) => match proposeS P ρ (some (some j)) e with
        | some c => some (.guardBody c)
        | none => some .guardJoint
      | none => (proposeS P ρ (some none) e).map .guardBody
    | g => match headP ρ g with
      | some c => some c
      | none => match proposeS P ρ none e with
        | some c => some (.guardBody c)
        | none => if anyFalse ρ (leadAtoms (.guard g e)) then some .guardJoint else none
  | _, .let_ (a := .nat) .free body =>
    if jointEmpty ρ body then some (.letFree .guardJoint) else
    match chainP P ρ (.let_ .free body) with
    | some c => some c
    | none => match uniP ρ body with
      | some c => some (.letFree c)
      | none => match proposeS P (.cons .nzero ρ) none body, succP ρ body with
        | some cz, some cs => some (.letCases cz cs)
        | _, _ => none
  | _, .caseNat (.var x) z f => match ρ.get x with
    | .nzero => (proposeS P ρ none z).map .caseZero
    | .succ u => (proposeS P (.cons u ρ) none f).map .caseSucc
    | _ => none
  | _, .pair e₁ e₂ => match proposeS P ρ none e₁ with
    | some c => some (.pairFst c)
    | none => (proposeS P ρ none e₂).map .pairSnd
  | _, _ => none

theorem anyFalse_eq_firstFalse {Γ : Ctx} (ρ : Env Γ) :
    ∀ cs : List (Atom Γ), anyFalse ρ cs = (AbsRules.firstFalse ρ cs).isSome
  | [] => rfl
  | c :: cs => by
    unfold anyFalse AbsRules.firstFalse
    cases h : c.holds? ρ <;> simp [anyFalse_eq_firstFalse ρ cs]

/-- A summary that agrees with the chain: the first false leading atom of the term. -/
def SummaryOk {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (s : Option (Option Nat)) : Prop :=
  ∀ ff, s = some ff → ff = AbsRules.firstFalse ρ (leadAtoms e)

theorem SummaryOk.none {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} : SummaryOk ρ e none :=
  fun _ h => nomatch h

theorem firstFalse_guard {Γ : Ctx} {a : Ty} (ρ : Env Γ) (rel : Rel) (ts : List (Int × Var Γ .nat))
    (k : Int) (e : Tm Γ a) :
    AbsRules.firstFalse ρ (leadAtoms (.guard (.atom rel ts k) e)) =
      if Atom.holds? ρ ⟨rel, ts, k⟩ then (AbsRules.firstFalse ρ (leadAtoms e)).map (· + 1)
      else some 0 := rfl

/-- **Z6: the summarised proposal returns what the proposal returns**, certificate included, given a
summary that agrees with the chain. -/
theorem proposeS_eq {P : Proposer} {Γ : Ctx} {a : Ty} (e : Tm Γ a) :
    ∀ (ρ : Env Γ) (s : Option (Option Nat)), SummaryOk ρ e s → proposeS P ρ s e = propose P ρ e := by
  induction e with
  | failed => intro _ _ _; rfl
  | choice e₁ e₂ ih₁ ih₂ =>
    intro ρ _ _
    show (match proposeS P ρ none e₁, proposeS P ρ none e₂ with
      | some c₁, some c₂ => some (CertX.choice c₁ c₂)
      | _, _ => none) = _
    rw [ih₁ ρ none .none, ih₂ ρ none .none]
    rfl
  | guard g e _ ih =>
    intro ρ s hs
    -- what both do at a guard, given what the body's proposal is
    let F (g : Tm _ .bit) (r : Option CertX) : Option CertX := match headP ρ g with
      | some c => some c
      | none => match r with
        | some c => some (.guardBody c)
        | none => if anyFalse ρ (leadAtoms (.guard g e)) then some .guardJoint else none
    cases g with
    | atom rel ts k =>
      -- the summary, read or computed, is the chain's first false atom
      have key : proposeS P ρ s (.guard (.atom rel ts k) e) =
          proposeS P ρ none (.guard (.atom rel ts k) e) := by
        cases s with
        | none => rfl
        | some ff => obtain rfl := hs ff rfl; rfl
      rw [key]
      show (match AbsRules.firstFalse ρ (leadAtoms (.guard (.atom rel ts k) e)) with
        | some 0 => some CertX.guardAtom
        | some (j + 1) => match proposeS P ρ (some (some j)) e with
          | some c => some (.guardBody c)
          | none => some .guardJoint
        | none => (proposeS P ρ (some none) e).map .guardBody) =
        (match headP ρ (Tm.atom rel ts k) with
        | some c => some c
        | none => match propose P ρ e with
          | some c => some (.guardBody c)
          | none => if anyFalse ρ (leadAtoms (.guard (.atom rel ts k) e)) then some .guardJoint else none)
      rw [firstFalse_guard]
      have hhead : headP ρ (Tm.atom rel ts k) =
          if Atom.holds? ρ ⟨rel, ts, k⟩ then none else some .guardAtom := by
        show (if atomFalse ρ rel ts k then some CertX.guardAtom else
          if false = true then some .guardProjAtom else
          if atomFalse ρ rel ts k then some .guardProj else none) = _
        rw [AbsRules.atomFalse_eq]
        cases Atom.holds? ρ ⟨rel, ts, k⟩ <;> rfl
      rw [hhead]
      cases hh : Atom.holds? ρ ⟨rel, ts, k⟩ with
      | false => rfl
      | true =>
        simp only [ite_true]
        have hany : anyFalse ρ (leadAtoms (.guard (.atom rel ts k) e)) =
            (AbsRules.firstFalse ρ (leadAtoms e)).isSome := by
          rw [anyFalse_eq_firstFalse, firstFalse_guard, hh]
          show (Option.map (fun x => x + 1) (AbsRules.firstFalse ρ (leadAtoms e))).isSome = _
          cases AbsRules.firstFalse ρ (leadAtoms e) <;> rfl
        rw [hany]
        cases hf : AbsRules.firstFalse ρ (leadAtoms e) with
        | none =>
          simp only [Option.map_none, ih ρ (some none) (fun ff h => by cases h; exact hf.symm)]
          cases propose P ρ e <;> rfl
        | some j =>
          simp only [Option.map_some, ih ρ (some (some j)) (fun ff h => by cases h; exact hf.symm)]
          cases propose P ρ e <;> rfl
    | var x => exact congrArg (F (.var x)) (ih ρ none .none)
    | let_ e₁ e₂ => exact congrArg (F (.let_ e₁ e₂)) (ih ρ none .none)
    | choice e₁ e₂ => exact congrArg (F (.choice e₁ e₂)) (ih ρ none .none)
    | failed => exact congrArg (F (.failed)) (ih ρ none .none)
    | zero => exact congrArg (F (.zero)) (ih ρ none .none)
    | one => exact congrArg (F (.one)) (ih ρ none .none)
    | fst p => exact congrArg (F (.fst p)) (ih ρ none .none)
    | snd p => exact congrArg (F (.snd p)) (ih ρ none .none)
    | caseNat t z f => exact congrArg (F (.caseNat t z f)) (ih ρ none .none)
    | guard g g' => exact congrArg (F (.guard g g')) (ih ρ none .none)
    | caseBit b e₁ e₂ => exact congrArg (F (.caseBit b e₁ e₂)) (ih ρ none .none)
    | free => exact congrArg (F (.free)) (ih ρ none .none)
    | eq e₁ e₂ => exact congrArg (F (.eq e₁ e₂)) (ih ρ none .none)
    | recNat n z s => exact congrArg (F (.recNat n z s)) (ih ρ none .none)
  | @let_ _ t _ e₁ body _ ihb =>
    intro ρ _ _
    cases t <;> cases e₁ <;> first
      | rfl
      | show (if jointEmpty ρ body then some (CertX.letFree .guardJoint) else
          match chainP P ρ (.let_ .free body) with
          | some c => some c
          | none => match uniP ρ body with
            | some c => some (.letFree c)
            | none => match proposeS P (.cons .nzero ρ) none body, succP ρ body with
              | some cz, some cs => some (.letCases cz cs)
              | _, _ => none) = _
        rw [ihb _ none .none]
        rfl
  | caseNat sc z f _ ihz ihf =>
    intro ρ _ _
    cases sc with
    | var x =>
      show (match ρ.get x with
        | .nzero => (proposeS P ρ none z).map CertX.caseZero
        | .succ u => (proposeS P (.cons u ρ) none f).map .caseSucc
        | _ => none) =
        (match ρ.get x with
        | .nzero => (propose P ρ z).map CertX.caseZero
        | .succ u => (propose P (.cons u ρ) f).map .caseSucc
        | _ => none)
      cases ρ.get x with
      | nzero => exact congrArg (Option.map CertX.caseZero) (ihz ρ none .none)
      | succ u => exact congrArg (Option.map CertX.caseSucc) (ihf _ none .none)
      | bot => rfl
    | _ => rfl
  | pair e₁ e₂ ih₁ ih₂ =>
    intro ρ _ _
    show (match proposeS P ρ none e₁ with
      | some c => some (CertX.pairFst c)
      | none => (proposeS P ρ none e₂).map .pairSnd) = _
    rw [ih₁ ρ none .none, ih₂ ρ none .none]
    rfl
  | _ => intro _ _ _; rfl

end Cleap.Bridge.AbsCases
