import Cleap.Bridge.M164Value
import Cleap.Bridge.NegFind

/-!
# Cleap.Bridge.M170Value: a requested value, read with one coefficient for each unknown (step M170, a private study)

doc/TASK-LEAN-AFTER-1314.md M170; doc/reports/REPORT-M170.md. For any result `#logic_neg_find` reads a query with names for sums through `M163Plan.plan`. For a requested value it writes the result out as one sum
(`M143Flat.flat`) and reads no name in a guard. So it can display a number and then not say that this number is a result. The plan has the result as one `Lin` already, and the value's two rows are made from that.

* `rows_iff`: **the requested number is a result at the actual input exactly when some numbers satisfy the guards' rows and the two rows of the value.**
* `pair_iff`: and the two rows are the value's equation. At numbers that satisfy the guards the query has one result, and the two rows hold exactly when it is the requested one.
* `rows_any`: the guards' rows are those of "any result", so the two questions are about the same numbers. `asked_back`: **a number that is displayed for any result is accepted as a value, with the same witness.**
* `shows_sound`, `excludes_sound`: what the kernel checks for the two messages, about the query as it was written.
* `covers`: **whatever the command's two readers of a value make readable, this one reads**, so nothing that is answered today can be outside.
* `Place`, `problem`, `answer`, `respond`: the command's fast way with this reader in one of three places. In all of them a request for any result is the command's own.

**No command, rule or table reads this module.**
-/

namespace Cleap.Bridge.M170Value

open Lean Meta Elab
open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives)
open Cleap.Bridge.NegTable (Inp)
open Cleap.Bridge.NegShow (Asked Claim)
open Cleap.Bridge.LeastPoint (Con Sol)
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M50Numbers (Nums Reads)
open Cleap.Bridge.M33First (Ask Yes)
open Cleap.Bridge.M143Flat (Meaning)
open Cleap.Bridge.M154Named (At)
open Cleap.Bridge.M163Plan (Lin Plan plan eval scale)
open Cleap.Bridge.M163Any (inputs constants gives at_constants)
open Cleap.Bridge.NegFind (Reading Why Target Known Problem)
open Cleap.Bridge.M144Stops (Watch First Stage Reply within over look after)

section Rows

variable {Γ : Ctx} {a : Ty} {input : Inp Γ} {ρ : Env Γ} {e : Tm Γ a} {q : Ask a} {ns : Nums Γ}

/-- The two rows of "`d` is `m`" for `n` unknowns: at most `m`, and at least `m`. -/
def pair (n : Nat) (d : Lin) (m : Nat) : List Con := let cs := scale 1 d.cs (List.replicate n 0); [⟨0, cs, d.k - m⟩, ⟨0, cs.map (-·), -(d.k - m)⟩]

/-- **They say what they should.** -/
theorem sol_pair {n m : Nat} {d : Lin} {ys : List Nat} : Sol (pair n d m) ys ↔ d.number ys = m := by
  simp only [pair, Sol, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, LeastPoint.Con.holds, decide_eq_true_eq, LeastPoint.dot_neg, M163Plan.dot_scale, LeastPoint.dot_zeros, Lin.number]
  exact ⟨fun ⟨_, _⟩ => by omega, fun _ => ⟨by omega, by omega⟩⟩

/-- The plan of the query at the inputs. -/
def planOf (ns : Nums Γ) (e : Tm Γ a) : Option Plan := plan 0 1 (constants ns) [] e

/-- The number of private unknowns, the rows of the guards, and last the two of the value. -/
def valueRows (ns : Nums Γ) (e : Tm Γ a) : Option Nat → Option (Nat × List Con)
  | some m => (planOf ns e).map fun p => (p.unknowns, p.rows ++ pair p.unknowns p.result m)
  | none => none

theorem num?_unique {v w : Val a} {m : Nat} (hv : v.num? = some m) (hw : w.num? = some m) : v = w := by
  cases a with
  | nat => rw [PairSound.eq_ofNat_of_num? hv, PairSound.eq_ofNat_of_num? hw]
  | _ => cases v <;> cases hv

/-- **At numbers that satisfy the guards the query has one result, and the two rows are its equation.** `y` has the innermost unknown first. -/
theorem pair_iff (h : Reads ρ ns) {p : Plan} (hp : planOf ns e = some p) {y : List Nat} (hl : y.length = p.unknowns) (hy : Sol p.rows y) :
    ∃ (r : Nat) (v : Val a), v.num? = some r ∧ At y.reverse ρ e v ∧ ∀ m, Sol (pair p.unknowns p.result m) y ↔ r = m := by
  obtain ⟨_, hv⟩ := M163Plan.eval_plan 0 1 _ [] e (us := y.reverse) (ys := []) hp (by rw [List.length_reverse]; exact hl) (by rw [List.reverse_reverse, List.append_nil]; exact hy)
  rw [List.reverse_reverse, List.append_nil, at_constants] at hv
  obtain ⟨v, h1, h2⟩ := M163Plan.eval_at y.reverse _ e (gives h) hv
  exact ⟨_, v, h1, h2, fun _ => sol_pair⟩

/-- **The request and its rows, both ways.** -/
theorem rows_iff (h : Reads ρ ns) {v : Val a} {m n : Nat} {gs : List Con} (hv : v.num? = some m) (hr : valueRows ns e (some m) = some (n, gs)) :
    Derives ρ e v ↔ ∃ y : List Nat, y.length = n ∧ Sol gs y := by
  obtain ⟨p, hp, hs⟩ := Option.map_eq_some_iff.mp hr
  cases hs
  constructor
  · intro hd
    obtain ⟨zs, h1, h2, h3⟩ := M163Plan.plan_sound 0 1 _ [] e hp (ys := []) rfl (fun x m hm _ => gives h x m (by rw [← at_constants ns []]; exact hm)) (fun _ h => nomatch h)
      (M163Plan.total_of_num? hv) hd
    exact ⟨zs, h1, M163Plan.sol_append.mpr ⟨h2, sol_pair.mpr (Option.some.inj (h3.symm.trans hv))⟩⟩
  · rintro ⟨y, hl, hy⟩
    obtain ⟨h1, h2⟩ := M163Plan.sol_append.mp hy
    obtain ⟨r, w, hw, hat, iff⟩ := pair_iff h hp hl h1
    cases (iff m).mp h2
    rw [num?_unique hv hw]
    exact hat.derives

/-- The guards' rows are those of the question for any result. -/
theorem rows_any {m n : Nat} {gs : List Con} (hr : valueRows ns e (some m) = some (n, gs)) : ∃ hs vs, M163Any.anyRows ns e = some (n, hs) ∧ gs = hs ++ vs := by
  obtain ⟨p, hp, hs⟩ := Option.map_eq_some_iff.mp hr
  cases hs
  exact ⟨_, _, by unfold M163Any.anyRows; rw [show plan 0 1 (constants ns) [] e = some p from hp]; rfl, rfl⟩

/-! ## Nothing that the command reads today is lost -/

/-- Something is known of each number that the query may use. -/
def Told {Δ : Ctx} (σ : List (Option Lin)) : Prop := ∀ x : Var Δ .nat, (M163Plan.find σ x).isSome = true

theorem Told.cons {Δ : Ctx} {σ : List (Option Lin)} (h : Told (Δ := Δ) σ) (d : Lin) : Told (Δ := .nat :: Δ) (some d :: σ)
  | .here => rfl
  | .there x => h x

theorem Told.under {Δ : Ctx} {σ : List (Option Lin)} (h : Told (Δ := Δ) σ) : Told (Δ := .nat :: Δ) (some .last :: σ.map (Option.map .shift))
  | .here => rfl
  | .there x => by
    show (M163Plan.find (σ.map (Option.map Lin.shift)) x).isSome = true
    rw [M163Plan.find_map, Option.isSome_map]
    exact h x

theorem sum_of_read {Γ Δ : Ctx} {c : Ty} (e : Tm Δ c) (σ : Meaning Γ Δ) : ∀ {σ' : List (Option Lin)}, Told (Δ := Δ) σ' → (M143Flat.read e σ).isSome = true → (M163Plan.sum M163Plan.lins σ' e).isSome = true := by
  fun_induction M143Flat.read e σ with
  | case1 _ x => exact fun hσ _ => hσ x
  | case2 => exact fun _ _ => rfl
  | case3 _ e σ ih =>
    intro σ' hσ h
    rw [Option.isSome_map] at h
    rw [M163Plan.sum, Option.isSome_map]
    exact ih hσ h
  | case4 _ e z σ d d' hz he ihe ihz =>
    intro σ' hσ _
    obtain ⟨_, h1⟩ := Option.isSome_iff_exists.mp (ihe hσ (by rw [he]; rfl))
    obtain ⟨_, h2⟩ := Option.isSome_iff_exists.mp (ihz hσ (by rw [hz]; rfl))
    rw [M163Plan.sum, h1, h2]; rfl
  | case5 => intro _ _ h; cases h
  | case6 _ _ e body σ d he ihe ihb =>
    intro σ' hσ h
    obtain ⟨d', h1⟩ := Option.isSome_iff_exists.mp (ihe hσ (by rw [he]; rfl))
    rw [M163Plan.sum, h1]
    exact ihb (hσ.cons d') h
  | case7 => intro _ _ h; cases h
  | case8 => intro _ _ h; cases h

theorem row_isSome {Δ : Ctx} {σ : List (Option Lin)} (hσ : Told (Δ := Δ) σ) (n : Nat) : ∀ ts : List (Int × Var Δ .nat), (M163Plan.row n σ ts).isSome = true
  | [] => rfl
  | (c, x) :: ts => by
    obtain ⟨_, h1⟩ := Option.isSome_iff_exists.mp (hσ x)
    obtain ⟨_, h2⟩ := Option.isSome_iff_exists.mp (row_isSome hσ n ts)
    rw [M163Plan.row, h1, h2]; rfl

/-- What step M154 reads has a plan. -/
theorem plan_of_plain {Δ : Ctx} {a : Ty} (e : Tm Δ a) {Γ : Ctx} (σ : Meaning Γ Δ) : ∀ {n g : Nat} {σ' : List (Option Lin)} {acc : List Con},
    Told (Δ := Δ) σ' → (M154Named.plain e σ).isSome = true → (plan n g σ' acc e).isSome = true := by
  fun_induction M154Named.plain e σ with
  | case1 _ _ body σ ih =>
    intro n g σ' acc hσ h
    rw [Option.isSome_map] at h
    rw [plan]
    exact ih hσ.under h
  | case2 _ _ e body hne σ d hr ih =>
    intro n g σ' acc hσ h
    obtain ⟨d', h1⟩ := Option.isSome_iff_exists.mp (sum_of_read e σ hσ (by rw [hr]; rfl))
    rw [plan, h1]
    · exact ih (hσ.cons d') h
    · exact fun _ _ he _ => hne (eq_of_heq he)
  | case3 => intro _ _ _ _ _ h; cases h
  | case4 _ _ r ts k e σ ih =>
    intro n g σ' acc hσ h
    rw [Option.isSome_map] at h
    obtain ⟨⟨cs, k'⟩, h1⟩ := Option.isSome_iff_exists.mp (row_isSome hσ n ts)
    rw [plan, h1]
    exact ih hσ h
  | case5 _ e σ h1 h2 h3 =>
    intro n g σ' acc hσ h
    rw [Option.isSome_map] at h
    rw [plan, Option.isSome_map]
    · exact sum_of_read e σ hσ h
    · exact h1
    · -- A name for something that is no number isn't read.
      intro a e' body he
      subst he
      cases a with
      | nat => exact h2 _ _ rfl
      | _ => cases h
    · exact h3
  | case6 => intro _ _ _ _ _ h; cases h

/-- **Whatever the command reads for a value today, as it stands or with the result written out, has rows here**, at inputs that are defined. -/
theorem covers (h : Reads ρ ns) (hρ : NegTable.EnvTotal ρ) (m : Nat) (hf : AnyWitness.sumBody e = true ∨ AnyWitness.sumBody (M143Flat.flat e) = true) : (valueRows ns e (some m)).isSome = true := by
  rw [valueRows, Option.isSome_map]
  refine plan_of_plain e M143Flat.Sum.var (fun x => ?_) (M164Value.plain_of_flat e _ (hf.elim (M143Flat.sumBody_flat e) id))
  rw [constants, M163Plan.find_map, Option.isSome_map, M163Any.find_inputs, ← h x]
  obtain ⟨n, hn⟩ := (WitnessLaw.envTotal_get x hρ).exists_ofNat
  rw [hn, PairSound.num?_ofNat]; rfl

/-! ## What the kernel checks -/

/-- **The message "has a result"**: at the private numbers `us`, in the query's own order, the result is `r`, and that is the requested value. -/
def Shown (input : Inp Γ) (e : Tm Γ a) (q : Ask a) (us : List Nat) (r : Nat) : Prop := ∃ v hv, q = .value v hv ∧ v.num? = some r ∧ At us (Inp.env input) e v

def shows (ns : Nums Γ) (e : Tm Γ a) (m : Option Nat) (us : List Nat) (r : Nat) : Bool := decide (m = some r) && M163Any.shows ns e us r

theorem shows_sound {m : Option Nat} {us : List Nat} {r : Nat} (h : Reading input q ns m) (hs : shows ns e m us r = true) : Shown input e q us r := by
  obtain ⟨hr, rfl⟩ := h
  obtain ⟨hm, hs⟩ := Bool.and_eq_true_iff.mp hs
  have hm := of_decide_eq_true hm
  obtain ⟨w, hw, _, hat⟩ := M163Any.shows_sound ⟨hr, rfl⟩ hs
  cases q with
  | any => cases hm
  | value v hv => exact ⟨v, hv, rfl, hm, by rw [num?_unique (show v.num? = some r from hm) hw]; exact hat⟩

/-- **What is displayed for any result can be asked back as a value**, and the same private numbers show it. -/
theorem asked_back {us : List Nat} {r : Nat} {v : Val a} {hv : Total v} (hr : v.num? = some r) (h : M163Any.Shown input e us r) : Shown input e (.value v hv) us r := by
  obtain ⟨w, hw, _, hat⟩ := h
  exact ⟨v, hv, rfl, hr, by rw [num?_unique hr hw]; exact hat⟩

/-- **The message "this value is excluded"**: the `n` unknowns and the rows `gs` are the query's with the requested number `m`, and it isn't a result. Nothing is said of another number. -/
structure Excluded (input : Inp Γ) (e : Tm Γ a) (q : Ask a) (n : Nat) (gs : List Con) (m : Nat) : Prop where
  rows : ∃ ns, Reads (Inp.env input) ns ∧ valueRows ns e (some m) = some (n, gs)
  value : ∃ v hv, q = .value v hv ∧ v.num? = some m
  no : ¬ Yes (Inp.env input) e q

/-- The rows are the query's own, and the derivation is replayed on them. -/
def excludes (ns : Nums Γ) (e : Tm Γ a) (m : Option Nat) (n : Nat) (gs : List Con) (r : Nat) (D : Derivation) : Bool :=
  decide (m = some r) && (decide (valueRows ns e m = some (n, gs)) && (M23Round.check n gs D).isNone)

theorem excludes_sound {m : Option Nat} {n r : Nat} {gs : List Con} {D : Derivation} (h : Reading input q ns m) (hs : excludes ns e m n gs r D = true) : Excluded input e q n gs r := by
  obtain ⟨hr, hq⟩ := h
  obtain ⟨hm, hs⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨hg, hd⟩ := Bool.and_eq_true_iff.mp hs
  cases of_decide_eq_true hm
  have hg := of_decide_eq_true hg
  cases q with
  | any => cases hq
  | value v hv =>
    refine ⟨⟨ns, hr, hg⟩, ⟨v, hv, rfl, hq⟩, fun hd' => ?_⟩
    obtain ⟨y, _, hy⟩ := (rows_iff hr hq hg).mp hd'
    exact M23Round.check_sound (Option.isNone_iff_eq_none.mp hd) hy

end Rows

/-! ## The variants of the command's fast way -/

/-- What `found` says, as a statement about the query's own term and input, with the proof that the kernel checks. -/
def claim (t : Target) (k : Known) (found : NegFind.Direct) : MetaM Claim := do
  let yes := mkConst ``true
  let claim (thm : Name) (test statement : Expr) : MetaM Claim :=
    return { statement, proof := ← mkAppM thm #[k.proof, ← mkExpectedTypeHint (← mkEqRefl yes) (← mkEq test yes)] }
  match found with
  | .yes _ us r =>
    let args := #[toExpr us, mkRawNatLit r]
    claim ``shows_sound (← mkAppM ``shows (#[k.nums, t.body, k.value] ++ args)) (← mkAppM ``Shown (#[t.input, t.body, t.ask] ++ args))
  | .no names gs (some m) D =>
    let args := #[mkRawNatLit names.length, toExpr gs, mkRawNatLit m]
    claim ``excludes_sound (← mkAppM ``excludes (#[k.nums, t.body, k.value] ++ args.push (toExpr D))) (← mkAppM ``Excluded (#[t.input, t.body, t.ask] ++ args))
  | .no .. => found.claim t k

/-- Which requests for a value the new reader takes. -/
inductive Place where
  /-- Those that the command would leave to the table because of the query's form. The command's own readers are asked first. -/
  | fallback
  /-- All those that the command reads a second time, with the result written out. That is where step M164 put its reader. -/
  | second
  /-- All of them. -/
  | every
  deriving DecidableEq, Repr

/-- The request in rows, by coefficients. `w` is the reason to give if they can't be read. -/
def coefficients (a : Asked) (t : Target) (k : Known) (w : Why) : MetaM (Except Why (Problem × NegFind.Meaning)) := do
  let some rows ← NegFind.read? (Option (Nat × List Con)) (← mkAppM ``valueRows #[k.nums, t.body, k.value]) | return .error (.unread "guards")
  let some (n, gs) := rows | return .error w
  return .ok (⟨k, t.body, ``M163Any.numberOf, ← NegFind.allNames n a.type.getAppArgs, gs⟩, claim t k)

/-- **`NegFind.problem` with the coefficients in one place.** Everything else is the command's own program. -/
def problem (place : Place) (a : Asked) : MetaM (Except Why (Problem × NegFind.Meaning)) := do
  unless a.isValue do return ← NegFind.problem a
  if place = .fallback then
    match ← NegFind.problem a with
    | .error (.outside .form) => let t ← Target.of a; return ← coefficients a t (← t.known) (.outside .form)
    | r => return r
  let t ← Target.of a
  let k ← t.known
  let some w ← NegFind.read? (Option NegFind.Outside) (← mkAppM ``NegFind.outside #[t.supplied, t.listing, k.total, k.nums, t.body, t.ask, k.value]) | return .error (.unread "request")
  match w with
  | none =>
    if place = .every then return ← coefficients a t k (.outside .form)
    let some (n, gs) ← NegFind.read? (Nat × List Con) (← mkAppM ``NegFind.rows #[k.nums, t.body, k.value]) | return .error (.unread "guards")
    return .ok (⟨k, t.body, ``NegFind.numberOf, NegFind.privateNames n (← NegTableGen.operandNames a.type.getAppArgs), gs⟩, fun d => d.claim t k)
  | some w => if w = .value || w = .form then coefficients a t k (.outside w) else return .error (.outside w)

/-- `NegFind.answer`, word for word, but with `problem` above. -/
def answer (place : Place) (watch : Watch) (a : Asked) (lim : M92Joint.Limits) : ExceptT First MetaM NegFind.Direct := do
  let stage {α : Type} (s : Stage) (x : MetaM α) : ExceptT First MetaM α := within (fun r => return ⟨.spent r, s, []⟩) (do watch s; x)
  let ended {α : Type} (s : Stage) (w : Why) (bs : List M135Miss.Barrier := []) : ExceptT First MetaM α := throwThe First ⟨w, s, bs⟩
  let (p, claim) ← match ← stage .request (problem place a) with
    | .ok p => pure p
    | .error w => ended .request w
  let ((found, barriers), spent) ← stage .search do
    let r := look p.names.length p.rows lim ()
    return (r, ← over)
  let check {α : Type} (x : MetaM α) : ExceptT First MetaM α := within (fun r => return ⟨.spent r, if spent && r = .heartbeats then .search else .check, []⟩) x
  let found ← match found with
    | .stopped why => ended .search (.stopped why) barriers
    | .no D =>
      check (watch .check)
      let some m ← check (NegFind.read? (Option Nat) p.known.value) | ended .check (.unread "requested value")
      pure (NegFind.Direct.no p.names p.rows m D)
    | .yes y =>
      check (watch .check)
      let us := y.reverse
      let some (some r) ← check do NegFind.read? (Option Nat) (← mkAppM p.number #[toExpr us, p.known.nums, p.body]) | ended .check (.unread "result")
      pure (NegFind.Direct.yes p.names us r)
  match ← check do NegFind.confirms? (← claim found) with
  | none => return found
  | some w => ended .check w

/-- `NegFind.respond` with `answer` above. -/
def respond (place : Place) (a : Asked) (lim : M92Joint.Limits := NegFind.commandLimits) (part : Nat := 4) (watch : Watch := fun _ => pure ()) : MetaM Reply := do
  after watch a (← NegFind.withShare part (answer place watch a lim).run)

end Cleap.Bridge.M170Value
