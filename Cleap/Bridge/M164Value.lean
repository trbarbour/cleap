import Cleap.Bridge.M154Any

/-!
# Cleap.Bridge.M164Value: a requested value, read with step M154's reader (step M164, a private variant)

doc/TASK-LEAN-AFTER-1258.md M164; doc/reports/REPORT-M164.md. `#logic_neg_find` has two readers for sums. For a requested value it takes step M143's `flat`, which reads the `let`s of the result only. Here step M154's
`plain` takes its place, which also reads sums that are named before the guards. The search, the two rows of the value and the messages are the command's own.

* `rows_iff`: **the requested number is a result at the actual input exactly when some numbers satisfy the guards' rows and the two rows of the value.**
* `pair_iff`: and the two rows are the value's equation. At numbers that satisfy the guards the query has one result, and the two rows hold exactly when it is the requested one.
* `shows_sound`, `excludes_sound`: what the kernel checks for the two messages, about the query as it was written.
* `plain_of_flat`: **whatever `flat` made readable, `plain` reads**, so nothing that the command answers today is outside.
* `problem`, `answer`, `respond`: `NegFind`'s, with the other reader in the one place where it asks `flat`. Requests for any result aren't touched.

**No command, rule or table reads this module.**
-/

namespace Cleap.Bridge.M164Value

open Lean Meta Elab
open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.NegTable (EnvTotal Inp)
open Cleap.Bridge.NegShow (Asked Claim)
open Cleap.Bridge.NegTableGen (operandNames)
open Cleap.Bridge.LeastPoint (Con Sol)
open Cleap.Bridge.AnyWitness (sumBody)
open Cleap.Bridge.M143Flat (Sum Meaning flat)
open Cleap.Bridge.M143Sums (sumRows valuePair valuePair_iff sumRows_eq)
open Cleap.Bridge.M154Named (plain At plain_derives plain_at)
open Cleap.Bridge.M154Any (sumBody_plain)
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M50Numbers (Nums Reads numberAt? numberResult)
open Cleap.Bridge.M56Scale (fullSystem fullSystem_sol)
open Cleap.Bridge.M91Read (ix)
open Cleap.Bridge.M33First (Ask Yes)
open Cleap.Bridge.NegFind (Reading Why Target Known Problem)
open Cleap.Bridge.M144Stops (Watch First Stage Reply within over look after)

section Rows

variable {Γ : Ctx} {a : Ty} {input : Inp Γ} {ρ : Env Γ} {e : Tm Γ a} {q : Ask a} {ns : Nums Γ} {m : Option Nat}

/-- The number of private unknowns, the rows of the guards, and last the two of the value, once no sum has a name. -/
def valueRows (ns : Nums Γ) (e : Tm Γ a) (m : Option Nat) : Option (Nat × List Con) := (plain e Sum.var).map (sumRows ns · m)

/-- **The request and its rows, both ways.** -/
theorem rows_iff {e : Tm Γ .nat} (h : Reads ρ ns) (hρ : EnvTotal ρ) {m n : Nat} {gs : List Con} (hr : valueRows ns e (some m) = some (n, gs)) :
    Derives ρ e (.ofNat m) ↔ ∃ y : List Nat, y.length = n ∧ Sol gs y := by
  obtain ⟨e', he, hs⟩ := Option.map_eq_some_iff.mp hr
  rw [← plain_derives he (Total.ofNat m)]
  constructor
  · intro hd
    have := fullSystem_sol (Total.ofNat m) hd
    rwa [sumRows_eq h, PairSound.num?_ofNat, hs] at this
  · rintro ⟨y, hl, hy⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
    exact M50Numbers.valueResult h ((valuePair_iff h hρ (sumBody_plain e _ he) hl (fun c hc => hy c (List.mem_append_left _ hc)) m).mp fun c hc => hy c (List.mem_append_right _ hc))

/-- **The two rows are the value's equation**, on the original query and at the actual input. At numbers `y` that satisfy the guards, the innermost first, there is one result, and the rows of `m` hold exactly when it is
`m`. -/
theorem pair_iff {e e' : Tm Γ .nat} (h : Reads ρ ns) (hρ : EnvTotal ρ) (he : plain e Sum.var = some e') {y : List Nat} (hl : y.length = (LeastPoint.system (ix ns) 0 e').1)
    (hy : Sol (LeastPoint.system (ix ns) 0 e').2 y) : ∃ r, At y.reverse ρ e (.ofNat r) ∧ ∀ m, Sol (valuePair ns e' (some m)) y ↔ r = m := by
  have hb := sumBody_plain e _ he
  have iff := valuePair_iff h hρ hb hl hy
  cases hn : numberAt? y.reverse ns e' with
  | none =>
    obtain ⟨w, hw, _⟩ := AnyWitness.valueAt?_of_sol (us := y.reverse) (LeastPoint.Under.zero ρ) hρ hb (by rw [List.length_reverse, M91Read.numIx_eq h]; exact hl)
      (by rw [List.reverse_reverse, show LeastPoint.nums 0 ρ = [] by cases ρ <;> rfl, List.append_nil, M91Read.numIx_eq h]; exact hy)
    rw [M50Numbers.valueAt?_eq h, hn] at hw
    cases hw
  | some r =>
    refine ⟨r, plain_at he (Total.ofNat r) (numberResult h hn), fun m => ?_⟩
    rw [iff m, hn, Option.some.injEq]

/-! ## Nothing that the command reads today is lost -/

/-- Whether a term is a sum doesn't depend on what its variables stand for. -/
theorem read_isSome {Γ Γ' : Ctx} {Δ : Ctx} {c : Ty} (e : Tm Δ c) (σ : Meaning Γ Δ) : ∀ σ' : Meaning Γ' Δ, (M143Flat.read e σ).isSome = true → (M143Flat.read e σ').isSome = true := by
  fun_induction M143Flat.read e σ with
  | case1 => exact fun _ _ => rfl
  | case2 => exact fun _ _ => rfl
  | case3 _ e σ ih =>
    intro σ' h
    rw [Option.isSome_map] at h
    rw [M143Flat.read, Option.isSome_map]
    exact ih σ' h
  | case4 _ e z σ d d' hz he ihe ihz =>
    intro σ' _
    obtain ⟨_, h1⟩ := Option.isSome_iff_exists.mp (ihe σ' (by rw [he]; rfl))
    obtain ⟨_, h2⟩ := Option.isSome_iff_exists.mp (ihz σ' (by rw [hz]; rfl))
    rw [M143Flat.read, h1, h2]; rfl
  | case5 => intro _ h; cases h
  | case6 _ _ e body σ d he ihe ihb =>
    intro σ' h
    obtain ⟨d', h1⟩ := Option.isSome_iff_exists.mp (ihe σ' (by rw [he]; rfl))
    rw [M143Flat.read, h1]
    exact ihb _ h
  | case7 => intro _ h; cases h
  | case8 => intro _ h; cases h

/-- A plain sum is read. -/
theorem read_of_sumView {Γ Δ : Ctx} {c : Ty} (e : Tm Δ c) : ∀ σ : Meaning Γ Δ, (SumFibre.sumView? e).isSome = true → (M143Flat.read e σ).isSome = true := by
  fun_induction SumFibre.sumView? e with
  | case1 => exact fun _ _ => rfl
  | case2 => exact fun _ _ => rfl
  | case3 _ e ih =>
    intro σ h
    rw [Option.isSome_map] at h
    rw [M143Flat.read, Option.isSome_map]
    exact ih σ h
  | case4 _ e z d d' hz he ihe ihz =>
    intro σ _
    obtain ⟨_, h1⟩ := Option.isSome_iff_exists.mp (ihe σ (by rw [he]; rfl))
    obtain ⟨_, h2⟩ := Option.isSome_iff_exists.mp (ihz σ (by rw [hz]; rfl))
    rw [M143Flat.read, h1, h2]; rfl
  | case5 => intro _ h; cases h
  | case6 => intro _ h; cases h

/-- Only a number is a sum. -/
theorem read_nat {Γ Δ : Ctx} {c : Ty} (e : Tm Δ c) (σ : Meaning Γ Δ) : (M143Flat.read e σ).isSome = true → c = .nat := by
  fun_induction M143Flat.read e σ with
  | case1 => exact fun _ => rfl
  | case2 => exact fun _ => rfl
  | case3 => exact fun _ => rfl
  | case4 => exact fun _ => rfl
  | case5 => intro h; cases h
  | case6 _ _ e body σ d he ihe ihb => exact ihb
  | case7 => intro h; cases h
  | case8 => intro h; cases h

/-- What step M143 reads as a result, `plain` reads as a query. -/
theorem plain_of_read {Δ : Ctx} {a : Ty} (e : Tm Δ a) {Γ : Ctx} (σ : Meaning Γ Δ) : (M143Flat.read e σ).isSome = true → (plain e σ).isSome = true := by
  fun_induction plain e σ with
  | case1 => intro h; rw [M143Flat.read] at h; cases h
  | case2 _ _ e body σ hne d hr ih =>
    intro h
    rw [M143Flat.read, hr] at h
    exact ih h
  | case3 _ _ e body σ hne hr =>
    intro h
    rw [M143Flat.read, hr] at h
    cases h
  | case4 => intro h; rw [M143Flat.read] at h <;> first | cases h | nofun
  | case5 => intro h; rw [Option.isSome_map]; exact h
  | case6 _ a e _ _ _ hne σ =>
    intro h
    obtain rfl := read_nat e σ h
    exact (hne e rfl HEq.rfl).elim

/-- **Whatever `flat` makes readable, `plain` reads.** -/
theorem plain_of_flat {Δ : Ctx} {a : Ty} (e : Tm Δ a) : ∀ {Γ : Ctx} (σ : Meaning Γ Δ), sumBody (flat e) = true → (plain e σ).isSome = true := by
  -- A term that is no sum of step M143 is no plain sum either.
  have leaf : ∀ {Δ : Ctx} {a : Ty} (e : Tm Δ a) {Γ : Ctx} (σ : Meaning Γ Δ), WitnessLaw.isSum e = true → (plain e σ).isSome = true := by
    intro Δ a e Γ σ h
    cases a with
    | nat => exact plain_of_read e σ (read_of_sumView e σ h)
    | _ => cases h
  have front : ∀ {Δ : Ctx} {a : Ty} (e : Tm Δ a) {Γ : Ctx} (σ : Meaning Γ Δ), (∀ r k ts e', e = .guard (.atom r ts k) e' → False) → WitnessLaw.isSum (SumFibre.afterLead e) = true → (plain e σ).isSome = true := by
    intro Δ a e Γ σ hg h
    unfold SumFibre.afterLead at h
    split at h
    · exact (hg _ _ _ _ rfl).elim
    · exact leaf e σ h
  -- Under guards alone, and then under the unknowns before them.
  have lead : ∀ {Δ : Ctx} {a : Ty} (e : Tm Δ a) {Γ : Ctx} (σ : Meaning Γ Δ), WitnessLaw.isSum (SumFibre.afterLead (flat e)) = true → (plain e σ).isSome = true := by
    intro Δ a e
    fun_induction flat e with
    | case1 _ a body _ => intro _ _ h; cases a <;> cases h
    | case2 _ _ r ts k e ih =>
      intro _ σ h
      rw [plain, Option.isSome_map]
      exact ih σ h
    | case3 _ d e _ _ hd => intro _ σ _; exact plain_of_read e σ (read_isSome e Sum.var σ (by rw [hd]; rfl))
    | case4 _ e _ hg _ => exact fun σ => front e σ hg
    | case5 _ _ e _ hg _ => exact fun σ => front e σ hg
  have rest : ∀ {Δ : Ctx} {a : Ty} (e : Tm Δ a), (∀ body : Tm (.nat :: Δ) a, e = .let_ .free body → False) → sumBody e = true → WitnessLaw.isSum (SumFibre.afterLead e) = true := by
    intro Δ a e hne h
    unfold sumBody at h
    split at h
    · exact (hne _ rfl).elim
    · exact h
  fun_induction flat e with
  | case1 _ _ body ih =>
    intro _ σ h
    rw [plain, Option.isSome_map]
    exact ih _ h
  | case2 _ _ r ts k e _ => intro _ σ h; exact lead (.guard (.atom r ts k) e) σ h
  | case3 _ d e _ _ hd => intro _ σ _; exact plain_of_read e σ (read_isSome e Sum.var σ (by rw [hd]; rfl))
  | case4 _ e hf hg _ => exact fun σ h => front e σ hg (rest e hf h)
  | case5 _ _ e hf hg _ => exact fun σ h => front e σ hg (rest e hf h)

/-! ## What the kernel checks -/

/-- **The message "has a result"**: at the private numbers `us`, in the query's own order, the result is `r`, and that is the requested value. -/
def Shown (input : Inp Γ) (e : Tm Γ a) (q : Ask a) (us : List Nat) (r : Nat) : Prop :=
  ∃ v hv, q = .value v hv ∧ v.num? = some r ∧ At us (Inp.env input) e v

def shows (ns : Nums Γ) (e : Tm Γ a) (m : Option Nat) (us : List Nat) (r : Nat) : Bool := (plain e Sum.var).any fun e' => m.isSome && NegFind.shows ns e' m us r

theorem shows_sound {us : List Nat} {r : Nat} (h : Reading input q ns m) (hs : shows ns e m us r = true) : Shown input e q us r := by
  obtain ⟨e', he, hs⟩ := (Option.any_eq_true ..).mp hs
  obtain ⟨hm, hs⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨w, hr, ht, hw, hq⟩ := NegFind.shows_sound h hs
  obtain ⟨_, rfl⟩ := h
  cases q with
  | any => cases hm
  | value v hv =>
    cases hq v hv rfl
    exact ⟨w, hv, rfl, hr, plain_at he hv hw⟩

/-- **The message "this value is excluded"**: the `n` unknowns and the rows `gs` are the query's, `m` is the requested number, and it isn't a result. Nothing is said of another number. -/
structure Excluded (input : Inp Γ) (e : Tm Γ a) (q : Ask a) (n : Nat) (gs : List Con) (m : Nat) : Prop where
  rows : ∃ e' v hv, plain e Sum.var = some e' ∧ q = .value v hv ∧ v.num? = some m ∧ fullSystem (Inp.env input) e' v = (n, gs)
  no : ¬ Yes (Inp.env input) e q

/-- The rows are the query's own, and the derivation is replayed on them. -/
def excludes (ns : Nums Γ) (e : Tm Γ a) (m : Option Nat) (n : Nat) (gs : List Con) (r : Nat) (D : Derivation) : Bool :=
  decide (m = some r) && (decide (valueRows ns e m = some (n, gs)) && (M23Round.check n gs D).isNone)

theorem excludes_sound {n r : Nat} {gs : List Con} {D : Derivation} (h : Reading input q ns m) (hs : excludes ns e m n gs r D = true) : Excluded input e q n gs r := by
  obtain ⟨hr, rfl⟩ := h
  obtain ⟨hm, hs⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨hg, hd⟩ := Bool.and_eq_true_iff.mp hs
  have hm := of_decide_eq_true hm
  obtain ⟨e', he, hg⟩ := Option.map_eq_some_iff.mp (of_decide_eq_true hg)
  cases q with
  | any => cases hm
  | value v hv =>
    have hf : fullSystem (Inp.env input) e' v = (n, gs) := (sumRows_eq hr v).trans hg
    refine ⟨⟨e', v, hv, he, rfl, hm, hf⟩, fun hd' => ?_⟩
    obtain ⟨y, _, hy⟩ := fullSystem_sol hv ((plain_derives he hv).mpr hd')
    rw [hf] at hy
    exact M23Round.check_sound (Option.isNone_iff_eq_none.mp hd) hy

end Rows

/-! ## The variant of the command's fast way -/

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

/-- **`NegFind.problem` with `plain` in the place of `flat`.** A request that `flat` isn't asked for is read by the command's own program, and its names are the command's own. -/
def problem (a : Asked) : MetaM (Except Why (Problem × NegFind.Meaning)) := do
  unless a.isValue do return ← NegFind.problem a
  let t ← Target.of a
  let k ← t.known
  let some w ← NegFind.read? (Option NegFind.Outside) (← mkAppM ``NegFind.outside #[t.supplied, t.listing, k.total, k.nums, t.body, t.ask, k.value]) | return .error (.unread "request")
  let some w := w | NegFind.problem a
  unless w == .value || w == .form do return .error (.outside w)
  let some rows ← NegFind.read? (Option (Nat × List Con)) (← mkAppM ``valueRows #[k.nums, t.body, k.value]) | return .error (.unread "guards")
  let some (n, gs) := rows | return .error (.outside w)
  return .ok (⟨k, ← mkAppM ``M154Any.body #[t.body], ``NegFind.numberOf, ← NegFind.allNames n a.type.getAppArgs, gs⟩, claim t k)

/-- `NegFind.answer`, word for word, but with `problem` above. -/
def answer (watch : Watch) (a : Asked) (lim : M92Joint.Limits) : ExceptT First MetaM NegFind.Direct := do
  let stage {α : Type} (s : Stage) (x : MetaM α) : ExceptT First MetaM α := within (fun r => return ⟨.spent r, s, []⟩) (do watch s; x)
  let ended {α : Type} (s : Stage) (w : Why) (bs : List M135Miss.Barrier := []) : ExceptT First MetaM α := throwThe First ⟨w, s, bs⟩
  let (p, claim) ← match ← stage .request (problem a) with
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
def respond (a : Asked) (lim : M92Joint.Limits := NegFind.limits) (part : Nat := 4) (watch : Watch := fun _ => pure ()) : MetaM Reply := do
  after watch a (← NegFind.withShare part (answer watch a lim).run)

end Cleap.Bridge.M164Value
