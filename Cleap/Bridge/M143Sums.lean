import Cleap.Bridge.M143Flat
import Cleap.Bridge.M56Scale

/-!
# Cleap.Bridge.M143Sums: a requested value of a result that is a sum, asked in `#logic_neg_find`'s way (step M143, a private variant)

doc/TASK-LEAN-AFTER-1147.md M143; doc/reports/REPORT-M143.md. `#logic_neg_find` reads the equation of a requested value only where the result is one private number, perhaps plus
a constant. For a result such as `a + b` or `a + a + 1` it asks the table, and a total of three numbers it doesn't take for a sum at all. Here the two rows of the equation are read for every sum, as in step
M56, on the query with its result as one plain sum (`M143Flat.flat`). The rest is `NegFind`'s own search and check.

* `valuePair`, `sumRows`: the two rows without that restriction, and the whole system. `valuePair_kept`: where `NegFind` reads the equation, they are its rows.
* `valuePair_iff`: **at numbers that satisfy the guards the two rows say exactly that the query's term has the requested number as its result.** `derives_iff`: so the requested number is a result of the
  original query exactly when some numbers satisfy all rows. Both are about the actual input, in its own numbers (`Reading`).
* `outside_value`: a request that `NegFind` leaves to the table for want of an equation always has both rows here.
* `SumExcluded`, `sumExcludes_sound`: what the kernel checks for "this value is excluded". For "has a result" it is `NegFind.Shown`, about the original query (`sumShows_sound`).
* `direct`, `reply`: `NegFind`'s, and this way only where they give up because of the requested value's equation or the form of the result. So every other request is treated as before, by the same program.

**No command, rule or table reads this module.**
-/

namespace Cleap.Bridge.M143Sums

open Lean Meta Elab
open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.NegTable (EnvTotal Inp)
open Cleap.Bridge.NegShow (Asked Claim)
open Cleap.Bridge.LeastPoint (Under nums Con Sol dot dot_neg equation)
open Cleap.Bridge.AnyWitness (sumBody valueAt?_of_sol)
open Cleap.Bridge.SumFibre (sumView?)
open Cleap.Bridge.WitnessLaw (isSum)
open Cleap.Bridge.M143Flat (flat flat_derives flat_reaches sumBody_flat)
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M50Numbers (Nums Reads numberAt? valueAt?_eq)
open Cleap.Bridge.M56Scale (fullCons fullSystem fullSystem_sol)
open Cleap.Bridge.M91Read (ix numIx_eq)
open Cleap.Bridge.M33First (Ask Yes)
open Cleap.Bridge.NegFind (Reading askNum? Outside Why End Target Known Reply)

/-! ## The rows -/

section Rows

variable {Γ : Ctx} {a : Ty} {input : Inp Γ} {ρ : Env Γ} {e : Tm Γ a} {q : Ask a} {ns : Nums Γ} {m : Option Nat}

/-- **The two rows of the requested value's equation**, whatever sum the result is: the result is at most `m`, and at least `m`. -/
def valuePair (ns : Nums Γ) (e : Tm Γ a) (m : Option Nat) : List Con := match equation (ix ns) 0 e, m with
  | some (cs, k), some m => [⟨0, cs, k - m⟩, ⟨0, cs.map (-·), -(k - m)⟩]
  | _, _ => []

/-- The number of private unknowns, the rows of the guards, and last the two of the value. -/
def sumRows (ns : Nums Γ) (e : Tm Γ a) (m : Option Nat) : Nat × List Con := let s := LeastPoint.system (ix ns) 0 e; (s.1, s.2 ++ valuePair ns e m)

/-- They are step M56's. -/
theorem sumRows_eq (h : Reads ρ ns) (v : Val a) : fullSystem ρ e v = sumRows ns e v.num? := by
  unfold fullSystem fullCons sumRows valuePair
  rw [numIx_eq h]
  cases equation (ix ns) 0 e <;> cases v.num? <;> rfl

/-- **Where `#logic_neg_find` reads the equation, these are the rows that it reads.** -/
theorem valuePair_kept (h : (NegFind.valueRows ns e m).isEmpty = false) : valuePair ns e m = NegFind.valueRows ns e m := by
  unfold NegFind.valueRows at h ⊢
  unfold valuePair
  revert h
  rcases equation (ix ns) 0 e with _ | ⟨cs, k⟩
  · exact fun _ => rfl
  cases m with
  | none => exact fun _ => rfl
  | some m =>
    dsimp only
    intro h
    by_cases hc : (Diff.edge? ⟨0, cs, k - m⟩).isSome = true
    · rw [ite_eq_left hc, Int.neg_sub]
    · rw [ite_eq_right hc] at h; cases h

/-- A sum has an equation, and nothing else has. -/
theorem equation_isSome {pub : Nat → Int} {n : Nat} {Δ : Ctx} {c : Ty} {e : Tm Δ c} : (equation pub n e).isSome = sumBody e := by
  fun_induction equation pub n e with
  | case1 _ _ _ _ ih => unfold sumBody; exact ih
  | case2 _ _ _ e hne =>
    unfold sumBody
    split
    · exact (hne _ rfl).elim
    · rw [Option.isSome_map]
      unfold isSum
      split
      · rfl
      · rename_i hn
        refine Bool.eq_false_iff.mpr fun h => ?_
        cases M117Early.sumView?_nat h
        exact hn _ rfl HEq.rfl

/-- **What the two rows say.** The numbers `y` satisfy the guards, the innermost first. Then they satisfy the two rows exactly when the check of the original term at them, and at the actual input,
gives the requested number. -/
theorem valuePair_iff {e : Tm Γ .nat} (h : Reads ρ ns) (hρ : EnvTotal ρ) (hb : sumBody e = true) {y : List Nat} (hl : y.length = (LeastPoint.system (ix ns) 0 e).1)
    (hy : Sol (LeastPoint.system (ix ns) 0 e).2 y) (m : Nat) : Sol (valuePair ns e (some m)) y ↔ numberAt? y.reverse ns e = some m := by
  rw [← numIx_eq h] at hl hy
  have hr : y.reverse.reverse ++ nums 0 ρ = y := by rw [List.reverse_reverse, show nums 0 ρ = [] by cases ρ <;> rfl, List.append_nil]
  obtain ⟨w, hw, hq⟩ := valueAt?_of_sol (us := y.reverse) (Under.zero ρ) hρ hb (by rw [List.length_reverse]; exact hl) (by rw [hr]; exact hy)
  obtain ⟨⟨cs, k⟩, he⟩ := Option.isSome_iff_exists.mp (equation_isSome.trans hb)
  obtain ⟨r, hr', heq⟩ := hq cs k he
  rw [hr] at heq
  rw [valueAt?_eq h] at hw
  obtain ⟨r', hn, rfl⟩ := Option.map_eq_some_iff.mp hw
  rw [PairSound.num?_ofNat] at hr'
  cases hr'
  rw [hn, Option.some.injEq]
  unfold valuePair
  rw [← numIx_eq h, he]
  constructor
  · intro hs
    have h1 := hs _ (.head _)
    have h2 := hs _ (.tail _ (.head _))
    simp only [LeastPoint.Con.holds, decide_eq_true_eq, dot_neg] at h1 h2
    omega
  · rintro rfl
    refine List.forall_mem_cons.mpr ⟨decide_eq_true ?_, List.forall_mem_cons.mpr ⟨decide_eq_true ?_, nofun⟩⟩
    · show dot cs y + (k - r) ≤ 0; omega
    · show dot (cs.map (-·)) y + -(k - r) ≤ 0; rw [dot_neg]; omega

/-- **The request and its rows, both ways**: the requested number is a result of the query exactly when some numbers satisfy the guards and the two rows. -/
theorem derives_iff {e : Tm Γ .nat} (h : Reads ρ ns) (hρ : EnvTotal ρ) (hb : sumBody (flat e) = true) (m : Nat) :
    Derives ρ e (.ofNat m) ↔ ∃ y : List Nat, y.length = (sumRows ns (flat e) (some m)).1 ∧ Sol (sumRows ns (flat e) (some m)).2 y := by
  rw [← flat_derives e (Total.ofNat m)]
  constructor
  · intro hd
    have := fullSystem_sol (Total.ofNat m) hd
    rwa [sumRows_eq h, PairSound.num?_ofNat] at this
  · rintro ⟨y, hl, hy⟩
    exact M50Numbers.valueResult h ((valuePair_iff h hρ hb hl (fun c hc => hy c (List.mem_append_left _ hc)) m).mp fun c hc => hy c (List.mem_append_right _ hc))

/-- A requested value of a sum has both rows. -/
theorem valuePair_length (h : Reading input q ns m) (hb : sumBody e = true) (hq : m.isSome = true) : (valuePair ns e m).length = 2 := by
  obtain ⟨m, rfl⟩ := Option.isSome_iff_exists.mp hq
  obtain ⟨⟨cs, k⟩, he⟩ := Option.isSome_iff_exists.mp ((equation_isSome (pub := ix ns) (n := 0)).trans hb)
  unfold valuePair
  rw [he]
  rfl

/-- **No request is left over**: where `#logic_neg_find` finds no equation for the requested value, there are two rows here. -/
theorem outside_value {supplied listing total : Bool} (h : Reading input q ns m) (ho : NegFind.outside supplied listing total ns e q m = some .value) :
    (valuePair ns (flat e) m).length = 2 := by
  have hr := h
  obtain ⟨_, rfl⟩ := hr
  unfold NegFind.outside at ho
  split at ho; · cases ho
  split at ho; · cases ho
  split at ho; · cases ho
  split at ho; · cases ho
  rename_i hb
  cases q with
  | any => cases ho
  | value v hv =>
    have hb : sumBody e = true := by simpa using hb
    have hb := sumBody_flat e hb
    refine valuePair_length h hb ?_
    cases M117Early.equation_nat (pub := ix ns) (n := 0) (equation_isSome.trans hb)
    exact M117Early.num?_isSome hv

/-! ## What the kernel checks -/

/-- **The message "this value is excluded"**: the `n` unknowns and the rows `gs` are the query's, `m` is the requested number, and it isn't a result. Nothing is said of another number. -/
structure SumExcluded (input : Inp Γ) (e : Tm Γ a) (q : Ask a) (n : Nat) (gs : List Con) (m : Nat) : Prop where
  rows : ∃ v hv, q = .value v hv ∧ v.num? = some m ∧ fullSystem (Inp.env input) (flat e) v = (n, gs)
  no : ¬ Yes (Inp.env input) e q

/-- The rows are the query's own, and the derivation is replayed on them. -/
def sumExcludes (ns : Nums Γ) (e : Tm Γ a) (m : Option Nat) (n : Nat) (gs : List Con) (r : Nat) (D : Derivation) : Bool :=
  decide (m = some r) && decide (sumRows ns (flat e) m = (n, gs)) && (M23Round.check n gs D).isNone

theorem sumExcludes_sound {n r : Nat} {gs : List Con} {D : Derivation} (h : Reading input q ns m) (hs : sumExcludes ns e m n gs r D = true) :
    SumExcluded input e q n gs r := by
  obtain ⟨hr, rfl⟩ := h
  obtain ⟨hg, hd⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨hm, hg⟩ := Bool.and_eq_true_iff.mp hg
  have hg := of_decide_eq_true hg
  have hm := of_decide_eq_true hm
  cases q with
  | any => cases hm
  | value v hv =>
    have hf : fullSystem (Inp.env input) (flat e) v = (n, gs) := (sumRows_eq hr v).trans hg
    refine ⟨⟨v, hv, rfl, hm, hf⟩, fun hd' => ?_⟩
    obtain ⟨y, _, hy⟩ := fullSystem_sol hv ((flat_derives e hv).mpr hd')
    rw [hf] at hy
    exact M23Round.check_sound (Option.isNone_iff_eq_none.mp hd) hy

/-- The numbers and the result of "has a result", with the plain sum. -/
def sumShows (ns : Nums Γ) (e : Tm Γ a) (m : Option Nat) (us : List Nat) (r : Nat) : Bool := NegFind.shows ns (flat e) m us r

/-- It is `NegFind`'s statement, about the original query. -/
theorem sumShows_sound {us : List Nat} {r : Nat} (h : Reading input q ns m) (hs : sumShows ns e m us r = true) : NegFind.Shown input e q us r :=
  let ⟨v, hm, ht, hr, hq⟩ := NegFind.shows_sound h hs
  ⟨v, hm, ht, flat_reaches e ht hr, hq⟩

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
    claim ``sumShows_sound (← mkAppM ``sumShows (#[k.nums, t.body, k.value] ++ args)) (← mkAppM ``NegFind.Shown (#[t.input, t.body, t.ask] ++ args))
  | .no names gs (some m) D =>
    let args := #[mkRawNatLit names.length, toExpr gs, mkRawNatLit m]
    claim ``sumExcludes_sound (← mkAppM ``sumExcludes (#[k.nums, t.body, k.value] ++ args.push (toExpr D))) (← mkAppM ``SumExcluded (#[t.input, t.body, t.ask] ++ args))
  | .no .. => found.claim t k

/-- **A requested value of a result that is a sum** once its `let`s are read. `why` is why `NegFind` gave up, and it stays the reason if the result is no sum. -/
def sum (a : Asked) (why : Why) (lim : M92Joint.Limits := NegFind.limits) : MetaM (Except Why NegFind.Direct) := do
  let t ← Target.of a
  let body ← mkAppM ``flat #[t.body]
  let some isSum ← NegFind.read? Bool (← mkAppM ``sumBody #[body]) | return .error (.unread "query")
  unless isSum do return .error why
  let k ← t.known
  let some (n, gs) ← NegFind.read? (Nat × List Con) (← mkAppM ``sumRows #[k.nums, body, k.value]) | return .error (.unread "guards")
  let some (some m) ← NegFind.read? (Option Nat) k.value | return .error (.unread "requested value")
  let names := NegFind.privateNames n (← NegTableGen.operandNames a.type.getAppArgs)
  let found ← match NegFind.search n gs lim with
    | .stopped why => return .error (.stopped why)
    | .no D => pure (NegFind.Direct.no names gs (some m) D)
    | .yes y => pure (NegFind.Direct.yes names y.reverse m)
  match ← NegFind.confirms? (← claim t k found) with
  | none => return .ok found
  | some w => return .error w

/-- `NegFind.direct`, and `sum` only where that finds no equation for the requested value, or no sum. -/
def direct (a : Asked) (lim : M92Joint.Limits := NegFind.limits) : MetaM (Except Why NegFind.Direct) := do
  match ← NegFind.direct a lim with
  | .error (.outside w) => if a.isValue && (w == .value || w == .form) then sum a (.outside w) lim else return .error (.outside w)
  | r => return r

/-- `NegFind.reply` with `direct` above: the same share of the heartbeat limit, and the same way to the table with its cuts. -/
def reply (a : Asked) (lim : M92Joint.Limits := NegFind.limits) (part : Nat := 4) : MetaM Reply := do
  match ← NegFind.limited (NegFind.withShare part (direct a lim)) with
  | .ok d => return .direct d
  | .error w =>
    let settled ← tryCatchRuntimeEx a.settle? fun _ => return none
    return .table w (← NegTableGen.operandNames a.type.getAppArgs) (← a.record settled)

end Cleap.Bridge.M143Sums
