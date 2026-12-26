import Cleap.Bridge.M74Inputs

/-!
# Cleap.Bridge.M91Read: where a found point reads the public inputs (step M91, a study)

doc/TASK-LEAN-AFTER-811.md M91; doc/reports/REPORT-M91.md. Step M50A checks found numbers in binary, and step M74 gives that check the client's inputs as numbers. The search before it, the test that the
input is total, and the rules still count each input's successors. **No rule, table or command reads this module.**

* `ix`, `numIx_eq`: **every search reads the inputs through the one function `numIx ρ`**, and with known numbers it is a lookup.
* `leastFrom`, `found?`: the first search of the command for any result, with its two readings as arguments: one for the search and one for the check. `leastOf_eq`: the command's.
* `found_same`: any two readings of one environment find the same point and the same result. `found_command`, `found_derives`: that is the command's own witness, and a result of the term.
* `total_of`: numbers for all inputs show that the input is total, without a look at the values.
* `settled_eq`: with that evidence the reply can be evaluated without the test, which is the only part that reads an input that no guard reads.
* `ofEnv`, `push`: an input that isn't written as a number is counted as before, also beside others that are. `agree`, `claim?`: a reading from elsewhere is counted too, and refused if it is wrong.
-/

namespace Cleap.Bridge.M91Read

open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.LeastPoint (Con system solve inClass fuel leastOf solveOf Res)
open Cleap.Bridge.M50Numbers
open Cleap.Bridge.M74Inputs (Supplied)
open Cleap.Bridge.NegTable (EnvTotal)

/-! ## One lookup for the searches -/

/-- The number at a position, `0` where there is none, as `numIx` has it. -/
def ix : {Γ : Ctx} → Nums Γ → Nat → Int
  | _, .nil, _ => 0
  | _, .cons n _, 0 => (n.getD 0 : Nat)
  | _, .cons _ ns, i + 1 => ix ns i

/-- **What the searches read** is the lookup, for every environment and every reading of it. -/
theorem numIx_eq : ∀ {Γ : Ctx} {ρ : Env Γ} {ns : Nums Γ}, Reads ρ ns → numIx ρ = ix ns
  | _, .nil, .nil, _ => rfl
  | _, .cons _ ρ, .cons _ ns, h => funext fun
    | 0 => congrArg (fun m : Option Nat => ((m.getD 0 : Nat) : Int)) (h .here)
    | i + 1 => congrFun (numIx_eq (ρ := ρ) (ns := ns) fun x => h (.there x)) i

/-- Whether every input has a number. -/
def numbers : {Γ : Ctx} → Nums Γ → Bool
  | _, .nil => true
  | _, .cons n ns => n.isSome && numbers ns

/-- **Then the input is total.** The command decides this from the successors. -/
theorem total_of : ∀ {Γ : Ctx} {ρ : Env Γ} {ns : Nums Γ}, Reads ρ ns → numbers ns = true → EnvTotal ρ
  | _, .nil, .nil, _, _ => trivial
  | a :: _, .cons v ρ, .cons n ns, h, hn => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hn
    obtain ⟨m, rfl⟩ := Option.isSome_iff_exists.mp h1
    have hv : v.num? = some m := h .here
    refine ⟨?_, total_of (ρ := ρ) (ns := ns) (fun x => h (.there x)) h2⟩
    cases a with
    | nat => rw [PairSound.eq_ofNat_of_num? hv]; exact Total.ofNat m
    | _ => cases v <;> cases hv

/-! ## A found point -/

section Point

variable {Γ : Ctx} {ρ : Env Γ} {ns ms : Nums Γ} {e : Tm Γ .nat}

/-- Step M7's least numbers, from a reading of the inputs. -/
def leastFrom {Δ : Ctx} {c : Ty} (pub : Nat → Int) (e : Tm Δ c) : Option (List Nat) :=
  let s := system pub 0 e
  match solve (inClass s.2) fuel (List.replicate s.1 0) with
  | .least x => some x.reverse
  | _ => none

theorem leastOf_eq {c : Ty} (ρ : Env Γ) (e : Tm Γ c) : leastOf ρ e = leastFrom (numIx ρ) e := rfl

/-- The private numbers, outermost binder first, and the result there. -/
structure Found where
  numbers : List Nat
  result : Nat
  deriving DecidableEq, Repr

/-- **The search and the check**, each with a reading of its own. -/
def found? (pub : Nat → Int) (ns : Nums Γ) (e : Tm Γ .nat) : Option Found :=
  (leastFrom pub e).bind fun us => (numberAt? us ns e).map (Found.mk us)

/-- **A reading changes nothing**: the same point and the same result, or none. -/
theorem found_same (h : Reads ρ ns) (g : Reads ρ ms) : found? (ix ns) ms e = found? (numIx ρ) (read ρ) e := by
  have : ms = read ρ := reads_unique g (reads_read ρ)
  rw [this, numIx_eq h]
where
  reads_unique : ∀ {Γ : Ctx} {ρ : Env Γ} {ns ms : Nums Γ}, Reads ρ ns → Reads ρ ms → ns = ms
    | _, .nil, .nil, .nil, _, _ => rfl
    | _, .cons _ ρ, .cons _ ns, .cons _ ms, h, g => by
      have h1 := (h .here).symm.trans (g .here)
      have h2 := reads_unique (ρ := ρ) (ns := ns) (ms := ms) (fun x => h (.there x)) (fun x => g (.there x))
      cases h2; exact congrArg (Nums.cons · ns) h1

/-- It is what the command's first search and check give (`tryPoint` at `leastOf`). -/
theorem found_command : (found? (numIx ρ) (read ρ) e).map (fun f => Val.ofNat f.result) = (leastOf ρ e).bind fun us => Cleap.Bridge.AnyWitness.valueBin us ρ e := by
  rw [leastOf_eq]
  unfold found? Cleap.Bridge.AnyWitness.valueBin
  cases leastFrom (numIx ρ) e with
  | none => rfl
  | some us => dsimp only [Option.bind]; cases numberAt? us (read ρ) e <;> rfl

/-- **A result of the term**, for the source's own environment. -/
theorem found_derives {pub : Nat → Int} (h : Reads ρ ns) {f : Found} (hf : found? pub ns e = some f) : Derives ρ e (.ofNat f.result) := by
  obtain ⟨us, _, hu⟩ := Option.bind_eq_some_iff.mp hf
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hu
  exact valueResult h hm

end Point

/-! ## The reply at an input that is known to be total -/

section Settled

open Cleap.Bridge.NegTable (NegQuery Inp RunReport AnswerG replyG)
open KicsLean (Valuation Program)

variable {Γ : Ctx} {a : Ty} {q : NegQuery Γ a} {input : Inp Γ} {E : Valuation → Type} {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
  [KicsLean.Simulates α β] [KicsLean.TermTyping α β] [KicsLean.BranchTerm α β] {P : Program α}

/-- The reply without the test: its payload at the canonical valuation. -/
def settled (hu : Inp.Total input) (f : ∀ ρ, q.env 0 ρ = Inp.env input → E ρ) (rep : RunReport q.S P) : AnswerG q input E β rep where
  cuts := rep.cuts β
  cuts_eq := rfl
  outcome := .at (q.canon input) (q.canon_dom input) (q.canon_env hu) (f _ (q.canon_env hu))

/-- **It is the reply.** So a command that knows the input to be total can evaluate this one, and confirm the same claim about the user's own answer. -/
theorem settled_eq (hu : Inp.Total input) (f : ∀ ρ, q.env 0 ρ = Inp.env input → E ρ) (rep : RunReport q.S P) :
    replyG (β := β) q input E f rep = settled hu f rep := by
  unfold replyG settled
  rw [dite_eq_left hu]

/-- The evidence for an input whose numbers are known. -/
theorem total_input {ns : Nums Γ} (h : Reads (Inp.env input) ns) (hn : numbers ns = true) : Inp.Total input := (Inp.total_iff input).mpr (total_of h hn)

end Settled

/-! ## Inputs that aren't written as numbers -/

/-- Any environment, counted. -/
def ofEnv {Γ : Ctx} (ρ : Env Γ) : Supplied Γ := ⟨ρ, read ρ, reads_read ρ⟩

/-- One more input of any form, counted, beside inputs that needn't be. -/
def push {Γ : Ctx} {a : Ty} (s : Supplied Γ) (v : Val a) : Supplied (a :: Γ) := ⟨.cons v s.env, .cons v.num? s.nums, Reads.cons s.reads rfl⟩

/-- Whether a reading from elsewhere is the environment's. This counts. -/
def agree : {Γ : Ctx} → Env Γ → Nums Γ → Bool
  | _, .nil, .nil => true
  | _, .cons v ρ, .cons n ns => decide (v.num? = n) && agree ρ ns

theorem agree_iff : ∀ {Γ : Ctx} {ρ : Env Γ} {ns : Nums Γ}, agree ρ ns = true ↔ Reads ρ ns
  | _, .nil, .nil => ⟨fun _ => Reads.nil, fun _ => rfl⟩
  | _, .cons v ρ, .cons n ns => by
    show (decide (v.num? = n) && agree ρ ns) = true ↔ _
    rw [Bool.and_eq_true, decide_eq_true_iff, agree_iff]
    exact ⟨fun h => Reads.cons h.2 h.1, fun h => ⟨h .here, fun x => h (.there x)⟩⟩

/-- A reading from elsewhere, if it is right. -/
def claim? {Γ : Ctx} (ρ : Env Γ) (ns : Nums Γ) : Option (Supplied Γ) := if h : agree ρ ns = true then some ⟨ρ, ns, agree_iff.mp h⟩ else none

/-- **A wrong reading is refused, and only a wrong one.** -/
theorem claim_none {Γ : Ctx} {ρ : Env Γ} {ns : Nums Γ} : claim? ρ ns = none ↔ ¬ Reads ρ ns := by
  unfold claim?
  split
  · rename_i h; exact ⟨fun hc => (Option.some_ne_none _ hc).elim, fun hn => absurd (fun {_} x => agree_iff.mp h x) hn⟩
  · rename_i h; exact ⟨fun _ hr => h (agree_iff.mpr hr), fun _ => rfl⟩

end Cleap.Bridge.M91Read
