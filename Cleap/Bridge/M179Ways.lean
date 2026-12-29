import Cleap.Bridge.M170Value
import Cleap.Bridge.M178Ways

/-!
# Cleap.Bridge.M179Ways: a requested value of a query with choices is a result exactly where one of its alternatives has it (step M179)

doc/TASK-LEAN-AFTER-1379.md M179; doc/reports/REPORT-M179.md. Step M178 has the alternatives of a query, and step M170 the rows of one alternative for one value. This puts the two together.

* `yes_iff`: **the query has what is asked for exactly where one of its alternatives has it**, whether any result or one value is asked for. So `no_iff`: it lacks it exactly where every alternative does.
* `Shown`, `shows_sound`: from alternative `i`, with its own witness, the requested value is a result of the query. `asked_back`: **what is displayed for any result is accepted as a value**, with the same alternative
  and the same numbers.
* `Excluded`, `excludes_sound`: **"this value is excluded" needs evidence against every alternative.** `Without` is the statement about one of them, and it says nothing about the query.

The study's private command is in `Cleap.Bridge.M179Find`. `#logic_neg_find` doesn't use this.
-/

namespace Cleap.Bridge.M179Ways

open Cleap.Source (Ctx Ty Tm Val Env Total)
open Cleap.Bridge.NegTable (Inp)
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M50Numbers (Nums)
open Cleap.Bridge.M33First (Ask Yes)
open Cleap.Bridge.M178Ways (ways)
open Cleap.Bridge.NegFind (Reading)

/-- **What is asked for, any result or one value, is there exactly where an alternative has it.** -/
theorem yes_iff {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} : ∀ {q : Ask a}, Yes ρ e q ↔ ∃ b ∈ ways e, Yes ρ b q
  | .any => M178Ways.yes_iff
  | .value .. => M178Ways.derives_iff e

/-- **It is missing exactly where every alternative lacks it**: one that isn't excluded is enough to leave the question open. -/
theorem no_iff {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {q : Ask a} : ¬ Yes ρ e q ↔ ∀ b ∈ ways e, ¬ Yes ρ b q :=
  ⟨fun h b hb hy => h (yes_iff.mpr ⟨b, hb, hy⟩), fun h hy => let ⟨b, hb, hy⟩ := yes_iff.mp hy; h b hb hy⟩

/-! ## What the kernel checks -/

section Checks

variable {Γ : Ctx} {a : Ty} {input : Inp Γ} {e : Tm Γ a} {q : Ask a} {ns : Nums Γ} {m : Option Nat}

/-- **"Has a result"**: at the private numbers `us`, in the order of the query, alternative `i` has the result `r`, and that is the requested value. -/
def Shown (input : Inp Γ) (e : Tm Γ a) (q : Ask a) (i : Nat) (us : List Nat) (r : Nat) : Prop := ∃ b, (ways e)[i]? = some b ∧ M170Value.Shown input b q us r

def shows (ns : Nums Γ) (e : Tm Γ a) (m : Option Nat) (i : Nat) (us : List Nat) (r : Nat) : Bool := match (ways e)[i]? with
  | some b => M170Value.shows ns b m us r
  | none => false

theorem shows_sound {i : Nat} {us : List Nat} {r : Nat} (h : Reading input q ns m) (hs : shows ns e m i us r = true) : Shown input e q i us r := by
  unfold shows at hs
  split at hs
  · next b hb => exact ⟨b, hb, M170Value.shows_sound h hs⟩
  · cases hs

/-- **The value of one alternative is one of the query**, whatever became of the others. -/
theorem Shown.yes {i : Nat} {us : List Nat} {r : Nat} : Shown input e q i us r → Yes (Inp.env input) e q := by
  rintro ⟨b, hb, v, hv, rfl, _, hat⟩
  exact yes_iff.mpr ⟨b, List.mem_of_getElem? hb, hat.derives⟩

/-- **What is displayed for any result can be asked back as a value**: the same alternative has it, at the same private numbers. -/
theorem asked_back {i : Nat} {us : List Nat} {r : Nat} {v : Val a} {hv : Total v} (hr : v.num? = some r) : M178Ways.Shown input e i us r → Shown input e (.value v hv) i us r :=
  fun ⟨b, hb, h⟩ => ⟨b, hb, M170Value.asked_back hr h⟩

/-- Alternative `i` hasn't the requested number `r`: its `n` unknowns and its rows. **This says nothing about the query.** -/
def Without (input : Inp Γ) (e : Tm Γ a) (q : Ask a) (r i n : Nat) (gs : List Con) : Prop := ∃ b, (ways e)[i]? = some b ∧ M170Value.Excluded input b q n gs r

def lacks (ns : Nums Γ) (e : Tm Γ a) (m : Option Nat) (r i n : Nat) (gs : List Con) (D : Derivation) : Bool := match (ways e)[i]? with
  | some b => M170Value.excludes ns b m n gs r D
  | none => false

theorem lacks_sound {r i n : Nat} {gs : List Con} {D : Derivation} (h : Reading input q ns m) (hs : lacks ns e m r i n gs D = true) : Without input e q r i n gs := by
  unfold lacks at hs
  split at hs
  · next b hb => exact ⟨b, hb, M170Value.excludes_sound h hs⟩
  · cases hs

/-- **"This value is excluded"**: `r` is the requested number, `parts` has the unknowns and rows of each alternative, and the query hasn't the value. Nothing is said of another number. -/
structure Excluded (input : Inp Γ) (e : Tm Γ a) (q : Ask a) (r : Nat) (parts : List (Nat × List Con)) : Prop where
  value : ∃ v hv, q = .value v hv ∧ v.num? = some r
  all : parts.length = (ways e).length
  each : ∀ i n gs, parts[i]? = some (n, gs) → Without input e q r i n gs
  no : ¬ Yes (Inp.env input) e q

/-- One derivation for each alternative, no more and no less. -/
def excludesAll (ns : Nums Γ) (m : Option Nat) (r : Nat) : List (Tm Γ a) → List (Nat × List Con) → List Derivation → Bool
  | [], [], [] => true
  | b :: bs, (n, gs) :: ps, D :: Ds => M170Value.excludes ns b m n gs r D && excludesAll ns m r bs ps Ds
  | _, _, _ => false

def excludes (ns : Nums Γ) (e : Tm Γ a) (m : Option Nat) (r : Nat) (parts : List (Nat × List Con)) (Ds : List Derivation) : Bool := decide (m = some r) && excludesAll ns m r (ways e) parts Ds

theorem excludes_each (h : Reading input q ns m) {r : Nat} : ∀ {bs : List (Tm Γ a)} {ps : List (Nat × List Con)} {Ds : List Derivation}, excludesAll ns m r bs ps Ds = true →
    ps.length = bs.length ∧ (∀ (i n : Nat) (gs : List Con), ps[i]? = some (n, gs) → ∃ b, bs[i]? = some b ∧ M170Value.Excluded input b q n gs r) ∧ ∀ b ∈ bs, ¬ Yes (Inp.env input) b q
  | [], [], [], _ => ⟨rfl, nofun, nofun⟩
  | b :: bs, (n, gs) :: ps, D :: Ds, hs => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hs
    have h1 := M170Value.excludes_sound h h1
    obtain ⟨h3, h4, h5⟩ := excludes_each h h2
    refine ⟨congrArg (· + 1) h3, fun i m rs hi => ?_, fun b' hb => ?_⟩
    · cases i with
      | zero => cases hi; exact ⟨b, rfl, h1⟩
      | succ i => exact h4 i m rs hi
    · cases hb with
      | head => exact h1.no
      | tail _ hb => exact h5 b' hb

theorem excludes_sound {r : Nat} {parts : List (Nat × List Con)} {Ds : List Derivation} (h : Reading input q ns m) (hs : excludes ns e m r parts Ds = true) : Excluded input e q r parts := by
  obtain ⟨hm, hs⟩ := Bool.and_eq_true_iff.mp hs
  have hm := of_decide_eq_true hm
  obtain ⟨h1, h2, h3⟩ := excludes_each h hs
  refine ⟨?_, h1, h2, no_iff.mpr h3⟩
  cases q with
  | any => cases h.value.trans hm
  | value v hv => exact ⟨v, hv, rfl, h.value.trans hm⟩

end Checks

end Cleap.Bridge.M179Ways
