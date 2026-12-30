import Cleap.Bridge.M179Ways

/-!
# Cleap.Bridge.M190Ways: what one alternative says of a query whose other alternatives aren't read (step M190)

doc/TASK-LEAN-AFTER-1440.md M190; doc/reports/REPORT-M190.md, doc/reports/REPORT-M190A.md. The search of `#logic_neg_find` reads an alternative as rows of guards. An alternative with a `match`, for instance, has no rows. Here is what the others still say:

* `into`: **a result of one alternative is a result of the query**, whatever the others are. Its place in `ways` is all that this needs. So `M179Ways.Shown.yes` and `M178Ways.Shown.yes`, which the kernel checks on the query as it was
  written, need no change.
* `unread_any`, `unread_value`: **no evidence is accepted for "no result", or for "this value is excluded", where one alternative isn't read.** So such a reply can't be given by mistake.
* `perm_iff`: **the order of the alternatives doesn't matter** for what the query has.

**Nothing here is trusted beyond the kernel.** `#logic_neg_find` searches such queries since step M190A (`Cleap.Bridge.M178Find`), and these theorems say why it may.
-/

namespace Cleap.Bridge.M190Ways

open Cleap.Source (Ctx Ty Tm Env)
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M50Numbers (Nums)
open Cleap.Bridge.M33First (Ask Yes)
open Cleap.Bridge.M178Ways (ways)

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {q : Ask a} {ns : Nums Γ}

/-- **From alternative `i` into the query**, for any result and for one value. -/
theorem into {i : Nat} {b : Tm Γ a} (hb : (ways e)[i]? = some b) (h : Yes ρ b q) : Yes ρ e q := M179Ways.yes_iff.mpr ⟨b, List.mem_of_getElem? hb, h⟩

/-- **The order of the alternatives doesn't matter.** -/
theorem perm_iff {e' : Tm Γ a} (h : (ways e).Perm (ways e')) : Yes ρ e q ↔ Yes ρ e' q :=
  M179Ways.yes_iff.trans (.trans (exists_congr fun _ => and_congr_left fun _ => h.mem_iff) M179Ways.yes_iff.symm)

theorem excludes_reads : ∀ {bs : List (Tm Γ a)} {ps : List (Nat × List Con)} {Ds : List Derivation}, M178Ways.excludes ns bs ps Ds = true → ∀ b ∈ bs, M163Any.anyRows ns b ≠ none
  | [], _, _, _ => nofun
  | b :: bs, (n, gs) :: ps, D :: Ds, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    intro b' hb
    cases hb with
    | head => rw [of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h1).2).1]; nofun
    | tail _ hb => exact excludes_reads h2 b' hb

/-- **"No result" has no evidence that is accepted while an alternative isn't read.** -/
theorem unread_any {b : Tm Γ a} (hb : b ∈ ways e) (h : M163Any.anyRows ns b = none) (parts : List (Nat × List Con)) (Ds : List Derivation) : M178Ways.excludes ns (ways e) parts Ds = false :=
  Bool.eq_false_iff.mpr fun hs => excludes_reads hs b hb h

theorem excludesAll_reads {m : Option Nat} {r : Nat} : ∀ {bs : List (Tm Γ a)} {ps : List (Nat × List Con)} {Ds : List Derivation}, M179Ways.excludesAll ns m r bs ps Ds = true → ∀ b ∈ bs, M170Value.valueRows ns b m ≠ none
  | [], _, _, _ => nofun
  | b :: bs, (n, gs) :: ps, D :: Ds, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    intro b' hb
    cases hb with
    | head => rw [of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h1).2).1]; nofun
    | tail _ hb => exact excludesAll_reads h2 b' hb

/-- **"This value is excluded" has none either.** -/
theorem unread_value {m : Option Nat} {r : Nat} {b : Tm Γ a} (hb : b ∈ ways e) (h : M170Value.valueRows ns b m = none) (parts : List (Nat × List Con)) (Ds : List Derivation) : M179Ways.excludes ns e m r parts Ds = false :=
  Bool.eq_false_iff.mpr fun hs => excludesAll_reads (Bool.and_eq_true_iff.mp hs).2 b hb h

end Cleap.Bridge.M190Ways
