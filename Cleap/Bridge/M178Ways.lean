import Cleap.Bridge.M163Any

/-!
# Cleap.Bridge.M178Ways: a query with choices has a result exactly where one of its alternatives has one (step M178)

doc/TASK-LEAN-AFTER-1314.md M178; doc/reports/REPORT-M178.md. Step M163 reads a query of guards and named sums as one plan. A choice between two sums is no such query, but each of its alternatives is one.

* `ways`: the alternatives of a query, each a whole query without that choice. **What stands before a choice is in every alternative after it**: its unknowns, its names and its guards. A guard inside an
  alternative is in that one only. So `g &> (x <|> y)` has the alternatives `g &> x` and `g &> y`, and `g &> x <|> y`, which means `(g &> x) <|> y`, has `g &> x` and `y`.
* `derives_iff`: **the query derives a value exactly where one of its alternatives does.** This uses that a name is bound once: `let x := a <|> b` is one choice for all uses of `x`.
* `count`: how many there are, without writing them out.
* `Shown`, `shows_sound`: a result from alternative `i` is a result of the query.
* `Excluded`, `excludes_sound`: **"no result" needs evidence against each alternative.** `Without` is the statement about one of them. It says nothing about the query.

**Nothing here is trusted beyond the kernel.** `#logic_neg_find` uses it since step M178A, through `M178Find`.
-/

namespace Cleap.Bridge.M178Ways

open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives)
open Cleap.Bridge.NegTable (Inp)
open Cleap.Bridge.LeastPoint (Con Sol)
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M50Numbers (Nums Reads)
open Cleap.Bridge.M33First (Ask Yes)
open Cleap.Bridge.NegFind (Reading)

/-! ## The alternatives -/

/-- **The alternatives, in the order of the text.** Only a choice at the end of the query or as the value of a name is taken apart. -/
def ways : {Γ : Ctx} → {a : Ty} → Tm Γ a → List (Tm Γ a)
  | _, _, .choice l r => ways l ++ ways r
  | _, _, .guard c e => (ways e).map (.guard c)
  | _, _, .let_ e body => (ways e).flatMap fun e' => (ways body).map (.let_ e')
  | _, _, e => [e]

/-- How many there are. Each choice in a name multiplies them, so this is asked before they are written out. -/
def count : {Γ : Ctx} → {a : Ty} → Tm Γ a → Nat
  | _, _, .choice l r => count l + count r
  | _, _, .guard _ e => count e
  | _, _, .let_ e body => count e * count body
  | _, _, _ => 1

theorem count_eq {Γ : Ctx} {a : Ty} (e : Tm Γ a) : (ways e).length = count e := by
  fun_induction ways e with
  | case1 _ _ l r h1 h2 => rw [List.length_append, h1, h2]; rfl
  | case2 _ _ c e h => rw [List.length_map, h]; rfl
  | case3 _ _ _ e body h2 h1 =>
    rw [List.length_flatMap, show (fun e' => ((ways body).map (Tm.let_ e')).length) = fun _ => count body from funext fun _ => by rw [List.length_map, h2]]
    rw [List.map_const', List.sum_replicate_nat, h1]; rfl
  | case4 _ _ e h1 h2 h3 => cases e <;> first | rfl | exact (h1 _ _ rfl).elim | exact (h2 _ _ rfl).elim | exact (h3 _ _ _ rfl).elim

/-- **A value of the query is one of an alternative**, and the other way round. -/
theorem derives_iff {Γ : Ctx} {a : Ty} (e : Tm Γ a) : ∀ {ρ : Env Γ} {v : Val a}, Derives ρ e v ↔ ∃ b ∈ ways e, Derives ρ b v := by
  fun_induction ways e with
  | case1 _ _ l r h1 h2 =>
    intro ρ v
    constructor
    · intro h
      cases h with
      | bot => obtain ⟨b, hb, _⟩ := h1.mp (.bot (ρ := ρ)); exact ⟨b, List.mem_append_left _ hb, .bot⟩
      | choiceL h => obtain ⟨b, hb, h⟩ := h1.mp h; exact ⟨b, List.mem_append_left _ hb, h⟩
      | choiceR h => obtain ⟨b, hb, h⟩ := h2.mp h; exact ⟨b, List.mem_append_right _ hb, h⟩
    · rintro ⟨b, hb, h⟩
      exact (List.mem_append.mp hb).elim (fun hb => .choiceL (h1.mpr ⟨b, hb, h⟩)) fun hb => .choiceR (h2.mpr ⟨b, hb, h⟩)
  | case2 _ _ c e ih =>
    intro ρ v
    constructor
    · intro h
      cases h with
      | bot => obtain ⟨b, hb, _⟩ := ih.mp (.bot (ρ := ρ)); exact ⟨.guard c b, List.mem_map.mpr ⟨b, hb, rfl⟩, .bot⟩
      | guard hc h => obtain ⟨b, hb, h⟩ := ih.mp h; exact ⟨.guard c b, List.mem_map.mpr ⟨b, hb, rfl⟩, .guard hc h⟩
    · rintro ⟨_, hm, h⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
      cases h with
      | bot => exact .bot
      | guard hc h => exact .guard hc (ih.mpr ⟨b, hb, h⟩)
  | case3 _ _ _ e body h2 h1 =>
    intro ρ v
    constructor
    · intro h
      cases h with
      | bot =>
        obtain ⟨e', he, _⟩ := h1.mp (.bot (ρ := ρ))
        obtain ⟨b, hb, _⟩ := h2.mp (.bot (ρ := .cons .bot ρ))
        exact ⟨.let_ e' b, List.mem_flatMap.mpr ⟨e', he, List.mem_map.mpr ⟨b, hb, rfl⟩⟩, .bot⟩
      | let_ hu h =>
        obtain ⟨e', he, hu⟩ := h1.mp hu
        obtain ⟨b, hb, h⟩ := h2.mp h
        exact ⟨.let_ e' b, List.mem_flatMap.mpr ⟨e', he, List.mem_map.mpr ⟨b, hb, rfl⟩⟩, .let_ hu h⟩
    · rintro ⟨_, hm, h⟩
      obtain ⟨e', he, hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
      cases h with
      | bot => exact .bot
      | let_ hu h => exact .let_ (h1.mpr ⟨e', he, hu⟩) (h2.mpr ⟨b, hb, h⟩)
  | case4 => intro ρ v; exact ⟨fun h => ⟨_, .head _, h⟩, fun ⟨_, hb, h⟩ => by cases hb with | head => exact h | tail _ hb => cases hb⟩

/-- **Any result**: the query has one exactly where an alternative has one. -/
theorem yes_iff {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} : Yes ρ e .any ↔ ∃ b ∈ ways e, Yes ρ b .any :=
  ⟨fun ⟨v, ht, h⟩ => let ⟨b, hb, h⟩ := (derives_iff e).mp h; ⟨b, hb, v, ht, h⟩, fun ⟨b, hb, v, ht, h⟩ => ⟨v, ht, (derives_iff e).mpr ⟨b, hb, h⟩⟩⟩

/-! ## What the kernel checks -/

section Checks

variable {Γ : Ctx} {a : Ty} {input : Inp Γ} {e : Tm Γ a} {ns : Nums Γ}

/-- **"Has a result"**: at the private numbers `us`, in the order of the query, alternative `i` has the result `r`. -/
def Shown (input : Inp Γ) (e : Tm Γ a) (i : Nat) (us : List Nat) (r : Nat) : Prop := ∃ b, (ways e)[i]? = some b ∧ M163Any.Shown input b us r

def shows (ns : Nums Γ) (e : Tm Γ a) (i : Nat) (us : List Nat) (r : Nat) : Bool := match (ways e)[i]? with
  | some b => M163Any.shows ns b us r
  | none => false

theorem shows_sound {i : Nat} {us : List Nat} {r : Nat} (h : Reading input (.any : Ask a) ns none) (hs : shows ns e i us r = true) : Shown input e i us r := by
  unfold shows at hs
  split at hs
  · next b hb => exact ⟨b, hb, M163Any.shows_sound h hs⟩
  · cases hs

/-- **A result of one alternative is one of the query**, whatever became of the others. -/
theorem Shown.yes {i : Nat} {us : List Nat} {r : Nat} (h : Shown input e i us r) : Yes (Inp.env input) e .any :=
  let ⟨b, hb, h⟩ := h; yes_iff.mpr ⟨b, List.mem_of_getElem? hb, h.yes⟩

/-- Alternative `i` has no result: its `n` unknowns and its rows. **This says nothing about the query.** -/
def Without (input : Inp Γ) (e : Tm Γ a) (i n : Nat) (gs : List Con) : Prop := ∃ b, (ways e)[i]? = some b ∧ M163Any.Excluded input b n gs

def lacks (ns : Nums Γ) (e : Tm Γ a) (i n : Nat) (gs : List Con) (D : Derivation) : Bool := match (ways e)[i]? with
  | some b => M163Any.excludes ns b n gs none D
  | none => false

theorem lacks_sound {i n : Nat} {gs : List Con} {D : Derivation} (h : Reading input (.any : Ask a) ns none) (hs : lacks ns e i n gs D = true) : Without input e i n gs := by
  unfold lacks at hs
  split at hs
  · next b hb => exact ⟨b, hb, M163Any.excludes_sound h hs⟩
  · cases hs

/-- **"No result"**: `parts` has the unknowns and rows of each alternative, and the query has none. -/
structure Excluded (input : Inp Γ) (e : Tm Γ a) (parts : List (Nat × List Con)) : Prop where
  all : parts.length = (ways e).length
  each : ∀ i n gs, parts[i]? = some (n, gs) → Without input e i n gs
  no : ¬ Yes (Inp.env input) e .any

/-- One derivation for each alternative, no more and no less. -/
def excludes (ns : Nums Γ) : List (Tm Γ a) → List (Nat × List Con) → List Derivation → Bool
  | [], [], [] => true
  | b :: bs, (n, gs) :: ps, D :: Ds => M163Any.excludes ns b n gs none D && excludes ns bs ps Ds
  | _, _, _ => false

theorem excludes_each (h : Reading input (.any : Ask a) ns none) : ∀ {bs : List (Tm Γ a)} {ps : List (Nat × List Con)} {Ds : List Derivation}, excludes ns bs ps Ds = true →
    ps.length = bs.length ∧ (∀ (i n : Nat) (gs : List Con), ps[i]? = some (n, gs) → ∃ b, bs[i]? = some b ∧ M163Any.Excluded input b n gs) ∧ ∀ b ∈ bs, ¬ Yes (Inp.env input) b .any
  | [], [], [], _ => ⟨rfl, nofun, nofun⟩
  | b :: bs, (n, gs) :: ps, D :: Ds, hs => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hs
    have h1 := M163Any.excludes_sound h h1
    obtain ⟨h3, h4, h5⟩ := excludes_each h h2
    refine ⟨congrArg (· + 1) h3, fun i m rs hi => ?_, fun b' hb => ?_⟩
    · cases i with
      | zero => cases hi; exact ⟨b, rfl, h1⟩
      | succ i => exact h4 i m rs hi
    · cases hb with
      | head => exact h1.no
      | tail _ hb => exact h5 b' hb

theorem excludes_sound {parts : List (Nat × List Con)} {Ds : List Derivation} (h : Reading input (.any : Ask a) ns none) (hs : excludes ns (ways e) parts Ds = true) : Excluded input e parts :=
  let ⟨h1, h2, h3⟩ := excludes_each h hs
  ⟨h1, h2, fun hy => let ⟨b, hb, hy⟩ := yes_iff.mp hy; h3 b hb hy⟩

end Checks

end Cleap.Bridge.M178Ways
