import Cleap.Bridge.ReachSupp
import Cleap.Bridge.AllocRec

/-!
# Cleap.Bridge.ReadSetTerm: read sets bounded by term, fuel and supply (step V10.4)

doc/TASK-V10.md H7, L7, L8. Step V8's rule `CmpF.recNatS` asks a read set `W n s` indexed by fuel
and supply, for a class of scrutinees closed under selection; its instance is the class of holes
over inherited roots (`AllocRec.HoleIn`). Two things stop a larger class (REPORT-V8 F7):

* `Supp` reads unreachable alternatives, so a choice whose out-of-range alternatives are numerals
  of every size has **no** finite read set, even at one fuel (L8, `tailT_no_read_set`);
* a successor costs no fuel, so one fuel admits numerals of every depth, and no read set that
  ignores the term bounds them (H7).

So the read set here, `wT n s t`, is indexed by the **term** as well, and support is reachable
support (`ReachSupp.SuppR`). For `addC`'s step (`AllocRec.stC`) and every scrutinee of the class
`ScrutR R` (guard-free; every in-range alternative and every hole reads `R`), the recursion at
fuel `n` and supply `s` is reachably supported by `wT n s t ++ R` (L7, `suppR_wT`). The read set
of a successor is the step site at `s` and the read set of the predecessor at `0 :: s`; of a hole,
step V8's `allocs n s`; of a choice, the union over its **in-range** alternatives.

The witness, `tailT`, is outside step V8's class: a choice whose one reachable alternative is a hole
over an inherited root, and whose unreachable alternatives are the numerals `1, 2, …`.

Step V12 (doc/TASK-V12.md T5): the recursion rule on reachable support (`AllocRec.CmpFR.recNatS`)
applied to `addC x x` over a scrutinee of the class (`addCxx_cmpFR`), for `tailT` (where step V8's
form has no instance, `t5_full_refused`) and for `tailF`, whose tail fails (both forms apply).

Nothing here bounds running time by fuel (H9).
-/

namespace Cleap.Bridge

namespace ReadSetTerm

open KicsLean (Valuation ID Supply)
open PVal PairComplete PairRec AllocRec ReachSupp
open KicsLean.N.L (Approx)

/-- The scrutinee class: guard-free terms whose in-range alternatives and holes read `R`. -/
inductive ScrutR (R : List (List Nat)) : KicsLean.N.L → Prop
  | zero : ScrutR R .zero
  | succ {x : KicsLean.N.L} : ScrutR R x → ScrutR R (.succ x)
  | choice {i : ID} {ars : List Nat} {alts : Nat → KicsLean.N.L} :
      rootOf i ∈ R → (∀ k, k < ars.length → ScrutR R (alts k)) → ScrutR R (.choice i ars alts)
  | fail : ScrutR R .fail
  | hole {i : ID} : rootOf i ∈ R → ScrutR R (.hole i)
  | cut : ScrutR R .cut

/-- **H7, the read set of `addC`'s recursion over a term `t` at fuel `n` and supply `s`**: indexed
by the term, the fuel and the supply. Finite by construction (a list). -/
def wT (n : Nat) : Supply → KicsLean.N.L → List (List Nat)
  | s, .succ p => (1 :: s) :: wT n (0 :: s) p
  | s, .choice _ ars alts => (List.range ars.length).flatMap fun k => wT n s (alts k)
  | s, .hole _ => allocs n s
  | _, _ => []

/-- `wT` lies in the region of its supply. -/
theorem wT_reg (n : Nat) : ∀ (s : Supply) (t : KicsLean.N.L) (c : List Nat), c ∈ wT n s t → s <:+ c
  | s, .succ p, c, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact List.suffix_cons 1 s
    · exact (List.suffix_cons 0 s).trans (wT_reg n (0 :: s) p c h)
  | s, .choice _ ars alts, c, h => by
    obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp h
    exact wT_reg n s (alts k) c hk
  | s, .hole _, c, h => allocs_reg n s c h
  | _, .zero, _, h => nomatch h
  | _, .fail, _, h => nomatch h
  | _, .cut, _, h => nomatch h
  | _, .guard _ _ _, _, h => nomatch h

theorem recLS_fail (tz : Nat → KicsLean.N.L) (st : StepS) (n : Nat) (s : Supply) :
    recLS tz st n s .fail = .fail := by cases n <;> rfl

theorem recLS_cut (tz : Nat → KicsLean.N.L) (st : StepS) (n : Nat) (s : Supply) :
    recLS tz st n s .cut = .cut := by cases n <;> rfl

/-- **L7, in general.** For `addC`'s step and every scrutinee of the class, the recursion at fuel
`n` and supply `s` is reachably supported by any list holding the term's read set `wT n s t` and
the inherited roots `R`. -/
theorem suppR_wT {R : List (List Nat)} {tz : Nat → KicsLean.N.L} (hzs : ∀ n, Supp R (tz n))
    (n : Nat) : ∀ {t : KicsLean.N.L}, ScrutR R t → ∀ (s : Supply) (L : List (List Nat)),
      (∀ c ∈ wT n s t, c ∈ L) → (∀ c ∈ R, c ∈ L) → SuppR L (recLS tz stC n s t)
  | _, .zero, s, L, _, hR => by
    rw [recLS_zero]; exact Supp.toR (Supp.sub hR (hzs n))
  | .succ p, .succ hp, s, L, hW, hR => by
    rw [recLS_succ]
    refine .choice (hW _ List.mem_cons_self) fun k hk => ?_
    match k, hk with
    | 0, _ => exact .succ (suppR_wT hzs n hp (0 :: s) L
        (fun c hc => hW c (List.mem_cons_of_mem _ hc)) hR)
    | 1, _ => exact .zero
  | .choice _ ars alts, .choice hi ha, s, L, hW, hR =>
    SuppR.recLS_choice tz stC n s (hR _ hi) fun k hk =>
      suppR_wT hzs n (ha k hk) s L
        (fun c hc => hW c (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, hc⟩)) hR
  | _, .fail, s, _, _, _ => by rw [recLS_fail]; exact .fail
  | .hole i, .hole hi, s, L, hW, hR => by
    have h := supp_allocs (R := L) (tz := tz) (fun n => Supp.sub hR (hzs n)) n s i (hR _ hi)
    refine Supp.toR (Supp.sub (fun c hc => ?_) h)
    rcases List.mem_append.mp hc with hc | hc
    · exact hW c hc
    · exact hc
  | _, .cut, s, _, _, _ => by rw [recLS_cut]; exact .cut

/-- L7 with the read set itself: `wT n s t ++ R`. -/
theorem suppR_wT_append {R : List (List Nat)} {tz : Nat → KicsLean.N.L}
    (hzs : ∀ n, Supp R (tz n)) (n : Nat) (s : Supply) {t : KicsLean.N.L} (ht : ScrutR R t) :
    SuppR (wT n s t ++ R) (recLS tz stC n s t) :=
  suppR_wT hzs n ht s _ (fun _ hc => List.mem_append_left _ hc)
    (fun _ hc => List.mem_append_right _ hc)

/-! ## The witness: a choice with an unbounded unreachable tail -/

/-- The numeral `k`. -/
def lit : Nat → KicsLean.N.L
  | 0 => .zero
  | k + 1 => .succ (lit k)

/-- **The witness.** A choice at the inherited root `[2]` with **one** alternative (`ars = [0]`):
the hole over the inherited root `[0]`. Its out-of-range alternatives are the numerals
`1, 2, 3, …`, which no decision selects. Not a hole: outside step V8's class `HoleIn`. -/
def tailT : KicsLean.N.L :=
  .choice (.prog [2]) [0] fun
    | 0 => .hole (.prog [0])
    | k + 1 => lit (k + 1)

/-- The inherited roots. -/
def tailR : List (List Nat) := [[2], [0]]

theorem tailT_scrut : ScrutR tailR tailT :=
  .choice (by decide) fun k hk => by
    match k, hk with
    | 0, _ => exact .hole (by decide)

theorem tailT_not_holeIn : ¬ HoleIn tailR tailT := fun ⟨_, h, _⟩ => nomatch h

/-- The read set of the witness at fuel `n` and supply `s`: the hole's, `allocs n s`. -/
theorem wT_tailT (n : Nat) (s : Supply) : wT n s tailT = allocs n s := by
  simp [wT, tailT]

/-- **L7 for the witness.** At every fuel `n` and supply `s`, `addC`'s recursion over `tailT`
has the finite reachable read set `allocs n s ++ [[2], [0]]`: bounded by the term (only the
in-range alternative counts), the fuel and the supply. -/
theorem tailT_read_set {tz : Nat → KicsLean.N.L} (hzs : ∀ n, Supp tailR (tz n)) (n : Nat)
    (s : Supply) : SuppR (allocs n s ++ tailR) (recLS tz stC n s tailT) := by
  have h := suppR_wT_append hzs n s tailT_scrut
  rwa [wT_tailT] at h

/-! ## L8: under `Supp`, no finite read set at one fuel -/

/-- Supporting `addC`'s recursion over the numeral `m` at supply `s` takes the step sites of the
first `m` levels below `s`, at **any** fuel: a successor costs no fuel. -/
theorem supp_lit_deep {L : List (List Nat)} {tz : Nat → KicsLean.N.L} (n : Nat) :
    ∀ (m : Nat) (s : Supply), Supp L (recLS tz stC n s (lit m)) →
      ∀ d, d < m → (1 :: deep d s) ∈ L
  | 0, _, _, _, hd => absurd hd (Nat.not_lt_zero _)
  | m + 1, s, h, d, hd => by
    rw [lit, recLS_succ] at h
    cases h with
    | choice hc ha =>
      cases d with
      | zero => exact hc
      | succ d =>
        have h0 := ha 0
        cases h0 with
        | succ h1 => exact supp_lit_deep n m (0 :: s) h1 d (Nat.lt_of_succ_lt_succ hd)

/-- **L8. The witness under `Supp` has no finite read set, at any single fuel**: every list
supporting the recursion misses some step site, which the unreachable numeral alternatives read. -/
theorem tailT_no_read_set (tz : Nat → KicsLean.N.L) (n : Nat) (s : Supply)
    (L : List (List Nat)) : ¬ Supp L (recLS tz stC n s tailT) := by
  intro h
  rw [tailT, recLS_choice] at h
  cases h with
  | choice _ ha =>
    let N := (L.map List.length).sum
    have hk := ha (N + 1)
    have hm := supp_lit_deep n (N + 1) s hk N (Nat.lt_succ_self N)
    have := length_le_sum hm
    rw [List.length_cons, deep_length] at this
    omega

/-- L8 in the form `CmpF.recNatS`'s `hW` would need at fuel 0: no read set at all. -/
theorem tailT_no_W (tz : Nat → KicsLean.N.L) (s : Supply) :
    ¬ ∃ W : List (List Nat), Supp (W ++ tailR) (recLS tz stC 0 s tailT) :=
  fun ⟨W, h⟩ => tailT_no_read_set tz 0 s (W ++ tailR) h


/-! ## V12.4 on instances: the separating case and a tail that fails (doc/TASK-V12.md T5)

`addC x x` (`AllocRec.addCxx`) with `x` bound to a scrutinee `t` of the class `ScrutR R`. On
reachable support the recursion rule applies with the read set `wT n s x` (A4,
`addCxx_cmpFR`). For `tailT`, whose out-of-range alternatives are numerals of every size, no read
set gives full support (`tailT_no_read_set`), so step V8's form has no instance (`t5_full_refused`).
For `tailF`, whose out-of-range alternatives fail, both forms apply and agree (`t5_tailF_*`). -/

section V12

open Cleap.Source (Tm Var)
open PairCompleteF

/-- The class is closed under selection. -/
theorem ScrutR.csel {R : List (List Nat)} {σ : Valuation} :
    ∀ {t p : KicsLean.N.L}, ScrutR R t → csel σ t = some (some p) → ScrutR R p
  | _, _, .zero, h => nomatch h
  | _, _, .succ hx, h => by cases h; exact hx
  | .choice i ars alts, _, .choice _ ha, h => by
    rw [csel.eq_3] at h
    cases hc : KicsLean.choose σ i ars with
    | none => rw [hc] at h; cases h
    | some k => rw [hc] at h; exact ScrutR.csel (ha k (choose_lt hc)) h
  | _, _, .fail, h => nomatch h
  | .hole i, _, .hole hi, h => by
    obtain ⟨_, _, rfl⟩ := csel_hole_succ h
    exact .hole hi
  | _, _, .cut, h => nomatch h

/-- A scrutinee of the class has reachable support. -/
theorem ScrutR.suppR {R : List (List Nat)} : ∀ {t : KicsLean.N.L}, ScrutR R t → SuppR R t
  | _, .zero => .zero
  | _, .succ h => .succ h.suppR
  | _, .choice hi ha => .choice hi fun k hk => (ha k hk).suppR
  | _, .fail => .fail
  | _, .hole hi => .hole hi
  | _, .cut => .cut

/-- **A4 on `addC x x`.** For every scrutinee `t` of the class whose zero-branch reading is
supported, `addC x x` with `x := t` is complete for its lift on **reachable** environments, by
`CmpFR.recNatS` with the term-indexed read set `wT`. -/
theorem addCxx_cmpFR {R : List (List Nat)} {t : KicsLean.N.L} (hR : Fresh [1] R) (ht : ScrutR R t)
    (hzs : Supp R t) :
    CmpFR allocCtx R (.cons t .nil) addCxx fun n => recLS (fun _ => t) stC n [1] t :=
  CmpFR.recNatS (P := ScrutR R) (W := wT) [1] hR (fun _ _ _ hx h => hx.csel h)
    (fun _ hx => hx.suppR) (fun n s _ hx => suppR_wT_append (fun _ => hzs) n s hx) wT_reg
    (CmpG.var .here) (fun _ => ht) (CmpG.toF (n := 0) (CmpG.var .here)) (fun _ => Approx.refl _)
    (fun _ hs _ _ _ hZ => CmpG.toF (n := 0) (CmpG.choice (allocCtx_branch hs)
      (fun hc => hZ _ hc (List.suffix_refl _)) (CmpG.succ (CmpG.var .here)) CmpG.nzero))
    stC_mono

theorem fresh_tailR : Fresh [1] tailR := by
  intro c hc h
  simp only [tailR, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact absurd h (by decide)

theorem lit_supp {R : List (List Nat)} : ∀ k, Supp R (lit k)
  | 0 => .zero
  | k + 1 => .succ (lit_supp k)

theorem tailT_supp : Supp tailR tailT :=
  .choice (by decide) fun
    | 0 => .hole (by decide)
    | k + 1 => lit_supp (k + 1)

/-- **T5, the separating case, on reachable support.** A4 applies to `addC x x` over `tailT`. -/
theorem t5_tailT_reach :
    CmpFR allocCtx tailR (.cons tailT .nil) addCxx fun n => recLS (fun _ => tailT) stC n [1] tailT :=
  addCxx_cmpFR fresh_tailR tailT_scrut tailT_supp

/-- **T5, the separating case, under full support.** Step V8's form asks a read set `W n s`
with full support of the recursion over every scrutinee of its class; for a class holding `tailT`
there is none, at any fuel (L8). -/
theorem t5_full_refused (tz : Nat → KicsLean.N.L) :
    ¬ ∃ W : Nat → Supply → List (List Nat), ∀ n s x, x = tailT →
      Supp (W n s ++ tailR) (recLS tz stC n s x) :=
  fun ⟨_, h⟩ => tailT_no_read_set tz 0 [1] _ (h 0 [1] tailT rfl)

/-- A choice like `tailT` whose out-of-range alternatives **fail**: `TailFail` holds. -/
def tailF : KicsLean.N.L :=
  .choice (.prog [2]) [0] fun
    | 0 => .hole (.prog [0])
    | _ + 1 => .fail

theorem tailF_tailFail : TailFail tailF :=
  .choice (fun k hk => match k, hk with | 0, _ => .hole) fun
    | 0, h => absurd h (by decide)
    | _ + 1, _ => rfl

theorem tailF_scrut : ScrutR tailR tailF :=
  .choice (by decide) fun k hk => match k, hk with | 0, _ => .hole (by decide)

theorem tailF_supp : Supp tailR tailF :=
  .choice (by decide) fun
    | 0 => .hole (by decide)
    | _ + 1 => .fail

/-- `tailF`'s term-indexed read set is the hole's, `allocs n s`. -/
theorem wT_tailF (n : Nat) (s : Supply) : wT n s tailF = allocs n s := by
  simp [wT, tailF]

/-- **T5, a tail that fails, on reachable support.** -/
theorem t5_tailF_reach :
    CmpFR allocCtx tailR (.cons tailF .nil) addCxx fun n => recLS (fun _ => tailF) stC n [1] tailF :=
  addCxx_cmpFR fresh_tailR tailF_scrut tailF_supp

/-- The class of step V8's form for `tailF`: `tailF` itself and the holes over `[0]`. -/
def TailFClass (x : KicsLean.N.L) : Prop := x = tailF ∨ HoleIn [[0]] x

theorem supp_recLS_tailF (n : Nat) (s : Supply) :
    Supp (allocs n s ++ tailR) (recLS (fun _ => tailF) stC n s tailF) := by
  have hzs : ∀ n : Nat, Supp tailR ((fun (_ : Nat) => tailF) n) := fun _ => tailF_supp
  rw [tailF, recLS_choice]
  refine .choice (List.mem_append_right _ (by decide)) fun
    | 0 => supp_allocs hzs n s (.prog [0]) (by decide)
    | _ + 1 => by rw [recLS_fail]; exact .fail

/-- **T5, a tail that fails, under full support.** Step V8's form applies to `tailF`, with the
read set `allocs n s` that ignores the term. -/
theorem t5_tailF_full :
    CmpF allocCtx tailR (.cons tailF .nil) addCxx fun n => recLS (fun _ => tailF) stC n [1] tailF := by
  refine CmpF.recNatS (P := TailFClass) (W := allocs) [1] fresh_tailR ?_ ?_ ?_ allocs_reg
    (Cmp.var .here) (fun _ => .inl rfl) (Cmp.toF (n := 0) (Cmp.var .here)) (fun _ => Approx.refl _)
    (fun s hs _ _ _ hZ => Cmp.toF (n := 0) (Cmp.choice (allocCtx_branch hs)
      (fun hc => hZ _ hc (List.suffix_refl _)) (Cmp.succ (Cmp.var .here)) Cmp.nzero)) stC_mono
  · rintro σ x p (rfl | hx) h
    · exact .inr (holeIn_sel σ _ p ⟨_, rfl, List.mem_singleton_self _⟩ (by
        rw [tailF, csel.eq_3] at h
        cases hc : KicsLean.choose σ (.prog [2]) [0] with
        | none => rw [hc] at h; cases h
        | some k =>
          rw [hc] at h
          have := choose_lt hc
          match k, this with
          | 0, _ => exact h))
    · exact .inr (holeIn_sel σ x p hx h)
  · rintro x (rfl | ⟨i, rfl, hi⟩)
    · exact tailF_supp
    · exact .hole (by simp only [tailR, List.mem_cons]; simp at hi; exact .inr (.inl hi))
  · rintro n s x (rfl | ⟨i, rfl, hi⟩)
    · exact supp_recLS_tailF n s
    · exact supp_allocs (fun _ => tailF_supp) n s i
        (by simp only [tailR, List.mem_cons]; simp at hi; exact .inr (.inl hi))

/-- **T5, the two forms agree on `tailF`.** The reachable form gives the full one (Z4), which is
the statement `t5_tailF_full` proves directly; on `tailF` the two supports coincide
(`supp_iff_suppR`, by `TailFail`) and so do the two read sets. -/
theorem t5_tailF_agree :
    CmpFR.toF t5_tailF_reach = t5_tailF_full ∧ (Supp tailR tailF ↔ SuppR tailR tailF) ∧
      ∀ n s, wT n s tailF = allocs n s :=
  ⟨rfl, supp_iff_suppR tailF_tailFail, wT_tailF⟩

end V12

end ReadSetTerm

end Cleap.Bridge
