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

Nothing here bounds running time by fuel (H9).
-/

namespace Cleap.Bridge

namespace ReadSetTerm

open KicsLean (Valuation ID Supply)
open PVal PairComplete PairRec AllocRec ReachSupp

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

end ReadSetTerm

end Cleap.Bridge
