import Cleap.Meta.PairTarget
import Cleap.Bridge.Regions
import Cleap.Bridge.ReadSetTerm
import Cleap.Bridge.V8Tests
import Cleap.Tests.Basic

/-!
# Cleap.Bridge.V10Tests: L1, L2 and tests M1–M7 of step V10

doc/TASK-V10.md.

* **L1**: `#logic_rec_supply` emits, by a generated proof (`Cleap.Meta.PairGen.recToRefS`), the
  equation between the generated lift and the model `recLS`, for `addC` (step V7's allocating
  recursion) and `addTwo` (the recursion of step V8's two-branch step `stTwo`).
* **L2**: step V8's pairing of `allocHaz`, restated at the **actual** lift `allocHaz.L`, through L1.
* **M1**–**M7** as the brief lists them; each checks decisions one by one, at named sites.
* Step V12 (doc/TASK-V12.md): T1–T3 (parents and calls, with the walker `callSitesOf`), T4 (M6's
  refusal of `addD`), T5 (`t5_separating`, `t5_tail_fails`), A2 and A5 on instances, axiom pins.
* Steps V13, V15 and V16 (doc/TASK-V13.md, doc/TASK-V15.md, doc/TASK-V16.md): sections at the end.
-/

namespace Cleap.Bridge.V10Tests

open Cleap.Source (Val Derives Env Le)
open KicsLean (Valuation GTerm ID Supply)
open KicsLean.N.L (Approx)
open Cleap.Std (N)
open Cleap.Std (val)
open PVal PairComplete PairCompleteF PairRec AllocRec StableIdentity ReachSupp ReadSetTerm
open Cleap.Bridge.V8Tests (obs stTwo dec)

/-! ## L1: the generated lift is the model -/

/--
info: Cleap.Bridge.V7Tests.addC.toRef_recS
-/
#guard_msgs in
#logic_rec_supply V7Tests.addC

/-- **L1 for `addC`**: at every fuel, supply and arguments, the generated lift is `recLS` with
the generated step, which is step V8's `stC` (`addC`'s step drawn at `site 1 s`). -/
theorem addC_is_model (n : Nat) (s : Supply) (a b : N.L) :
    (V7Tests.addC.L n s a b).toRef = recLS (fun _ => b.toRef) stC n s a.toRef :=
  V7Tests.addC.toRef_recS n s a b

/-- The recursion of step V8's `stTwo`, `(r + 1) <|> (r + 2)`, as a surface function: both
branches read one recursive result, bound once. -/
@[logic] def addTwo : N → N → N
  | .zero, y => y
  | .succ x, y =>
    let r := addTwo x y
    N.succ r <|> N.succ (N.succ r)

/--
info: Cleap.Bridge.V10Tests.addTwo.toRef_recS
-/
#guard_msgs in
#logic_rec_supply addTwo

/-- **L1 for `stTwo`'s recursion**: the generated lift of `addTwo` is `recLS` at `stTwo`. -/
theorem addTwo_is_model (n : Nat) (s : Supply) (a b : N.L) :
    (addTwo.L n s a b).toRef = recLS (fun _ => b.toRef) stTwo n s a.toRef :=
  addTwo.toRef_recS n s a b

/-! ## L2: `allocHaz` paired at its actual lift -/

run_meta discard <| Cleap.Meta.PairGen.caseToRef ``V7Tests.allocHaz.M1.L

/-- The actual lift of `allocHaz`, through `toRef`, is step V8's hand-written `allocHazP`: L1 for
the recursion, the generated case form for the match. -/
theorem allocHaz_toRef (n : Nat) (s : Supply) : (V7Tests.allocHaz.L n s).toRef = allocHazP n s := by
  show (V7Tests.allocHaz.M1.L n _ _ _).toRef = _
  rw [V7Tests.allocHaz.M1.toRef_case, V7Tests.addC.toRef_recS]
  simp only [N.L.toRef_ofRef]; rfl

/-- `allocHaz`'s source, as the reader extracts it, is step V8's `allocHazSrc`. -/
theorem allocHaz_source : source% V7Tests.allocHaz = allocHazSrc := rfl

/-- **L2. `allocHaz` is paired at its actual lift**: no model in the statement. The source the
reader extracts has, at the source level, exactly the answers of the generated lift's runs. -/
theorem allocHaz_paired_actual :
    AtomPaired.SourceLevelA allocCtx (source% V7Tests.allocHaz) AtomPaired.encNat
      fun n s => (V7Tests.allocHaz.L n s).toRef := by
  have e : (fun n s => (V7Tests.allocHaz.L n s).toRef) = allocHazP := by
    funext n s; exact allocHaz_toRef n s
  rw [e]
  exact allocHazV8_paired

/-! ## L3 and L4 on instances (`Cleap.Bridge.Regions`) -/

section RegionInstances

open Regions
open AllocRec (deep)

/-- `allocHaz`'s regions at the root supply: the unknown owns `[0]` (a number; its narrowings
keep its root), the recursion owns `[1]` (branch sites). -/
def allocRegions : List Entry :=
  [{ owner := 0, suffix := [0], site := .data .nat }, { owner := 1, suffix := [1], site := .branch }]

/-- **L3 for `allocHaz`.** Every site its lift exposes at any fuel lies in one of the two
regions, typed as the site requires: the unknown's narrowing a number with arities `[0, 1]`, a
step site a branch site with `[0, 0]`. -/
theorem allocT_region_typed (m : Nat) {j : ID} {bs : List Nat} (h : Exposes (allocT m []) j bs) :
    (regionCtx allocRegions (rootOf j) = some (.data .nat) ∧ bs = [0, 1]) ∨
      (regionCtx allocRegions (rootOf j) = some .branch ∧ bs = [0, 0]) := by
  rcases AllocRec.allocT_exposes_root (fun _ _ _ h => Exposes.not_hole h) m [1] _ h with
    ⟨hr, hb⟩ | ⟨k, hr, hb⟩
  · exact .inl ⟨by rw [hr]; rfl, hb⟩
  · refine .inr ⟨?_, hb⟩
    rw [hr]
    have h1 : [1] <:+ (1 :: deep k [1]) := (deep_suffix k [1]).trans (List.suffix_cons 1 _)
    have h0 : ¬ [0] <:+ (1 :: deep k [1]) := by
      intro h0
      obtain ⟨t, ht⟩ := h0
      have : (t ++ [0]).getLast? = (1 :: deep k [1]).getLast? := by rw [ht]
      rw [List.getLast?_append] at this
      have e2 := List.getLast?_concat (l := t) (a := (0 : Nat))
      have hd : (1 :: deep k [1]).getLast? = some 1 := by
        obtain ⟨u, hu⟩ := h1
        rw [← hu, List.getLast?_append]; simp
      rw [hd] at this; simp at this
    show Option.map Entry.site (innermost allocRegions _) = _
    simp only [allocRegions, innermost, ite_eq_right h0, ite_eq_left h1]; rfl

theorem allocT_regions (m : Nat) (j : ID) (bs : List Nat) (h : Exposes (allocT m []) j bs) :
    ∃ e ∈ allocRegions, e.suffix <:+ rootOf j := by
  have := allocT_region_typed m h
  rcases this with ⟨h', -⟩ | ⟨h', -⟩ <;>
    exact regionCtx_isSome.mp (by rw [h']; rfl)

/-- **L3, the contrast.** The roots read at fuel 1 (`allocs 1 [1]` and the unknown's) don't
include the step site first exposed at fuel 2, `[1, 0, 1]`; the region context types it. -/
theorem listCtx_misses :
    listCtx (allocs 1 [1] ++ [[0]]) .branch [1, 0, 1] = none ∧
      regionCtx allocRegions [1, 0, 1] = some .branch := by
  decide


/-- **L4, two owners refused**: a second owner claims `[1, 0, 1]`, inside the first owner's region
`[1]`, with no delegation from it: a fault, and the check names the site. -/
def clashing : List Entry :=
  [{ owner := 0, suffix := [1], site := .branch },
   { owner := 1, suffix := [1, 0, 1], site := .branch }]

theorem clashing_named :
    firstClash clashing = some (clashing[0], clashing[1], [1, 0, 1]) := by decide

/-- The same nesting, delegated, is accepted: the check tells delegation from a clash by the
parent link alone. -/
theorem delegated_ok :
    firstClash [{ owner := 0, suffix := [1], site := .branch },
      { owner := 1, suffix := [1, 0, 1], site := .branch, parent := some 0 }] = none := by decide

/-- **R4, strict nesting**: two entries with one suffix are a clash even with mutual parent
links and one sort, so typing never depends on list order and no delegation cycle passes. -/
theorem equal_suffix_refused :
    (firstClash [{ owner := 0, suffix := [1], site := .branch, parent := some 1 },
      { owner := 1, suffix := [1], site := .branch, parent := some 0 }]).isSome = true := by decide

/-- Owner uniqueness: a duplicated owner id is refused by `check`; the layout passes it. -/
theorem check_dup_owner :
    (check [{ owner := 0, suffix := [1], site := .branch },
      { owner := 0, suffix := [2], site := .branch }]).toBool = false ∧
      (check (layout [1] 3)).toBool = true := by decide

/-- L2's context (step V8's `allocCtx`) is contained in the region context: every path it types,
the region context types the same way. The region context also types the rest of `[0]`'s region,
which `allocCtx` leaves untyped; pairing under the region context is the next step's. -/
theorem allocCtx_le_regionCtx {c : List Nat} {t : KicsLean.Site} (h : allocCtx c = some t) :
    regionCtx allocRegions c = some t := by
  unfold allocCtx at h
  by_cases h0 : c = [0]
  · subst h0; rw [ite_eq_left rfl] at h; cases h; decide
  · rw [ite_eq_right h0] at h
    by_cases h1 : [1] <:+ c
    · rw [ite_eq_left h1] at h; cases h
      have hn : ¬ [0] <:+ c := by
        rintro ⟨u, hu⟩
        obtain ⟨v, hv⟩ := h1
        have := congrArg List.getLast? (hu.trans hv.symm)
        simp at this
      show Option.map Entry.site (innermost allocRegions _) = _
      simp only [allocRegions, innermost, ite_eq_right hn, ite_eq_left h1]; rfl
    · rw [ite_eq_right h1] at h; cases h

end RegionInstances

/-! ## M1: the swap, with the exchanged root inherited and private -/

/-- **M1 (a).** Step V8's swap still fails pairing, with `a` and `b` both inherited. -/
theorem m1_swap_fails :
    ¬ CmpF swapCtx swapR swapEnv swapSrc fun k => caseL k (swapTZ k) (swapTF k) (swapT k) :=
  swap_case_not_cmpF

/-- The swap of one root: at fuel 0 the scrutinee is `a`'s decision, from fuel 1 on `b`'s. -/
def privT : Nat → KicsLean.N.L
  | 0 => .choice (.prog a) [0, 0] num
  | _ + 1 => .choice (.prog b) [0, 0] num

/-- The environment reads `a` only. -/
def privEnv : TEnv [.nat] := .cons (privT 0) .nil

/-- Only `a` is inherited: `b` is private. -/
def privR : List (List Nat) := [a]

theorem choose_prog (r r' : List Nat → GTerm) (c c' : List Nat) (h : r c = r' c') :
    KicsLean.choose (val r) (.prog c) [0, 0] = KicsLean.choose (val r') (.prog c') [0, 0] := by
  show (if _ then _ else _) = (if _ then _ else _)
  simp only [val, h]
  rfl

theorem pval_num (σ : Valuation) {k : Nat} (hc : KicsLean.choose σ (.prog b) [0, 0] = some k) :
    pval σ (caseL 1 (swapTZ 1) (swapTF 1) (privT 1)) =
      pval σ (caseL 1 (swapTZ 1) (swapTF 1) (num k)) := by
  show pval σ (KicsLean.NonDet.choice _ _ _) = _
  rw [pval_choice_some σ _ hc]
  rfl

/-- **M1 (b). With the exchanged root private, the case pairs.** The final assignment sets the
private `b` to `a`'s decision; the inherited `a` is kept. -/
theorem m1_swap_private_pairs :
    CmpF swapCtx privR privEnv swapSrc fun k => caseL k (swapTZ k) (swapTF k) (privT k) := by
  intro _ r ρ v _ hρ hd
  let r' : List Nat → GTerm := fun c => if c = b then r a else r c
  have ha : AgreeOn privR r r' := by
    intro c hc
    rw [List.mem_singleton.mp hc]
    show r a = if a = b then r a else r a
    split <;> rfl
  refine ⟨1, r', rootsOK_swap _, ha, ?_⟩
  have hcb : KicsLean.choose (val r') (.prog b) [0, 0] = KicsLean.choose (val r) (.prog a) [0, 0] :=
    choose_prog r' r b a (by show (if b = b then r a else r b) = r a; rw [ite_eq_left rfl])
  have hu : ρ.get .here ⊑ pval (val r) (privT 0) := hρ _ .here
  rcases Derives.caseNat_iff.mp hd with rfl | ⟨hs, hz⟩ | ⟨u, hs, hf⟩
  · exact .bot
  · have h0 := Le.trans (Derives.var_iff.mp hs) hu
    rcases hc : KicsLean.choose (val r) (.prog a) [0, 0] with _ | k
    · have : pval (val r) (privT 0) = .bot := by
        show pval _ (KicsLean.N.L.choice _ _ _) = _
        rw [pval.eq_3, hc]
      rw [this] at h0; exact nomatch h0
    · have e0 : pval (val r) (privT 0) = pval (val r) (num k) := by
        show pval _ (KicsLean.NonDet.choice _ _ _) = _
        rw [pval_choice_some _ _ hc]
      rw [pval_num _ (hcb.trans hc)]
      rw [e0] at h0
      match k, h0 with
      | 0, _ => exact Le.trans (Derives.nzero_iff.mp hz) (Le.refl _)
      | 1, h0 => exact nomatch h0
      | _ + 2, h0 => exact nomatch h0
  · have h0 := Le.trans (Derives.var_iff.mp hs) hu
    rcases hc : KicsLean.choose (val r) (.prog a) [0, 0] with _ | k
    · have : pval (val r) (privT 0) = .bot := by
        show pval _ (KicsLean.N.L.choice _ _ _) = _
        rw [pval.eq_3, hc]
      rw [this] at h0; exact nomatch h0
    · have e0 : pval (val r) (privT 0) = pval (val r) (num k) := by
        show pval _ (KicsLean.NonDet.choice _ _ _) = _
        rw [pval_choice_some _ _ hc]
      rw [pval_num _ (hcb.trans hc)]
      rw [e0] at h0
      match k, h0 with
      | 0, h0 => exact nomatch h0
      | 1, _ =>
        rcases Derives.succ_iff.mp hf with rfl | ⟨v', rfl, hv'⟩
        · exact .bot
        · exact .succ (Derives.nzero_iff.mp hv')
      | _ + 2, h0 => exact nomatch h0

/-! ## M2: two independent calls of one allocating recursion -/

/-- The generated `addC 1 0` at the call's own supply `[j]` (site `j` of the root supply). -/
def call (j : Nat) : KicsLean.N.L := (V7Tests.addC.L 0 [j] (N.L.succ .zero) .zero).toRef

theorem call_model (j : Nat) : call j = recLS (fun _ => .zero) stC 0 [j] (.succ .zero) :=
  addC_is_model 0 [j] _ _

/-- The two calls' regions, owners `0` and `1`: disjoint, accepted by the overlap check. -/
def m2Regions : List Regions.Entry :=
  [{ owner := 0, suffix := [1], site := .branch }, { owner := 1, suffix := [2], site := .branch }]

theorem m2_regions_ok : Regions.firstClash m2Regions = none := by decide

/-- History `(d₁, d₂)`: `d₁` at the first call's step site `[1, 1]`, `d₂` at the second's
`[1, 2]`. -/
def hist2 (d₁ d₂ : Nat) : List Nat → GTerm := fun c =>
  if c = [1, 1] then dec d₁ else if c = [1, 2] then dec d₂ else dec 0

/-- **M2.** Four histories, four distinct observations: each call reads its own decision. -/
theorem m2_four_histories :
    (obs (pval (val (hist2 0 0)) (call 1)), obs (pval (val (hist2 0 0)) (call 2))) = (some 1, some 1) ∧
    (obs (pval (val (hist2 0 1)) (call 1)), obs (pval (val (hist2 0 1)) (call 2))) = (some 1, some 0) ∧
    (obs (pval (val (hist2 1 0)) (call 1)), obs (pval (val (hist2 1 0)) (call 2))) = (some 0, some 1) ∧
    (obs (pval (val (hist2 1 1)) (call 1)), obs (pval (val (hist2 1 1)) (call 2))) = (some 0, some 0) := by
  simp only [call_model]
  decide +kernel

/-! ## M3: one shared call, read twice -/

/-- **M3.** One identity: the result of `addC 1 0` read twice exposes one site, and under every
valuation only the diagonal is observed (step V8's `m2_sites`, `m2_diagonal`, over the same model
that L1 identifies with the generated lift). One region entry claims it. -/
theorem m3_shared : (V8Tests.sitesTo 10 V8Tests.m2T).eraseDups = [(.prog V8Tests.c₀, [0, 0])] ∧
    ∀ σ : Valuation, obs (pval σ V8Tests.m2T) = none ∨ obs (pval σ V8Tests.m2T) = some 0 ∨
      obs (pval σ V8Tests.m2T) = some 2 :=
  ⟨V8Tests.m2_sites, V8Tests.m2_diagonal⟩

theorem m3_one_region :
    Regions.firstClash [{ owner := 0, suffix := [1], site := .branch }] = none := by decide

/-! ## M4: a choice with an unbounded unreachable tail -/

/-- **M4.** L7 and L8 on `tailT`: a finite reachable read set at every fuel and supply; no read
set at all under `Supp`, at any fuel. -/
theorem m4_tail (n : Nat) (s : Supply) :
    SuppR (allocs n s ++ tailR) (recLS (fun _ => .zero) stC n s tailT) ∧
      ∀ L, ¬ Supp L (recLS (fun _ => .zero) stC n s tailT) :=
  ⟨tailT_read_set (fun _ => .zero) n s, tailT_no_read_set _ n s⟩

/-! ## M5: the emitter still refuses an allocating recursion -/

/-- A recursive scrutinee over `addTwo`. -/
@[logic] def twoHaz : N :=
  let x : N := free
  match addTwo x x with
  | .zero => N.zero
  | .succ p => p

/--
error: #logic_pairing: `Cleap.Bridge.V10Tests.addTwo.L` takes a supply (its step allocates): the table doesn't read a recursion that allocates (step V7 W8, Q25). The premise such a family would need, its support at every fuel (`hts` of `CmpF.caseRec`, `hzs`/`hfs` of `CmpF.recNat`), isn't generated for it
-/
#guard_msgs in
#logic_pairing twoHaz

/-! ## M6: the two limits, refused explicitly -/

/-- An allocating base case: the zero branch draws a choice from the supply. -/
@[logic] def addZ : N → N → N
  | .zero, _ => N.zero <|> N.succ N.zero
  | .succ x, y => N.succ (addZ x y) <|> N.zero

/--
error: #logic_pairing: `Cleap.Bridge.V10Tests.addZ.G`'s zero branch reads the supply: a base case that allocates is outside step V10's rule (H8; `recLS`'s zero branch takes no supply)
-/
#guard_msgs in
#logic_rec_supply addZ

/-- A step that calls the recursion twice: the two calls get `site 0 s` and `site 1 s`, the
choice `site 2 s`, a layout `recLS` doesn't model (REPORT-V10 F1). Binding the call once
(`addTwo`) gives step V8's layout. **T4 (step V12 Z5)**: the refusal names the restriction to one
syntactic recursive call. -/
@[logic] def addD : N → N → N
  | .zero, y => y
  | .succ x, y => N.succ (addD x y) <|> N.succ (N.succ (addD x y))

/--
error: #logic_pairing: `Cleap.Bridge.V10Tests.addD.G`'s step makes recursive calls at 2 supplies: `IsRecLS` is generated for one syntactic recursive call (step V12 Z5); a step with two or more calls is refused until its layout is modelled
-/
#guard_msgs in
#logic_rec_supply addD

/-- **M6 (a), a scrutinee with private roots.** The scrutinee `addC x x` of a nested allocating
recursion (`addC (addC x x) x`) reads a step site of its own region: it is not supported by the
inherited roots, which `CmpF.recNatS` asks of every scrutinee of its class (`hPR`). -/
theorem m6_private_scrutinee : ¬ Supp [[0]] (allocT 1 []) := by
  intro h
  have := (supp_step_inv (n := 0) (s := [1]) (i := .prog [0])
    (tz := fun _ => xHole []) h).1
  exact absurd this (by decide)

/-- The same, as the refusal of `CmpF.recNatS`'s premise for the class holding that scrutinee. -/
theorem m6_hPR_refused : ¬ ∀ x, x = allocT 1 [] → Supp [[0]] x :=
  fun h => m6_private_scrutinee (h _ rfl)

/-! ## M7: axioms -/

/-- info: 'Cleap.Bridge.PairRecGen.IsRecLS.toRef' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms PairRecGen.IsRecLS.toRef

/-- info: 'Cleap.Bridge.V7Tests.addC.toRef_recS' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms V7Tests.addC.toRef_recS

/-- info: 'Cleap.Bridge.V10Tests.addTwo.toRef_recS' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms addTwo.toRef_recS

/-- info: 'Cleap.Bridge.V10Tests.allocHaz_paired_actual' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms allocHaz_paired_actual

/-- info: 'Cleap.Bridge.Regions.typed_every_fuel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Regions.typed_every_fuel

/-- info: 'Cleap.Bridge.Regions.firstClash_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Regions.firstClash_none

/-- info: 'Cleap.Bridge.Regions.firstClash_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Regions.firstClash_some

/-- info: 'Cleap.Bridge.ReachSupp.supp_iff_suppR' does not depend on any axioms -/
#guard_msgs in #print axioms supp_iff_suppR

/-- info: 'Cleap.Bridge.ReachSupp.pval_agreeR' depends on axioms: [propext] -/
#guard_msgs in #print axioms pval_agreeR

/-- info: 'Cleap.Bridge.ReadSetTerm.suppR_wT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms suppR_wT

/-- info: 'Cleap.Bridge.ReadSetTerm.tailT_read_set' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tailT_read_set


/-! ## Step V12.2–V12.5: reachable support, the recursion rule, sort and owner (T4, T5, A2–A5) -/

section V12Reach

/-- **T5, the separating case.** On reachable support the recursion rule applies to `addC x x`
over `tailT` (A4); under full support no read set exists for it, at any fuel, so step V8's form
has no instance (L8). -/
theorem t5_separating :
    CmpFR allocCtx tailR (.cons tailT .nil) addCxx
        (fun n => recLS (fun _ => tailT) stC n [1] tailT) ∧
      ¬ ∃ W : Nat → Supply → List (List Nat), ∀ n s x, x = tailT →
        Supp (W n s ++ tailR) (recLS (fun _ => tailT) stC n s x) :=
  ⟨t5_tailT_reach, t5_full_refused _⟩

/-- **T5, a tail that fails.** On `tailF` (`TailFail`) both forms apply, the reachable form gives
the full one, and supports and read sets coincide. -/
theorem t5_tail_fails :
    CmpFR allocCtx tailR (.cons tailF .nil) addCxx
        (fun n => recLS (fun _ => tailF) stC n [1] tailF) ∧
      CmpF allocCtx tailR (.cons tailF .nil) addCxx
        (fun n => recLS (fun _ => tailF) stC n [1] tailF) ∧
      (Supp tailR tailF ↔ SuppR tailR tailF) ∧ ∀ n s, wT n s tailF = AllocRec.allocs n s :=
  ⟨t5_tailF_reach, t5_tailF_full, t5_tailF_agree.2⟩

/-- **A2 on an instance.** The environment binding `tailT` is reachably supported by `tailR`, so
agreeing assignments read it alike. -/
theorem a2_tailT {r r' : List Nat → GTerm} (h : AgreeOn tailR r r') :
    envOf (val r) (.cons tailT .nil) = envOf (val r') (.cons tailT .nil) :=
  envOf_agreeR h ⟨tailT_scrut.suppR, trivial⟩

/-- **A5 (Z6) on `allocHaz`.** Every site its lift exposes at any fuel has an owner in
`allocRegions`, the innermost region holding it, whose sort the context gives it: the unknown
(owner 0, a number) or the recursion (owner 1, branch sites). -/
theorem a5_allocT_owner (m : Nat) {j : ID} {bs : List Nat} (h : Exposes (allocT m []) j bs) :
    ∃ e ∈ allocRegions, e.suffix <:+ rootOf j ∧
      Regions.regionCtx allocRegions (rootOf j) = some e.site ∧
      ((e.owner = 0 ∧ e.site = .data .nat) ∨ (e.owner = 1 ∧ e.site = .branch)) := by
  obtain ⟨e, he, hs, hc, -⟩ := Regions.typed_every_fuel (fun m => allocT m [])
    (fun m j bs h => allocT_regions m j bs h) h
  refine ⟨e, he, hs, hc, ?_⟩
  simp only [allocRegions, List.mem_cons, List.not_mem_nil,
    or_false] at he
  rcases he with rfl | rfl
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

end V12Reach

/-! ## Step V12.1: parents and calls (doc/TASK-V12.md Z1, Z2, T1–T3) -/

section V12Regions

open Regions
open Lean Meta in
/-- A site digit that is a closed literal (a term with a bound variable, such as a `let`-bound
digit, is not one). -/
def litDigit (j : Expr) : MetaM (Option Nat) := do
  if j.hasLooseBVars || j.hasFVar then return none
  return (← whnf j).rawNatLit?

open Lean Meta in
/-- The path of `e` below the level's supply `s`: `s` is `[]`, `site j t` is `j ::` the path of
`t`. `none` when `e` is not built from `s` by sites. -/
def sitePath (s : Expr) : Expr → MetaM (Option (List Nat))
  | e@(.app (.app (.const n _) j) t) => do
    if e == s then return some []
    if n != ``Cleap.Supply.site then return none
    let some d ← litDigit j |
      throwError "a site whose digit is not a literal: its path cannot be determined, refused"
    let some p ← sitePath s t |
      throwError "a site of a supply not built from the level's: refused"
    return some (d :: p)
  | e => return if e == s then some [] else none

/-- Whether `e` uses the level's supply `s`: mentions it, or a `site`/`idAt` built in it. -/
def usesSupply (s e : Lean.Expr) : Bool :=
  e.containsFVar s.fvarId! || (e.find? fun x => x.isAppOfArity ``Cleap.Supply.site 2 ||
    x.isAppOfArity ``Cleap.Supply.idAt 2).isSome

/-- `usesSupply` after replacing the local definitions in `e` by their values: a supply stored in a
local binding (`let box := (s, ()); … box.1`) is still a use of `s`. -/
def usesSupplyM (s e : Lean.Expr) : Lean.Meta.MetaM Bool := do
  return usesSupply s (← Lean.Meta.zetaReduce e)

open Lean Meta in
/-- One pass of the walker (step V13, G3–G5), by structural recursion on the term, numbering
occurrences: every application node `f a` whose argument `a` is a sub-supply `site … s` of the
level's supply is a delegation (to the level itself when the head is `G`, to the named function
when the head is another constant, to a higher-order parameter when the head is one of the
equation's variables); every `idAt j t` with `t` built from `s` is a local allocation at
`j :: path t`. The supply primitives `site` and `idAt` are not callees, and a recognised supply
path is not searched again. A sub-supply handed to anything else is refused, not classified.
Supply aliases (`have t := site 0 s`) are substituted first (`zetaSupplies`). A bound function
that captures the supply or a sub-supply (`let g := k (site 0 s)`, `let g := k s`) is refused:
binding a function, unlike binding a call's result, does not share its later calls; so is a
callback (any function-typed argument, a lambda or a callee applied to some arguments) that uses
the supply or a sub-supply passed to anything but a choice, a match or a registered narrowing, which
may call it more than once. Each occurrence is its own identity: the walker reads the body before
inlining (`G.eq_def`), where a call bound by `let`/`have` occurs once.

**Scope.** This is a test oracle, not a decision procedure over arbitrary Lean: its domain is the
bodies the lifter generates and the mutants named in this file's section V13. Its refusals are
conservative limits of that domain (REPORT-V13 F1). -/
def summaryGo (G : Name) (s : Expr) (params : Array (Expr × Option String)) :
    Nat → Expr → Array Use → MetaM (Array Use)
  | 0, _, _ => throwError "the body is nested deeper than the walker's bound: refused"
  | fuel + 1, e@(.app f a), acc => do
    if let .lam _ t _ _ := f then
      if (← usesSupplyM s a) && (← whnf t).isForall then
        throwError "a function capturing the supply or a sub-supply is bound: its later calls would \
          not share results, so the shape is refused"
      if ← isDefEq t (mkConst ``KicsLean.Supply) then
        throwError "a supply bound by a beta-redex survives alias substitution, so its uses are not \
          modelled: refused"
      -- otherwise walk the redex as the binding it is, so its body sees the bound value
      if let .lam n _ b _ := f then
        return ← summaryGo G s params fuel (.letE n t a b false) acc
    let mut acc := acc
    let head := e.getAppFn
    -- a callback that uses the supply or a sub-supply may be called any number of times by its callee: only a
    -- choice (one alternative per path), a match (one arm) and a lifted type's registered narrowing
    -- (one alternative per path; `narrow i (k s y)` in a hole arm) are modelled
    if (← usesSupplyM s a) && (← whnf (← inferType a)).isForall then
      let ok ← match head with
        | .const n _ => do
          let narrowing := match Cleap.Meta.findIn Cleap.Meta.liftedTypeExt (← getEnv) n.getPrefix.getPrefix with
            | some info => info.narrow == n
            | none => false
          pure (n == ``Cleap.choice2 || n == ``KicsLean.NonDet.choice || narrowing || (← isMatcher n))
        | _ => pure false
      unless ok do
        throwError "a callback that uses the supply is passed to `{head}`, whose calls of it are \
          not modelled: refused"
    let prim := head.isConstOf ``Cleap.Supply.site || head.isConstOf ``Cleap.Supply.idAt
    let ap ← sitePath s a
    -- every supply built from the level's and handed to anything must have a determined path: a
    -- supply computed some other way (`k (supplyId s) x`) would hide which region its consumer
    -- reaches (`Supply` is `List Nat`, so the test needs the use of `s`, not the type alone)
    if ap.isNone && (← usesSupplyM s a) && (← isDefEq (← inferType a) (mkConst ``KicsLean.Supply)) then
      throwError "a supply whose path below the level's cannot be determined is handed to `{head}`: \
        refused"
    if let some p := ap then
      if !prim then
        -- the level itself (or its continuation) at its own supply is the same invocation
        let kind? : Option UseKind ← match head with
          | .const n _ =>
            pure (if n == G then (if p.isEmpty then none else some (.delegate .self))
              else some (.delegate (.fn n.toString)))
          | h@(.fvar _) => match params.find? (·.1 == h) with
            | some (_, some k) => pure (some (.delegate (.param k)))
            | some (_, none) => pure (if p.isEmpty then none else some (.delegate .self))
            | none => throwError "the supply {p} is handed to `{h}`: unclassified"
          | h => throwError "the supply {p} is handed to `{h}`: unclassified"
        if let some kind := kind? then acc := acc.push { ident := [acc.size], path := p, kind }
    if e.isAppOfArity ``Cleap.Supply.idAt 2 then
      let some d ← litDigit f.appArg! |
        throwError "an allocation whose digit is not a literal: its path cannot be determined, refused"
      let some p := ap | throwError "an allocation at a supply not built from the level's: refused"
      acc := acc.push { ident := [acc.size], path := d :: p, kind := .alloc }
    let acc' ← summaryGo G s params fuel f acc
    -- a recognised supply path is not searched again for delegations
    if ap.isSome then return acc' else summaryGo G s params fuel a acc'
  | fuel + 1, .lam n t b bi, acc => do
    let acc ← summaryGo G s params fuel t acc
    withLocalDecl n bi t fun x => summaryGo G s params fuel (b.instantiate1 x) acc
  | fuel + 1, .forallE n t b bi, acc => do
    let acc ← summaryGo G s params fuel t acc
    withLocalDecl n bi t fun x => summaryGo G s params fuel (b.instantiate1 x) acc
  | fuel + 1, .letE n t v b _, acc => do
    if (← usesSupplyM s v) && (← whnf t).isForall then
      throwError "a function capturing the supply or a sub-supply is bound by `let`: its later calls \
        would not share results, so the shape is refused"
    if ← isDefEq t (mkConst ``KicsLean.Supply) then
      throwError "a supply bound by `let` survives alias substitution, so its uses are not \
        modelled: refused"
    let acc ← summaryGo G s params fuel v (← summaryGo G s params fuel t acc)
    withLetDecl n t v fun x => summaryGo G s params fuel (b.instantiate1 x) acc
  | fuel + 1, .mdata _ e, acc => summaryGo G s params fuel e acc
  | fuel + 1, .proj _ _ e, acc => summaryGo G s params fuel e acc
  | _ + 1, _, acc => return acc

open Lean Meta in
/-- **The walker (G3, G4).** The summary of a level `G` whose supply is its argument number `sup`,
read from its unfolding equation `G.eq_def`: the body Lean records before compiling the recursion,
where a `let`/`have` still binds a shared call once (the equation lemmas inline it). The argument
number `cont` is the level's continuation (the next fuel level of the same recursion, `none` for a
level that has none). A callee handed the whole supply is a delegation of `[]`, which meets every
other use; the level itself or its continuation at its own supply is the same invocation.

**A test instrument** (step V17, acceptance 2): the emitted records (`#logic_summary`) are the
summaries of lifted bodies; the walker checks them (V16's T4a, V17's `emittedHistory`). It reads no
origins. **Unsupported, refused by name:** a site or allocation whose digit is not a literal, or
whose supply is not built from the level's; a callback that uses the supply passed to a function
whose calls of it are not modelled (a lifted function such as `twiceF.L`: so `useTwice`, `lamRec`;
their lambdas are read standalone, `useTwiceLam`, `lamRecLam`); a supply with an undetermined path
handed to a callee, or handed to an unclassified head; a function capturing the supply bound by
`let` or by a beta-redex; a supply bound by `let` or a redex that survives alias substitution; a
body nested deeper than the walker's bound; a hand-written level outside these shapes (V13's
adversarial levels are answered by scope, Fable's ruling on V13). -/
def summaryOf (G : Name) (sup : Nat := 2) (cont : Option Nat := some 0) : MetaM Summary := do
  let some eqDef ← getUnfoldEqnFor? G (nonRec := true) | throwError "`{G}` has no unfolding equation"
  forallTelescopeReducing (← inferType (mkConst eqDef)) fun xs b => do
    let some (_, _, r) := b.eq? | throwError "`{eqDef}` is not an equation"
    let params ← xs.mapIdxM fun i x => do
      let name := (← x.fvarId!.getDecl).userName.toString
      return (x, if cont == some i then none else some name)
    return (← summaryGo G xs[sup]! params 100000 (Cleap.Meta.PairGen.zetaSupplies r) #[]).toList

open Lean Meta in
/-- **The walker (Z2)**, step V12's interface: one level's call sites, derived from its summary
(`Summary.callSites`), which groups occurrences by identity and refuses a supply used under two
identities (step V13 G4). A digit handed to a function other than the level is refused. -/
def callSitesOf (G : Name) : MetaM CallSites := do
  match (← summaryOf G).callSites with
  | .ok cs => return cs
  | .error m => throwError m

/-- info: { recs := [0], allocs := [1] } -/
#guard_msgs in #eval callSitesOf ``V7Tests.addC.G

/-- info: { recs := [0], allocs := [1] } -/
#guard_msgs in #eval callSitesOf ``addTwo.G

/-- info: { recs := [0, 1], allocs := [2] } -/
#guard_msgs in #eval callSitesOf ``addD.G

/-- `addC`'s call sites, as the walker finds them. -/
def addCSites : CallSites := ⟨[0], [1]⟩

/-- **T2.** The generator's table for `addC`'s call sites is step V10's layout, which still
passes the check, now with its parents examined. -/
theorem t2_layout :
    layoutOf addCSites [1] 3 = .ok (layout [1] 3) ∧ (check (layout [1] 3)).toBool = true ∧
      (edgeCheck addCSites [1] 3 (layout [1] 3)).toBool = true :=
  ⟨by simp only [layoutOf, addCSites, ite_eq_left, layoutOfAux_eq_layout], by decide, by decide⟩

/-- **T1.** Four refusals, each with its own message: a parent that isn't in the table; an entry
that is its own parent; a two-cycle; a parent whose region equals the child's. -/
def t1Tables : List (List Entry) :=
  [[{ owner := 0, suffix := [1], site := .branch, parent := some 99 }],
   [{ owner := 0, suffix := [1], site := .branch, parent := some 0 }],
   [{ owner := 0, suffix := [1], site := .branch, parent := some 1 },
    { owner := 1, suffix := [1, 0], site := .branch, parent := some 0 }],
   [{ owner := 0, suffix := [1], site := .branch },
    { owner := 1, suffix := [1], site := .branch, parent := some 0 }]]

/--
info: [Except.error "the parent 99 of owner 0 is not an owner in the table",
 Except.error "owner 0 is its own parent",
 Except.error "owner 0 is on a cycle of parent links",
 Except.error "the region of owner 0 does not strictly contain the region [1] of its child, owner 1"]
-/
#guard_msgs in #eval t1Tables.map check

theorem t1_refused : t1Tables.all (fun es => !(check es).toBool) = true := by decide

/-- **T3 (a).** The layout with one edge removed: the step of the first invocation loses its
parent. -/
def t3Removed : List Entry :=
  (layout [1] 3).map fun e => if e.owner = 1 then { e with parent := none } else e

/-- **T3 (b).** The layout with an edge to a non-caller: the second step's parent is the first
step, which hands nothing out. -/
def t3NonCaller : List Entry :=
  (layout [1] 3).map fun e => if e.owner = 3 then { e with parent := some 1 } else e

/--
info: [Except.error "the call site handing region [1, 1] out of region [1] has no parent edge",
 Except.error "the parent edge from region [1, 1] to region [1, 0, 1] has no call site"]
-/
#guard_msgs in #eval [t3Removed, t3NonCaller].map (edgeCheck addCSites [1] 3)

theorem t3_refused :
    (edgeCheck addCSites [1] 3 t3Removed).toBool = false ∧
      (edgeCheck addCSites [1] 3 t3NonCaller).toBool = false := by decide

/--
info: Except.error "a level with recursive calls at sites [0, 1]: the table is generated for one syntactic recursive call, at site 0 (step V12 Z5)"
-/
#guard_msgs in #eval layoutOf ⟨[0, 1], [2]⟩ [1] 3 -- Z5: `addD`'s two calls, refused

/-- info: 'Cleap.Bridge.Regions.check_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms check_ok

/-- info: 'Cleap.Bridge.Regions.edgeCheck_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms edgeCheck_ok

/-- info: 'Cleap.Bridge.ReachSupp.envOf_agreeR' depends on axioms: [propext] -/
#guard_msgs in #print axioms ReachSupp.envOf_agreeR

/-- info: 'Cleap.Bridge.AllocRec.stepS_cmpG' depends on axioms: [propext] -/
#guard_msgs in #print axioms AllocRec.stepS_cmpG

/-- info: 'Cleap.Bridge.AllocRec.CmpFR.recNatS' depends on axioms: [propext] -/
#guard_msgs in #print axioms AllocRec.CmpFR.recNatS

/-- info: 'Cleap.Bridge.ReadSetTerm.t5_tailT_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReadSetTerm.t5_tailT_reach

/-- info: 'Cleap.Bridge.ReadSetTerm.t5_tailF_full' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReadSetTerm.t5_tailF_full

/-- info: 'Cleap.Bridge.V10Tests.a5_allocT_owner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms a5_allocT_owner

end V12Regions

/-! ## Step V13: exact roots, a sharing identity, call summaries (doc/TASK-V13.md T1–T6) -/

section V13

open Regions
open Cleap.Std (N)
open KicsLean (Supply)

/-! ### T1: exact roots (V13.1, G2, I1) -/

/-- The brief's table: a fresh, parentless owner at `[2]` beside the three-level layout at `[1]`. -/
def v13ExtraRoot : List Entry := layout [1] 3 ++ [{ owner := 99, suffix := [2], site := .branch }]

/-- Step V12's two checks pass it (the gap the brief names). -/
theorem v13_extraRoot_gap :
    (check v13ExtraRoot).toBool = true ∧ (edgeCheck addCSites [1] 3 v13ExtraRoot).toBool = true := by
  decide

/--
info: [Except.error "owner 99 at region [2] has no parent and is not a permitted root", Except.ok (), Except.ok ()]
-/
#guard_msgs in
#eval [exactCheck addCSites [1] 3 [] v13ExtraRoot, exactCheck addCSites [1] 3 [[2]] v13ExtraRoot,
  exactCheck addCSites [1] 3 [] (layout [1] 3)]

/-- **T1.** The extra root is refused by the exact check; declared as an additional root of a hand
table, it is accepted. The generated layout is exact (`layoutOf_exact`). -/
theorem v13_t1 :
    (exactCheck addCSites [1] 3 [] v13ExtraRoot).toBool = false ∧
      (exactCheck addCSites [1] 3 [[2]] v13ExtraRoot).toBool = true ∧
      (exactCheck addCSites [1] 3 [] (layout [1] 3)).toBool = true := by
  decide

/-- I1 on the generated table: its parentless entries are exactly `[1]`. -/
theorem v13_layout_roots : ∀ r, r ∈ rootsOf (layout [1] 3) ↔ r ∈ genRoots [1] 3 ++ [] :=
  (exactCheck_ok (cs := addCSites) (ok_of_toBool (by decide))).2

/-! ### T2, T3: the sharing identity (V13.2, G3, G4) -/

/-- `addC`'s summary, as the walker reads it from `addC.G.eq_def`: the step's choice at `site 1 s`
(identity `[0]`), the recursive call at `site 0 s` (identity `[1]`). -/
def addCSum : Summary :=
  [{ ident := [0], path := [1], kind := .alloc }, { ident := [1], path := [0], kind := .delegate .self }]

/-- `addTwo`'s summary: the call bound once by `let r` (identity `[0]`), the choice (`[1]`). -/
def addTwoSum : Summary :=
  [{ ident := [0], path := [0], kind := .delegate .self }, { ident := [1], path := [1], kind := .alloc }]

/--
info: [{ ident := [0], path := [1], kind := Cleap.Bridge.Regions.UseKind.alloc },
 { ident := [1], path := [0], kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.self) }]
-/
#guard_msgs in #eval summaryOf ``V7Tests.addC.G

/--
info: [{ ident := [0], path := [0], kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.self) },
 { ident := [1], path := [1], kind := Cleap.Bridge.Regions.UseKind.alloc }]
-/
#guard_msgs in #eval summaryOf ``addTwo.G

/--
info: [{ ident := [0], path := [2], kind := Cleap.Bridge.Regions.UseKind.alloc },
 { ident := [1], path := [0], kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.self) },
 { ident := [2], path := [1], kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.self) }]
-/
#guard_msgs in #eval summaryOf ``addD.G

open KicsLean.NonDet in
/-- **T2's mutant**: `addD`'s two independent calls given one supply, `site 0 s`, with the choice
at `site 1 s`. Written in the generated shape (a level `G` and a fuel recursion `L`), so that
`#logic_rec_supply` reads it. After inlining it is `addTwo`'s level exactly: the equation at the
successor and the summary after removing duplicates by supply are the same. -/
def mutTwo.G (k : Supply → N.L → N.L → N.L) (lvl : Nat) (s : Supply) (y : N.L) (x : N.L) : N.L :=
  match x with
  | .zero => y
  | .succ x' => Cleap.choice2 (Cleap.Supply.idAt 1 s) (fun _ => (mutTwo.G k lvl (Cleap.Supply.site 0 s) y x').succ)
      fun _ => (mutTwo.G k lvl (Cleap.Supply.site 0 s) y x').succ.succ
  | .choice i ars alts => choice i ars fun j => mutTwo.G k lvl s y (alts j)
  | .fail => fail
  | .hole i => N.L.narrow i (k s y)
  | .guard g c x' => guard g c (mutTwo.G k lvl s y x')
  | .cut => cut

/-- The fuel recursion of the mutant, in the generated shape. -/
def mutTwo.L : Nat → Supply → N.L → N.L → N.L
  | 0 => fun s x y => mutTwo.G (fun _ _ _ => KicsLean.NonDet.cut) 0 s y x
  | m + 1 => fun s x y => mutTwo.G (fun s p x => mutTwo.L m s x p) (m + 1) s y x

/-- After inlining, the mutant's successor equation is `addTwo`'s (up to the constant). -/
example (k : Supply → N.L → N.L → N.L) (lvl : Nat) (s : Supply) (y x : N.L) :
    mutTwo.G k lvl s y (.succ x) = Cleap.choice2 (Cleap.Supply.idAt 1 s)
      (fun _ => (mutTwo.G k lvl (Cleap.Supply.site 0 s) y x).succ)
      (fun _ => (mutTwo.G k lvl (Cleap.Supply.site 0 s) y x).succ.succ) := by
  rw [mutTwo.G]

/--
info: [{ ident := [0], path := [1], kind := Cleap.Bridge.Regions.UseKind.alloc },
 { ident := [1], path := [0], kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.self) },
 { ident := [2], path := [0], kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.self) }]
-/
#guard_msgs in #eval summaryOf ``mutTwo.G

/-- The mutant's summary, as the walker reads it: two identities at `site 0 s`. -/
def mutTwoSum : Summary :=
  [{ ident := [0], path := [1], kind := .alloc }, { ident := [1], path := [0], kind := .delegate .self },
   { ident := [2], path := [0], kind := .delegate .self }]

/-- info: Except.error "the supply [0] is used under two identities, [1] and [2]" -/
#guard_msgs in #eval identCheck mutTwoSum

/--
error: the supply [0] is used under two identities, [1] and [2]
-/
#guard_msgs in #eval callSitesOf ``mutTwo.G

/--
error: #logic_pairing: `Cleap.Bridge.V10Tests.mutTwo.G` makes two independent recursive calls at one supply `site 0 s` (two occurrences in `Cleap.Bridge.V10Tests.mutTwo.G.eq_def`, before inlining): a shared call is bound once, independent calls need their own supplies (step V13 G3)
-/
#guard_msgs in
#logic_rec_supply mutTwo

open KicsLean.NonDet in
/-- **T2, through an alias**: the mutant with its one supply bound first, `have t := site 0 s`,
and `t` handed to both calls. The aliases are substituted before the identities are compared
(`zetaSupplies`), so the two calls still meet at `site 0 s`. -/
def mutAlias.G (k : Supply → N.L → N.L → N.L) (lvl : Nat) (s : Supply) (y : N.L) (x : N.L) : N.L :=
  match x with
  | .zero => y
  | .succ x' =>
    have t := Cleap.Supply.site 0 s
    Cleap.choice2 (Cleap.Supply.idAt 1 s) (fun _ => (mutAlias.G k lvl t y x').succ)
      fun _ => (mutAlias.G k lvl t y x').succ.succ
  | .choice i ars alts => choice i ars fun j => mutAlias.G k lvl s y (alts j)
  | .fail => fail
  | .hole i => N.L.narrow i (k s y)
  | .guard g c x' => guard g c (mutAlias.G k lvl s y x')
  | .cut => cut

/-- The fuel recursion of the aliased mutant, in the generated shape. -/
def mutAlias.L : Nat → Supply → N.L → N.L → N.L
  | 0 => fun s x y => mutAlias.G (fun _ _ _ => KicsLean.NonDet.cut) 0 s y x
  | m + 1 => fun s x y => mutAlias.G (fun s p x => mutAlias.L m s x p) (m + 1) s y x

/--
info: [{ ident := [0], path := [1], kind := Cleap.Bridge.Regions.UseKind.alloc },
 { ident := [1], path := [0], kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.self) },
 { ident := [2], path := [0], kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.self) }]
-/
#guard_msgs in #eval summaryOf ``mutAlias.G

/--
error: #logic_pairing: `Cleap.Bridge.V10Tests.mutAlias.G` makes two independent recursive calls at one supply `site 0 s` (two occurrences in `Cleap.Bridge.V10Tests.mutAlias.G.eq_def`, before inlining): a shared call is bound once, independent calls need their own supplies (step V13 G3)
-/
#guard_msgs in
#logic_rec_supply mutAlias

open KicsLean.NonDet in
/-- **T2, through a digit alias** (Codex finding): the mutant with one call's digit bound first,
`let j := 0`, and that call at `site j s`. The equation lemmas inline `j`, so comparing calls there
would merge the two; in `G.eq_def` the digit is bound, its position is undetermined, and the
generator refuses the call. -/
def mutDigit.G (k : Supply → N.L → N.L → N.L) (lvl : Nat) (s : Supply) (y : N.L) (x : N.L) : N.L :=
  match x with
  | .zero => y
  | .succ x' =>
    let j := 0
    Cleap.choice2 (Cleap.Supply.idAt 1 s) (fun _ => (mutDigit.G k lvl (Cleap.Supply.site j s) y x').succ)
      fun _ => (mutDigit.G k lvl (Cleap.Supply.site 0 s) y x').succ.succ
  | .choice i ars alts => choice i ars fun j => mutDigit.G k lvl s y (alts j)
  | .fail => fail
  | .hole i => N.L.narrow i (k s y)
  | .guard g c x' => guard g c (mutDigit.G k lvl s y x')
  | .cut => cut

/-- The fuel recursion of the digit-aliased mutant, in the generated shape. -/
def mutDigit.L : Nat → Supply → N.L → N.L → N.L
  | 0 => fun s x y => mutDigit.G (fun _ _ _ => KicsLean.NonDet.cut) 0 s y x
  | m + 1 => fun s x y => mutDigit.G (fun s p x => mutDigit.L m s x p) (m + 1) s y x

/--
error: #logic_pairing: `Cleap.Bridge.V10Tests.mutDigit.G` makes a recursive call at a supply whose digit or base is not a literal site of the level's supply in `Cleap.Bridge.V10Tests.mutDigit.G.eq_def`: its identity cannot be determined before inlining, so the call is refused (step V13 G3)
-/
#guard_msgs in
#logic_rec_supply mutDigit

open KicsLean.NonDet in
/-- **T2, through a closure** (Codex finding): the mutant with its recursive call bound as a
closure, `let g := fun _ => G … (site 0 s) …`, invoked in both alternatives. One occurrence in
`G.eq_def`, two calls after inlining: the generator refuses the binding. -/
def mutClosure.G (k : Supply → N.L → N.L → N.L) (lvl : Nat) (s : Supply) (y : N.L) (x : N.L) : N.L :=
  match x with
  | .zero => y
  | .succ x' =>
    let g := fun (_ : Unit) => mutClosure.G k lvl (Cleap.Supply.site 0 s) y x'
    Cleap.choice2 (Cleap.Supply.idAt 1 s) (fun _ => (g ()).succ) fun _ => (g ()).succ.succ
  | .choice i ars alts => choice i ars fun j => mutClosure.G k lvl s y (alts j)
  | .fail => fail
  | .hole i => N.L.narrow i (k s y)
  | .guard g c x' => guard g c (mutClosure.G k lvl s y x')
  | .cut => cut

/-- The fuel recursion of the closure mutant, in the generated shape. -/
def mutClosure.L : Nat → Supply → N.L → N.L → N.L
  | 0 => fun s x y => mutClosure.G (fun _ _ _ => KicsLean.NonDet.cut) 0 s y x
  | m + 1 => fun s x y => mutClosure.G (fun s p x => mutClosure.L m s x p) (m + 1) s y x

/--
error: #logic_pairing: `Cleap.Bridge.V10Tests.mutClosure.G` has a binding whose value contains a recursive call without being one call's result: inlining may copy it, so one occurrence in `Cleap.Bridge.V10Tests.mutClosure.G.eq_def` would stand for several calls; refused (step V13 G3)
-/
#guard_msgs in
#logic_rec_supply mutClosure

/--
error: a function capturing the supply or a sub-supply is bound by `let`: its later calls would not share results, so the shape is refused
-/
#guard_msgs in #eval summaryOf ``mutClosure.G

/-- A helper that calls its callback in both alternatives. -/
def dup (i : KicsLean.ID) (g : Unit → N.L) : N.L :=
  Cleap.choice2 i (fun _ => (g ()).succ) fun _ => (g ()).succ.succ

open KicsLean.NonDet in
/-- **T2, through a helper** (Codex finding): the mutant's recursive call handed as a closure to
`dup`, which invokes it twice. `dup` is not a modelled consumer, so the generator refuses. -/
def mutHelper.G (k : Supply → N.L → N.L → N.L) (lvl : Nat) (s : Supply) (y : N.L) (x : N.L) : N.L :=
  match x with
  | .zero => y
  | .succ x' => dup (Cleap.Supply.idAt 1 s) fun _ => mutHelper.G k lvl (Cleap.Supply.site 0 s) y x'
  | .choice i ars alts => choice i ars fun j => mutHelper.G k lvl s y (alts j)
  | .fail => fail
  | .hole i => N.L.narrow i (k s y)
  | .guard g c x' => guard g c (mutHelper.G k lvl s y x')
  | .cut => cut

/-- The fuel recursion of the helper mutant, in the generated shape. -/
def mutHelper.L : Nat → Supply → N.L → N.L → N.L
  | 0 => fun s x y => mutHelper.G (fun _ _ _ => KicsLean.NonDet.cut) 0 s y x
  | m + 1 => fun s x y => mutHelper.G (fun s p x => mutHelper.L m s x p) (m + 1) s y x

/--
error: #logic_pairing: `Cleap.Bridge.V10Tests.mutHelper.G` has a function containing a recursive call handed to `dup`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `Cleap.Bridge.V10Tests.mutHelper.G.eq_def` would stand for several calls; refused (step V13 G3)
-/
#guard_msgs in
#logic_rec_supply mutHelper

/--
error: a callback that uses the supply is passed to `dup`, whose calls of it are not modelled: refused
-/
#guard_msgs in #eval summaryOf ``mutHelper.G

open KicsLean.NonDet in
/-- **T2, through a helper and a closure-returning application** (Codex finding): the callback
handed to `dup` is an application returning the closure, not a lambda. The check is by type, so the
generator refuses it as well. -/
def mutHelperApp.G (k : Supply → N.L → N.L → N.L) (lvl : Nat) (s : Supply) (y : N.L) (x : N.L) : N.L :=
  match x with
  | .zero => y
  | .succ x' => dup (Cleap.Supply.idAt 1 s)
      ((fun (_ : Unit) => fun (_ : Unit) => mutHelperApp.G k lvl (Cleap.Supply.site 0 s) y x') ())
  | .choice i ars alts => choice i ars fun j => mutHelperApp.G k lvl s y (alts j)
  | .fail => fail
  | .hole i => N.L.narrow i (k s y)
  | .guard g c x' => guard g c (mutHelperApp.G k lvl s y x')
  | .cut => cut

/-- The fuel recursion of the second helper mutant, in the generated shape. -/
def mutHelperApp.L : Nat → Supply → N.L → N.L → N.L
  | 0 => fun s x y => mutHelperApp.G (fun _ _ _ => KicsLean.NonDet.cut) 0 s y x
  | m + 1 => fun s x y => mutHelperApp.G (fun s p x => mutHelperApp.L m s x p) (m + 1) s y x

/--
error: #logic_pairing: `Cleap.Bridge.V10Tests.mutHelperApp.G` has a function containing a recursive call handed to `dup`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `Cleap.Bridge.V10Tests.mutHelperApp.G.eq_def` would stand for several calls; refused (step V13 G3)
-/
#guard_msgs in
#logic_rec_supply mutHelperApp

/--
error: a callback that uses the supply is passed to `dup`, whose calls of it are not modelled: refused
-/
#guard_msgs in #eval summaryOf ``mutHelperApp.G

/--
error: a site whose digit is not a literal: its path cannot be determined, refused
-/
#guard_msgs in #eval summaryOf ``mutDigit.G

/-! #### T4 (step V15.5): a function-valued argument behind a wrapper

`mutHelper` passes the recursive call to `dup` as an explicit lambda; the two mutants below pass it
through an identity wrapper and as an under-applied function. The production check (`#logic_rec_supply`,
by the type of the argument) and the walker (`summaryOf`, by the type of the argument) refuse all
three. -/

/-- An identity wrapper on callbacks. -/
def wrapK (g : Unit → N.L) : Unit → N.L := g

/-- A constant callback, built by applying `constK` to one argument. -/
def constK (r : N.L) (_ : Unit) : N.L := r

open KicsLean.NonDet in
/-- **T4, wrapper.** The recursive call reaches `dup` inside `wrapK`'s argument. -/
def mutWrap.G (k : Supply → N.L → N.L → N.L) (lvl : Nat) (s : Supply) (y : N.L) (x : N.L) : N.L :=
  match x with
  | .zero => y
  | .succ x' => dup (Cleap.Supply.idAt 1 s) (wrapK fun _ => mutWrap.G k lvl (Cleap.Supply.site 0 s) y x')
  | .choice i ars alts => choice i ars fun j => mutWrap.G k lvl s y (alts j)
  | .fail => fail
  | .hole i => N.L.narrow i (k s y)
  | .guard g c x' => guard g c (mutWrap.G k lvl s y x')
  | .cut => cut

def mutWrap.L : Nat → Supply → N.L → N.L → N.L
  | 0 => fun s x y => mutWrap.G (fun _ _ _ => KicsLean.NonDet.cut) 0 s y x
  | m + 1 => fun s x y => mutWrap.G (fun s p x => mutWrap.L m s x p) (m + 1) s y x

/--
error: #logic_pairing: `Cleap.Bridge.V10Tests.mutWrap.G` has a function containing a recursive call handed to `dup`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `Cleap.Bridge.V10Tests.mutWrap.G.eq_def` would stand for several calls; refused (step V13 G3)
-/
#guard_msgs in
#logic_rec_supply mutWrap

/--
error: a callback that uses the supply is passed to `dup`, whose calls of it are not modelled: refused
-/
#guard_msgs in #eval summaryOf ``mutWrap.G

open KicsLean.NonDet in
/-- **T4, an under-applied function.** The callback handed to `dup` is `constK` applied to the
recursive call: no lambda is written. -/
def mutConst.G (k : Supply → N.L → N.L → N.L) (lvl : Nat) (s : Supply) (y : N.L) (x : N.L) : N.L :=
  match x with
  | .zero => y
  | .succ x' => dup (Cleap.Supply.idAt 1 s) (constK (mutConst.G k lvl (Cleap.Supply.site 0 s) y x'))
  | .choice i ars alts => choice i ars fun j => mutConst.G k lvl s y (alts j)
  | .fail => fail
  | .hole i => N.L.narrow i (k s y)
  | .guard g c x' => guard g c (mutConst.G k lvl s y x')
  | .cut => cut

def mutConst.L : Nat → Supply → N.L → N.L → N.L
  | 0 => fun s x y => mutConst.G (fun _ _ _ => KicsLean.NonDet.cut) 0 s y x
  | m + 1 => fun s x y => mutConst.G (fun s p x => mutConst.L m s x p) (m + 1) s y x

/--
error: #logic_pairing: `Cleap.Bridge.V10Tests.mutConst.G` has a function containing a recursive call handed to `dup`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `Cleap.Bridge.V10Tests.mutConst.G.eq_def` would stand for several calls; refused (step V13 G3)
-/
#guard_msgs in
#logic_rec_supply mutConst

/--
error: a callback that uses the supply is passed to `dup`, whose calls of it are not modelled: refused
-/
#guard_msgs in #eval summaryOf ``mutConst.G

/-- **T2.** The mutant is refused (by the identity check and by I2's converse), though its summary
after removing duplicates by supply is `addTwo`'s: the old walker returned `addTwo`'s call sites
for it (REPORT-V13, pinned once). -/
theorem v13_t2 :
    (identCheck mutTwoSum).toBool = false ∧ (mutTwoSum.map (·.path)).eraseDups = [[1], [0]] ∧
      identCheck mutTwoSum ≠ .ok () :=
  ⟨by decide, by decide,
    identCheck_shared (sum := mutTwoSum) (u := mutTwoSum[1]) (v := mutTwoSum[2]) (by decide) (by decide) (by decide)
      (by decide) (by decide) rfl⟩

/-- **T3.** `addTwo`'s one call, read twice after inlining, is one identity: the summary passes,
and its call sites are step V12's. `addC` and `addD` pass too (two identities at two supplies). -/
theorem v13_t3 :
    (identCheck addTwoSum).toBool = true ∧ addTwoSum.callSites.toOption = some ⟨[0], [1]⟩ ∧
      (identCheck addCSum).toBool = true ∧ addCSum.callSites.toOption = some addCSites := by
  decide

/-- **I2 on `addTwo`.** The recursive call's supply and the choice's are disjoint, at every
supply. -/
theorem v13_addTwo_disj (s : Supply) :
    KicsLean.Disj (KicsLean.Region.under ([0] ++ s)) (KicsLean.Region.under ([1] ++ s)) :=
  identCheck_disj (sum := addTwoSum) (u := addTwoSum[0]) (v := addTwoSum[1])
    (ok_of_toBool (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) s

/-! ### T4: delegation against local allocation (V13.3, G5) -/

/-- `addC`'s summary with the recursive call recorded as a local allocation. -/
def addCDelegAsAlloc : Summary :=
  [{ ident := [0], path := [1], kind := .alloc }, { ident := [1], path := [0], kind := .alloc }]

/-- `addC`'s summary with the choice recorded as a delegation to the level. -/
def addCAllocAsDeleg : Summary :=
  [{ ident := [0], path := [1], kind := .delegate .self }, { ident := [1], path := [0], kind := .delegate .self }]

/--
info: [Except.ok (),
 Except.error "identity [1] at [0] is a delegation in the program, recorded as a local allocation",
 Except.error "identity [0] at [1] is a local allocation in the program, recorded as a delegation"]
-/
#guard_msgs in #eval [conform addCSum addCSum, conform addCSum addCDelegAsAlloc,
  conform addCSum addCAllocAsDeleg]

/-- **T4.** Against the program's summary, a delegation recorded as a local allocation and the
reverse are two refusals; the program's own summary conforms. -/
theorem v13_t4 :
    (conform addCSum addCSum).toBool = true ∧ (conform addCSum addCDelegAsAlloc).toBool = false ∧
      (conform addCSum addCAllocAsDeleg).toBool = false := by
  decide

/-! ### V13.4: the summary proved from the model (G6, I3) -/

/-- `addC`'s step allocates locally at `site 1 s` only. -/
theorem stC_local : StepLocal [1] AllocRec.stC := by
  intro n s p q j bs h
  rcases h.choice_inv with ⟨rfl, -⟩ | ⟨k, h⟩
  · exact .inr (.inr ⟨1, List.mem_singleton_self _, rfl⟩)
  · match k, h with
    | 0, h => exact .inl h.succ_inv
    | 1, h => exact absurd h Exposes.not_zero
    | _ + 2, h => exact absurd h Exposes.not_fail

/-- **I3 (G6) for `addC`.** Every site the generated lift of `addC` exposes, at any fuel, supply
and arguments, is mentioned by an argument or accounted for by `addCSum` at that supply: the
step's choice at `1 :: s`, or the region `0 :: s` delegated to the recursive call. A theorem
about the lift (through L1 and `recLS`), not a table compared with a walk. -/
theorem addC_summary (n : Nat) (s : Supply) (a b : N.L) {j : ID} {bs : List Nat}
    (h : Exposes (V7Tests.addC.L n s a b).toRef j bs) :
    Mentions a.toRef (rootOf j) ∨ Mentions b.toRef (rootOf j) ∨ Covers addCSum s (rootOf j) := by
  rw [addC_is_model] at h
  exact recLS_covers stC_local (fun _ _ _ h => mentions_of_exposes h)
    ⟨addCSum[1], by decide, rfl, rfl⟩
    (fun a ha => ⟨addCSum[0], by decide, rfl, by rw [List.mem_singleton.mp ha]; rfl⟩) n s _ h

/-! ### T5: a higher-order callee, summarised at instantiation (V13.5, G7, I4) -/

open KicsLean.NonDet in
/-- A level with a higher-order callee `k`: it hands `site 0 s` to `k` and draws its own choice at
`site 1 s`. -/
def hoLevel (k : Supply → N.L → N.L) (s : Supply) (x : N.L) : N.L :=
  match x with
  | .succ x' => Cleap.choice2 (Cleap.Supply.idAt 1 s) (fun _ => k (Cleap.Supply.site 0 s) x') fun _ => .zero
  | x' => x'

/--
info: [{ ident := [0], path := [1], kind := Cleap.Bridge.Regions.UseKind.alloc },
 { ident := [1], path := [0], kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.param "k") }]
-/
#guard_msgs in #eval summaryOf ``hoLevel (sup := 1) (cont := none)

open KicsLean.NonDet in
/-- A level that allocates and delegates below a site of its supply: `idAt 1 (site 0 s)` is one
local allocation at `[1, 0]`, not a delegation to `idAt`, and `site 0 (site 0 s)` handed to `k` is
one delegation at `[0, 0]`, not also a delegation to `site`. -/
def nestLevel (k : Supply → N.L → N.L) (s : Supply) (x : N.L) : N.L :=
  match x with
  | .succ x' => Cleap.choice2 (Cleap.Supply.idAt 1 (Cleap.Supply.site 0 s))
      (fun _ => k (Cleap.Supply.site 0 (Cleap.Supply.site 0 s)) x') fun _ => .zero
  | x' => x'

/--
info: [{ ident := [0], path := [1, 0], kind := Cleap.Bridge.Regions.UseKind.alloc },
 { ident := [1],
   path := [0, 0],
   kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.param "k") }]
-/
#guard_msgs in #eval summaryOf ``nestLevel (sup := 1) (cont := none)

open KicsLean.NonDet in
/-- A level that hands its whole supply to `k` and also allocates: the delegation of `[]` meets
the allocation, and the summary is refused. -/
def hoWhole (k : Supply → N.L → N.L) (s : Supply) (x : N.L) : N.L :=
  match x with
  | .succ x' => Cleap.choice2 (Cleap.Supply.idAt 1 s) (fun _ => k s x') fun _ => .zero
  | x' => x'

/--
info: Except.error "the regions [1] and [] of identities [0] and [1] meet"
-/
#guard_msgs in #eval return identCheck (← summaryOf ``hoWhole (sup := 1) (cont := none))

open KicsLean.NonDet in
/-- A level that binds `k` applied to `site 0 s` and calls it twice: the two
calls are independent and would allocate at one supply, so the walker refuses the shape. -/
def hoPartial (k : Supply → N.L → N.L) (s : Supply) (x : N.L) : N.L :=
  match x with
  | .succ x' =>
    let g := k (Cleap.Supply.site 0 s)
    Cleap.choice2 (Cleap.Supply.idAt 1 s) (fun _ => g x') fun _ => g x'.succ
  | x' => x'

/--
error: a function capturing the supply or a sub-supply is bound by `let`: its later calls would not share results, so the shape is refused
-/
#guard_msgs in #eval summaryOf ``hoPartial (sup := 1) (cont := none)

open KicsLean.NonDet in
/-- A level that binds `k` applied to the whole supply and calls it twice (Codex finding): the two
calls are independent and would allocate at one supply, so the walker refuses the shape. -/
def hoWholeLet (k : Supply → N.L → N.L) (s : Supply) (x : N.L) : N.L :=
  let g := k s
  g (g x)

/--
error: a function capturing the supply or a sub-supply is bound by `let`: its later calls would not share results, so the shape is refused
-/
#guard_msgs in #eval summaryOf ``hoWholeLet (sup := 1) (cont := none)

/-- A combinator that calls its callback twice. -/
def twice (f : N.L → N.L) (x : N.L) : N.L := Cleap.choice2 (Cleap.Supply.idAt 9 []) (fun _ => f x) fun _ => f (f x)

/-- A level that passes a callback using `site 0 s` to `twice`: refused, since `twice` may call it
twice at one supply. -/
def hoCallback (k : Supply → N.L → N.L) (s : Supply) (x : N.L) : N.L :=
  match x with
  | .succ x' => twice (fun y => k (Cleap.Supply.site 0 s) y) x'
  | x' => x'

/--
error: a callback that uses the supply is passed to `twice`, whose calls of it are not modelled: refused
-/
#guard_msgs in #eval summaryOf ``hoCallback (sup := 1) (cont := none)

/-- A named callee whose summary delegates to an unknown function: refused, so wrapping an unknown
callee in a known one does not bypass the refusal. -/
def wrapMissing : SumEnv := [(.fn "f", [{ ident := [0], path := [0], kind := .delegate (.fn "missing") }])]

/--
info: Except.error "the summary of `f` delegates [0] to a callee with no summary here (Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.fn \"missing\"))"
-/
#guard_msgs in #eval instantiate wrapMissing [{ ident := [0], path := [0], kind := .delegate (.fn "f") }]

/-- `hoLevel`'s summary, as the walker reads it. -/
def hoSum : Summary :=
  [{ ident := [0], path := [1], kind := .alloc }, { ident := [1], path := [0], kind := .delegate (.param "k") }]

/-- A correct summary for `k` (in the caller's coordinates): the closure draws one choice at
`site 0 t`, `t = site 0 s`. -/
def hoGood : SumEnv := [(.param "k", [{ ident := [0], path := [0, 0], kind := .alloc }])]

/-- A summary for `k` that delegates too much: the closure hands the caller's whole supply on. -/
def hoTooMuch : SumEnv := [(.param "k", [{ ident := [0], path := [], kind := .delegate (.fn "g") }])]

/-- A summary for `k` whose closure delegates to a function with no summary here. -/
def hoMissing : SumEnv := [(.param "k", [{ ident := [0], path := [0, 0], kind := .delegate (.fn "missing") }])]

/--
info: Except.error "the summary supplied for `k` delegates [0, 0] to a callee with no summary here (Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.fn \"missing\"))"
-/
#guard_msgs in #eval instantiate hoMissing hoSum

/--
info: [Except.ok [{ ident := [0], path := [1], kind := Cleap.Bridge.Regions.UseKind.alloc },
  { ident := [1],
    path := [0],
    kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.resolved "k") },
  { ident := [1, 0], path := [0, 0], kind := Cleap.Bridge.Regions.UseKind.alloc }],
 Except.error "the summary supplied for `k` reaches the region [], outside the region [0] delegated to it",
 Except.error "no summary is supplied for the higher-order callee `k`"]
-/
#guard_msgs in #eval [instantiate hoGood hoSum, instantiate hoTooMuch hoSum, instantiate [] hoSum]

/-- **T5.** With a correct summary, `hoLevel`'s instantiation is accepted; with one that
delegates too much, refused; with none, refused by name; with one whose closure delegates to a
function with no summary, refused. The step-V12 call sites refuse the higher-order callee by name
too. -/
theorem v13_t5 :
    (instantiate hoGood hoSum).toBool = true ∧ (instantiate hoTooMuch hoSum).toBool = false ∧
      (instantiate [] hoSum).toBool = false ∧ (instantiate hoMissing hoSum).toBool = false := by
  decide

/--
info: Except.error "identity [1] delegates [0] to the higher-order callee `k`: its summary is supplied at instantiation"
-/
#guard_msgs in #eval hoSum.callSites

/-- An unknown named callee is refused by name; with its summary, it composes (its delegation to
itself becomes a delegation to the named function, whose summary covers every supply). -/
def namedSum : Summary :=
  [{ ident := [0], path := [0], kind := .delegate (.fn "addC") }, { ident := [1], path := [1], kind := .alloc }]

/--
info: [Except.error "the callee `addC` has no summary: an unknown callee is refused",
 Except.ok [{ ident := [0],
    path := [0],
    kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.fn "addC") },
  { ident := [0, 0], path := [1, 0], kind := Cleap.Bridge.Regions.UseKind.alloc },
  { ident := [0, 1],
    path := [0, 0],
    kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.fn "addC") },
  { ident := [1], path := [1], kind := Cleap.Bridge.Regions.UseKind.alloc }]]
-/
#guard_msgs in #eval [instantiate [] namedSum, instantiate [(.fn "addC", addCSum)] namedSum]

/-- A callback that captures the whole supply, passed to `twice`: refused too. -/
def hoCallbackWhole (k : Supply → N.L → N.L) (s : Supply) (x : N.L) : N.L :=
  match x with
  | .succ x' => twice (fun y => k s y) x'
  | x' => x'

/--
error: a callback that uses the supply is passed to `twice`, whose calls of it are not modelled: refused
-/
#guard_msgs in #eval summaryOf ``hoCallbackWhole (sup := 1) (cont := none)

/-- A partially applied callee passed as the callback, `twice (k s) x` (Codex finding): not a
lambda, but a function that captures the supply; refused the same way (the check is by type). -/
def hoCallbackPartial (k : Supply → N.L → N.L) (s : Supply) (x : N.L) : N.L :=
  match x with
  | .succ x' => twice (k s) x'
  | x' => x'

/--
error: a callback that uses the supply is passed to `twice`, whose calls of it are not modelled: refused
-/
#guard_msgs in #eval summaryOf ``hoCallbackPartial (sup := 1) (cont := none)

/-- A function type behind an abbreviation. -/
abbrev Callback := N.L → N.L

/-- A bound function whose annotated type is an abbreviation of an arrow (Codex finding): the
binder type is normalised before the check, so the shape is refused like `hoWholeLet`. -/
def hoTypeAlias (k : Supply → N.L → N.L) (s : Supply) (x : N.L) : N.L :=
  let g : Callback := k s
  g (g x)

/--
error: a function capturing the supply or a sub-supply is bound by `let`: its later calls would not share results, so the shape is refused
-/
#guard_msgs in #eval summaryOf ``hoTypeAlias (sup := 1) (cont := none)

/-- A supply alias annotated with the unfolding `List Nat` (Codex finding): substituted like a
`Supply` alias, so the delegation to `k` at `[]` is recorded, not omitted. -/
def supplyListAlias (k : Supply → N.L → N.L) (s : Supply) (x : N.L) : N.L :=
  let t : List Nat := s
  k t x

/--
info: [{ ident := [0], path := [], kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.param "k") }]
-/
#guard_msgs in #eval summaryOf ``supplyListAlias (sup := 1) (cont := none)

/-- The continuation applied to the level's own supply, passed as a callback to `twice` (Codex
finding): `twice` is not a modelled consumer, so the shape is refused; only a choice, a match and a
registered narrowing are. -/
def hoContTwice (k : Supply → N.L → N.L → N.L) (_lvl : Nat) (s : Supply) (y : N.L) (x : N.L) : N.L :=
  twice (k s y) x

/--
error: a callback that uses the supply is passed to `twice`, whose calls of it are not modelled: refused
-/
#guard_msgs in #eval summaryOf ``hoContTwice

/-- A supply type behind an abbreviation. -/
abbrev SupplyAlias := Supply

/-- The identity on supplies, opaque to alias substitution. -/
def supplyId (s : Supply) : Supply := s

/-- A beta-redex binding a supply of an abbreviated type to a call (Codex finding): not
substituted, so the binder is refused rather than its uses lost. -/
def betaSupplyAlias (k : Supply → N.L → N.L) (s : Supply) (x : N.L) : N.L :=
  (fun (t : SupplyAlias) => k t (k t x)) (supplyId s)

/--
error: a supply bound by a beta-redex survives alias substitution, so its uses are not modelled: refused
-/
#guard_msgs in #eval summaryOf ``betaSupplyAlias (sup := 1) (cont := none)

/-- A supply computed by a call, handed to `k` (Codex finding): its path is not determined, so the
walker refuses rather than omit the delegation. -/
def computedSupply (k : Supply → N.L → N.L) (s : Supply) (x : N.L) : N.L :=
  k (supplyId s) x

/--
error: a supply whose path below the level's cannot be determined is handed to `k`: refused
-/
#guard_msgs in #eval summaryOf ``computedSupply (sup := 1) (cont := none)

/-- A supply stored in a local pair and read back by projection (Codex finding): the local
definition is unfolded when looking for uses of the supply, so the projection, which has no
determined path, is refused. -/
def boxedSupply (k : Supply → N.L → N.L) (s : Supply) (x : N.L) : N.L :=
  let box : Supply × Unit := (s, ())
  k box.1 (k box.1 x)

/--
error: a supply whose path below the level's cannot be determined is handed to `k`: refused
-/
#guard_msgs in #eval summaryOf ``boxedSupply (sup := 1) (cont := none)

/-- An allocation whose digit is bound by `let`: refused, not silently omitted. -/
def letDigit (s : Supply) (x : N.L) : N.L :=
  match x with
  | .succ x' => let j := 1; Cleap.choice2 (Cleap.Supply.idAt j s) (fun _ => x') fun _ => .zero
  | x' => x'

/--
error: an allocation whose digit is not a literal: its path cannot be determined, refused
-/
#guard_msgs in #eval summaryOf ``letDigit (sup := 0) (cont := none)

/-- An instantiated higher-order summary composes into another caller: its delegation to `k` is
marked resolved. -/
def hoComposed : Except String Summary := do
  let flat ← instantiate hoGood hoSum
  instantiate [(.fn "f", flat)] [{ ident := [0], path := [0], kind := .delegate (.fn "f") }]

/-- info: true -/
#guard_msgs in #eval hoComposed.toBool

/-- **I4 on T5.** The accepted instantiation's table passes the root check with the caller's
region alone, and the table check. -/
theorem v13_i4 :
    (match instantiate hoGood hoSum with
      | .ok flat => (rootCheck [[5]] (flatTable flat [5])).toBool && (check (flatTable flat [5])).toBool
      | .error _ => false) = true := by
  decide

/-! ### G8: the sort obligation, discharged for `allocHaz` -/

/-- **G8 for `allocHaz`.** The named goal holds for its table: every site its lift exposes, at any
fuel, is typed by `allocRegions` with a sort its arities fit. -/
theorem allocHaz_sortGoal : SortGoal (fun m => allocT m []) allocRegions := by
  intro m j bs h
  rcases allocT_region_typed m h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · exact ⟨_, h1, rfl⟩
  · exact ⟨_, h1, rfl⟩

/-! ### Pins -/

/-- info: 'Cleap.Bridge.Regions.exactCheck_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exactCheck_ok

/-- info: 'Cleap.Bridge.Regions.layoutOf_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms layoutOf_exact

/-- info: 'Cleap.Bridge.Regions.identCheck_disj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms identCheck_disj

/-- info: 'Cleap.Bridge.Regions.identCheck_shared' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms identCheck_shared

/-- info: 'Cleap.Bridge.Regions.recLS_summary' depends on axioms: [propext] -/
#guard_msgs in #print axioms recLS_summary

/-- info: 'Cleap.Bridge.V10Tests.addC_summary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms addC_summary

/-- info: 'Cleap.Bridge.Regions.instantiate_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms instantiate_exact

/-- info: 'Cleap.Bridge.V10Tests.allocHaz_sortGoal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms allocHaz_sortGoal

/-- info: 'Cleap.Bridge.V10Tests.v13_t2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms v13_t2


end V13

/-! ## Step V15: an instantiated summary is checked as a table -/

section V15

open Regions

/-! ### T1: a callee at its delegated root (V15.1, V15.2; W1–W4) -/

/-- The review's counterexample: `hoGood` with the callback's allocation at `[0]`, the very root
delegated to `k`, instead of `[0, 0]`. -/
def hoRoot : SumEnv := [(.param "k", [{ ident := [0], path := [0], kind := .alloc }])]

/-- V13's table of it: the delegation and its callee's allocation are two owners of `[0, 5]`, and
the table check refuses it, although the identity and root checks pass. -/
theorem v15_counterexample :
    (match instantiate hoRoot hoSum with
      | .ok flat => (identCheck flat).toBool && (rootCheck [[5]] (flatTable flat [5])).toBool &&
          !(check (flatTable flat [5])).toBool
      | .error _ => false) = true := by
  decide

/--
info: [Except.error "the region of owner 2 does not strictly contain the region [0, 5] of its child, owner 3"]
-/
#guard_msgs in
#eval match instantiate hoRoot hoSum with
  | .ok flat => [check (flatTable flat [5])]
  | .error m => [.error m]

-- W2: the shape, by name.
/--
info: some "identity [1, 0] uses the region [0] delegated to identity [1] at its very root"
-/
#guard_msgs in
#eval match instantiate hoRoot hoSum with
  | .ok flat => descentFault flat
  | .error m => some m

-- W3: the callee's allocation is a use of the delegated root by its owner (owner 2, the
-- delegation); no second owner.
/--
info: Except.ok [{ owner := 0, suffix := [5], site := KicsLean.Site.branch, parent := none },
 { owner := 1, suffix := [1, 5], site := KicsLean.Site.branch, parent := some 0 },
 { owner := 2, suffix := [0, 5], site := KicsLean.Site.branch, parent := some 0 }]
-/
#guard_msgs in #eval instTable hoRoot hoSum [5]

/-- info: Except.ok [(2, { ident := [1, 0], path := [0], kind := Cleap.Bridge.Regions.UseKind.alloc })] -/
#guard_msgs in #eval (instantiate hoRoot hoSum).map fun flat => rootUses (canon flat)

/-- **T1.** `hoRoot` is accepted with a well-formed table (W3, by E1); `hoGood` unchanged: its
table has the callee's allocation as an owner of its own, and no root uses. -/
theorem v15_t1 :
    (instTable hoRoot hoSum [5]).toBool = true ∧
    (match instantiate hoGood hoSum with
      | .ok flat => (check (instTableOf flat [5])).toBool && (rootUses (canon flat)).isEmpty &&
          (instTableOf flat [5]).length == 4
      | .error _ => false) = true := by
  decide

/-- E1 on `hoRoot`, as a theorem rather than a computation. -/
theorem v15_e1_hoRoot (flat : Summary) (h : instantiate hoRoot hoSum = .ok flat) (s : List Nat) :
    check (instTableOf flat s) = .ok () :=
  instantiate_check h s

/-- A callee that delegates its whole received root on, and its own callee allocating below it:
the middle use folds into the delegation's owner, and the allocation's parent is that owner. -/
def deepRoot : SumEnv :=
  [(.param "k", [{ ident := [0], path := [0], kind := .delegate (.fn "g") },
    { ident := [0, 0], path := [0, 0], kind := .alloc }]),
   (.fn "g", [])]

/--
info: Except.ok [{ owner := 0, suffix := [5], site := KicsLean.Site.branch, parent := none },
 { owner := 1, suffix := [1, 5], site := KicsLean.Site.branch, parent := some 0 },
 { owner := 2, suffix := [0, 5], site := KicsLean.Site.branch, parent := some 0 },
 { owner := 4, suffix := [0, 0, 5], site := KicsLean.Site.branch, parent := some 2 }]
-/
#guard_msgs in #eval instTable deepRoot hoSum [5]

/-! ### T2: repeated identical uses (V15.3, W5) -/

/-- A summary listing one use twice: the identity check accepts it (one identity, one supply). -/
def twiceListed : Summary :=
  [{ ident := [0], path := [1], kind := .alloc }, { ident := [0], path := [1], kind := .alloc }]

/-- **T2.** V13's table gives the repeated use two owners of one region, which the table check
refuses; the canonical table has one owner for it and passes. -/
theorem v15_t2 :
    (identCheck twiceListed).toBool = true ∧ (check (flatTable twiceListed [5])).toBool = false ∧
      canon twiceListed = [{ ident := [0], path := [1], kind := .alloc }] ∧
      ((instTable [] twiceListed [5]).toOption.map List.length) = some 2 := by
  decide

/-! ### T3: a summary tied to its closure (V15.4, W6, E2) -/

/-- `hoLevel`'s callback as a closure: it captures `site 0 s` (path `[0]` in the caller's
coordinates) and draws one choice at the root of what it captures. -/
def kClosure : Closure :=
  { capture := [0], body := ⟨[{ ident := [0], path := [0], kind := .alloc }], .raw (by decide)⟩ }

/-- The same callback capturing the caller's own sub-supply `[1]` instead. -/
def kStolen : Closure := { kClosure with capture := [1] }

def bGood : Bindings := { fns := [], params := [("k", kClosure)] }
def bStolen : Bindings := { fns := [], params := [("k", kStolen)] }
def bTwice : Bindings := { fns := [], params := [("k", kClosure), ("k", kStolen)] }

/-- A summary as written that carries a `resolved` tag no instantiation produced. -/
def forged : Summary := hoSum ++ [{ ident := [2], path := [2], kind := .delegate (.resolved "k") }]

/--
info: [Except.ok [{ ident := [0], path := [1], kind := Cleap.Bridge.Regions.UseKind.alloc },
  { ident := [1],
    path := [0],
    kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.resolved "k") },
  { ident := [1, 0], path := [0, 0], kind := Cleap.Bridge.Regions.UseKind.alloc }],
 Except.error "the summary supplied for `k` reaches the region [0, 1], outside the region [0] delegated to it",
 Except.error "a higher-order parameter is bound twice",
 Except.error "identity [2] carries a `resolved` tag that no validated instantiation produced"]
-/
#guard_msgs in
#eval [instantiateV bGood hoSum, instantiateV bStolen hoSum, instantiateV bTwice hoSum,
  instantiateV bGood forged]

/-- **T3.** The closure's summary is computed from the closure (it agrees with V13's hand-supplied
`hoGood`); a closure capturing the wrong sub-supply, a parameter bound twice and a raw `resolved`
tag are each refused. -/
theorem v15_t3 :
    (instantiateV bGood hoSum).toOption = (instantiate hoGood hoSum).toOption ∧
    (instantiateV bStolen hoSum).toBool = false ∧ (instantiateV bTwice hoSum).toBool = false ∧
    (instantiateV bGood forged).toBool = false := by
  decide

/-- E2 on `hoLevel`: the delegation to `k` is resolved by the one closure bound to it, and that
closure's allocation, under the delegation's identity, is in the result, inside `[0]`. -/
theorem v15_e2_hoLevel (out : Summary) (h : instantiateV bGood hoSum = .ok out) :
    ∃ c, ("k", c) ∈ bGood.params ∧ (∀ c', ("k", c') ∈ bGood.params → c' = c) ∧
      { ident := [1], path := [0], kind := .delegate (.resolved "k") } ∈ out ∧
      ∀ v ∈ c.summary, { v with ident := [1] ++ v.ident } ∈ out ∧ [0] <:+ v.path :=
  instantiateV_sound h (u := { ident := [1], path := [0], kind := .delegate (.param "k") })
    (by decide) rfl

/-- W6: what `instantiateV` returns is a validated summary, so it can be a closure body. -/
theorem v15_valid (out : Summary) (h : instantiateV bGood hoSum = .ok out) : Valid out :=
  instantiateV_valid h

/-! ### E3: one level of composition (W7) -/

/-- A caller of `addC`: its own choice at `site 1 s`, and `addC` called on the sub-supply
`site 0 s` in its first alternative. -/
def callC (n : Nat) (s : Supply) (a b : N.L) : KicsLean.N.L :=
  .choice (.prog (1 :: s)) [] fun
    | 0 => (V7Tests.addC.L n (0 :: s) a b).toRef
    | _ => .zero

/-- `callC`'s summary: the allocation at `[1]`, and the delegation of `[0]` to `addC`. -/
def callCSum : Summary :=
  [{ ident := [0], path := [1], kind := .alloc }, { ident := [1], path := [0], kind := .delegate (.fn "addC") }]

/-- Whatever a summary covers at the supply `p ++ s` lies in the region `p ++ s`. -/
theorem covers_suffix {sum : Summary} {p s r : List Nat} (h : Covers sum (p ++ s) r) : p ++ s <:+ r := by
  obtain ⟨u, -, ⟨-, rfl⟩ | ⟨-, hs⟩⟩ := h
  · exact List.suffix_append _ _
  · exact (List.suffix_append _ _).trans hs

/-- **E3 (W7).** `callC`'s summary, proved from `addC_summary`, a theorem quantified over every
supply, used at `0 :: s` as it stands: `addC`'s recursion is not unfolded, and `addC`'s summary
enters only through the region it covers. -/
theorem callC_summary (n : Nat) (s : Supply) (a b : N.L) {j : ID} {bs : List Nat}
    (h : Exposes (callC n s a b) j bs) :
    Mentions a.toRef (rootOf j) ∨ Mentions b.toRef (rootOf j) ∨ Covers callCSum s (rootOf j) := by
  rcases h.choice_inv with ⟨rfl, -⟩ | ⟨k, h⟩
  · exact .inr (.inr ⟨callCSum[0], by decide, .inl ⟨rfl, rfl⟩⟩)
  · match k, h with
    | 0, h =>
      rcases addC_summary n (0 :: s) a b h with hm | hm | hc
      · exact .inl hm
      · exact .inr (.inl hm)
      · exact .inr (.inr ⟨callCSum[1], by decide, .inr ⟨by decide, covers_suffix (p := [0]) hc⟩⟩)
    | _ + 1, h => nomatch h

/-! ### W1: the exact check runs the table check -/

/-- A table whose edges and roots are the generated ones but whose owner ids repeat: V13's exact
check would have passed it; it is refused now. -/
def v15DupOwner : List Entry := (layout [1] 3).map fun e => { e with owner := 0 }

/-- info: Except.error "an owner id is used twice" -/
#guard_msgs in #eval exactCheck addCSites [1] 3 [] v15DupOwner

/-! ### Pins -/

/-- info: 'Cleap.Bridge.Regions.instantiate_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms instantiate_check

/-- info: 'Cleap.Bridge.Regions.ownTable_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ownTable_check

/-- info: 'Cleap.Bridge.Regions.instTable_of_instantiate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms instTable_of_instantiate

/-- info: 'Cleap.Bridge.Regions.exactCheck_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exactCheck_check

/-- info: 'Cleap.Bridge.Regions.instantiateV_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms instantiateV_sound

/-- info: 'Cleap.Bridge.Regions.instantiateV_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms instantiateV_valid

/-- info: 'Cleap.Bridge.V10Tests.callC_summary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms callC_summary

end V15

/-! ## Step V16: composition coarse and precise; summaries emitted with the lift; closures tied to
their descriptions (doc/TASK-V16.md T1–T6) -/

section V16

open Regions

/-! ### V16.1 (F1): the coarse lemma -/

/-- `hoGood`'s instantiation of `hoLevel`'s summary, and the same with the callee's allocation
deleted while its delegation stays. -/
def v16Flat : Summary :=
  [{ ident := [0], path := [1], kind := .alloc }, { ident := [1], path := [0], kind := .delegate (.resolved "k") },
   { ident := [1, 0], path := [0, 0], kind := .alloc }]
def v16Dropped : Summary := v16Flat.take 2

theorem v16_flat : instantiate hoGood hoSum = .ok v16Flat := rfl

/-- **T1, coarse half.** `Covers` cannot tell the instantiation from the one with the child deleted:
both cover exactly what `hoLevel`'s own summary covers. -/
theorem v16_t1_coarse (s r : List Nat) :
    (Covers v16Flat s r ↔ Covers hoSum s r) ∧ (Covers v16Dropped s r ↔ Covers v16Flat s r) := by
  refine ⟨covers_instantiate v16_flat s r, ?_⟩
  constructor
  · rintro ⟨w, hw, h⟩; exact ⟨w, List.mem_of_mem_take hw, h⟩
  · rintro ⟨w, hw, h⟩
    simp only [v16Flat, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨_, by decide, h⟩
    · exact ⟨_, by decide, h⟩
    · rcases h with ⟨-, rfl⟩ | ⟨h, -⟩
      · exact ⟨v16Flat[1], by decide, .inr ⟨nofun, List.suffix_append [0] _⟩⟩
      · exact absurd rfl h

/-- **T1, precise half.** The trace check passes on the instantiation and fails on the deletion; on a
named callee (`addC` under `namedSum`) the same. -/
theorem v16_t1_precise :
    traceCheck hoGood hoSum v16Flat [5] = true ∧ traceCheck hoGood hoSum v16Dropped [5] = false := by
  decide

-- The trace of `hoLevel` under `hoGood`: the closure's allocation, captured (already in the
-- caller's coordinates), with its owner record.
/--
info: [({ via := { ident := [1],
             path := [0],
             kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.param "k") },
    src := { ident := [0], path := [0, 0], kind := Cleap.Bridge.Regions.UseKind.alloc },
    image := { ident := [1, 0], path := [0, 0], kind := Cleap.Bridge.Regions.UseKind.alloc },
    pathKind := Cleap.Bridge.Regions.PathKind.captured },
  true)]
-/
#guard_msgs in #eval hoSum.flatMap fun u => (images hoGood u).map fun im => (im, ownerOK v16Flat [5] im.image)


/-- `namedSum` under `addC`'s summary, and the same with `addC`'s allocation deleted. -/
def v16Named : Summary :=
  [{ ident := [0], path := [0], kind := .delegate (.fn "addC") }, { ident := [0, 0], path := [1, 0], kind := .alloc },
   { ident := [0, 1], path := [0, 0], kind := .delegate (.fn "addC") }, { ident := [1], path := [1], kind := .alloc }]
def v16NamedDropped : Summary := v16Named.eraseIdx 1

-- The rebased images of `addC`'s entries under `namedSum`'s delegation.
/--
info: [(Cleap.Bridge.Regions.PathKind.rebased,
  { ident := [0, 0], path := [1, 0], kind := Cleap.Bridge.Regions.UseKind.alloc }),
 (Cleap.Bridge.Regions.PathKind.rebased,
  { ident := [0, 1],
    path := [0, 0],
    kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.fn "addC") })]
-/
#guard_msgs in #eval namedSum.flatMap fun u => (images [(.fn "addC", addCSum)] u).map fun im => (im.pathKind, im.image)

/-- **T1 for a named callee**: the same, with rebased paths. -/
theorem v16_t1_named :
    instantiate [(.fn "addC", addCSum)] namedSum = .ok v16Named ∧
    traceCheck [(.fn "addC", addCSum)] namedSum v16Named [5] = true ∧
    traceCheck [(.fn "addC", addCSum)] namedSum v16NamedDropped [5] = false ∧
    (∀ s r, Covers v16NamedDropped s r ↔ Covers v16Named s r) := by
  refine ⟨rfl, by decide, by decide, fun s r => ?_⟩
  constructor
  · rintro ⟨w, hw, h⟩; exact ⟨w, List.mem_of_mem_eraseIdx hw, h⟩
  · rintro ⟨w, hw, h⟩
    simp only [v16Named, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨_, by decide, h⟩
    · rcases h with ⟨-, rfl⟩ | ⟨h, -⟩
      · exact ⟨v16Named[0], by decide, .inr ⟨nofun, List.suffix_append [1] _⟩⟩
      · exact absurd rfl h
    · exact ⟨_, by decide, h⟩
    · exact ⟨_, by decide, h⟩

/-- **F2 on `hoLevel`**: the closure's allocation is traced to its captured image, with its owner. -/
theorem v16_trace_hoLevel (out : Summary) (h : instantiateV bGood hoSum = .ok out) (s : List Nat) :
    ∃ c, ("k", c) ∈ bGood.params ∧ ∀ v ∈ c.summary,
      { v with ident := [1] ++ v.ident } ∈ out ∧ ownerOK out s { v with ident := [1] ++ v.ident } = true := by
  obtain ⟨c, hc, -, hv⟩ := (instantiateV_trace h (u := { ident := [1], path := [0], kind := .delegate (.param "k") })
    (by decide) s).2 "k" rfl
  exact ⟨c, hc, hv⟩

/-! ### Rebased closures (Fable's ruling, Q1) -/

/-- What the lifter emits for `twiceF f x = f (f x)` (`twiceF.summary` below): two applications of
`f`, two regions. -/
def twiceSum : Summary :=
  [{ ident := [0], path := [0], kind := .delegate (.param "f") }, { ident := [1], path := [1], kind := .delegate (.param "f") }]

/-- A lambda's body that draws one choice at its own supply (`useTwice.lam0.summary` below). -/
def lamSum : VSum := ⟨[{ ident := [0], path := [0], kind := .alloc }], .raw (by decide)⟩

/--
info: [Except.ok [{ ident := [0],
    path := [0],
    kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.fn "λf") },
  { ident := [0, 0], path := [0, 0], kind := Cleap.Bridge.Regions.UseKind.alloc },
  { ident := [1], path := [1], kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.fn "λf") },
  { ident := [1, 0], path := [0, 1], kind := Cleap.Bridge.Regions.UseKind.alloc }],
 Except.error "the summary supplied for `f` reaches the region [0, 0], outside the region [1] delegated to it"]
-/
#guard_msgs in
#eval [instantiateR [("f", lamSum)] ⟨[], []⟩ twiceSum,
  instantiateV ⟨[], [("f", { capture := [0], body := lamSum })]⟩ twiceSum]

/-- **Rebased against captured.** Bound as a rebased closure, `f` serves both applications, each at
its own region; bound as a captured closure (V15's `Closure`, one capture), it cannot. -/
theorem v16_twice :
    (instantiateR [("f", lamSum)] ⟨[], []⟩ twiceSum).toBool = true ∧
    (instantiateV ⟨[], [("f", { capture := [0], body := lamSum })]⟩ twiceSum).toBool = false := by
  decide


/-! ### V16.3: summaries emitted with the lift (T3), against the walker (T4a, brief test T4) -/

/-- A higher-order function: two applications of its parameter. -/
@[logic] def twiceF (f : N → N) (x : N) : N := f (f x)

/-- A lifted lambda handed to `twiceF`: it draws a choice at its own supply. -/
@[logic] def useTwice (x : N) : N := twiceF (fun y => N.succ y <|> N.zero) x

/-- An under-applied call handed to `twiceF`: its closure hands its whole supply to `addC`. -/
@[logic] def usePartial (x : N) : N := twiceF (V7Tests.addC x) x

/-- A recursive call of the group inside a lambda (Fable's ruling, Q1): a delegation to the unit
by name, not to the level itself. -/
@[logic] def lamRec : N → N
  | .zero => .zero
  | .succ x => twiceF (fun _ => lamRec x) x

/-- A function value bound by `let` and applied: its callee is unknown to the summary. -/
@[logic] def letFn (x : N) : N :=
  let g : N → N := fun y => N.succ y <|> y
  g (g x)

/-- Two identical-looking producers at distinct sites, each read twice (V16.5, T5). -/
@[logic] def coinsAt (x : N) : N :=
  let a := (N.zero <|> N.succ N.zero)
  let b := (N.zero <|> N.succ N.zero)
  V7Tests.addC (V7Tests.addC a a) (V7Tests.addC b (V7Tests.addC b x))

/-- Two producers bound by `let` inside a lifted lambda (V16.5 for closures): their origins are the
lambda's own, emitted as `lamCoins.lam0.origins`. -/
@[logic] def lamCoins (x : N) : N :=
  twiceF (fun y =>
    let a := (N.zero <|> y)
    let b := (N.zero <|> y)
    V7Tests.addC a b) x

/--
info: [Cleap.Bridge.V7Tests.addC.summary, Cleap.Bridge.V7Tests.addC.origins]
-/
#guard_msgs in
#logic_summary V7Tests.addC
/--
info: [Cleap.Bridge.V10Tests.addTwo.summary, Cleap.Bridge.V10Tests.addTwo.origins]
-/
#guard_msgs in
#logic_summary addTwo
/--
info: [Cleap.Bridge.V10Tests.addD.summary, Cleap.Bridge.V10Tests.addD.origins]
-/
#guard_msgs in
#logic_summary addD
/--
info: [Cleap.Bridge.V10Tests.twoHaz.summary, Cleap.Bridge.V10Tests.twoHaz.origins]
-/
#guard_msgs in
#logic_summary twoHaz
/--
info: [Cleap.Bridge.V10Tests.twiceF.summary, Cleap.Bridge.V10Tests.twiceF.origins]
-/
#guard_msgs in
#logic_summary twiceF
/--
info: [Cleap.Bridge.V10Tests.useTwice.summary,
 Cleap.Bridge.V10Tests.useTwice.origins,
 Cleap.Bridge.V10Tests.useTwice.lam0.summary,
 Cleap.Bridge.V10Tests.useTwice.lam0.origins,
 Cleap.Bridge.V10Tests.useTwice.lam0.supply,
 Cleap.Bridge.V10Tests.useTwice.lam0.fn]
-/
#guard_msgs in
#logic_summary useTwice
/--
info: [Cleap.Bridge.V10Tests.usePartial.summary,
 Cleap.Bridge.V10Tests.usePartial.origins,
 Cleap.Bridge.V10Tests.usePartial.lam0.summary,
 Cleap.Bridge.V10Tests.usePartial.lam0.origins,
 Cleap.Bridge.V10Tests.usePartial.lam0.supply,
 Cleap.Bridge.V10Tests.usePartial.lam0.fn]
-/
#guard_msgs in
#logic_summary usePartial
/--
info: [Cleap.Bridge.V10Tests.lamRec.summary,
 Cleap.Bridge.V10Tests.lamRec.origins,
 Cleap.Bridge.V10Tests.lamRec.lam0.summary,
 Cleap.Bridge.V10Tests.lamRec.lam0.origins,
 Cleap.Bridge.V10Tests.lamRec.lam0.supply,
 Cleap.Bridge.V10Tests.lamRec.lam0.fn]
-/
#guard_msgs in
#logic_summary lamRec
/--
info: [Cleap.Bridge.V10Tests.coinsAt.summary, Cleap.Bridge.V10Tests.coinsAt.origins]
-/
#guard_msgs in
#logic_summary coinsAt

/--
info: [Cleap.Bridge.V10Tests.letFn.summary,
 Cleap.Bridge.V10Tests.letFn.origins,
 Cleap.Bridge.V10Tests.letFn.lam0.summary,
 Cleap.Bridge.V10Tests.letFn.lam0.origins,
 Cleap.Bridge.V10Tests.letFn.lam0.supply,
 Cleap.Bridge.V10Tests.letFn.lam0.fn]
-/
-- `letFn` applies a let-bound function: since step V19.2 the lifter names it (the lambda the `let`
-- binds, J2), so its summary is emitted.
#guard_msgs in
#logic_summary letFn

/-- A function value bound by a pattern and applied: its receiver is unknown from the body (step
V19.2, J5). -/
@[logic] def headApp (fs : List (N → N)) (x : N) : N :=
  match fs with
  | [] => x
  | f :: _ => f x

/-- error: #logic_summary: `Cleap.Bridge.V10Tests.headApp` has no record: unknown receiver `head_1` (step V19.1) -/
-- `headApp` applies a pattern-bound function: refused, naming the cause, and nothing is added.
#guard_msgs in
#logic_summary headApp

/--
info: [{ ident := [0], path := [0], kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.self) },
 { ident := [1], path := [1], kind := Cleap.Bridge.Regions.UseKind.alloc }]
-/
#guard_msgs in
#eval V7Tests.addC.summary
/--
info: [{ ident := [0], path := [0], kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.self) },
 { ident := [1], path := [1], kind := Cleap.Bridge.Regions.UseKind.alloc }]
-/
#guard_msgs in
#eval addTwo.summary
/--
info: [{ ident := [0], path := [0], kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.self) },
 { ident := [1], path := [1], kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.self) },
 { ident := [2], path := [2], kind := Cleap.Bridge.Regions.UseKind.alloc }]
-/
#guard_msgs in
#eval addD.summary
/--
info: [{ ident := [0], path := [0], kind := Cleap.Bridge.Regions.UseKind.alloc },
 { ident := [1],
   path := [1],
   kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.fn "Cleap.Bridge.V10Tests.addTwo.L") }]
-/
#guard_msgs in
#eval twoHaz.summary
/--
info: [{ ident := [0], path := [0], kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.param "f") },
 { ident := [1], path := [1], kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.param "f") }]
-/
#guard_msgs in
#eval twiceF.summary
/--
info: [{ ident := [0],
   path := [1],
   kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.fn "Cleap.Bridge.V10Tests.twiceF.L") }]
-/
#guard_msgs in
#eval useTwice.summary
/--
info: [{ ident := [0], path := [0], kind := Cleap.Bridge.Regions.UseKind.alloc }]
-/
#guard_msgs in
#eval useTwice.lam0.summary
/--
info: [{ ident := [0],
   path := [0],
   kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.fn "Cleap.Bridge.V10Tests.twiceF.L") }]
-/
#guard_msgs in
#eval usePartial.summary
/--
info: [{ ident := [0],
   path := [],
   kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.fn "Cleap.Bridge.V7Tests.addC.L") }]
-/
#guard_msgs in
#eval usePartial.lam0.summary
/--
info: [{ ident := [0],
   path := [1],
   kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.fn "Cleap.Bridge.V10Tests.twiceF.L") }]
-/
#guard_msgs in
#eval lamRec.summary
/--
info: [{ ident := [0],
   path := [0],
   kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.fn "Cleap.Bridge.V10Tests.lamRec.G") }]
-/
#guard_msgs in
#eval lamRec.lam0.summary
/--
info: [{ ident := [0], path := [0], kind := Cleap.Bridge.Regions.UseKind.alloc },
 { ident := [1], path := [1], kind := Cleap.Bridge.Regions.UseKind.alloc },
 { ident := [2],
   path := [2],
   kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.fn "Cleap.Bridge.V7Tests.addC.L") },
 { ident := [3],
   path := [3],
   kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.fn "Cleap.Bridge.V7Tests.addC.L") },
 { ident := [4],
   path := [4],
   kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.fn "Cleap.Bridge.V7Tests.addC.L") },
 { ident := [5],
   path := [5],
   kind := Cleap.Bridge.Regions.UseKind.delegate (Cleap.Bridge.Regions.Callee.fn "Cleap.Bridge.V7Tests.addC.L") }]
-/
#guard_msgs in
#eval coinsAt.summary
/--
info: [([0], "a"), ([1], "b")]
-/
#guard_msgs in
#eval coinsAt.origins

/--
info: [Cleap.Bridge.V10Tests.lamCoins.summary,
 Cleap.Bridge.V10Tests.lamCoins.origins,
 Cleap.Bridge.V10Tests.lamCoins.lam0.summary,
 Cleap.Bridge.V10Tests.lamCoins.lam0.origins,
 Cleap.Bridge.V10Tests.lamCoins.lam0.supply,
 Cleap.Bridge.V10Tests.lamCoins.lam0.fn]
-/
#guard_msgs in
#logic_summary lamCoins
/--
info: [([0], "a"), ([1], "b")]
-/
#guard_msgs in
#eval lamCoins.lam0.origins
/-- **V16.5 for closures**: the unit's own origins hold none of the lambda's bindings. -/
example : lamCoins.origins = [] := rfl

/-- **V16.5 for closures** (Codex review of PR 228): the lambda's bindings are recorded beside the
lambda's summary, at the lambda's own identities. -/
theorem v16_t5_lam : lamCoins.lam0.origins = [([0], "a"), ([1], "b")] := rfl

open Lean Meta in
/-- **T4a** (brief test T4): the emitted summary of a level against the walker's reading of its
unfolding equation, up to identities (`sameUses`: the lifter numbers uses in the order it allocates
them, the walker in the order it meets them). Equal on every lifted body the walker reads: `addC`,
`addTwo`, `addD`, `twoHaz`, `twiceF`, `coinsAt`, `usePartial`. **Differences, explained:** on
`useTwice` and `lamRec` the walker refuses, since a lambda whose body draws sites is handed to a
lifted function (`twiceF.L`), which it does not model; the lifter knows that a lifted lambda takes
its own supply at each application (D27) and emits the lambda's body as a summary of its own
(`useTwice.lam0.summary`, `lamRec.lam0.summary`), bound as a rebased callee (`instantiateR`). -/
def emittedAgrees (emitted : Summary) (G : Name) (sup : Nat := 2) (cont : Option Nat := some 0) :
    MetaM Bool :=
  return sameUses emitted (← summaryOf G sup cont)

/--
info: true
-/
#guard_msgs in
#eval emittedAgrees V7Tests.addC.summary ``V7Tests.addC.G
/--
info: true
-/
#guard_msgs in
#eval emittedAgrees addTwo.summary ``addTwo.G
/--
info: true
-/
#guard_msgs in
#eval emittedAgrees addD.summary ``addD.G
/--
info: true
-/
#guard_msgs in
#eval emittedAgrees twoHaz.summary ``twoHaz.L (sup := 1) (cont := none)
/--
info: true
-/
#guard_msgs in
#eval emittedAgrees twiceF.summary ``twiceF.L (sup := 1) (cont := none)
/--
info: true
-/
#guard_msgs in
#eval emittedAgrees coinsAt.summary ``coinsAt.L (sup := 1) (cont := none)
/--
error: a callback that uses the supply is passed to `twiceF.L`, whose calls of it are not modelled: refused
-/
#guard_msgs in
#eval emittedAgrees useTwice.summary ``useTwice.L (sup := 1) (cont := none)
/--
info: true
-/
#guard_msgs in
#eval emittedAgrees usePartial.summary ``usePartial.L (sup := 1) (cont := none)
/--
error: a callback that uses the supply is passed to `twiceF.L`, whose calls of it are not modelled: refused
-/
#guard_msgs in
#eval emittedAgrees lamRec.summary ``lamRec.G

/-! ### V16.4: a closure's description against the closure (T4b; brief tests T2, T3) -/

/-- A callback as a reference term: one choice at site `d` of its own supply, the argument in
its first alternative. -/
def kRef (d : Nat) (t : List Nat) (x : KicsLean.N.L) : KicsLean.N.L :=
  .choice (.prog (d :: t)) [] fun | 0 => x | _ => .zero

/-- The description of `kRef d`: one allocation at `[d]`. -/
def kDesc (d : Nat) : Summary := [{ ident := [0], path := [d], kind := .alloc }]

/-- `kRef d` conforms to its own description. -/
theorem kRef_conforms (d : Nat) : ConformsRef (kRef d) (kDesc d) := by
  intro t x j bs h
  rcases h.choice_inv with ⟨rfl, -⟩ | ⟨k, h⟩
  · exact .inr ⟨_, List.mem_singleton_self _, .inl ⟨rfl, rfl⟩⟩
  · match k, h with
    | 0, h => exact .inl (mentions_of_exposes h)
    | _ + 1, h => exact absurd h Exposes.not_zero

/-- **F3 (T4b) for V15's fixture.** `kClosure`'s body is `kDesc 0`, and `hoLevel`'s callback
`kRef 0` conforms to it. -/
theorem v16_f3 : kClosure.body.val = kDesc 0 ∧ ConformsRef (kRef 0) kClosure.body.val :=
  ⟨rfl, kRef_conforms 0⟩

/-- A description that does not account for the site `kRef d` draws fails. -/
theorem kRef_not_conforms {d e : Nat} (hne : d ≠ e) : ¬ ConformsRef (kRef d) (kDesc e) := by
  intro h
  rcases h [] .zero (j := .prog [d]) (bs := []) Exposes.here with hm | ⟨u, hu, ⟨-, hr⟩ | ⟨hk, -⟩⟩
  · cases hm
  · simp only [kDesc, List.mem_singleton] at hu; subst hu
    simp only [rootOf, List.append_nil, List.cons.injEq, and_true] at hr; exact hne hr
  · simp only [kDesc, List.mem_singleton] at hu; subst hu; exact hk rfl

/-- A callback bound with the description `kDesc e`, capturing `[0]`. -/
theorem kDesc_raw (e : Nat) : isRaw (kDesc e) = true := rfl

def kSwapped (e : Nat) : Closure := { capture := [0], body := ⟨kDesc e, .raw (kDesc_raw e)⟩ }

/-- **Brief test T2.** Two closures with one capture whose descriptions are exchanged: the
validated instantiation and the table accept both (each description is well formed and inside the
delegated region), and conformance refuses both. Exchanging the captures themselves (`[0]` against
`[1]`) is already refused by `instUse`'s region check (`kStolen`, V15). -/
theorem v16_t2 :
    (instantiateV ⟨[], [("k", kSwapped 1)]⟩ hoSum).toBool = true ∧
    (instantiateV ⟨[], [("k", kSwapped 0)]⟩ hoSum).toBool = true ∧
    (instTable (Bindings.env ⟨[], [("k", kSwapped 1)]⟩) hoSum [5]).toBool = true ∧
    (instTable (Bindings.env ⟨[], [("k", kSwapped 0)]⟩) hoSum [5]).toBool = true ∧
    ¬ ConformsRef (kRef 0) (kDesc 1) ∧ ¬ ConformsRef (kRef 1) (kDesc 0) :=
  ⟨by decide, by decide, by decide, by decide, kRef_not_conforms (by decide), kRef_not_conforms (by decide)⟩

/-- `addTwo`'s step allocates locally at `site 1 s` only. -/
theorem stTwo_local : StepLocal [1] stTwo := by
  intro n s p q j bs h
  rcases h.choice_inv with ⟨rfl, -⟩ | ⟨k, h⟩
  · exact .inr (.inr ⟨1, List.mem_singleton_self _, rfl⟩)
  · match k, h with
    | 0, h => exact .inl h.succ_inv
    | 1, h => exact .inl h.succ_inv.succ_inv
    | _ + 2, h => exact absurd h Exposes.not_fail

/-- I3 for `addTwo`: every exposed site is mentioned by an argument or covered by `addTwoSum`. -/
theorem addTwo_summary (n : Nat) (s : Supply) (a b : N.L) {j : ID} {bs : List Nat}
    (h : Exposes (addTwo.L n s a b).toRef j bs) :
    Mentions a.toRef (rootOf j) ∨ Mentions b.toRef (rootOf j) ∨ Covers addTwoSum s (rootOf j) := by
  rw [addTwo.toRef_recS] at h
  exact recLS_covers stTwo_local (fun _ _ _ h => mentions_of_exposes h)
    ⟨addTwoSum[0], by decide, rfl, rfl⟩
    (fun a ha => ⟨addTwoSum[1], by decide, rfl, by rw [List.mem_singleton.mp ha]; rfl⟩) n s _ h

/-- `mutConst`'s level is `addTwo`'s: `dup i (constK r)` is `addTwo`'s step on the shared result. -/
theorem mutConst_G_eq (k : Supply → N.L → N.L → N.L) (lvl : Nat) (x : N.L) :
    ∀ (s : Supply) (y : N.L), mutConst.G k lvl s y x = addTwo.G k lvl s y x := by
  induction x with
  | zero => intro s y; simp [mutConst.G, addTwo.G]
  | succ x ih => intro s y; simp [mutConst.G, addTwo.G, dup, constK, ih]
  | choice i ars alts ih => intro s y; simp [mutConst.G, addTwo.G, ih]
  | fail => intro s y; simp [mutConst.G, addTwo.G]
  | hole i => intro s y; simp [mutConst.G, addTwo.G]
  | guard g c x ih => intro s y; simp [mutConst.G, addTwo.G, ih]
  | cut => intro s y; simp [mutConst.G, addTwo.G]

/-- **Brief test T3, as a theorem (Fable's ruling, Q2).** `mutConst`'s fuel recursion is `addTwo`'s
lift, extensionally: Lean computes the shared recursive result once (referential transparency), so
no semantic statement, conformance included, can tell them apart. -/
theorem mutConst_eq_addTwo : ∀ (n : Nat) (s : Supply) (x y : N.L), mutConst.L n s x y = addTwo.L n s x y := by
  intro n
  induction n with
  | zero => intro s x y; simp [mutConst.L, addTwo.L, mutConst_G_eq]
  | succ m ih => intro s x y; simp [mutConst.L, addTwo.L, mutConst_G_eq, ih]

/-- So conformance holds for `mutConst` with `addTwo`'s description: the semantic check cannot see
the mutant. -/
theorem v16_t3_conforms (n : Nat) (s : Supply) (a b : N.L) {j : ID} {bs : List Nat}
    (h : Exposes (mutConst.L n s a b).toRef j bs) :
    Mentions a.toRef (rootOf j) ∨ Mentions b.toRef (rootOf j) ∨ Covers addTwoSum s (rootOf j) := by
  rw [mutConst_eq_addTwo] at h
  exact addTwo_summary n s a b h

-- What catches it is the identity side (T4a): the lifter records nothing for the hand-written
-- `mutConst` (refused below), and the walker refuses it (V15's T4 pin above).
/--
error: #logic_summary: `Cleap.Bridge.V10Tests.mutConst` has no recorded lift: `#logic_summary` reads what the lifter recorded when it lifted the definition (step V16.3)
-/
#guard_msgs in
#logic_summary mutConst

/-! ### V16.5: the originating binding (T7; brief test T5) -/

/-- **Brief test T5.** `coinsAt`'s two producers look alike (`N.zero <|> N.succ N.zero`), each read
twice; they are two identities with two origins, `a` and `b`. The origin is recorded for the keys
walk to read; it never merges two identities. -/
theorem v16_t5 :
    coinsAt.origins = [([0], "a"), ([1], "b")] ∧
    (coinsAt.summary.filter (·.kind == .alloc)).map (·.ident) = [[0], [1]] ∧
    (identCheck coinsAt.summary).toBool = true := by
  decide

/-! ### F4: owner numbers are internal (T8) -/

/-- `v16Flat` with its two independent top entries exchanged. -/
def v16Reordered : Summary := [v16Flat[1], v16Flat[0], v16Flat[2]]

/-- `v16Named` with its first and last entries exchanged. -/
def v16NamedReordered : Summary := [v16Named[3], v16Named[1], v16Named[2], v16Named[0]]

/-- **F4 (wanted), on two fixtures.** Reordering independent entries renumbers the owners (the
tables differ) but leaves the ownership relation (each region with its parent's region) the same. -/
theorem v16_f4 :
    (ownRel (instTableOf v16Flat [5])).isPerm (ownRel (instTableOf v16Reordered [5])) = true ∧
    instTableOf v16Flat [5] ≠ instTableOf v16Reordered [5] ∧
    (ownRel (instTableOf v16Named [5])).isPerm (ownRel (instTableOf v16NamedReordered [5])) = true ∧
    instTableOf v16Named [5] ≠ instTableOf v16NamedReordered [5] := by
  decide

/-! ### Pins -/

/--
info: 'Cleap.Bridge.Regions.covers_instantiate' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms covers_instantiate

/--
info: 'Cleap.Bridge.Regions.instantiateV_trace' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms instantiateV_trace

/--
info: 'Cleap.Bridge.Regions.traceCheck_of_instantiate' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms traceCheck_of_instantiate

/--
info: 'Cleap.Bridge.Regions.covers_instantiateR' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms covers_instantiateR

/--
info: 'Cleap.Bridge.V10Tests.v16_t2' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms v16_t2

/--
info: 'Cleap.Bridge.V10Tests.mutConst_eq_addTwo' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms mutConst_eq_addTwo

/--
info: 'Cleap.Bridge.V10Tests.v16_t3_conforms' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms v16_t3_conforms

end V16

/-! ## Step V17: what identifies a use (doc/TASK-V17.md) -/

section V17

open Regions

/-! ### V17.1: comparison up to a consistent renaming (T1, L1) -/

/-- The brief's first list: the second identity extends the first. -/
def t1Nested : Summary :=
  [{ ident := [0], path := [0], kind := .alloc }, { ident := [0, 0], path := [1], kind := .alloc }]

/-- The brief's second list: two unrelated identities. -/
def t1Apart : Summary :=
  [{ ident := [0], path := [0], kind := .alloc }, { ident := [1], path := [1], kind := .alloc }]

/-- **T1.** The multiset comparison accepts the pair; no consistent renaming exists (a theorem, not
a refusal of the search), and the check refuses. -/
theorem v17_t1 : sameUses t1Nested t1Apart = true ∧ ¬ SameHistory t1Nested [] t1Apart [] ∧
    historyCheck t1Nested [] t1Apart [] = false :=
  ⟨by decide,
   not_sameHistory_of_nested (u := t1Nested[0]) (v := t1Nested[1]) (by decide) (by decide)
     (List.isPrefixOf_iff_prefix.mp (by decide)) (by decide) (flat_of_flatB (by decide)),
   by decide⟩

/-- `t1Apart` renamed and reordered: the check finds the renaming. -/
def t1Renamed : Summary :=
  [{ ident := [7], path := [1], kind := .alloc }, { ident := [3], path := [0], kind := .alloc }]

theorem v17_renamed : SameHistory t1Apart [] t1Renamed [] := historyCheck_sound (by decide)

/-- **L1 on the emitted fixtures**: every emitted record's origins name identities of its summary,
so `SameHistory` is an equivalence on them (`sameHistory_refl`, `sameHistory_symm`,
`sameHistory_trans`); and every emitted summary is flat, so on them the multiset comparison is
enough up to renaming (`sameHistory_of_sameUses`). -/
theorem v17_l1_fixtures :
    originsInB coinsAt.summary coinsAt.origins = true ∧
    originsInB lamCoins.lam0.summary lamCoins.lam0.origins = true ∧
    originsInB addTwo.summary addTwo.origins = true ∧
    [V7Tests.addC.summary, addTwo.summary, addD.summary, twoHaz.summary, twiceF.summary,
      useTwice.summary, useTwice.lam0.summary, usePartial.summary, usePartial.lam0.summary,
      lamRec.summary, lamRec.lam0.summary, coinsAt.summary, lamCoins.summary,
      lamCoins.lam0.summary].all flatB = true := by
  decide

/-! ### T2 and L3: the link from the lifted body to the record (R6), on V16's fixtures

**The link is test-level.** For a body the walker reads, it is `SameHistory` between the walker's
reading of the body's own unfolding equation and the emitted record, decided by the sound checker
(an *equation*, up to renaming). The walker reads no origins, so origins are compared only between
emitted records. No production check consumes an emitted record yet. -/

open Lean Meta in
/-- **R6 by the walker**: the emitted record against the walker's reading of the actual body, up
to a consistent renaming (`historyCheck`, sound: `true` gives `SameHistory`). -/
def emittedHistory (emitted : Summary) (G : Name) (sup : Nat := 2) (cont : Option Nat := some 0) :
    MetaM Bool :=
  return historyCheck emitted [] (← summaryOf G sup cont) []

/--
info: [true, true, true, true, true, true, true]
-/
#guard_msgs in
#eval return [← emittedHistory V7Tests.addC.summary ``V7Tests.addC.G,
  ← emittedHistory addTwo.summary ``addTwo.G, ← emittedHistory addD.summary ``addD.G,
  ← emittedHistory twoHaz.summary ``twoHaz.L 1 none, ← emittedHistory twiceF.summary ``twiceF.L 1 none,
  ← emittedHistory coinsAt.summary ``coinsAt.L 1 none,
  ← emittedHistory usePartial.summary ``usePartial.L 1 none]

/-- The walker's reading of `coinsAt.L`, pinned: it numbers in traversal order, so identities and
subregions pair up differently from the emission. -/
def coinsWalked : Summary :=
  [{ ident := [0], path := [0], kind := .alloc }, { ident := [1], path := [1], kind := .alloc },
   { ident := [2], path := [5], kind := .delegate (.fn "Cleap.Bridge.V7Tests.addC.L") },
   { ident := [3], path := [2], kind := .delegate (.fn "Cleap.Bridge.V7Tests.addC.L") },
   { ident := [4], path := [4], kind := .delegate (.fn "Cleap.Bridge.V7Tests.addC.L") },
   { ident := [5], path := [3], kind := .delegate (.fn "Cleap.Bridge.V7Tests.addC.L") }]

/--
info: true
-/
#guard_msgs in
#eval return (← summaryOf ``coinsAt.L 1 none) == coinsWalked

/-- **L3 for `coinsAt`, as a theorem**: the emitted record and the pinned reading have the same
history. -/
theorem v17_l3_coinsAt : SameHistory coinsAt.summary [] coinsWalked [] := historyCheck_sound (by decide)

/-! #### Lambdas, read standalone

The walker refuses a body that hands a lambda drawing sites to a lifted function (V16, F3). Each
lambda is written out as a definition of its own and tied to the lifted body by `rfl`
(definitional equality: the lifted term is that lambda), and the walker reads the definition. -/

/-- `useTwice`'s lambda. -/
def useTwiceLam (s : Supply) (y : N.L) : N.L :=
  Cleap.choice2 (Cleap.Supply.idAt 0 s) (fun _ => y.succ) fun _ => N.L.zero

theorem useTwice_lam_link :
    useTwice.L = fun lvl s x => twiceF.L lvl (Cleap.Supply.site 1 s) useTwiceLam x := rfl

/-- `usePartial`'s closure, with its captured argument. -/
def usePartialLam (lvl : Nat) (x : N.L) (s : Supply) (a : N.L) : N.L := V7Tests.addC.L lvl s x a

theorem usePartial_lam_link :
    usePartial.L = fun lvl s x => twiceF.L lvl (Cleap.Supply.site 0 s) (usePartialLam lvl x) x := rfl

/-- `lamCoins`'s lambda. -/
def lamCoinsLam (lvl : Nat) (s : Supply) (y : N.L) : N.L :=
  have a := Cleap.choice2 (Cleap.Supply.idAt 0 s) (fun _ => N.L.zero) fun _ => y
  have b := Cleap.choice2 (Cleap.Supply.idAt 1 s) (fun _ => N.L.zero) fun _ => y
  V7Tests.addC.L lvl (Cleap.Supply.site 2 s) a b

theorem lamCoins_lam_link :
    lamCoins.L = fun lvl s x => twiceF.L lvl (Cleap.Supply.site 3 s) (lamCoinsLam lvl) x := rfl

/-- `lamRec`'s lambda, at a successor: a call of the group's unit by name at its own supply. -/
def lamRecLam (k : Supply → N.L → N.L) (lvl : Nat) (n : N.L) (s : Supply) (_y : N.L) : N.L :=
  lamRec.G k lvl (Cleap.Supply.site 0 s) n

theorem lamRec_lam_link (k : Supply → N.L → N.L) (lvl : Nat) (s : Supply) (n : N.L) :
    lamRec.G k lvl s n.succ = twiceF.L lvl (Cleap.Supply.site 1 s) (lamRecLam k lvl n) n := by
  simp [lamRec.G]; rfl

/--
info: [true, true, true, true]
-/
#guard_msgs in
#eval return [← emittedHistory useTwice.lam0.summary ``useTwiceLam 0 none,
  ← emittedHistory usePartial.lam0.summary ``usePartialLam 2 none,
  ← emittedHistory lamCoins.lam0.summary ``lamCoinsLam 1 none,
  ← emittedHistory lamRec.lam0.summary ``lamRecLam 3 none]

/-! ### V17.3: a fresh supply per application against a captured supply (T3, R5) -/

/-- What the lifter recorded for its function values: a fresh supply per application. -/
theorem v17_modes : useTwice.lam0.supply = .fresh ∧ usePartial.lam0.supply = .fresh ∧
    lamRec.lam0.supply = .fresh ∧ lamCoins.lam0.supply = .fresh := ⟨rfl, rfl, rfl, rfl⟩

/-- `useTwice`'s lambda as a validated summary. -/
def useTwiceLamV : VSum := ⟨useTwice.lam0.summary, .raw (by decide)⟩

/-- `twiceF`'s record with `useTwice`'s lambda bound by its recorded mode. -/
def twiceInst : Summary :=
  ((instantiateByMode [("f", useTwice.lam0.supply, useTwiceLamV)] ⟨[], []⟩ twiceF.summary).toOption).getD []

/-- **T3, a lifted value applied twice**: bound by its recorded mode, two applications draw at two
fresh regions, `[0, 0]` and `[0, 1]`. -/
theorem v17_t3_fresh :
    (instantiateByMode [("f", useTwice.lam0.supply, useTwiceLamV)] ⟨[], []⟩ twiceF.summary).toBool = true ∧
    ((twiceInst.filter (·.kind == .alloc)).map (·.path)) = [[0, 0], [0, 1]] := by
  decide

/-- **T3, a hand level with a captured supply applied twice**: both applications would use the one
capture `[0]`; the instantiation refuses (the second application's region `[1]` does not hold it). -/
theorem v17_t3_captured :
    (instantiateByMode [("f", .captured [0], useTwiceLamV)] ⟨[], []⟩ twiceF.summary).toBool = false := by
  decide

/-- Deterministic addition (no choice of its own, unlike `V7Tests.addC`). -/
@[logic] def addP : N → N → N
  | .zero, y => y
  | .succ x, y => N.succ (addP x y)

/-- A captured value that carries a choice: `c` is bound once, outside the lambda. -/
@[logic] def useShared (x : N) : N :=
  let c := (N.zero <|> N.succ N.zero)
  twiceF (fun y => addP c y) x

/--
info: [Cleap.Bridge.V10Tests.useShared.summary,
 Cleap.Bridge.V10Tests.useShared.origins,
 Cleap.Bridge.V10Tests.useShared.lam0.summary,
 Cleap.Bridge.V10Tests.useShared.lam0.origins,
 Cleap.Bridge.V10Tests.useShared.lam0.supply,
 Cleap.Bridge.V10Tests.useShared.lam0.fn]
-/
#guard_msgs in
#logic_summary useShared

/-- **T3, a captured value with a shared choice, record level**: the choice's site is in the unit's
record once, with origin `c`, and absent from the lambda's record. The mode `fresh` describes the
lambda's own supply, not its captured data. -/
theorem v17_t3_record :
    (useShared.summary.filter (·.kind == .alloc)).length = 1 ∧
    useShared.origins.map (·.2) = ["c"] ∧
    (useShared.lam0.summary.filter (·.kind == .alloc)).length = 0 ∧
    useShared.lam0.supply = .fresh := by
  decide

/-- **T3, the same value, value level** (kept apart from the record level, R1): only results
consistent with one choice of `c` occur: `c + (c + 0)` is `0` or `2`, never `1`. -/
theorem v17_t3_value :
    (Cleap.Tests.answers 32 (useShared.L 8 KicsLean.Supply.root N.L.zero)).isPerm
      [some N.zero, some (N.succ (N.succ N.zero))] = true := by
  decide

/-! ### V17.2: a table with an invalid parent reference (T4) -/

/-- Entry 1 names a parent, owner 2, that is not in the table. -/
def t4Table : List Entry :=
  [{ owner := 0, suffix := [5], site := .branch }, { owner := 1, suffix := [0, 5], site := .branch, parent := some 2 }]

/-- A renumbering injective on the table's owners (0 and 1) that sends the dangling 2 onto 0. -/
def t4σ (n : Nat) : Nat := if n = 2 then 0 else n

/-- **T4.** R4's premise fails (and `check` refuses the table); without it the conclusion of
`ownRel_renumber` is false: projected, the dangling parent looks like no parent (`none`), and
after the renumbering it looks like the root's region. -/
theorem v17_t4 :
    ¬ ValidParents t4Table ∧ (parentFault t4Table).isSome = true ∧
    (∀ e ∈ t4Table, ∀ e' ∈ t4Table, t4σ e.owner = t4σ e'.owner → e.owner = e'.owner) ∧
    ¬ (ownRel (t4Table.map (renum t4σ))).Perm (ownRel t4Table) := by
  refine ⟨fun h => ?_, by decide, by decide, fun h => ?_⟩
  · obtain ⟨e', he', ho⟩ := h t4Table[1] (by decide) 2 rfl
    simp [t4Table] at he'
    rcases he' with rfl | rfl <;> cases ho
  · have := (isPerm_iff_nc.mpr h)
    revert this; decide

/-! ### T5: a substituted record, and V16's two regressions -/

/-- **T5, another well-formed body's record substituted.** `addD`'s record for `addTwo`'s body:
the multiset comparison already differs, so no consistent renaming exists. -/
theorem v17_t5_substituted : ¬ SameHistory addD.summary [] addTwo.summary [] :=
  fun h => absurd (sameUses_of_sameHistory h) (by decide)

/-- **T5, a substitution no intensional check sees.** `addC` and `addTwo` have the same history
(a delegation to the level at `[0]`, an allocation at `[1]`): one's record substituted for the other
is undetectable by identity. -/
theorem v17_t5_same : SameHistory V7Tests.addC.summary [] addTwo.summary [] := historyCheck_sound (by decide)

/-- The flat relabelling of `twiceInst`: same subregions and kinds, fresh unrelated identities. -/
def twiceFlat : Summary := twiceInst.mapIdx fun i u => { u with ident := [i] }

/-- **Where the multiset comparison hides a difference.** Every emitted summary is flat
(`v17_l1_fixtures`), so between emitted records `sameUses` loses nothing (R3). An instantiation
is not flat: `twiceInst` places each allocation of the lambda under its application's identity.
Against its flat relabelling `sameUses` accepts and `SameHistory` refuses. -/
theorem v17_t5_nested : sameUses twiceInst twiceFlat = true ∧ ¬ SameHistory twiceInst [] twiceFlat [] :=
  ⟨by decide,
   not_sameHistory_of_nested (u := twiceInst[0]) (v := twiceInst[1]) (by decide) (by decide)
     (List.isPrefixOf_iff_prefix.mp (by decide)) (by decide) (flat_of_flatB (by decide))⟩

open Lean Meta in
/-- The emitted record of a unit, by its name, from the generated declarations (step V17.4,
Fable's ruling item 9). An absent record means the provenance this route needs is not available;
it does not say the program is wrong (R8). -/
def recordOf (u : Name) : MetaM Name := do
  let n := u ++ `summary
  unless (Cleap.Meta.generatedExt.getState (← getEnv)).contains n do
    throwError m!"no emitted record for `{u}`: the provenance this route needs is not available \
      (an absent record does not say the program is wrong)"
  return n

/--
info: `Cleap.Bridge.V10Tests.addTwo.summary
-/
#guard_msgs in
#eval recordOf `Cleap.Bridge.V10Tests.addTwo

/--
error: no emitted record for `Cleap.Bridge.V10Tests.mutConst`: the provenance this route needs is not available (an absent record does not say the program is wrong)
-/
-- **T5, `mutConst`**: caught by the absence of provenance (no record; the walker refuses it,
-- V15's T4 pin). Conformance does not catch it (`v16_t3_conforms`).
#guard_msgs in
#eval recordOf `Cleap.Bridge.V10Tests.mutConst

/-- **T5, exchanged captures**: caught by conformance (inclusion, not history), as in V16. -/
theorem v17_t5_swapped : ¬ ConformsRef (kRef 0) (kDesc 1) ∧ ¬ ConformsRef (kRef 1) (kDesc 0) :=
  ⟨v16_t2.2.2.2.2.1, v16_t2.2.2.2.2.2⟩

/-! ### Pins -/

/--
info: 'Cleap.Bridge.Regions.sameHistory_symm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms sameHistory_symm

/--
info: 'Cleap.Bridge.Regions.sameHistory_of_sameUses' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms sameHistory_of_sameUses

/--
info: 'Cleap.Bridge.Regions.historyCheck_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms historyCheck_sound

/--
info: 'Cleap.Bridge.Regions.ownRel_renumber' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ownRel_renumber

/--
info: 'Cleap.Bridge.Regions.ownTable_renames' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ownTable_renames

/--
info: 'Cleap.Bridge.V10Tests.v17_t4' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms v17_t4

/--
info: 'Cleap.Bridge.V10Tests.v17_t5_nested' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms v17_t5_nested

end V17

end Cleap.Bridge.V10Tests
