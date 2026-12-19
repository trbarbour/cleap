import Cleap.Meta.PairTarget
import Cleap.Bridge.Regions
import Cleap.Bridge.ReadSetTerm
import Cleap.Bridge.V8Tests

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
-/

namespace Cleap.Bridge.V10Tests

open Cleap.Source (Val Derives Env Le)
open KicsLean (Valuation GTerm ID Supply)
open KicsLean.N.L (Approx)
open Cleap.Tests (N)
open Cleap.Tests.AtomSurface (val)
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
    simp only [allocRegions, innermost, if_neg h0, if_pos h1]; rfl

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
  · subst h0; rw [if_pos rfl] at h; cases h; decide
  · rw [if_neg h0] at h
    by_cases h1 : [1] <:+ c
    · rw [if_pos h1] at h; cases h
      have hn : ¬ [0] <:+ c := by
        rintro ⟨u, hu⟩
        obtain ⟨v, hv⟩ := h1
        have := congrArg List.getLast? (hu.trans hv.symm)
        simp at this
      show Option.map Entry.site (innermost allocRegions _) = _
      simp only [allocRegions, innermost, if_neg hn, if_pos h1]; rfl
    · rw [if_neg h1] at h; cases h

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
    choose_prog r' r b a (by show (if b = b then r a else r b) = r a; rw [if_pos rfl])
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
/-- The site digit of `e` when `e` is `site j s` for the level's supply `s`. -/
def siteDigit (s e : Expr) : MetaM (Option Nat) := do
  if e.isAppOfArity ``Cleap.Supply.site 2 && e.appArg! == s then
    return (← whnf e.appFn!.appArg!).rawNatLit?
  return none

open Lean Meta in
/-- One pass of the walker, by structural recursion on the term: every application node `f a`
whose head is the level `G` and whose argument `a` is `site j s` records a recursive call at `j`;
every `idAt j s` records an allocation at `j`; a `site j s` handed to any other head is refused. -/
def callSitesGo (G : Name) (s : Expr) : Expr → Array Nat × Array Nat →
    MetaM (Array Nat × Array Nat)
  | e@(.app f a), acc => do
    let mut (recs, allocs) := acc
    if let some j ← siteDigit s a then
      if e.getAppFn.isConstOf G then recs := recs.push j
      else throwError "site {j} is handed to `{e.getAppFn}`, not a recursive call: unclassified"
    if e.isAppOfArity ``Cleap.Supply.idAt 2 && a == s then
      if let some j := (← whnf f.appArg!).rawNatLit? then allocs := allocs.push j
    let acc ← callSitesGo G s f (recs, allocs)
    if (← siteDigit s a).isSome then return acc else callSitesGo G s a acc
  | .lam _ t b _, acc => do callSitesGo G s b (← callSitesGo G s t acc)
  | .forallE _ t b _, acc => do callSitesGo G s b (← callSitesGo G s t acc)
  | .letE _ t v b _, acc => do
    callSitesGo G s b (← callSitesGo G s v (← callSitesGo G s t acc))
  | .mdata _ e, acc => callSitesGo G s e acc
  | .proj _ _ e, acc => callSitesGo G s e acc
  | _, acc => return acc

open Lean Meta in
/-- **The walker (Z2).** The call sites of one level of a generated recursion with a supply, found
by walking the right side of its successor equation (`callSitesGo`). A digit handed to anything
else, a higher-order callee included, is refused, not classified. A call repeated with one supply
is one call site: the equation lemma inlines `addTwo`'s `let r := …`, and two occurrences at
`site 0 s` are one identity (step V8's stable identity). -/
def callSitesOf (G : Name) : MetaM CallSites := do
  let eqS ← Cleap.Meta.PairGen.eqnAt G ``Cleap.Tests.N.L.succ
  forallTelescopeReducing (← inferType (mkConst eqS)) fun xs b => do
    let some (_, _, r) := b.eq? | throwError "`{eqS}` is not an equation"
    let (recs, allocs) ← callSitesGo G xs[2]! r (#[], #[])
    return { recs := recs.toList.eraseDups, allocs := allocs.toList.eraseDups }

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
  ⟨by simp only [layoutOf, addCSites, if_pos, layoutOfAux_eq_layout], by decide, by decide⟩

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

end Cleap.Bridge.V10Tests
