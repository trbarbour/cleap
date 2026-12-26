import Cleap.Bridge.REP31Source
import Cleap.Tests.REP28Guards

/-!
# Cleap.Tests.REP31Links: the link premise derived, used, and broken (step REP31)

doc/TASK-LEAN-AFTER-625.md, "REP31"; `Cleap/Bridge/REP31Linked.lean`, `Cleap/Bridge/REP31Source.lean`.

1. Queries that `@[logic]` generated for step REP28 are translations of programs of the source language, at every fuel and
   supply. So their trees are linked at every fuel, where REP28 checked one fuel.
2. Counts with an alias, a fixed bit, an unread draw and a draw with three alternatives.
3. Each premise is broken on its own: a label used twice, an ID left out of the world, a run that was cut, a result that isn't
   read, an ID that is an argument, and a constructor that the language doesn't have.
-/

namespace Cleap.Tests.REP31Links

open Cleap.REP24 Cleap.REP28 Cleap.REP31
open Cleap.Tests.REP28Guards
open KicsLean (DecisionMap Decision ID Supply Constraint levels searchAt)

/-- The library's reference bits. The generated queries have their own type `Bool.L`, with `toRef` between the two. -/
abbrev Ref := KicsLean.Bool.L

/-! ## Generated queries are translations -/

/-- `let x := free; let y := free; body`, with the labels 0 and 1. In the body `y` is variable 0 and `x` variable 1. -/
def bits2 (body : Src 2) : Src 0 := .bind (.free 0) (.bind (.free 1) body)
def vx : Src 2 := .var 1
def vy : Src 2 := .var 0
def tt {Γ : Nat} : Src Γ := .lit true
def ff {Γ : Nat} : Src Γ := .lit false

def sameS : Src 0 := bits2 (.post (.eq 2 vx vy) tt)
def chosenS : Src 0 := .bind (.or 0 ff tt) (.bind (.or 1 ff tt) (.post (.eq 2 vx vy) tt))
/-- Where `x` was read as `true`, the generator has already replaced it by `true`; so here and in `sometimesS`. -/
def readS : Src 0 := bits2 (.post (.eq 2 vx vy) (.test vx (.test tt vy ff) vy))
def neverS : Src 0 := bits2 (.post (.eq 2 vx vy) (.post (.eq 3 vx ff) (.post (.eq 4 vy tt) tt)))
def sometimesS : Src 0 := bits2 (.test vx (.post (.eq 2 tt vy) tt) ff)
def lazyS : Src 0 := bits2 (.test vx (.test vy tt ff) ff)

/-- `&>` at the generated type is that of the reference. -/
theorem ensure_ref (t : Bool.L) (n : Nat) (b : Ref) :
    (KicsLean.ensure.L n b t).toRef = KicsLean.ensure.L n b t.toRef := by
  have body : ∀ (k : Ref → Bool.L) (k' : Ref → Ref), (∀ b, (k b).toRef = k' b) →
      ∀ b, (KicsLean.ensure.G t k b).toRef = KicsLean.ensure.G t.toRef k' b := by
    intro k k' h b
    induction b with
    | choice i ars alts ih => exact congrArg (KicsLean.Bool.L.choice i ars) (funext ih)
    | hole i => exact congrArg (KicsLean.Bool.L.choice i [0, 0]) (funext fun
      | 0 => h _
      | 1 => h _
      | _ + 2 => rfl)
    | guard g c b ih => exact congrArg (KicsLean.Bool.L.guard g c) ih
    | _ => rfl
  induction n generalizing b with
  | zero => exact body _ _ (fun _ => rfl) b
  | succ n ih => exact body _ _ ih b

/-- A match that the generator made, `M n f t`, is the match of the translation. -/
def IsTest (M : Nat → (Unit → Bool.L) → (Unit → Bool.L) → Bool.L → Bool.L) : Prop :=
  ∀ n f t b, (M n f t b).toRef = test (t ()).toRef (f ()).toRef n b.toRef

/-- One induction for all generated matches on a bit. `G` is the generator's body, and each premise is one of its equations. -/
theorem isTest {M : Nat → (Unit → Bool.L) → (Unit → Bool.L) → Bool.L → Bool.L}
    (G : (Bool.L → Bool.L) → Nat → (Unit → Bool.L) → (Unit → Bool.L) → Bool.L → Bool.L)
    (h₀ : ∀ f t b, M 0 f t b = G KicsLean.cutK 0 f t b := by intros; rfl)
    (h₁ : ∀ n f t b, M (n + 1) f t b = G (M n f t) (n + 1) f t b := by intros; rfl)
    (hf : ∀ k n f t, G k n f t .false = f () := by intros; rfl) (ht : ∀ k n f t, G k n f t .true = t () := by intros; rfl)
    (hc : ∀ k n f t i ars alts, G k n f t (.choice i ars alts) = .choice i ars fun q => G k n f t (alts q) := by intros; rfl)
    (hx : ∀ k n f t, G k n f t .fail = .fail := by intros; rfl)
    (hh : ∀ k n f t i, G k n f t (.hole i) = choice2 i (fun _ => k .false) (fun _ => k .true) := by intros; rfl)
    (hg : ∀ k n f t g c b, G k n f t (.guard g c b) = .guard g c (G k n f t b) := by intros; rfl)
    (hz : ∀ k n f t, G k n f t .cut = .cut := by intros; rfl) : IsTest M := by
  have body : ∀ n f t (k : Bool.L → Bool.L) (k' : Ref → Ref), (∀ b, (k b).toRef = k' b.toRef) →
      ∀ b, (G k n f t b).toRef = test.G (t ()).toRef (f ()).toRef k' b.toRef := by
    intro n f t k k' h b
    induction b with
    | false => rw [hf]; rfl
    | true => rw [ht]; rfl
    | choice i ars alts ih => rw [hc]; exact congrArg (KicsLean.Bool.L.choice i ars) (funext ih)
    | fail => rw [hx]; rfl
    | hole i =>
      rw [hh]
      exact congrArg (KicsLean.Bool.L.choice i [0, 0]) (funext fun
        | 0 => h _
        | 1 => h _
        | _ + 2 => rfl)
    | guard g c b ih => rw [hg]; exact congrArg (KicsLean.Bool.L.guard g c) ih
    | cut => rw [hz]; rfl
  intro n f t b
  induction n generalizing b with
  | zero => rw [h₀]; exact body _ _ _ _ _ (fun _ => rfl) b
  | succ n ih => rw [h₁]; exact body _ _ _ _ _ ih b

theorem choose_ref (n k : Nat) (s : Supply) {Γ : Nat} (env : Fin Γ → Ref) :
    (choice2 (Supply.idAt k s) (fun _ => Bool.L.false) fun _ => .true).toRef = (Src.or k ff tt).lift (.at s) n env :=
  congrArg (KicsLean.Bool.L.choice _ [0, 0]) (funext fun
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl)

/-- **Six generated queries are translations of source programs**, at every fuel and supply. -/
theorem translations (n : Nat) (s : Supply) :
    (same.L n s).toRef = sameS.lift (.at s) n nobody ∧
    (sameChosen.L n s).toRef = chosenS.lift (.at s) n nobody ∧
    (sameRead.L n s).toRef = readS.lift (.at s) n nobody ∧
    (never.L n s).toRef = neverS.lift (.at s) n nobody ∧
    (sometimes.L n s).toRef = sometimesS.lift (.at s) n nobody ∧
    (lazyAnd.L n s).toRef = lazyS.lift (.at s) n nobody := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (ensure_ref _ n _).trans ?_
    rw [Bool.L.toRef_ofRef]; rfl
  · refine (ensure_ref _ n _).trans ?_
    rw [Bool.L.toRef_ofRef]
    refine congrArg (KicsLean.ensure.L n · _) ?_
    exact congr (congrArg (KicsLean.unify (Supply.site 2 s)) (choose_ref n 0 s nobody)) (choose_ref n 1 s (push _ nobody))
  · refine (ensure_ref _ n _).trans ?_
    rw [Bool.L.toRef_ofRef, isTest sameRead.M1.G, isTest sameRead.M2.G]; rfl
  · refine (ensure_ref _ n _).trans ?_
    rw [Bool.L.toRef_ofRef, ensure_ref, Bool.L.toRef_ofRef, ensure_ref, Bool.L.toRef_ofRef]; rfl
  · refine ((isTest sometimes.M1.G) n _ _ _).trans ?_
    rw [ensure_ref, Bool.L.toRef_ofRef]; rfl
  · refine ((isTest lazyAnd.M1.G) n _ _ _).trans ?_
    rw [isTest lazyAnd.M2.G]; rfl

theorem linked_query {t : Bool.L} {s : Supply} {n : Nat} {p : Src 0} (h : t.toRef = p.lift (.at s) n nobody) (hp : p.Fresh) :
    LinkedTree (p.world (.at s)) t :=
  linkedTree_ref Bool.L.refMaps (show LinkedTree _ t.toRef by rw [h]; exact Src.lift_linked_fresh hp n)

/-- **Their trees are linked, at every fuel and supply.** Step REP28 computed this for one fuel at the root supply. -/
theorem all_linked (n : Nat) (s : Supply) :
    LinkedTree (sameS.world (.at s)) (same.L n s) ∧ LinkedTree (chosenS.world (.at s)) (sameChosen.L n s) ∧
    LinkedTree (readS.world (.at s)) (sameRead.L n s) ∧ LinkedTree (neverS.world (.at s)) (never.L n s) ∧
    LinkedTree (sometimesS.world (.at s)) (sometimes.L n s) ∧ LinkedTree (lazyS.world (.at s)) (lazyAnd.L n s) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := translations n s
  exact ⟨linked_query h₁ (by decide), linked_query h₂ (by decide), linked_query h₃ (by decide),
    linked_query h₄ (by decide), linked_query h₅ (by decide), linked_query h₆ (by decide)⟩

/-- At the root supply, all six worlds are REP28's two bits. -/
theorem worlds : sameS.world .top = both ∧ chosenS.world .top = both ∧ readS.world .top = both ∧
    neverS.world .top = both ∧ sometimesS.world .top = both ∧ lazyS.world .top = both := by decide +kernel

/-! ## The count -/

/-- The total of the shares of the answers with the value `v`, and their number. -/
def found (W : World) (p : Src 0) (n budget : Nat) (v : Bool) : Nat × Nat :=
  let l := occurrences REP31.bit v (searchAt p.run n budget).answers
  (shares W l, l.length)

/-- **An alias, a fixed bit, an unread draw and a draw with three alternatives.**
`let x := free; let y := free; let z := (false <|> true <|> true); let u := free;`
`(x =:= y) &> ((x =:= true) &> match y with | true => z | false => false)` -/
def fixedS : Src 0 :=
  .bind (.free 0) (.bind (.free 1) (.bind (.pick 2 false [true, true]) (.bind (.free 3)
    (.post (.eq 4 (.var 3) (.var 2)) (.post (.eq 5 (.var 3) tt) (.test (.var 2) (.var 1) ff))))))

/-- **By the theorem**: 24 ways to draw; four give `true` and two give `false`. The answers are two and one, with two ways
each, since `u` isn't read. The other 18 were refused by the guards. -/
theorem fixed_count : fixedS.ways true = 4 ∧ fixedS.ways false = 2 ∧
    found (fixedS.world .top) fixedS 1 20 true = (4, 2) ∧ found (fixedS.world .top) fixedS 1 20 false = (2, 1) ∧
    size (fixedS.world .top) = 24 := by
  have hq : (searchAt fixedS.run 1 20).flags.budgetCut = false := by decide +kernel
  have h : ∀ v, fixedS.ways v = (found (fixedS.world .top) fixedS 1 20 v).1 := Src.count_ways (by decide) (by decide) hq
  have r : found (fixedS.world .top) fixedS 1 20 true = (4, 2) ∧ found (fixedS.world .top) fixedS 1 20 false = (2, 1) := by
    decide +kernel
  exact ⟨(h true).trans (congrArg Prod.fst r.1), (h false).trans (congrArg Prod.fst r.2), r.1, r.2, by decide +kernel⟩

/-- **The same numbers from the list of outcomes**: no search, no label and no ID. -/
theorem fixed_apart : fixedS.ways true = 4 ∧ fixedS.ways false = 2 ∧ (fixedS.outcomes nobody).length = 24 := by decide +kernel

/-- The path of an answer: an alias for `y`, the fixed bit for both, and the draw of `z`. `u` has no entry. -/
theorem fixed_maps : (searchAt fixedS.run 1 20).answers.map KicsLean.Answer.map =
    [0, 1, 2].map fun k => [(.prog [2], .ctor k 0), (.prog [1], .ctor 1 0), (.prog [0], .alias (.prog [1]))] := by
  decide +kernel

/-! ## Freshness broken -/

/-- `x` and `y` differ. -/
def differ : Src 2 := .test vx (.test vy ff tt) (.test vy tt ff)
/-- The two unknowns have one label. -/
def reused : Src 0 := .bind (.free 0) (.bind (.free 0) differ)
def oneBit : World := [(.prog [0], 2)]

/-- **A label used twice joins two draws.** The source gives `true` in two ways of four. In the translation `x` and `y` are one
unknown, so they never differ, and the search finds only `false`.
* The tree is still linked in the world with the one ID, at every fuel. So the count is right for the *translation*, and the
  translation isn't the source.
* In the world that lists both draws, an ID has two entries, and the product formula fails too: the path has two completions
  and the product says one. -/
theorem reuse : ¬ reused.Fresh ∧ reused.ways true = 2 ∧ (bits2 differ).ways true = 2 ∧
    found (bits2 differ |>.world .top) (bits2 differ) 1 20 true = (2, 2) ∧
    (∀ n, LinkedTree oneBit (reused.lift .top n nobody)) ∧
    valued oneBit (reused.lift .top 1 nobody) true = 0 ∧ found oneBit reused 1 20 true = (0, 0) ∧
    found oneBit reused 1 20 false = (2, 2) ∧
    ¬ ((reused.world .top).map Prod.fst).Nodup ∧
    region (reused.world .top) [(.prog [0], .ctor 0 0)] = 2 ∧ share (reused.world .top) [(.prog [0], .ctor 0 0)] = 1 := by
  refine ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel, fun n => ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact Src.lift_linked (by decide +kernel) (fun e he => by cases List.mem_singleton.mp he; exact ⟨_, rfl⟩) reused
    (by decide +kernel) n

/-- One label for a bit and for a draw with three alternatives: no world with one entry for each ID holds both. -/
theorem no_world {W : World} (hW : (W.map Prod.fst).Nodup) (h₂ : (.prog [0], 2) ∈ W) : (.prog [0], 3) ∉ W :=
  fun h₃ => by cases size_unique hW h₂ h₃

/-! ## An ID left out of the world -/

/-- **The world without `y`.** At every fuel the first map of the tree makes `x` equal to an ID that the world doesn't have, so
the premise fails. The count fails as well: an assignment gives a missing ID the alternative 0, so `y` is false, and no
assignment gives `true`, where the search still files a share of one. -/
theorem omitted : (∀ n, ¬ LinkedTree oneBit (readS.lift .top n nobody)) ∧
    valued oneBit (readS.lift .top 1 nobody) true = 0 ∧ found oneBit readS 1 20 true = (1, 1) ∧
    found (readS.world .top) readS 1 20 true = (1, 1) ∧ readS.ways true = 1 := by
  refine ⟨fun n => ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  refine not_linkedTree (d := 1) (D := [(.prog [0], .alias (.prog [1]))]) ?_ (by decide +kernel)
  cases n <;> exact List.mem_singleton_self _

/-- `x`, beside a `y` that nobody reads. -/
def unreadS : Src 0 := bits2 (.test vx tt ff)

/-- **An unread draw may be left out without breaking the link**, but the count is then one of a smaller world: one assignment
instead of two. The theorem for the source uses the program's own world, which has both. -/
theorem omitted_unread : treeB (linkedB oneBit) (unreadS.lift .top 1 nobody) 9 [[]] = true ∧
    found oneBit unreadS 1 20 true = (1, 1) ∧ found (unreadS.world .top) unreadS 1 20 true = (2, 1) ∧
    unreadS.ways true = 2 := by decide +kernel

/-! ## A run that was cut -/

/-- **Without fuel** the link holds as at every fuel, and REP28's count is right for the program at that fuel, which has no
value anywhere. The source gives `true` once. The path that was cut holds the two missing ways.
**With too few nodes** the shares are short too: the path for `true` still waits after three nodes. `budgetCut` tells. -/
theorem cut_short : LinkedTree (readS.world .top) (readS.lift .top 0 nobody) ∧
    valued both (readS.lift .top 0 nobody) true = 0 ∧ found both readS 0 20 true = (0, 0) ∧ readS.ways true = 1 ∧
    (searchAt readS.run 0 20).flags = ⟨true, false, false⟩ ∧
    ((round (readS.lift .top 0 nobody) 20).1.cut.map (share both)).sum = 2 ∧
    (searchAt readS.run 1 3).flags = ⟨false, true, false⟩ ∧ found both readS 1 3 true = (0, 0) ∧
    ((round (readS.lift .top 1 nobody) 3).2.map (share both)).sum = 1 :=
  ⟨Src.lift_linked_fresh (by decide) 0, by decide +kernel⟩

/-! ## A result that isn't read -/

/-- `let x := free; x`: the answer is open. -/
def openS : Src 0 := .bind (.free 0) (.var 0)

/-- **The reader premise fails for an open answer.** Its one path stands for both values, and a reader that must say one bit
says `false` twice. The check on the source refuses the program; the link and the budget are fine. -/
theorem open_answer : openS.settled = false ∧ openS.Fresh ∧ (∀ n, LinkedTree (openS.world .top) (openS.lift .top n nobody)) ∧
    (searchAt openS.run 1 20).flags.budgetCut = false ∧ openS.ways true = 1 ∧ openS.ways false = 1 ∧
    found (openS.world .top) openS 1 20 true = (0, 0) ∧ found (openS.world .top) openS 1 20 false = (2, 1) :=
  ⟨by decide +kernel, by decide, Src.lift_linked_fresh (by decide), by decide +kernel⟩

/-! ## Terms outside the language -/

/-- **The first constructor that the grammar can't have**: a value with an argument. An unknown number has an alternative whose
decision has arity 1, and it is linked in no world, whatever sizes the world gives. (`succ` also adds an ID below this one, so
no finite list would hold all of them.) -/
theorem unknown_number (W : World) (i : ID) (k : KicsLean.N.L → Ref) : ¬ LinkedTree W (KicsLean.N.L.narrow i k) := by
  have hD : [(i, Decision.ctor 1 1)] ∈ levels (KicsLean.N.L.narrow i k : Ref) 1 :=
    List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  refine not_linkedTree hD ?_
  rfl

/-- An argument of `prog [0]`, and a choice on it after `prog [0] = prog [1]`. -/
def argument : ID := .arg 0 (.prog [0])
def below : Ref := .guard (.prog [9]) (.bind [(.prog [0], .alias (.prog [1]))]) (.choice argument [0, 0] fun _ => .true)
def withArgument : World := [(.prog [0], 2), (.prog [1], 2), (argument, 2)]

/-- **Why no ID of the world may be an argument.** The term is within its world. But the equality also moves the argument of
`prog [0]` to the argument of `prog [1]`, which the world doesn't have. The language draws only at sites, so it can't say this,
and the term isn't good either: nothing says that `prog [0]` has an argument. -/
theorem roots_needed : Within withArgument below ∧ (withArgument.map Prod.fst).Nodup ∧ ¬ Roots withArgument ∧
    ¬ LinkedTree withArgument below ∧ ¬ KicsLean.Bool.L.Good [] below := by
  refine ⟨?_, by decide +kernel, ?_, ?_, ?_⟩
  · refine .guard (fun bs e => ?_) (.choice (n := 2) (i := argument) (by decide +kernel) fun _ _ => .true)
    cases e
    exact linked_equal (n := 2) (by decide +kernel) (by decide +kernel)
  · intro h
    obtain ⟨_, h⟩ := h (argument, 2) (by decide +kernel)
    cases h
  · refine not_linkedTree (d := 2) (D := [(.arg 0 (.prog [1]), .ctor 0 0), (.prog [0], .alias (.prog [1]))]) ?_
      (by decide +kernel)
    decide +kernel
  · intro h
    cases h with
    | guard _ h => cases h with
      | choice h _ =>
        obtain ⟨_, _, h, _⟩ := h
        cases h

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP31.linkedTree_of_within' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms linkedTree_of_within
/-- info: 'Cleap.REP31.linkedTree_ref' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms linkedTree_ref
/-- info: 'Cleap.REP31.Src.lift_linked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Src.lift_linked
/-- info: 'Cleap.REP31.Src.lift_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Src.lift_good
/-- info: 'Cleap.REP31.Src.lift_settled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Src.lift_settled
/-- info: 'Cleap.REP31.Src.lift_sem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Src.lift_sem
/-- info: 'Cleap.REP31.Src.outcomes_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Src.outcomes_eq
/-- info: 'Cleap.REP31.Src.ways_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Src.ways_eq
/-- info: 'Cleap.REP31.Src.count_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Src.count_at
/-- info: 'Cleap.REP31.Src.count_ways' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Src.count_ways
/-- info: 'Cleap.Tests.REP31Links.translations' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms translations
/-- info: 'Cleap.Tests.REP31Links.all_linked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms all_linked
/-- info: 'Cleap.Tests.REP31Links.fixed_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fixed_count
/-- info: 'Cleap.Tests.REP31Links.reuse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms reuse
/-- info: 'Cleap.Tests.REP31Links.omitted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms omitted
/-- info: 'Cleap.Tests.REP31Links.cut_short' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms cut_short
/-- info: 'Cleap.Tests.REP31Links.open_answer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms open_answer
/-- info: 'Cleap.Tests.REP31Links.unknown_number' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms unknown_number
/-- info: 'Cleap.Tests.REP31Links.roots_needed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms roots_needed

end Cleap.Tests.REP31Links
