import Cleap.Bridge.V21Read
import Cleap.Tests.RegressCore

/-!
# Cleap.Bridge.V21Twin: what the equations after inlining can't tell apart (step V21.2, H3)

doc/TASK-V21.md H3, T1, T3, T4 and its appendix. Hand-written levels of V20's class, on
`List.filter`'s matcher, that differ from each other only before inlining:

* `twice`: two independent recursive calls at one supply. Refusal G3 exists to refuse it.
* `shared`: one call, bound, its result read twice.

Both satisfy the class's equations with the same contexts, by `rfl`, so both have V20's `G3Inv`
(`twice_inv`, `shared_inv`). The obligation of `Cleap.Bridge.V21Occ` separates them: the
occurrences of `twice` fail it (`twice_fails`) and those of `shared` meet it (`shared_obl`). The
erasure of either's occurrences gives either's equation (`shared_erases_twice`), so a theorem about
data is evidence for a unit only when the data is the unit's own reading: `#record_compare` reads
the unit again.

The others are T3 and T4: one closure run once on each of two exclusive branches
(`closureBranches`) and twice on one path (`closureTwice`); a result discarded, from one binding
(`discardOne`) and from two calls (`discardTwo`); and a second call in another arm (`guardTwice`).
-/

namespace Cleap.Bridge.V21Twin

open KicsLean (Supply NonDet)
open Cleap.Bridge.V20Filter
open Cleap.Bridge.V21Occ

local notation "BL" => _root_.Bool.L
local notation "LL" => _root_.List.L

variable {α : Type} [NonDet α]

/-- An operation on two results. -/
def glue : LL α → LL α → LL α
  | .nil, y => y
  | x, _ => x

/-- The fuel levels over a step, as the lifter builds them. -/
def levels (G : (Supply → Pred α → LL α → LL α) → Nat → Supply → Pred α → LL α → LL α) :
    Nat → Supply → Pred α → LL α → LL α
  | 0 => fun s p x => G (fun _ _ _ => NonDet.cut) 0 s p x
  | n + 1 => fun s p x => G (fun s p t => levels G n s p t) (n + 1) s p x

omit [NonDet α] in
theorem levels_isL (G : (Supply → Pred α → LL α → LL α) → Nat → Supply → Pred α → LL α → LL α) :
    IsFilterL (levels G) G := ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- **The twin**: two independent recursive calls given one supply. -/
def twice.G (k : Supply → Pred α → LL α → LL α) (lvl : Nat) (s : Supply) (p : Pred α) :
    LL α → LL α
  | .nil => .nil
  | .cons h t =>
    let d := p (Cleap.Supply.site 0 s) h
    List.filter.M1.L lvl
      (fun _ => glue
        (twice.G k lvl (Cleap.Supply.site 1 s) p t)
        (twice.G k lvl (Cleap.Supply.site 1 s) p t))
      (fun _ => .cons h (twice.G k lvl (Cleap.Supply.site 2 s) p t))
      d
  | .choice i ars alts => NonDet.choice i ars fun j => twice.G k lvl s p (alts j)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s p)
  | .guard g c x => NonDet.guard g c (twice.G k lvl s p x)
  | .cut => NonDet.cut

/-- The twin's fuel function, as the lifter writes one. -/
def twice.L : Nat → Supply → Pred α → LL α → LL α
  | 0 => fun s p x => twice.G (fun _ _ _ => NonDet.cut) 0 s p x
  | n + 1 => fun s p x => twice.G (fun s p t => twice.L n s p t) (n + 1) s p x

/-- **Its sharing counterpart**: one call, whose result is read twice. -/
def shared.G (k : Supply → Pred α → LL α → LL α) (lvl : Nat) (s : Supply) (p : Pred α) :
    LL α → LL α
  | .nil => .nil
  | .cons h t =>
    let d := p (Cleap.Supply.site 0 s) h
    List.filter.M1.L lvl
      (fun _ =>
        let r := (shared.G k lvl (Cleap.Supply.site 1 s) p t)
        glue r r)
      (fun _ => .cons h (shared.G k lvl (Cleap.Supply.site 2 s) p t))
      d
  | .choice i ars alts => NonDet.choice i ars fun j => shared.G k lvl s p (alts j)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s p)
  | .guard g c x => NonDet.guard g c (shared.G k lvl s p x)
  | .cut => NonDet.cut

/-- One closure, run once on each of two exclusive branches. -/
def closureBranches.G (k : Supply → Pred α → LL α → LL α) (lvl : Nat) (s : Supply) (p : Pred α) :
    LL α → LL α
  | .nil => .nil
  | .cons h t =>
    let d := p (Cleap.Supply.site 0 s) h
    let c := fun _ : Unit => (closureBranches.G k lvl (Cleap.Supply.site 1 s) p t)
    List.filter.M1.L lvl
      (fun _ => c ())
      (fun _ => .cons h (c ()))
      d
  | .choice i ars alts => NonDet.choice i ars fun j => closureBranches.G k lvl s p (alts j)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s p)
  | .guard g c x => NonDet.guard g c (closureBranches.G k lvl s p x)
  | .cut => NonDet.cut

/-- One closure, run twice on one path, at the same argument. -/
def closureTwice.G (k : Supply → Pred α → LL α → LL α) (lvl : Nat) (s : Supply) (p : Pred α) :
    LL α → LL α
  | .nil => .nil
  | .cons h t =>
    let d := p (Cleap.Supply.site 0 s) h
    let c := fun _ : Unit => (closureTwice.G k lvl (Cleap.Supply.site 1 s) p t)
    List.filter.M1.L lvl
      (fun _ => glue (c ()) (c ()))
      (fun _ => .cons h (c ()))
      d
  | .choice i ars alts => NonDet.choice i ars fun j => closureTwice.G k lvl s p (alts j)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s p)
  | .guard g c x => NonDet.guard g c (closureTwice.G k lvl s p x)
  | .cut => NonDet.cut

/-- One call, bound, its result discarded. -/
def discardOne.G (k : Supply → Pred α → LL α → LL α) (lvl : Nat) (s : Supply) (p : Pred α) :
    LL α → LL α
  | .nil => .nil
  | .cons h t =>
    let d := p (Cleap.Supply.site 0 s) h
    List.filter.M1.L lvl
      (fun _ =>
        let _r := (discardOne.G k lvl (Cleap.Supply.site 1 s) p t)
        .nil)
      (fun _ => .cons h (discardOne.G k lvl (Cleap.Supply.site 2 s) p t))
      d
  | .choice i ars alts => NonDet.choice i ars fun j => discardOne.G k lvl s p (alts j)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s p)
  | .guard g c x => NonDet.guard g c (discardOne.G k lvl s p x)
  | .cut => NonDet.cut

/-- Two calls at one supply, both results discarded. -/
def discardTwo.G (k : Supply → Pred α → LL α → LL α) (lvl : Nat) (s : Supply) (p : Pred α) :
    LL α → LL α
  | .nil => .nil
  | .cons h t =>
    let d := p (Cleap.Supply.site 0 s) h
    List.filter.M1.L lvl
      (fun _ =>
        let _r := (discardTwo.G k lvl (Cleap.Supply.site 1 s) p t)
        let _r' := (discardTwo.G k lvl (Cleap.Supply.site 1 s) p t)
        .nil)
      (fun _ => .cons h (discardTwo.G k lvl (Cleap.Supply.site 2 s) p t))
      d
  | .choice i ars alts => NonDet.choice i ars fun j => discardTwo.G k lvl s p (alts j)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s p)
  | .guard g c x => NonDet.guard g c (discardTwo.G k lvl s p x)
  | .cut => NonDet.cut

/-- A second call outside the `cons` step: `shared`, whose guard arm makes its call twice and discards
one. Every equation is `shared`'s. -/
def guardTwice.G (k : Supply → Pred α → LL α → LL α) (lvl : Nat) (s : Supply) (p : Pred α) :
    LL α → LL α
  | .nil => .nil
  | .cons h t =>
    let d := p (Cleap.Supply.site 0 s) h
    List.filter.M1.L lvl
      (fun _ =>
        let r := (guardTwice.G k lvl (Cleap.Supply.site 1 s) p t)
        glue r r)
      (fun _ => .cons h (guardTwice.G k lvl (Cleap.Supply.site 2 s) p t))
      d
  | .choice i ars alts => NonDet.choice i ars fun j => guardTwice.G k lvl s p (alts j)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s p)
  | .guard g c x =>
    let _r := guardTwice.G k lvl s p x
    NonDet.guard g c (guardTwice.G k lvl s p x)
  | .cut => NonDet.cut

/-- `shared`, whose guard arm runs one delayed call twice and discards one result. The call is written
once, and every equation is `shared`'s. -/
def guardClosure.G (k : Supply → Pred α → LL α → LL α) (lvl : Nat) (s : Supply) (p : Pred α) :
    LL α → LL α
  | .nil => .nil
  | .cons h t =>
    let d := p (Cleap.Supply.site 0 s) h
    List.filter.M1.L lvl
      (fun _ =>
        let r := (guardClosure.G k lvl (Cleap.Supply.site 1 s) p t)
        glue r r)
      (fun _ => .cons h (guardClosure.G k lvl (Cleap.Supply.site 2 s) p t))
      d
  | .choice i ars alts => NonDet.choice i ars fun j => guardClosure.G k lvl s p (alts j)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s p)
  | .guard g c x => 
    let run := fun _ : Unit => guardClosure.G k lvl s p x
    NonDet.guard g c ((fun r _ => r) (run ()) (run ()))
  | .cut => NonDet.cut

/-- A second call that is the discarded argument of a function under a binding. -/
def redexDropped.G (k : Supply → Pred α → LL α → LL α) (lvl : Nat) (s : Supply) (p : Pred α) :
    LL α → LL α
  | .nil => .nil
  | .cons h t =>
    let d := p (Cleap.Supply.site 0 s) h
    List.filter.M1.L lvl
      (fun _ =>
        let r := (redexDropped.G k lvl (Cleap.Supply.site 1 s) p t)
        (fun _ : LL α => glue r r) (redexDropped.G k lvl (Cleap.Supply.site 1 s) p t))
      (fun _ => .cons h (redexDropped.G k lvl (Cleap.Supply.site 2 s) p t))
      d
  | .choice i ars alts => NonDet.choice i ars fun j => redexDropped.G k lvl s p (alts j)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s p)
  | .guard g c x => NonDet.guard g c (redexDropped.G k lvl s p x)
  | .cut => NonDet.cut

/-- One call, the argument of a function that reads it twice: one binding. -/
def redexShared.G (k : Supply → Pred α → LL α → LL α) (lvl : Nat) (s : Supply) (p : Pred α) :
    LL α → LL α
  | .nil => .nil
  | .cons h t =>
    let d := p (Cleap.Supply.site 0 s) h
    List.filter.M1.L lvl
      (fun _ =>
        let e : LL α := .nil
        (fun r : LL α => glue r (glue r e)) (redexShared.G k lvl (Cleap.Supply.site 1 s) p t))
      (fun _ => .cons h (redexShared.G k lvl (Cleap.Supply.site 2 s) p t))
      d
  | .choice i ars alts => NonDet.choice i ars fun j => redexShared.G k lvl s p (alts j)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s p)
  | .guard g c x => NonDet.guard g c (redexShared.G k lvl s p x)
  | .cut => NonDet.cut

/-- A second call inside the argument a delayed call is run at. -/
def unitArg.G (k : Supply → Pred α → LL α → LL α) (lvl : Nat) (s : Supply) (p : Pred α) :
    LL α → LL α
  | .nil => .nil
  | .cons h t =>
    let d := p (Cleap.Supply.site 0 s) h
    List.filter.M1.L lvl
      (fun _ =>
        let run := fun _ : Unit => (unitArg.G k lvl (Cleap.Supply.site 1 s) p t)
        run (let _r := (unitArg.G k lvl (Cleap.Supply.site 1 s) p t); ()))
      (fun _ => .cons h (unitArg.G k lvl (Cleap.Supply.site 2 s) p t))
      d
  | .choice i ars alts => NonDet.choice i ars fun j => unitArg.G k lvl s p (alts j)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s p)
  | .guard g c x => NonDet.guard g c (unitArg.G k lvl s p x)
  | .cut => NonDet.cut

/-- A second call inside the digit of the first one's supply. -/
def digitCall.G (k : Supply → Pred α → LL α → LL α) (lvl : Nat) (s : Supply) (p : Pred α) :
    LL α → LL α
  | .nil => .nil
  | .cons h t =>
    let d := p (Cleap.Supply.site 0 s) h
    List.filter.M1.L lvl
      (fun _ =>
        digitCall.G k lvl (Cleap.Supply.site ((fun _ : LL α => 1) (digitCall.G k lvl (Cleap.Supply.site 1 s) p t)) s) p t)
      (fun _ => .cons h (digitCall.G k lvl (Cleap.Supply.site 2 s) p t))
      d
  | .choice i ars alts => NonDet.choice i ars fun j => digitCall.G k lvl s p (alts j)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s p)
  | .guard g c x => NonDet.guard g c (digitCall.G k lvl s p x)
  | .cut => NonDet.cut

/-- `List.filter`'s matcher, but it runs its first continuation twice and discards one result. -/
def runsTwice.G {γ : Type} [NonDet γ] (k : _root_.Bool.L → LL γ) (lvl : Nat) (c c₁ : Unit → LL γ) : _root_.Bool.L → LL γ
  | .false => let _r := c (); c ()
  | .true => c₁ ()
  | .choice i ars alts => NonDet.choice i ars fun j => runsTwice.G k lvl c c₁ (alts j)
  | .fail => NonDet.fail
  | .hole i => _root_.Bool.L.narrow i k
  | .guard g cn x => NonDet.guard g cn (runsTwice.G k lvl c c₁ x)
  | .cut => NonDet.cut

/-- Its fuel levels. -/
def runsTwice.L {γ : Type} [NonDet γ] : Nat → (Unit → LL γ) → (Unit → LL γ) → _root_.Bool.L → LL γ
  | 0 => fun c c₁ x => runsTwice.G (fun _ => NonDet.cut) 0 c c₁ x
  | m + 1 => fun c c₁ x => runsTwice.G (fun x => runsTwice.L m c c₁ x) (m + 1) c c₁ x

/-- `shared` on that matcher: one call written, two run. -/
def matcherTwice.G (k : Supply → Pred α → LL α → LL α) (lvl : Nat) (s : Supply) (p : Pred α) :
    LL α → LL α
  | .nil => .nil
  | .cons h t =>
    let d := p (Cleap.Supply.site 0 s) h
    runsTwice.L lvl
      (fun _ =>
        let r := (matcherTwice.G k lvl (Cleap.Supply.site 1 s) p t)
        glue r r)
      (fun _ => .cons h (matcherTwice.G k lvl (Cleap.Supply.site 2 s) p t))
      d
  | .choice i ars alts => NonDet.choice i ars fun j => matcherTwice.G k lvl s p (alts j)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s p)
  | .guard g c x => NonDet.guard g c (matcherTwice.G k lvl s p x)
  | .cut => NonDet.cut

/-- A unit whose fuel level makes the level's call twice and discards one result. -/
def fuelTwice.G (k : Supply → Pred α → LL α → LL α) (lvl : Nat) (s : Supply) (p : Pred α) (x : LL α) :
    LL α := shared.G k lvl s p x

/-- Its fuel levels. -/
def fuelTwice.L : Nat → Supply → Pred α → LL α → LL α
  | 0 => fun s p x => fuelTwice.G (fun _ _ _ => NonDet.cut) 0 s p x
  | m + 1 => fun s p x =>
    let _r := fuelTwice.G (fun s p x => fuelTwice.L m s p x) (m + 1) s p x
    fuelTwice.G (fun s p x => fuelTwice.L m s p x) (m + 1) s p x

/-! ## H3: V20's invariant holds of both, the obligation of one -/

theorem filterM_isL : IsCaseBoolL (List.filter.M1.L (α := α)) List.filter.M1.G :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem filterM_isG : IsCaseBoolG (List.filter.M1.G (α := α)) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- The twin has the class's equations: its context reads the result twice. -/
theorem twice_class : IsFilterG (twice.G (α := α)) List.filter.M1.L 0 1 2 (fun _ r => glue r r)
    _root_.List.L.cons :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- Its counterpart has the same equations, with the same contexts. -/
theorem shared_class : IsFilterG (shared.G (α := α)) List.filter.M1.L 0 1 2 (fun _ r => glue r r)
    _root_.List.L.cons :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- **H3, 1.** The twin has V20's invariant, for every fuel, predicate and list. -/
theorem twice_inv (n : Nat) (p : Pred α) (x : LL α) : G3Inv (levels twice.G) 0 1 2 n p x :=
  filterClass_inv (levels_isL _) twice_class filterM_isL filterM_isG (by decide) (by decide) n p x

/-- **H3, 2.** So has its counterpart. -/
theorem shared_inv (n : Nat) (p : Pred α) (x : LL α) : G3Inv (levels shared.G) 0 1 2 n p x :=
  filterClass_inv (levels_isL _) shared_class filterM_isL filterM_isG (by decide) (by decide) n p x

/-- A discarded second call in the guard arm changes no equation either. -/
theorem guardTwice_class : IsFilterG (guardTwice.G (α := α)) List.filter.M1.L 0 1 2
    (fun _ r => glue r r) _root_.List.L.cons :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- Nor does a delayed call run twice in the guard arm. -/
theorem guardClosure_class : IsFilterG (guardClosure.G (α := α)) List.filter.M1.L 0 1 2
    (fun _ r => glue r r) _root_.List.L.cons :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- The matcher that runs its continuation twice has a matcher's equations, -/
theorem runsTwice_isL : IsCaseBoolL (runsTwice.L (γ := α)) runsTwice.G :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem runsTwice_isG : IsCaseBoolG (runsTwice.G (γ := α)) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- and the fuel level that makes its call twice has a fuel level's. -/
theorem fuelTwice_isL : IsFilterL (fuelTwice.L (α := α)) fuelTwice.G :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- The operations of both: `glue`, and `cons` of the element. -/
def ops (h : α) : Ops (LL α) := .ofLists .fail [] [.cons h] [glue]

/-- The twin's occurrences: two calls at `site 1 s` in the first continuation. -/
def twiceBody : Body := .mtch 0 (.tail (.op2 0 (.call 1) (.call 1))) (.tail (.op1 0 (.call 2)))

/-- Its counterpart's: one call, bound, read twice. -/
def sharedBody : Body :=
  .mtch 0 (.tail (.letV (.call 1) (.op2 0 (.ref 0) (.ref 0)))) (.tail (.op1 0 (.call 2)))

theorem twice_erases : Erases (twice.G (α := α)) List.filter.M1.L ops twiceBody :=
  fun _ _ _ _ _ _ => rfl

theorem shared_erases : Erases (shared.G (α := α)) List.filter.M1.L ops sharedBody :=
  fun _ _ _ _ _ _ => rfl

/-- The erasure of the counterpart's occurrences gives the twin's equation too: which data is a
unit's is the reading's part. -/
theorem shared_erases_twice : Erases (twice.G (α := α)) List.filter.M1.L ops sharedBody :=
  fun _ _ _ _ _ _ => rfl

omit [NonDet α] in
/-- **H3, 3. The twin fails the obligation**: where the predicate is false, one path runs two
occurrences given one supply. -/
theorem twice_fails (n : Nat) (s : Supply) (h : α) :
    ¬ OnePer (selF (fun _ _ => .false) n s h) twiceBody := by
  intro hO
  have r₁ : Runs (selF (fun _ _ => .false) n s h) [] twiceBody ([] ++ []) ⟨[0, 0], 1, true⟩ :=
    .fst (c := ⟨[0], 1, true⟩) .false (.tail (by decide))
  have r₂ : Runs (selF (fun _ _ => .false) n s h) [] twiceBody ([] ++ []) ⟨[0, 1], 1, true⟩ :=
    .fst (c := ⟨[1], 1, true⟩) .false (.tail (by decide))
  exact absurd (hO r₁ r₂ (.inl (List.prefix_refl _)) rfl) (by decide)

/-- So no evidence built on the twin's own occurrences exists. -/
theorem twice_no_obl [Inhabited α] {o : α → Ops (LL α)} {a j₁ j₂ : Nat} :
    ¬ G3Obl (levels twice.G) twice.G List.filter.M1.L o twiceBody a j₁ j₂ :=
  fun h => twice_fails 0 [] default (h.once _ 0 [] default)

/-- **H3, 4. Its counterpart meets it**: H1 and H2. -/
theorem shared_obl : G3Obl (levels shared.G) (shared.G (α := α)) List.filter.M1.L ops sharedBody
    0 1 2 :=
  g3Obl_of shared_erases filterM_isL filterM_isG (by decide) (by decide) shared_inv

end Cleap.Bridge.V21Twin
