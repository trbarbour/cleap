import Cleap.Bridge.REP41Draws

/-!
# Cleap.Tests.REP41Nested: nested values of depth two and three, counted and listed (step REP41)

doc/TASK-LEAN-AFTER-692.md, "REP41". The main type is `Nest`: `none | both (a : Opt) (b : Bool)` with
`Opt`: `none | some (c : Bool)`, a constructor without arguments beside a pair whose first part is optional.
-/

namespace Cleap.Tests.REP41Nested

open Cleap.REP41

/-! ## The types -/

/-- Lean's own version, with its own listing. The counts below are checked against it. -/
inductive Opt
  | none
  | some (c : Bool)

inductive Nest
  | none
  | both (a : Opt) (b : Bool)

def Opt.every : List Opt := [.none, .some false, .some true]

def Nest.every : List Nest :=
  [.none, .both .none false, .both .none true, .both (.some false) false, .both (.some false) true, .both (.some true) false,
    .both (.some true) true]

def bit : Ty .type := .data (.alt .nil (.alt .nil .none))
def opt (t : Ty .type) : Ty .type := .data (.alt .nil (.alt (.field t .nil) .none))
def record (t t' : Ty .type) : Ty .type := .data (.alt (.field t (.field t' .nil)) .none)
def nest : Ty .type := .data (.alt .nil (.alt (.field (opt bit) (.field bit .nil)) .none))
/-- One level more: an optional pair of optional pairs. -/
def deep : Ty .type := opt (record nest (opt bit))
def empty : Ty .type := .data .none

def ofBool : Bool → Val bit
  | false => .con (.here .unit)
  | true => .con (.there (.here .unit))

def ofOpt : Opt → Val (opt bit)
  | .none => .con (.here .unit)
  | .some c => .con (.there (.here (.pair (ofBool c) .unit)))

def ofNest : Nest → Val nest
  | .none => .con (.here .unit)
  | .both a b => .con (.there (.here (.pair (ofOpt a) (.pair (ofBool b) .unit))))

/-- The two listings are the same, so every count below is one over `Nest`. -/
theorem listings : all nest = Nest.every.map ofNest := rfl

theorem count_nest (G : Val nest → Bool) : (all nest).countP G = Nest.every.countP fun n => G (ofNest n) := by
  rw [listings, List.countP_map]; rfl

theorem depths : bit.depth = 0 ∧ (opt bit).depth = 1 ∧ nest.depth = 2 ∧ deep.depth = 4 := by decide
theorem sizes : bit.size = 2 ∧ (opt bit).size = 3 ∧ nest.size = 7 ∧ deep.size = 22 := by decide

/-! ## Partial observations -/

def optNone {t : Ty .type} : Obs (opt t) := .con (.here .unit)
def optSome {t : Ty .type} (o : Obs t) : Obs (opt t) := .con (.there (.here (.pair o .unit)))
def nestNone : Obs nest := .con (.here .unit)
def nestBoth (a : Obs (opt bit)) (b : Obs bit) : Obs nest := .con (.there (.here (.pair a (.pair b .unit))))
def bitIs : Bool → Obs bit
  | false => .con (.here .unit)
  | true => .con (.there (.here .unit))

/-- Nothing read; `none`; `both`; then the inner tag, both ways; then the inner bit; then everything. -/
theorem counts : ([.any, nestNone, nestBoth .any .any, nestBoth (optSome .any) .any, nestBoth optNone .any,
    nestBoth (optSome (bitIs true)) .any, nestBoth (optSome (bitIs true)) (bitIs false)] : List (Obs nest)).map Obs.count
    = [7, 1, 6, 4, 2, 2, 1] := by decide

/-- The same numbers from Lean's own type, by tests that mention no observation. -/
theorem counts_apart :
    [Nest.every.countP fun _ => true,
      Nest.every.countP fun | .none => true | _ => false,
      Nest.every.countP fun | .both .. => true | _ => false,
      Nest.every.countP fun | .both (.some _) _ => true | _ => false,
      Nest.every.countP fun | .both .none _ => true | _ => false,
      Nest.every.countP fun | .both (.some true) _ => true | _ => false,
      Nest.every.countP fun | .both (.some true) false => true | _ => false] = [7, 1, 6, 4, 2, 2, 1] := by decide

/-- The observation of the inner tag says what the test says, value by value. -/
theorem inner_tag : ∀ n : Nest, (nestBoth (optSome .any) .any).fits (ofNest n)
    = (match n with | .both (.some _) _ => true | _ => false)
  | .none | .both .none _ | .both (.some _) _ => rfl

/-- **An inactive child.** Once the inner tag is `none`, its bit is no factor: 2 and not 4. With `none` outside, nothing is. -/
theorem inactive : (nestBoth optNone .any).count = 2 ∧ (nestBoth (optSome .any) .any).count = 4 ∧ nestNone.count = 1 := by decide

/-- Three levels down. The first component is `both (some _) _`, and the second is unread: 4 * 3. -/
theorem deeper : (optSome (t := record nest (opt bit))
    (.con (.here (.pair (nestBoth (optSome .any) .any) (.pair .any .unit))))).count = 12 := by decide

/-- Two observations of one value together. The last two are refused, one at the outer constructor and one at the inner. -/
theorem together :
    ((nestBoth .any (bitIs true)).meet (nestBoth (optSome .any) .any)).map Obs.count = some 2
    ∧ ((nestBoth .any .any).meet nestNone).isNone
    ∧ ((nestBoth optNone .any).meet (nestBoth (optSome .any) .any)).isNone := by decide

theorem nest_solid : nest.Solid := by decide

/-- **Broken control: a type without values.** Two observations are accepted together and nothing agrees with them. So
`meet_none_iff` needs its premise. -/
theorem empty_accepts : ((Obs.any : Obs empty).meet .any).isSome ∧ (all empty).length = 0 ∧ ¬ empty.Solid := by decide

/-! ## Aliases -/

def noneP {Γ : List (Ty .type)} : Pat Γ (opt bit) := .con (.here .unit)
def someP {Γ : List (Ty .type)} (p : Pat Γ bit) : Pat Γ (opt bit) := .con (.there (.here (.pair p .unit)))
def bothP {Γ : List (Ty .type)} (p : Pat Γ (opt bit)) (q : Pat Γ bit) : Pat Γ nest :=
  .con (.there (.here (.pair p (.pair q .unit))))
def pairP {Γ : List (Ty .type)} {t t' : Ty .type} (p : Pat Γ t) (q : Pat Γ t') : Pat Γ (record t t') :=
  .con (.here (.pair p (.pair q .unit)))

/-- **An alias that crosses fields and depths**: `both (some x) x`. The bit inside the optional field is the second field. -/
def crossing : Pat [bit] nest := bothP (someP (.var .z)) (.var .z)

/-- The same with two names. -/
def apart : Pat [bit, bit] nest := bothP (someP (.var .z)) (.var (.s .z))

/-- 2 with the alias and 4 without, by the formula, by the listing, and by a test of Lean's own type. -/
theorem crossing_count : share [bit] crossing.uses = 2 ∧ (all nest).countP crossing.agrees = 2 ∧ crossing.erase.count = 4
    ∧ (Nest.every.countP fun | .both (.some c) b => c == b | _ => false) = 2 := by decide

theorem apart_count : share [bit, bit] apart.uses = 4 ∧ (all nest).countP apart.agrees = 4 := by decide

/-- **Broken control: the product over the fields.** Each field alone counts 2, and together they count 2 and not 4. -/
theorem no_product : (all (opt bit)).countP (someP (.var .z) : Pat [bit] _).agrees = 2
    ∧ (all (.field bit .nil)).countP (.pair (.var .z) .unit : Pat [bit] _).agrees = 2
    ∧ (all nest).countP crossing.agrees ≠ 2 * 2 := by decide

/-- The reason: the two fields can't be combined freely, since the shared name has two values. -/
theorem crossing_dependent : ¬ Independent (someP (.var .z)) (.pair (.var .z) .unit : Pat [bit] (.field bit .nil)) := by
  rw [independent_iff _ _ (by decide)]
  exact fun h => absurd (h .z rfl) (by decide)

/-- A shared name of a type with one value does no harm. -/
theorem harmless : Independent (.var .z) (.pair (.var .z) .unit : Pat [tree 0] (.field (tree 0) .nil)) := by
  rw [independent_iff _ _ (by decide)]
  intro _ x _
  cases x with
  | z => decide
  | s x => exact nomatch x

/-- An alias of a whole nested field: `(x, both x y)`. It counts 3 * 2, and without the names 3 * 6. -/
def nested : Pat [opt bit, bit] (record (opt bit) nest) := pairP (.var .z) (bothP (.var .z) (.var (.s .z)))

theorem nested_count : share [opt bit, bit] nested.uses = 6 ∧ (all (record (opt bit) nest)).countP nested.agrees = 6
    ∧ nested.erase.count = 18 := by decide

/-- **An alias to a field that may not exist**: in `(x, o)`, if `o` is `some b` then `b` is `x`. No pattern says this before `o`
was read. Then there are two patterns that exclude each other, and they count 2 + 2 of the 6. -/
def optional : List (Pat [bit] (record bit (opt bit))) := [pairP (.var .z) noneP, pairP (.var .z) (someP (.var .z))]

def ifThere : Val (record bit (opt bit)) → Bool
  | .con (.here (.pair _ (.pair (.con (.here _)) _))) => true
  | .con (.here (.pair x (.pair (.con (.there (.here (.pair b _)))) _))) => same x b

theorem optional_says : ∀ v ∈ all (record bit (opt bit)), (optional.any fun p => p.agrees v) = ifThere v := by decide

theorem optional_count : (all (record bit (opt bit))).countP ifThere = 4 ∧ (optional.map fun p => share [bit] p.uses) = [2, 2] := by
  decide

/-- **Broken control: patterns that overlap.** `(x, _)` and `(_, y)` with everything open count twice. -/
theorem overlap :
    let ps : List (Pat [bit, bit] (record bit bit)) := [pairP (.var .z) (.var (.s .z)), pairP (.var (.s .z)) (.var .z)]
    (all (record bit bit)).countP (fun v => ps.any fun p => p.agrees v) = 4
    ∧ (ps.map fun p => share [bit, bit] p.uses).sum = 8 := by decide

/-- **Broken control: a name without a value.** It doesn't occur, but no environment exists. So `count_pat` needs its premise. -/
theorem no_environment : let p : Pat [empty, bit] bit := .var (.s .z)
    share [empty, bit] p.uses = 2 ∧ (all bit).countP p.agrees = 0 ∧ ¬ Filled [empty, bit] p.uses := by decide

/-- And so does `independent_iff`: nothing agrees with either field here, so they combine freely, but they share a bit. -/
theorem no_environment_free : Independent (.var (.s .z)) (.pair (.var (.s .z)) .unit : Pat [empty, bit] (.field bit .nil))
    ∧ ¬ Trivial [empty, bit] ((.var (.s .z) : Pat [empty, bit] bit).uses) := by
  refine ⟨fun v _ hv _ => ?_, fun h => absurd (h (.s .z) rfl) (by decide)⟩
  obtain ⟨σ, _⟩ := (agrees_iff _ v).mp hv
  exact nomatch mem_all (σ.get .z)

/-- A condition that no pattern says, "the inner tag is `some` or the bit is true", still is a sum over the first field: 1 for its
`none` and 2 for each of the two others. No product of the two fields gives 5. -/
def either : Val (.field (opt bit) (.field bit .nil)) → Bool
  | .pair (.con (.there _)) _ => true
  | .pair (.con (.here _)) (.pair (.con (.there _)) _) => true
  | .pair (.con (.here _)) (.pair (.con (.here _)) _) => false

theorem either_sum : (all _).countP either = 5
    ∧ ((all (opt bit)).map fun v => (all (.field bit .nil)).countP fun w => either (.pair v w)) = [1, 2, 2] := by decide

theorem either_no_product (p : Val (opt bit) → Bool) (q : Val (.field bit .nil) → Bool)
    (h : ∀ v w, either (.pair v w) = (p v && q w)) : False := by
  have h₁ := h (.con (.here .unit)) (.pair (ofBool true) .unit)
  have h₂ := h (ofOpt (.some true)) (.pair (ofBool false) .unit)
  have h₃ := h (.con (.here .unit)) (.pair (ofBool false) .unit)
  rw [((Bool.and_eq_true _ _).mp h₁.symm).1, ((Bool.and_eq_true _ _).mp h₂.symm).2] at h₃
  cases h₃

/-! ## Histories that draw everything -/

/-- 16 histories for 7 values. `none` has 8 of them, `both none _` 2 each, and the others 1. -/
theorem histories : nest.drawn = 16 ∧ (all nest).map Val.weight = [8, 2, 2, 1, 1, 1, 1] := by decide

/-- For the observations of `counts`, in the same order. -/
def historiesOf (o : Obs nest) : Nat := (draws nest).countP fun d => o.fits d.value

theorem histories_apart :
    ([.any, nestNone, nestBoth .any .any, nestBoth (optSome .any) .any, nestBoth optNone .any] : List (Obs nest)).map historiesOf = [16, 8, 8, 4, 4] := by decide

/-- **No common factor** leads from the histories to the counts. -/
theorem no_factor : ¬ ∃ a b : Nat, 0 < a ∧ ∀ o : Obs nest, a * historiesOf o = b * o.count := by
  rintro ⟨a, b, ha, h⟩
  have h₁ : a * 8 = b * 1 := h nestNone
  have h₂ : a * 8 = b * 6 := h (nestBoth .any .any)
  omega

/-! ## The flat worlds, and a cut recursive type -/

/-- REP28's two equal bits: 2 of 4, as a condition on the world, on the record, and as an alias. -/
def twoBits : REP24.World := [(.prog [0], 2), (.prog [1], 2)]

theorem flat_equal : REP28.satisfying twoBits (fun ρ => Nat.beq ρ.1 ρ.2.1) = 2 ∧ (row twoBits).size = 4
    ∧ share [flat 2] (.pair (.var .z) (.pair (.var .z) .unit) : Pat [flat 2] (row twoBits)).uses = 2 := by decide

theorem trees : [0, 1, 2, 3, 4].map (fun n => (tree n).size) = [1, 2, 5, 26, 677] := by decide

/-! ## Axioms -/

/-- info: 'Cleap.REP41.mem_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mem_all
/-- info: 'Cleap.REP41.all_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms all_nodup
/-- info: 'Cleap.REP41.all_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms all_length
/-- info: 'Cleap.REP41.countP_alt' depends on axioms: [propext] -/
#guard_msgs in #print axioms countP_alt
/-- info: 'Cleap.REP41.countP_field' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms countP_field
/-- info: 'Cleap.REP41.countP_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms countP_apart
/-- info: 'Cleap.REP41.count_obs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms count_obs
/-- info: 'Cleap.REP41.Obs.meet_fits' does not depend on any axioms -/
#guard_msgs in #print axioms Obs.meet_fits
/-- info: 'Cleap.REP41.count_meet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms count_meet
/-- info: 'Cleap.REP41.meet_none_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms meet_none_iff
/-- info: 'Cleap.REP41.satisfying_flat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms satisfying_flat
/-- info: 'Cleap.REP41.size_flat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms size_flat
/-- info: 'Cleap.REP41.tree_grows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tree_grows
/-- info: 'Cleap.REP41.agrees_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms agrees_iff
/-- info: 'Cleap.REP41.inst_eq_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms inst_eq_iff
/-- info: 'Cleap.REP41.count_pat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms count_pat
/-- info: 'Cleap.REP41.count_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms count_pair
/-- info: 'Cleap.REP41.independent_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms independent_iff
/-- info: 'Cleap.REP41.count_disjoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms count_disjoint
/-- info: 'Cleap.REP41.count_family' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms count_family
/-- info: 'Cleap.REP41.count_erase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms count_erase
/-- info: 'Cleap.REP41.draws_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms draws_nodup
/-- info: 'Cleap.REP41.draws_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms draws_length
/-- info: 'Cleap.REP41.count_histories' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms count_histories
/-- info: 'Cleap.REP41.count_weight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms count_weight
/-- info: 'Cleap.REP41.drawn_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms drawn_eq
/-- info: 'Cleap.Tests.REP41Nested.listings' does not depend on any axioms -/
#guard_msgs in #print axioms listings
/-- info: 'Cleap.Tests.REP41Nested.count_nest' depends on axioms: [propext] -/
#guard_msgs in #print axioms count_nest
/-- info: 'Cleap.Tests.REP41Nested.depths' does not depend on any axioms -/
#guard_msgs in #print axioms depths
/-- info: 'Cleap.Tests.REP41Nested.sizes' does not depend on any axioms -/
#guard_msgs in #print axioms sizes
/-- info: 'Cleap.Tests.REP41Nested.counts' does not depend on any axioms -/
#guard_msgs in #print axioms counts
/-- info: 'Cleap.Tests.REP41Nested.counts_apart' does not depend on any axioms -/
#guard_msgs in #print axioms counts_apart
/-- info: 'Cleap.Tests.REP41Nested.inner_tag' does not depend on any axioms -/
#guard_msgs in #print axioms inner_tag
/-- info: 'Cleap.Tests.REP41Nested.inactive' does not depend on any axioms -/
#guard_msgs in #print axioms inactive
/-- info: 'Cleap.Tests.REP41Nested.deeper' does not depend on any axioms -/
#guard_msgs in #print axioms deeper
/-- info: 'Cleap.Tests.REP41Nested.together' does not depend on any axioms -/
#guard_msgs in #print axioms together
/-- info: 'Cleap.Tests.REP41Nested.nest_solid' does not depend on any axioms -/
#guard_msgs in #print axioms nest_solid
/-- info: 'Cleap.Tests.REP41Nested.empty_accepts' does not depend on any axioms -/
#guard_msgs in #print axioms empty_accepts
/-- info: 'Cleap.Tests.REP41Nested.crossing_count' does not depend on any axioms -/
#guard_msgs in #print axioms crossing_count
/-- info: 'Cleap.Tests.REP41Nested.apart_count' does not depend on any axioms -/
#guard_msgs in #print axioms apart_count
/-- info: 'Cleap.Tests.REP41Nested.no_product' does not depend on any axioms -/
#guard_msgs in #print axioms no_product
/-- info: 'Cleap.Tests.REP41Nested.crossing_dependent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms crossing_dependent
/-- info: 'Cleap.Tests.REP41Nested.harmless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms harmless
/-- info: 'Cleap.Tests.REP41Nested.nested_count' does not depend on any axioms -/
#guard_msgs in #print axioms nested_count
/-- info: 'Cleap.Tests.REP41Nested.optional_says' does not depend on any axioms -/
#guard_msgs in #print axioms optional_says
/-- info: 'Cleap.Tests.REP41Nested.optional_count' does not depend on any axioms -/
#guard_msgs in #print axioms optional_count
/-- info: 'Cleap.Tests.REP41Nested.overlap' does not depend on any axioms -/
#guard_msgs in #print axioms overlap
/-- info: 'Cleap.Tests.REP41Nested.no_environment' does not depend on any axioms -/
#guard_msgs in #print axioms no_environment
/-- info: 'Cleap.Tests.REP41Nested.no_environment_free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_environment_free
/-- info: 'Cleap.Tests.REP41Nested.either_sum' does not depend on any axioms -/
#guard_msgs in #print axioms either_sum
/-- info: 'Cleap.Tests.REP41Nested.either_no_product' depends on axioms: [propext] -/
#guard_msgs in #print axioms either_no_product
/-- info: 'Cleap.Tests.REP41Nested.histories' does not depend on any axioms -/
#guard_msgs in #print axioms histories
/-- info: 'Cleap.Tests.REP41Nested.histories_apart' does not depend on any axioms -/
#guard_msgs in #print axioms histories_apart
/-- info: 'Cleap.Tests.REP41Nested.no_factor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_factor
/-- info: 'Cleap.Tests.REP41Nested.flat_equal' does not depend on any axioms -/
#guard_msgs in #print axioms flat_equal
/-- info: 'Cleap.Tests.REP41Nested.trees' does not depend on any axioms -/
#guard_msgs in #print axioms trees

end Cleap.Tests.REP41Nested
