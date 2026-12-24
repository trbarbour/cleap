import Cleap.Bridge.TraceCount
library_module bridge

/-!
# Cleap.Bridge.TraceReader: one way to build what a reader reads (step REP1.1)

doc/TASK-REP1.md REP1.1; doc/NOTE-REPRESENTATION.md "Canonical maps in Lean"; doc/DESIGN.md D33, L21.

A `Reading D T` is a reader `D → T` with a function back that is its inverse on both sides. Then a map
into `D` is determined by what the reader says of it (`Reading.unique`): every map `u : X → T` comes
from exactly one map `X → D`. The rest follows from that one lemma: two representations read into the
same `T` have one comparison that keeps the reading (`compare`), with its round trips and its
composition.

**Both inverse laws are used.** `read_build` gives existence and `build_read` uniqueness. A reader with
a right inverse only may have several (`Cleap/Tests/TraceReader.lean`: two occurrences of one value).

**The client is step C6.** `traceReading`: the derivations of `v` of a translated program, read as
traces. The program, the level and the value are parameters: a comparison is between readings into the
*same* set of traces. `derivationAt_level` uses it: the derivation of a trace is the same answer at
every level.

`Reading` is a structure that is always passed by name. There is no class, no instance, no search for
a conversion.
-/

namespace Cleap.Trace

open KicsLean

/-! ## Maps into something that is read -/

/-- **A reader of `D` in `T`, with its inverse.** The functions are data; the laws are pointwise. -/
structure Reading (D T : Type) where
  read : D → T
  build : T → D
  /-- What is built reads as intended: existence. -/
  read_build : ∀ t, read (build t) = t
  /-- Nothing else reads the same: uniqueness. -/
  build_read : ∀ d, build (read d) = d

namespace Reading

variable {X D D' D'' T : Type}

/-- The map into `D` that reads as `u`. -/
def lift (r : Reading D T) (u : X → T) : X → D := fun x => r.build (u x)

/-- **Existence**: reading the lift gives `u`. -/
theorem read_lift (r : Reading D T) (u : X → T) (x : X) : r.read (r.lift u x) = u x :=
  r.read_build (u x)

/-- **Uniqueness**: a map that reads as `u` is the lift of `u`. -/
theorem unique (r : Reading D T) {u : X → T} {f : X → D} (h : ∀ x, r.read (f x) = u x) (x : X) :
    f x = r.lift u x :=
  (r.build_read (f x)).symm.trans (congrArg r.build (h x))

/-- Two maps that read the same are the same. The form in which the rest uses uniqueness. -/
theorem agree (r : Reading D T) {f g : X → D} (h : ∀ x, r.read (f x) = r.read (g x)) (x : X) :
    f x = g x :=
  (r.unique h x).trans (r.unique (u := fun x => r.read (g x)) (fun _ => rfl) x).symm

/-- **The reader has one section**, the case `X = T` and `u = id`. -/
theorem section_unique (r : Reading D T) {f : T → D} (h : ∀ t, r.read (f t) = t) (t : T) :
    f t = r.build t := r.unique (u := id) h t

/-! ### Two representations with the same readings -/

/-- **The comparison**: read on one side, build on the other. -/
def compare (r : Reading D T) (r' : Reading D' T) : D → D' := r'.lift r.read

theorem read_compare (r : Reading D T) (r' : Reading D' T) (d : D) :
    r'.read (r.compare r' d) = r.read d := r'.read_lift r.read d

/-- **It is the only map that keeps the reading.** -/
theorem compare_unique (r : Reading D T) (r' : Reading D' T) {g : D → D'}
    (h : ∀ d, r'.read (g d) = r.read d) (d : D) : g d = r.compare r' d := r'.unique h d

/-- The identity keeps the reading. -/
theorem compare_self (r : Reading D T) (d : D) : r.compare r d = d :=
  (r.compare_unique r (g := id) (fun _ => rfl) d).symm

/-- **Direct and composite agree**: the composite keeps the reading, and only one map does. -/
theorem compare_trans (r : Reading D T) (r' : Reading D' T) (r'' : Reading D'' T) (d : D) :
    r'.compare r'' (r.compare r' d) = r.compare r'' d :=
  r.compare_unique r'' (g := fun d => r'.compare r'' (r.compare r' d))
    (fun d => (r'.read_compare r'' _).trans (r.read_compare r' d)) d

/-- **A round trip** is the composite of a comparison with the one back. The other round trip is this
one with `r` and `r'` exchanged. -/
theorem compare_back (r : Reading D T) (r' : Reading D' T) (d : D) :
    r'.compare r (r.compare r' d) = d := (r.compare_trans r' r d).trans (r.compare_self d)

end Reading

/-! ## The client: derivations read as traces -/

variable {a : Ty}

/-- **The fixed reader of step C6**, for one program, level and value. -/
def traceReading (e : Tm [] a) (lvl : Nat) (v : Val a) :
    Reading { t : Answer (L a) // DerivationOf (target e lvl) v t } { ks // Valid e v ks } where
  read := toTrace e lvl v
  build := toDerivation e lvl v
  read_build := toTrace_toDerivation e lvl v
  build_read := toDerivation_toTrace e lvl v

/-- A derivation at one level is one at every higher level: the same answer. -/
def raise {e : Tm [] a} {n m : Nat} (h : n ≤ m) (v : Val a)
    (t : { t : Answer (L a) // DerivationOf (target e n) v t }) :
    { t : Answer (L a) // DerivationOf (target e m) v t } :=
  ⟨t.1, t.2.1.below (fun D => LawfulProbe.probe_approx D ((refining e).refines Supply.root h)), t.2.2⟩

/-- To raise a derivation is to compare the two levels, since both keep the trace. -/
theorem raise_eq_compare {e : Tm [] a} {n m : Nat} (h : n ≤ m) (v : Val a)
    (t : { t : Answer (L a) // DerivationOf (target e n) v t }) :
    raise h v t = (traceReading e n v).compare (traceReading e m v) t :=
  (traceReading e n v).compare_unique (traceReading e m v) (fun _ => rfl) t

/-- **The derivation of a trace doesn't depend on the level.** The map that raises levels leaves the
answer alone, so by uniqueness the reference's two builders give the same answer. -/
theorem derivationAt_level {e : Tm [] a} {v : Val a} {ks : List Bool} (h : Valid e v ks) (n m : Nat) :
    derivationAt e n v ks = derivationAt e m v ks := by
  have up : ∀ {n m : Nat}, n ≤ m → derivationAt e n v ks = derivationAt e m v ks := fun {n m} hnm =>
    congrArg Subtype.val ((traceReading e m v).section_unique
      (f := fun ks => raise hnm v (toDerivation e n v ks)) (toTrace_toDerivation e n v) ⟨ks, h⟩)
  exact (up (Nat.zero_le n)).symm.trans (up (Nat.zero_le m))

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.Reading.compare' does not depend on any axioms -/
#guard_msgs in #print axioms Reading.compare
/-- info: 'Cleap.Trace.Reading.unique' does not depend on any axioms -/
#guard_msgs in #print axioms Reading.unique
/-- info: 'Cleap.Trace.Reading.compare_trans' does not depend on any axioms -/
#guard_msgs in #print axioms Reading.compare_trans
/-- info: 'Cleap.Trace.Reading.compare_back' does not depend on any axioms -/
#guard_msgs in #print axioms Reading.compare_back
/-- info: 'Cleap.Trace.derivationAt_level' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms derivationAt_level

end Cleap.Trace
