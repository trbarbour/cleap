import Cleap.Bridge.TraceGenerated
library_module bridge

/-!
# Cleap.Bridge.REP3Demand: what a consumer of a pair needs to know about the pair (step REP3, part 2)

doc/TASK-REP3.md; doc/DESIGN.md D24, D33, Q22. `Follows` (step REP1.2) compares what two probes of a **whole**
value ask. A projection doesn't keep that: `Cleap/Tests/REP3Boundary.lean` has two pairs that agree so at every map
and whose second fields occur once and twice. This module has the premise that a projection does need.

* `expose D p` asks for the pair's **constructor** only, and returns the two fields as they stand. `exposeRef` is the
  same for the reference's pairs.
* `Reads k m`: `m` is a consumer that takes the pair apart and goes on with `k`. It has one equation for each form
  that a known pair can have. The generated `match` functions, the owner's `p.1` and `p.2`, and the reference's
  projections are such consumers, by `rfl`.
* `Reads.obs_eq`: what such a consumer asks is what `expose` asks, and then what `k` asks at the same map.
* `Exposes D Q p p'`: the two constructors are exposed in step, and the fields are related by `Q`. **The rule**
  (`Exposes.consumer`): `Q` is asked only of what the consumer goes on with, so a projection needs nothing of the
  field that it drops.
* `exposes_iff`: at a map, exposure with both fields in step is the same as agreement for three consumers: `p.1`,
  `p.2`, and the one that looks at the constructor only. The third can't be left out (`Cleap/Tests/REP3Boundary.lean`).
* `search_sameRun`: two programs in step give the same flags, the same number of nodes and answers that match in
  order, at every node budget.

**What is left out.** A pair that isn't known yet: the generated `match` is cut on it at level 0, so the rules take
`Known p`, or `OpensHoles`, which holds from level 1 on.
-/

namespace Cleap.Trace.Demand

open KicsLean

/-! ## One step of a probe, at a choice and at a guard -/

/-- Go on with a value; every other outcome stays. -/
def andThen {α β : Type} : Probe α → (α → Probe β) → Probe β
  | .value x, f => f x
  | .fail, _ => .fail
  | .cut, _ => .cut
  | .need i ars, _ => .need i ars
  | .assume i D, _ => .assume i D

/-- What a choice asks: its own decision, and then the alternative that the decision picks. -/
def askChoice {α : Type} (D : DecisionMap) (i : ID) (ars : List Nat) (f : Nat → Probe α) : Probe α :=
  match D.lookup (D.canon i) with
  | none => .need (D.canon i) ars
  | some d => match d.pick ars with
    | some k => f k
    | none => .fail

/-- What a guard asks: its constraint, and then the guarded term. -/
def askGuard {α : Type} (D : DecisionMap) (c : Constraint) (p : Probe α) : Probe α :=
  match checkConstraint D c with
  | .ok => p
  | .bad => .fail
  | .atom => .cut
  | .missing j D' => .assume j D'

theorem andThen_askChoice {α β : Type} (D : DecisionMap) (i : ID) (ars : List Nat) (f : Nat → Probe α)
    (g : α → Probe β) : andThen (askChoice D i ars f) g = askChoice D i ars fun k => andThen (f k) g := by
  unfold askChoice
  cases D.lookup (D.canon i) with
  | none => rfl
  | some d => dsimp only; cases d.pick ars <;> rfl

theorem andThen_askGuard {α β : Type} (D : DecisionMap) (c : Constraint) (p : Probe α) (g : α → Probe β) :
    andThen (askGuard D c p) g = askGuard D c (andThen p g) := by
  unfold askGuard
  cases checkConstraint D c <;> rfl

theorem askChoice_congr {α : Type} {D : DecisionMap} {i : ID} {ars : List Nat} {f g : Nat → Probe α}
    (h : ∀ k, f k = g k) : askChoice D i ars f = askChoice D i ars g := congrArg _ (funext h)

/-- **A type with one constructor**: only the first alternative counts. -/
theorem askChoice_sole {α : Type} {D : DecisionMap} {i : ID} {a : Nat} {f g : Nat → Probe α} (h : f 0 = g 0) :
    askChoice D i [a] f = askChoice D i [a] g := by
  unfold askChoice
  cases D.lookup (D.canon i) with
  | none => rfl
  | some d => match d with
    | .alias _ => rfl
    | .ctor (_ + 1) _ => rfl
    | .ctor 0 b =>
      dsimp only [Decision.pick, nth]
      split
      · rename_i k hk
        rcases Decidable.em (some a = some b) with e | e
        · cases (ite_eq_left e).symm.trans hk; exact h
        · cases (ite_eq_right e).symm.trans hk
      · rfl

/-- A pair asks for its first field, and goes on with the second. -/
theorem seq2_eq_andThen {α β γ : Type} (f : α → β → γ) (p : Probe α) (q : Probe β) :
    Probe.seq2 f p q = andThen p fun x => q.map (f x) := by cases p <;> rfl

/-- **One choice in both fields** is one choice of the pair. -/
theorem seq2_askChoice {α β γ : Type} (h : α → β → γ) (D : DecisionMap) (i : ID) (ars : List Nat) (f : Nat → Probe α)
    (g : Nat → Probe β) : Probe.seq2 h (askChoice D i ars f) (askChoice D i ars g) =
      askChoice D i ars fun k => Probe.seq2 h (f k) (g k) := by
  unfold askChoice
  cases D.lookup (D.canon i) with
  | none => rfl
  | some d => dsimp only; cases d.pick ars <;> rfl

/-- **Two choices with one identity and the same alternatives are in step**, if what each decision that the map can
hold picks is in step. -/
theorem inStep_askChoice {α β : Type} {R : α → β → Prop} {D : DecisionMap} (i : ID) (ars : List Nat)
    {f : Nat → Probe α} {g : Nat → Probe β}
    (h : ∀ d k, D.lookup (D.canon i) = some d → d.pick ars = some k → InStep R (f k) (g k)) :
    InStep R (askChoice D i ars f) (askChoice D i ars g) := by
  unfold askChoice
  cases hd : D.lookup (D.canon i) with
  | none => exact .need _ _
  | some d =>
    dsimp only
    cases hk : d.pick ars with
    | none => exact .fail
    | some k => exact h d k hd hk

theorem inStep_andThen {α β γ δ : Type} {Q : α → β → Prop} {R : γ → δ → Prop} {p : Probe α} {q : Probe β}
    {f : α → Probe γ} {g : β → Probe δ} (h : InStep Q p q) (hf : ∀ x y, Q x y → InStep R (f x) (g y)) :
    InStep R (andThen p f) (andThen q g) := by
  cases h with
  | value h => exact hf _ _ h
  | fail => exact .fail
  | cut => exact .cut
  | need => exact .need _ _
  | assume => exact .assume _ _

/-! ## Observations that follow the choices of a term -/

/-- **`obs` asks for what stands on top of a term first.** Of the four forms that every lifted type has. Evidence
passed by name; it holds of the probes and of `expose`. -/
structure Follow {γ δ : Type} [NonDet γ] (obs : DecisionMap → γ → Probe δ) : Prop where
  choice : ∀ D i ars alts, obs D (NonDet.choice i ars alts) = askChoice D i ars fun k => obs D (alts k)
  guard : ∀ D g c x, obs D (NonDet.guard g c x) = askGuard D c (obs D x)
  fail : ∀ D, obs D NonDet.fail = .fail
  cut : ∀ D, obs D NonDet.cut = .cut

theorem follow_refBit : Follow KicsLean.Bool.L.probe where
  choice D i ars alts := by
    show KicsLean.Bool.L.probe D (.choice i ars alts) = _
    rw [KicsLean.Bool.L.probe]; rfl
  guard D g c x := by
    show KicsLean.Bool.L.probe D (.guard g c x) = _
    rw [KicsLean.Bool.L.probe]; rfl
  fail _ := rfl
  cut _ := rfl

theorem map_eq_andThen {α β : Type} (f : α → β) (p : Probe α) : p.map f = andThen p fun x => .value (f x) := by
  cases p <;> rfl

/-- The derived bits, whose probe is the reference's, mapped. -/
theorem follow_bit : Follow (Normalize.probe (α := _root_.Bool.L)) where
  choice D i ars alts := by
    show (KicsLean.Bool.L.probe D (NonDet.choice i ars _)).map _ = _
    rw [follow_refBit.choice, map_eq_andThen, andThen_askChoice]
    exact askChoice_congr fun k => (map_eq_andThen _ _).symm
  guard D g c x := by
    show (KicsLean.Bool.L.probe D (NonDet.guard g c _)).map _ = _
    rw [follow_refBit.guard, map_eq_andThen, andThen_askGuard, ← map_eq_andThen]
    rfl
  fail _ := rfl
  cut _ := rfl

section Pairs

variable {α β : Type} [NonDet α] [NonDet β]

theorem follow_prod [Normalize α] [Normalize β] : Follow (Normalize.probe (α := Prod.L α β)) where
  choice D i ars alts := by
    show Prod.L.probe D (.choice i ars alts) = _
    rw [Prod.L.probe]; rfl
  guard D g c x := by
    show Prod.L.probe D (.guard g c x) = _
    rw [Prod.L.probe]; unfold askGuard; cases checkConstraint D c <;> rfl
  fail _ := rfl
  cut _ := rfl

theorem follow_refPair [Normalize α] [Normalize β] : Follow (Pair.L.probe (α := α) (β := β)) where
  choice D i ars alts := by
    show Pair.L.probe D (.choice i ars alts) = _
    rw [Pair.L.probe]; rfl
  guard D g c x := by
    show Pair.L.probe D (.guard g c x) = _
    rw [Pair.L.probe]; rfl
  fail _ := rfl
  cut _ := rfl

/-! ## The constructor of a pair -/

/-- **Ask for the constructor of a pair, and for nothing of its fields.** An unknown pair is opened, as `p.1` and
`p.2` do: a decision about it, and two unknown fields. -/
def expose (D : DecisionMap) : Prod.L α β → Probe (α × β)
  | .mk x y => .value (x, y)
  | .choice i ars alts => askChoice D i ars fun k => expose D (alts k)
  | .guard _ c x => askGuard D c (expose D x)
  | .fail => .fail
  | .cut => .cut
  | .hole i => askChoice D i [2] fun _ => .value (NonDet.hole (.arg 0 i), NonDet.hole (.arg 1 i))

/-- The same for the reference's pairs. -/
def exposeRef (D : DecisionMap) : Pair.L α β → Probe (α × β)
  | .mk x y => .value (x, y)
  | .choice i ars alts => askChoice D i ars fun k => exposeRef D (alts k)
  | .guard _ c x => askGuard D c (exposeRef D x)
  | .fail => .fail
  | .cut => .cut
  | .hole i => askChoice D i [2] fun _ => .value (NonDet.hole (.arg 0 i), NonDet.hole (.arg 1 i))

theorem follow_expose : Follow (expose (α := α) (β := β)) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem follow_exposeRef : Follow (exposeRef (α := α) (β := β)) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- No unknown stands where the constructor is asked for. Its fields may be anything. -/
def Known : Prod.L α β → Prop
  | .mk _ _ => True
  | .choice _ _ alts => ∀ k, Known (alts k)
  | .guard _ _ x => Known x
  | .fail => True
  | .cut => True
  | .hole _ => False

def KnownRef : Pair.L α β → Prop
  | .mk _ _ => True
  | .choice _ _ alts => ∀ k, KnownRef (alts k)
  | .guard _ _ x => KnownRef x
  | .fail => True
  | .cut => True
  | .hole _ => False

omit [NonDet α] [NonDet β] in
/-- A choice between two known pairs is known. -/
theorem known_choice2 (i : ID) {x y : Unit → Prod.L α β} (hx : Known (x ())) (hy : Known (y ())) :
    Known (Cleap.choice2 i x y)
  | 0 => hx
  | 1 => hy
  | _ + 2 => trivial
omit [NonDet α] [NonDet β] in
theorem knownRef_choice2 (i : ID) {x y : Unit → Pair.L α β} (hx : KnownRef (x ())) (hy : KnownRef (y ())) :
    KnownRef (Cleap.Trace.choice2 i x y)
  | 0 => hx
  | 1 => hy
  | _ + 2 => trivial

end Pairs

/-! ## Consumers -/

/-- **A consumer that takes a known pair apart and goes on with `k`.** Nothing is said of an unknown pair. -/
structure Reads {α β γ : Type} [NonDet α] [NonDet β] [NonDet γ] (k : α → β → γ) (m : Prod.L α β → γ) : Prop where
  pair : ∀ x y, m (.mk x y) = k x y
  choice : ∀ i ars alts, m (.choice i ars alts) = NonDet.choice i ars fun j => m (alts j)
  guard : ∀ g c x, m (.guard g c x) = NonDet.guard g c (m x)
  fail : m .fail = NonDet.fail
  cut : m .cut = NonDet.cut

/-- The same for the reference's pairs. -/
structure ReadsRef {α β γ : Type} [NonDet α] [NonDet β] [NonDet γ] (k : α → β → γ) (m : Pair.L α β → γ) : Prop where
  pair : ∀ x y, m (.mk x y) = k x y
  choice : ∀ i ars alts, m (.choice i ars alts) = NonDet.choice i ars fun j => m (alts j)
  guard : ∀ g c x, m (.guard g c x) = NonDet.guard g c (m x)
  fail : m .fail = NonDet.fail
  cut : m .cut = NonDet.cut

/-- What is left to say of a consumer for unknown pairs: it opens them, as `expose` does. -/
def OpensHoles {α β γ δ : Type} [NonDet α] [NonDet β] (obs : DecisionMap → γ → Probe δ) (k : α → β → γ)
    (m : Prod.L α β → γ) : Prop :=
  ∀ D i, obs D (m (.hole i)) = askChoice D i [2] fun _ => obs D (k (NonDet.hole (.arg 0 i)) (NonDet.hole (.arg 1 i)))

section Consumers

variable {α β γ δ : Type} [NonDet α] [NonDet β] [NonDet γ] {obs : DecisionMap → γ → Probe δ}
  {k : α → β → γ}

/-- **What a consumer asks**: for the constructor, and then what `k` asks, at the same map. With `obs` a probe this is
about a result; with `obs := expose` about the constructor of a result that is a pair, for a projection of a
projection. -/
theorem Reads.obs_eq {m : Prod.L α β → γ} (h : Reads k m) (hf : Follow obs) (D : DecisionMap) :
    ∀ p, Known p ∨ OpensHoles obs k m → obs D (m p) = andThen (expose D p) fun x => obs D (k x.1 x.2)
  | .mk x y, _ => by rw [h.pair]; rfl
  | .choice i ars alts, hp => by
    rw [h.choice, hf.choice, expose, andThen_askChoice]
    exact askChoice_congr fun j => h.obs_eq hf D (alts j) (hp.imp (fun hp => hp j) id)
  | .guard g c x, hp => by
    rw [h.guard, hf.guard, expose, andThen_askGuard, h.obs_eq hf D x hp]
  | .fail, _ => by rw [h.fail, hf.fail]; rfl
  | .cut, _ => by rw [h.cut, hf.cut]; rfl
  | .hole i, hp => by
    rw [hp.resolve_left id D i, expose, andThen_askChoice]
    rfl

theorem ReadsRef.obs_eq {m : Pair.L α β → γ} (h : ReadsRef k m) (hf : Follow obs) (D : DecisionMap) :
    ∀ p, KnownRef p → obs D (m p) = andThen (exposeRef D p) fun x => obs D (k x.1 x.2)
  | .mk x y, _ => by rw [h.pair]; rfl
  | .choice i ars alts, hp => by
    rw [h.choice, hf.choice, exposeRef, andThen_askChoice]
    exact askChoice_congr fun j => h.obs_eq hf D (alts j) (hp j)
  | .guard g c x, hp => by
    rw [h.guard, hf.guard, exposeRef, andThen_askGuard, h.obs_eq hf D x hp]
  | .fail, _ => by rw [h.fail, hf.fail]; rfl
  | .cut, _ => by rw [h.cut, hf.cut]; rfl

/-- Two consumers with one continuation ask the same of a known pair: the `match` that the generator writes at two
levels, or the `match` and the owner's projection. -/
theorem Reads.same {m m' : Prod.L α β → γ} (h : Reads k m) (h' : Reads k m') (hf : Follow obs) (D : DecisionMap)
    {p : Prod.L α β} (hp : Known p) : obs D (m p) = obs D (m' p) :=
  (h.obs_eq hf D p (.inl hp)).trans (h'.obs_eq hf D p (.inl hp)).symm

end Consumers

section Projections

variable {α β : Type} [NonDet α] [NonDet β]

/-- The owner's `p.1`. -/
theorem reads_fstO : Reads (fun x _ => x) (Prod.L.fstO (α := α) (β := β)) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
/-- The owner's `p.2`. -/
theorem reads_sndO : Reads (fun _ y => y) (Prod.L.sndO (α := α) (β := β)) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩

/-- They open an unknown pair, so for them nothing need be known. -/
theorem opens_fstO {δ : Type} {obs : DecisionMap → α → Probe δ} (hf : Follow obs) :
    OpensHoles obs (fun x _ => x) (Prod.L.fstO (α := α) (β := β)) := fun D i => hf.choice D i [2] _
theorem opens_sndO {δ : Type} {obs : DecisionMap → β → Probe δ} (hf : Follow obs) :
    OpensHoles obs (fun _ y => y) (Prod.L.sndO (α := α) (β := β)) := fun D i => hf.choice D i [2] _

/-- The reference's projections, at every level. -/
theorem reads_fst : ∀ n, ReadsRef (fun x _ => x) (KicsLean.fst.L n : Pair.L α β → α)
  | 0 | _ + 1 => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
theorem reads_snd : ∀ n, ReadsRef (fun _ y => y) (sndL n : Pair.L α β → β)
  | 0 | _ + 1 => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩

/-- **The consumer that looks at the constructor only**: `match p with | (_, _) => false`. -/
def seen : Prod.L α β → _root_.Bool.L
  | .mk _ _ => .false
  | .choice i ars alts => .choice i ars fun k => seen (alts k)
  | .guard g c x => .guard g c (seen x)
  | .fail => .fail
  | .cut => .cut
  | .hole i => .choice i [2] fun _ => .false

/-- The same for the reference's pairs. -/
def seenRef : Pair.L α β → KicsLean.Bool.L
  | .mk _ _ => .false
  | .choice i ars alts => .choice i ars fun k => seenRef (alts k)
  | .guard g c x => .guard g c (seenRef x)
  | .fail => .fail
  | .cut => .cut
  | .hole i => .choice i [2] fun _ => .false

theorem reads_seen : Reads (fun _ _ => .false) (seen (α := α) (β := β)) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
theorem reads_seenRef : ReadsRef (fun _ _ => .false) (seenRef (α := α) (β := β)) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩

end Projections

/-! ## The premise, and the rule -/

section Rule

variable {α β α' β' : Type} [NonDet α] [NonDet β] [NonDet α'] [NonDet β'] {D : DecisionMap}

/-- **The two constructors are exposed in step at `D`, and `Q` holds of the fields.** -/
def Exposes (D : DecisionMap) (Q : α × β → α' × β' → Prop) (p : Prod.L α β) (p' : Pair.L α' β') : Prop :=
  InStep Q (expose D p) (exposeRef D p')

namespace Exposes

variable {Q : α × β → α' × β' → Prop} {p : Prod.L α β} {p' : Pair.L α' β'}

/-- A pair that is written out. -/
theorem mk {x : α} {y : β} {x' : α'} {y' : β'} (h : Q (x, y) (x', y')) :
    Exposes D Q (.mk x y) (.mk x' y') := .value h

/-- **An outer choice** with one identity and the same alternatives. An alternative counts only at a map whose
decision picks it. -/
theorem choice (i : ID) (ars : List Nat) {f : Nat → Prod.L α β} {g : Nat → Pair.L α' β'}
    (h : ∀ d k, D.lookup (D.canon i) = some d → d.pick ars = some k → Exposes D Q (f k) (g k)) :
    Exposes D Q (.choice i ars f) (.choice i ars g) := inStep_askChoice i ars h

/-- A choice between two pairs, as the generator and the reference write it. -/
theorem choice2 (i : ID) {x y : Unit → Prod.L α β} {x' y' : Unit → Pair.L α' β'}
    (hx : Exposes D Q (x ()) (x' ())) (hy : Exposes D Q (y ()) (y' ())) :
    Exposes D Q (Cleap.choice2 i x y) (Cleap.Trace.choice2 i x' y') :=
  choice i [0, 0] fun
    | _, 0, _, _ => hx
    | _, 1, _, _ => hy
    | _, _ + 2, _, _ => .fail

theorem imp {Q' : α × β → α' × β' → Prop} (h : Exposes D Q p p') (hQ : ∀ x x', Q x x' → Q' x x') :
    Exposes D Q' p p' := by
  unfold Exposes at h ⊢
  generalize expose D p = a at h
  generalize exposeRef D p' = b at h
  cases h with
  | value h => exact .value (hQ _ _ h)
  | fail => exact .fail
  | cut => exact .cut
  | need => exact .need _ _
  | assume => exact .assume _ _

/-- **The rule.** Two consumers ask the same of two pairs whose constructors are exposed in step, if what they go on
with asks the same. `Q` is about the continuation only: a field that `k` drops isn't mentioned. -/
theorem consumer {γ γ' δ δ' : Type} [NonDet γ] [NonDet γ'] {obs : DecisionMap → γ → Probe δ}
    {obs' : DecisionMap → γ' → Probe δ'} {R : δ → δ' → Prop} {k : α → β → γ} {k' : α' → β' → γ'}
    {m : Prod.L α β → γ} {m' : Pair.L α' β' → γ'} (hm : Reads k m) (hm' : ReadsRef k' m') (hf : Follow obs)
    (hf' : Follow obs') (hp : Known p ∨ OpensHoles obs k m) (hp' : KnownRef p')
    (h : Exposes D (fun x x' => InStep R (obs D (k x.1 x.2)) (obs' D (k' x'.1 x'.2))) p p') :
    InStep R (obs D (m p)) (obs' D (m' p')) := by
  rw [hm.obs_eq hf D p hp, hm'.obs_eq hf' D p' hp']
  exact inStep_andThen h fun _ _ h => h

end Exposes

/-! ### The two fields, for a result that is a bit -/

/-- The premise for `p.1`: the constructor, and the first field. -/
def First (D : DecisionMap) (p : Prod.L _root_.Bool.L β) (p' : Pair.L KicsLean.Bool.L β') : Prop :=
  Exposes D (fun x x' => InStep (SameValue .bit) (Normalize.probe D x.1) (KicsLean.Bool.L.probe D x'.1)) p p'

/-- The premise for `p.2`: the constructor, and the second field. -/
def Second (D : DecisionMap) (p : Prod.L α _root_.Bool.L) (p' : Pair.L α' KicsLean.Bool.L) : Prop :=
  Exposes D (fun x x' => InStep (SameValue .bit) (Normalize.probe D x.2) (KicsLean.Bool.L.probe D x'.2)) p p'

/-- **A generated first projection and the reference's**, at any level of the reference. -/
theorem First.step {p : Prod.L _root_.Bool.L β} {p' : Pair.L KicsLean.Bool.L β'} (h : First D p p')
    {m : Prod.L _root_.Bool.L β → _root_.Bool.L} (hm : Reads (fun x _ => x) m)
    (hp : Known p ∨ OpensHoles Normalize.probe (fun x _ => x) m) (hp' : KnownRef p') (n : Nat) :
    InStep (SameValue .bit) (Normalize.probe D (m p)) (KicsLean.Bool.L.probe D (KicsLean.fst.L n p')) :=
  Exposes.consumer hm (reads_fst n) follow_bit follow_refBit hp hp' h

/-- **A generated second projection and the reference's.** -/
theorem Second.step {p : Prod.L α _root_.Bool.L} {p' : Pair.L α' KicsLean.Bool.L} (h : Second D p p')
    {m : Prod.L α _root_.Bool.L → _root_.Bool.L} (hm : Reads (fun _ y => y) m)
    (hp : Known p ∨ OpensHoles Normalize.probe (fun _ y => y) m) (hp' : KnownRef p') (n : Nat) :
    InStep (SameValue .bit) (Normalize.probe D (m p)) (KicsLean.Bool.L.probe D (sndL n p')) :=
  Exposes.consumer hm (reads_snd n) follow_bit follow_refBit hp hp' h

/-! ### Exposure is what three consumers see -/

variable [Normalize α] [Normalize β] [Normalize α'] [Normalize β']

/-- Both fields in step, each by a relation of its own. -/
def Fields (D : DecisionMap) (R : α → α' → Prop) (S : β → β' → Prop) (x : α × β) (x' : α' × β') : Prop :=
  InStep R (Normalize.probe D x.1) (Normalize.probe D x'.1) ∧ InStep S (Normalize.probe D x.2) (Normalize.probe D x'.2)

/-- **At a map, exposure with both fields in step is agreement for `p.1`, for `p.2` and for the consumer of the
constructor.** So the premise is no stronger than what these three together need. -/
theorem exposes_iff {R : α → α' → Prop} {S : β → β' → Prop} (ha : Follow (Normalize.probe (α := α)))
    (hb : Follow (Normalize.probe (α := β))) (ha' : Follow (Normalize.probe (α := α')))
    (hb' : Follow (Normalize.probe (α := β'))) (n : Nat) {p : Prod.L α β} {p' : Pair.L α' β'} (hp' : KnownRef p') :
    Exposes D (Fields D R S) p p' ↔
      InStep (SameValue .bit) (Normalize.probe D (seen p)) (KicsLean.Bool.L.probe D (seenRef p')) ∧
      InStep R (Normalize.probe D (Prod.L.fstO p)) (Normalize.probe D (KicsLean.fst.L n p')) ∧
      InStep S (Normalize.probe D (Prod.L.sndO p)) (Normalize.probe D (sndL n p')) := by
  have hs : OpensHoles (Normalize.probe (α := _root_.Bool.L)) (fun _ _ => .false) (seen (α := α) (β := β)) :=
    fun D i => follow_bit.choice D i [2] _
  constructor
  · intro h
    exact ⟨(h.imp fun _ _ _ => .value ⟨false, rfl, rfl⟩).consumer reads_seen reads_seenRef follow_bit follow_refBit
        (.inr hs) hp',
      (h.imp fun _ _ h => h.1).consumer reads_fstO (reads_fst n) ha ha' (.inr (opens_fstO ha)) hp',
      (h.imp fun _ _ h => h.2).consumer reads_sndO (reads_snd n) hb hb' (.inr (opens_sndO hb)) hp'⟩
  · rw [reads_seen.obs_eq follow_bit D p (.inr hs), reads_seenRef.obs_eq follow_refBit D p' hp',
      reads_fstO.obs_eq ha D p (.inr (opens_fstO ha)), (reads_fst n).obs_eq ha' D p' hp',
      reads_sndO.obs_eq hb D p (.inr (opens_sndO hb)), (reads_snd n).obs_eq hb' D p' hp']
    unfold Exposes
    generalize expose D p = a
    generalize exposeRef D p' = b
    rintro ⟨h, h₁, h₂⟩
    cases a <;> cases b <;>
      first
      | exact .value ⟨h₁, h₂⟩
      | (cases h <;> first | exact .fail | exact .cut | exact .need _ _ | exact .assume _ _)

end Rule

/-! ### Whole pairs -/

section Whole

variable {α β : Type} [NonDet α] [NonDet β] [Normalize α] [Normalize β]

/-- The whole pair asks for the constructor, and then for the first field and the second. -/
theorem probe_whole (D : DecisionMap) : ∀ p : Prod.L α β, Known p → Normalize.probe D p =
    andThen (expose D p) fun x => Probe.seq2 Prod.L.mk (Normalize.probe D x.1) (Normalize.probe D x.2)
  | .mk x y, _ => Cleap.Std.ProdStep.probe_mk D x y
  | .choice i ars alts, hp => by
    rw [expose, andThen_askChoice]
    exact (follow_prod.choice D i ars alts).trans (askChoice_congr fun k => probe_whole D (alts k) (hp k))
  | .guard g c x, hp => by
    rw [expose, andThen_askGuard, ← probe_whole D x hp]
    exact follow_prod.guard D g c x
  | .fail, _ => rfl
  | .cut, _ => rfl

theorem probe_wholeRef (D : DecisionMap) : ∀ p : Pair.L α β, KnownRef p → Normalize.probe D p =
    andThen (exposeRef D p) fun x => Probe.seq2 Pair.L.mk (Normalize.probe D x.1) (Normalize.probe D x.2)
  | .mk _ _, _ => rfl
  | .choice i ars alts, hp => by
    rw [exposeRef, andThen_askChoice]
    exact (follow_refPair.choice D i ars alts).trans (askChoice_congr fun k => probe_wholeRef D (alts k) (hp k))
  | .guard g c x, hp => by
    rw [exposeRef, andThen_askGuard, ← probe_wholeRef D x hp]
    exact follow_refPair.guard D g c x
  | .fail, _ => rfl
  | .cut, _ => rfl

/-- **Exposure with both fields gives agreement on whole pairs.** The converse is false. -/
theorem Exposes.whole {a b : Ty} {o : Outputs α a} {o' : Outputs β b} {D : DecisionMap} {p : Prod.L α β}
    {p' : Pair.L (L a) (L b)} (hp : Known p) (hp' : KnownRef p')
    (h : Exposes D (Fields D (SameValue o) (SameValue o')) p p') :
    InStep (SameValue (o.pair o')) (Normalize.probe D p) (Normalize.probe (α := L (.pair a b)) D p') := by
  show InStep _ _ (Normalize.probe (α := Pair.L (L a) (L b)) D p')
  rw [probe_whole D p hp, probe_wholeRef D p' hp']
  refine inStep_andThen h fun x x' h => ?_
  have := InStep.pair h.1 h.2
  rwa [show Normalize.probe D (Prod.L.mk x.1 x.2) = _ from Cleap.Std.ProdStep.probe_mk D x.1 x.2] at this

end Whole

/-! ## Two programs in step, searched with one budget -/

section Search

variable {α β : Type} [Normalize α] [Normalize β] {R : α → β → Prop} {t : α} {t' : β}

/-- Two lists of answers that match in order: values related by `R`, and the same decisions. -/
inductive Matched (R : α → β → Prop) : List (Answer α) → List (Answer β) → Prop
  | nil : Matched R [] []
  | cons {x : α} {y : β} {D : DecisionMap} {xs : List (Answer α)} {ys : List (Answer β)} (h : R x y)
      (hs : Matched R xs ys) : Matched R (⟨x, D⟩ :: xs) (⟨y, D⟩ :: ys)

omit [Normalize α] [Normalize β] in
theorem Matched.append {xs xs' : List (Answer α)} {ys ys' : List (Answer β)} (h : Matched R xs ys)
    (h' : Matched R xs' ys') : Matched R (xs ++ xs') (ys ++ ys') := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h ih

omit [Normalize α] [Normalize β] in
theorem Matched.reverse {xs : List (Answer α)} {ys : List (Answer β)} (h : Matched R xs ys) :
    Matched R xs.reverse ys.reverse := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    rw [List.reverse_cons, List.reverse_cons]
    exact ih.append (.cons h .nil)

/-- The two results of a round match. -/
structure SameRun (R : α → β → Prop) (r : Result α) (r' : Result β) : Prop where
  answers : Matched R r.answers r'.answers
  flags : r.flags = r'.flags
  nodes : r.nodes = r'.nodes

omit [Normalize α] [Normalize β] in
theorem SameRun.record {r : Result α} {r' : Result β} (h : SameRun R r r') (D : DecisionMap) {p : Probe α}
    {q : Probe β} (hp : InStep R p q) : SameRun R (KicsLean.record D r p) (KicsLean.record D r' q) := by
  have hn := congrArg (· + 1) h.nodes
  cases hp with
  | value hv => exact ⟨.cons hv h.answers, h.flags, hn⟩
  | cut => exact ⟨h.answers, congrArg (fun f : Flags => { f with narrowingCut := true }) h.flags, hn⟩
  | fail => exact ⟨h.answers, h.flags, hn⟩
  | need => exact ⟨h.answers, h.flags, hn⟩
  | assume => exact ⟨h.answers, h.flags, hn⟩

/-- A map that the search of `t` reaches. -/
def Reached (t : α) (D : DecisionMap) : Prop := ∃ d, D ∈ KicsLean.levels t d

theorem Reached.child {D D' : DecisionMap} (h : Reached t D) (hD : D' ∈ children D (Normalize.probe D t)) :
    Reached t D' :=
  let ⟨d, hd⟩ := h
  ⟨d + 1, List.mem_flatMap.mpr ⟨D, hd, hD⟩⟩

theorem bfs_sameRun (h : StepsWith R t t') : ∀ (b : Nat) (front back : List DecisionMap) {r : Result α}
    {r' : Result β}, (∀ D ∈ front, Reached t D) → (∀ D ∈ back, Reached t D) → SameRun R r r' →
      SameRun R (bfs t b front back r) (bfs t' b front back r')
  | 0, [], [], _, _, _, _, hr => hr
  | 0, _ :: _, _, _, _, _, _, hr =>
    ⟨hr.answers, congrArg (fun f : Flags => { f with budgetCut := true }) hr.flags, hr.nodes⟩
  | 0, [], _ :: _, _, _, _, _, hr =>
    ⟨hr.answers, congrArg (fun f : Flags => { f with budgetCut := true }) hr.flags, hr.nodes⟩
  | b + 1, D :: front, back, r, r', hF, hB, hr => by
    have hD := hF D List.mem_cons_self
    have hp : InStep R (Normalize.probe D t) (Normalize.probe D t') := let ⟨d, hd⟩ := hD; h d D hd
    show SameRun R (bfs t b front ((children D (Normalize.probe D t)).reverse ++ back) _)
      (bfs t' b front ((children D (Normalize.probe D t')).reverse ++ back) _)
    rw [← hp.children]
    refine bfs_sameRun h b _ _ (fun E hE => hF E (List.mem_cons_of_mem _ hE)) (fun E hE => ?_) (hr.record D hp)
    rcases List.mem_append.mp hE with hE | hE
    · exact hD.child (List.mem_reverse.mp hE)
    · exact hB E hE
  | b + 1, [], back, r, r', _, hB, hr => by
    rw [bfs, bfs]
    cases hb : back.reverse with
    | nil => exact hr
    | cons D front =>
      have hB' : ∀ E ∈ D :: front, Reached t E := fun E hE => hB E (List.mem_reverse.mp (hb ▸ hE))
      have hD := hB' D List.mem_cons_self
      have hp : InStep R (Normalize.probe D t) (Normalize.probe D t') := let ⟨d, hd⟩ := hD; h d D hd
      show SameRun R (bfs t b front (children D (Normalize.probe D t)).reverse _)
        (bfs t' b front (children D (Normalize.probe D t')).reverse _)
      rw [← hp.children]
      exact bfs_sameRun h b _ _ (fun E hE => hB' E (List.mem_cons_of_mem _ hE))
        (fun E hE => hD.child (List.mem_reverse.mp hE)) (hr.record D hp)

/-- **Two programs in step have the same round at every node budget**: matching answers in one order, the same flags
and the same number of nodes. The two levels may differ. -/
theorem search_sameRun {P : Program α} {P' : Program β} {n n' : Nat}
    (h : StepsWith R (P n Supply.root) (P' n' Supply.root)) (budget : Nat) :
    SameRun R (searchAt P n budget) (searchAt P' n' budget) :=
  have hr := bfs_sameRun h budget [[]] [] (r := ⟨[], Flags.none, 0⟩) (r' := ⟨[], Flags.none, 0⟩)
    (fun _ hD => ⟨0, hD⟩) (fun _ hD => nomatch hD) ⟨.nil, rfl, rfl⟩
  ⟨hr.answers.reverse, hr.flags, hr.nodes⟩

omit [Normalize α] in
theorem Matched.eq_of_eq {xs ys : List (Answer α)} (h : Matched Eq xs ys) : xs = ys := by
  induction h with
  | nil => rfl
  | cons h _ ih => cases h; rw [ih]

/-- **A level that the probes don't see**: the round at `n` is the round at `n'`. -/
theorem search_level {P : Program α} {n n' : Nat}
    (h : ∀ D, Normalize.probe D (P n Supply.root) = Normalize.probe D (P n' Supply.root)) (budget : Nat) :
    searchAt P n budget = searchAt P n' budget := by
  have hr := search_sameRun (R := Eq) (P := P) (P' := P) (n := n) (n' := n') (fun _ D _ => by
    rw [h D]
    cases Normalize.probe D (P n' Supply.root) <;> constructor
    rfl) budget
  have ha := hr.answers.eq_of_eq
  have hf := hr.flags
  have hn := hr.nodes
  revert ha hf hn
  generalize searchAt P n budget = r
  generalize searchAt P n' budget = r'
  cases r; cases r'
  rintro ⟨⟩ ⟨⟩ ⟨⟩
  rfl

end Search

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.Demand.Exposes.consumer' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Exposes.consumer
/-- info: 'Cleap.Trace.Demand.exposes_iff' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms exposes_iff
/-- info: 'Cleap.Trace.Demand.Exposes.whole' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Exposes.whole
/-- info: 'Cleap.Trace.Demand.search_sameRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms search_sameRun

end Cleap.Trace.Demand
