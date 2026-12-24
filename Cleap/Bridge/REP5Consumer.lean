import Cleap.Bridge.REP5Suffices
library_module bridge

/-!
# Cleap.Bridge.REP5Consumer: a first grammar of consumers, and its basis (step REP5.2)

doc/TASK-REP5.md; doc/DESIGN.md D24, D33, Q22. `Client S a b` is a consumer with **one** hole of type `a` and a result
of type `b`: the hole, a projection, a truth table after a bit, a constant that ignores the hole, and, if `S` is true,
`seen`, which demands a pair's constructor and returns a constant.

* **What is observed** of a consumer's result, at each type: the whole value, the ordered events with places and
  alternatives, and the alternatives left; or the place of the choice at which it waits (`LikeLog`).
* **The basis** is given apart from the consumers, by the positions of the type (`Spot`): the whole of what is at each
  position, and with `S` the constructor at each position of a pair type. `spots` lists the positions.
* **`client_iff`**: agreement for the basis is the same as agreement for every consumer.
* Without `S` the consumers are programs of step C6 (`Client.plug`) and what is observed is what their runs do
  (`sameFor_iff`). `seen` isn't one: `Cleap/Tests/REP5Regressions.lean` has two programs which no client of that
  language tells apart, and `seen` does.

A truth table is strict, also if it is constant: it demands its bit. `const` demands nothing. They are two consumers.
-/

namespace Cleap.Trace.Obs

open KicsLean

/-! ## The consumers -/

/-- **Consumers** with one hole of type `a`. -/
inductive Client (S : Bool) (a : Ty) : Ty → Type where
  | hole : Client S a a
  | fst {b c : Ty} (k : Client S a (.pair b c)) : Client S a b
  | snd {b c : Ty} (k : Client S a (.pair b c)) : Client S a c
  /-- A truth table after a bit. It is strict. -/
  | post (f : Bool → Bool) (k : Client S a .bit) : Client S a .bit
  /-- The hole isn't used. -/
  | const (v : Bool) : Client S a .bit
  /-- `match k with | (_, _) => false`. -/
  | seen {b c : Ty} (h : S = true) (k : Client S a (.pair b c)) : Client S a .bit

/-- One consumer after another. -/
def Client.comp {S : Bool} {a b : Ty} : {c : Ty} → Client S b c → Client S a b → Client S a c
  | _, .hole, j => j
  | _, .fst k, j => .fst (k.comp j)
  | _, .snd k, j => .snd (k.comp j)
  | _, .post f k, j => .post f (k.comp j)
  | _, .const v, _ => .const v
  | _, .seen h k, j => .seen h (k.comp j)

/-- **What a consumer does with a lifted value**, up to the constructor of its result. -/
def Client.read {S : Bool} {a : Ty} : {b : Ty} → Client S a b → L a → DecisionMap → List Bool → Walk (Head b)
  | _, .hole, x, D, ks => walk a x D ks
  | _, .fst k, x, D, ks => (k.read x D ks).bind fun y => walk _ y.1
  | _, .snd k, x, D, ks => (k.read x D ks).bind fun y => walk _ y.2
  | _, .post f k, x, D, ks => (k.read x D ks).bind fun v D ks => .ok (f v) D ks
  | _, .const v, _, D, ks => .ok v D ks
  | _, .seen _ k, x, D, ks => (k.read x D ks).bind fun _ D ks => .ok false D ks

/-- The whole result for the closed program `e`. -/
def Client.obs {S : Bool} {a b : Ty} (k : Client S a b) (e : Tm [] a) (lvl : Nat) (ks : List Bool) : Walk (Val b) :=
  (k.read (target e lvl) [] ks).bind (below b)

/-- **Two programs agree for the consumer `k`**: the same outcome at every list of alternatives and every level. -/
def SameFor {S : Bool} {a b : Ty} (k : Client S a b) (e e' : Tm [] a) : Prop :=
  ∀ lvl ks, LikeLog (placeOf e) (placeOf e') (k.obs e lvl ks) (k.obs e' lvl ks)

/-! ## The consumers of the language itself -/

/-- **A consumer as a program**, without `seen`. -/
def Client.plug {Γ : Ctx} {a : Ty} : {b : Ty} → Client false a b → Tm Γ a → Tm Γ b
  | _, .hole, e => e
  | _, .fst k, e => .fst (k.plug e)
  | _, .snd k, e => .snd (k.plug e)
  | _, .post f k, e => .ite (k.plug e) (.lit (f false)) (.lit (f true))
  | _, .const v, _ => .lit v

/-- To compose consumers is to plug one into the other. -/
theorem Client.plug_comp {Γ : Ctx} {a b : Ty} (j : Client false a b) (e : Tm Γ a) : ∀ {c : Ty} (k : Client false b c),
    (k.comp j).plug e = k.plug (j.plug e)
  | _, .hole => rfl
  | _, .fst k => congrArg Tm.fst (j.plug_comp e k)
  | _, .snd k => congrArg Tm.snd (j.plug_comp e k)
  | _, .post _ k => congrArg (Tm.ite · _ _) (j.plug_comp e k)
  | _, .const _ => rfl

/-- The hole keeps its numbers and places: a consumer has no choices of its own. -/
theorem Client.plug_placed {P : ID → Option Nat} {Γ : Ctx} {a : Ty} {e : Tm Γ a} {π : Row PlaceName Γ} {s : Supply}
    {n : Nat} (h : Placed P e π s n) : ∀ {b : Ty} (k : Client false a b), Placed P (k.plug e) π s n
  | _, .hole => h
  | _, .fst k => k.plug_placed h
  | _, .snd k => k.plug_placed h
  | _, .post _ k => fun i h₁ h₂ q => by
    refine (k.plug_placed h i h₁ h₂ q).trans ?_
    show _ = ite _ _ _
    exact (ite_eq_left h₂).symm
  | _, .const _ => fun _ h₁ h₂ => (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt h₁ h₂)).elim

theorem walk_plug (lvl : Nat) {Γ : Ctx} {a : Ty} (e : Tm Γ a) (τ : Row kics.Name Γ) (s : Supply) (n : Nat)
    (D : DecisionMap) (ks : List Bool) : ∀ {b : Ty} (k : Client false a b),
    k.read (tr kics lvl e τ s n) D ks ≠ .bad →
      walk b (tr kics lvl (k.plug e) τ s n) D ks = k.read (tr kics lvl e τ s n) D ks
  | _, .hole, _ => rfl
  | _, .fst k, h => by
    have ih := walk_plug lvl e τ s n D ks k (bind_not_bad h)
    refine (walk_fst lvl _ D ks (fun hb => bind_not_bad h (ih.symm.trans hb))).trans ?_
    exact congrArg (Walk.bind · _) ih
  | _, .snd k, h => by
    have ih := walk_plug lvl e τ s n D ks k (bind_not_bad h)
    refine (walk_snd lvl _ D ks (fun hb => bind_not_bad h (ih.symm.trans hb))).trans ?_
    exact congrArg (Walk.bind · _) ih
  | _, .post f k, h => by
    have ih := walk_plug lvl e τ s n D ks k (bind_not_bad h)
    refine (walk_ite lvl _ _ _ D ks (fun hb => bind_not_bad h (ih.symm.trans hb))).trans ?_
    refine (congrArg (Walk.bind · _) ih).trans (congrArg (Walk.bind _) (funext fun v => ?_))
    cases v
    · show walkBit (litL (f false)) = _
      cases f false <;> rfl
    · show walkBit (litL (f true)) = _
      cases f true <;> rfl
  | _, .const v, _ => by cases v <;> rfl

/-- No consumer meets an error if no demand of a bit does. -/
theorem Client.read_not_bad {S : Bool} {a : Ty} {x : L a} {D : DecisionMap} {ks : List Bool}
    (h : ∀ l, demand l x D ks ≠ .bad) : ∀ {b : Ty} (k : Client S a b) (l : Leaf b),
    (k.read x D ks).bind (under l) ≠ .bad
  | _, .hole, l => h l
  | _, .fst k, l => by
    have := k.read_not_bad h (.fst l)
    unfold Client.read
    rw [Walk.bind_assoc]
    exact this
  | _, .snd k, l => by
    have := k.read_not_bad h (.snd l)
    unfold Client.read
    rw [Walk.bind_assoc]
    exact this
  | _, .post f k, .bit => by
    have := bind_not_bad (k.read_not_bad h .bit)
    unfold Client.read
    revert this
    cases k.read x D ks <;> intro this <;> first | exact (this rfl).elim | nofun
  | _, .const _, .bit => nofun
  | _, .seen _ k, .bit => by
    have := bind_not_bad (k.read_not_bad h (Leaf.first _))
    unfold Client.read
    revert this
    cases k.read x D ks <;> intro this <;> first | exact (this rfl).elim | nofun

theorem target_demand {a : Ty} (e : Tm [] a) (lvl : Nat) (ks : List Bool) (l : Leaf a) :
    demand l (target e lvl) [] ks ≠ .bad :=
  (tr_local e lvl Supply.root (D₀ := []) (E₀ := []) (fun _ h => (List.not_mem_nil h).elim) (fun _ _ => rfl) l [] []
    ⟨[], rfl, rfl, fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩ ks).left

/-- The run of a closed program and the reading of its translation, for any placing that gives the program's places. -/
theorem run_placed {a : Ty} (e : Tm [] a) (lvl : Nat) {P : ID → Option Nat} (hP : Placed P e .nil Supply.root 0)
    (ks : List Bool) : Same P (Log P) (run e ks) (whole a (target e lvl) [] ks) := by
  have hI : Inv P lvl ks Idle [] (State.start ks) [] ks :=
    ⟨rfl, rfl, rfl, rfl, List.nodup_nil, fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
  refine Same.bind (eval_sim _ e (Nat.le_refl _) .nil hP (fun _ h => h.elim) hI
    ⟨fun _ _ => rfl, fun _ _ _ h => (nomatch h)⟩) ?_
  rintro w st y D ks' ⟨l, hI', _, hw, _⟩
  exact (observe_sim hw hI').imp fun _ _ _ _ _ ⟨h, _, hI⟩ => ⟨h, hI.input, hI.log⟩

/-- **The run of a consumer, as a program of step C6, does what the consumer does**: at every level. -/
theorem run_plug {a b : Ty} (k : Client false a b) (e : Tm [] a) (lvl : Nat) (ks : List Bool) :
    Same (placeOf e) (Log (placeOf e)) (run (k.plug e) ks) (k.obs e lvl ks) := by
  have h := run_placed (k.plug e) lvl (k.plug_placed (placeOf_placed e)) ks
  have e' : whole b (target (k.plug e) lvl) [] ks = k.obs e lvl ks := congrArg (Walk.bind · _)
    (walk_plug lvl e .nil Supply.root 0 [] ks k
      (bind_not_bad (k.read_not_bad (target_demand e lvl ks) (Leaf.first _))))
  rw [← e']
  exact h

/-- **To agree for a consumer is to agree as programs with the consumer around them.** -/
theorem sameFor_iff {a b : Ty} (k : Client false a b) (e e' : Tm [] a) :
    SameFor k e e' ↔ Agree (k.plug e) (k.plug e') :=
  ⟨fun h ks => (outcome_iff (run_plug k e 0 ks) (run_plug k e' 0 ks)).mpr (h 0 ks),
    fun h lvl ks => (outcome_iff (run_plug k e lvl ks) (run_plug k e' lvl ks)).mp (h ks)⟩

/-! ## The basis -/

/-- The positions of a type: where a value of type `c` is in one of type `a`. -/
inductive Spot : Ty → Ty → Type where
  | here {a : Ty} : Spot a a
  | fst {a b c : Ty} (s : Spot a c) : Spot (.pair a b) c
  | snd {a b c : Ty} (s : Spot b c) : Spot (.pair a b) c

/-- All positions of a type. -/
def spots : (a : Ty) → List ((c : Ty) × Spot a c)
  | .bit => [⟨_, .here⟩]
  | .pair a b => ⟨_, .here⟩ :: ((spots a).map fun s => ⟨s.1, .fst s.2⟩) ++ (spots b).map fun s => ⟨s.1, .snd s.2⟩

/-- **The basis is finite.** -/
theorem spots_all : ∀ {a c : Ty} (s : Spot a c), ⟨c, s⟩ ∈ spots a
  | .bit, _, .here => List.mem_cons_self
  | .pair _ _, _, .here => List.mem_cons_self
  | .pair _ _, _, .fst s => List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, spots_all s, rfl⟩))
  | .pair _ _, _, .snd s => List.mem_append_right _ (List.mem_map.mpr ⟨_, spots_all s, rfl⟩)

/-- The projections that lead to a position. -/
def Spot.at {S : Bool} {d : Ty} : {a c : Ty} → Spot a c → Client S d a → Client S d c
  | _, _, .here, k => k
  | _, _, .fst s, k => s.at (.fst k)
  | _, _, .snd s, k => s.at (.snd k)

theorem Spot.next_fst {S : Bool} {d : Ty} : ∀ {a b c : Ty} (s : Spot a (.pair b c)),
    ∃ s' : Spot a b, ∀ k : Client S d a, s'.at k = .fst (s.at k)
  | _, _, _, .here => ⟨.fst .here, fun _ => rfl⟩
  | _, _, _, .fst s => let ⟨s', h⟩ := s.next_fst (S := S) (d := d); ⟨.fst s', fun k => h (.fst k)⟩
  | _, _, _, .snd s => let ⟨s', h⟩ := s.next_fst (S := S) (d := d); ⟨.snd s', fun k => h (.snd k)⟩

theorem Spot.next_snd {S : Bool} {d : Ty} : ∀ {a b c : Ty} (s : Spot a (.pair b c)),
    ∃ s' : Spot a c, ∀ k : Client S d a, s'.at k = .snd (s.at k)
  | _, _, _, .here => ⟨.snd .here, fun _ => rfl⟩
  | _, _, _, .fst s => let ⟨s', h⟩ := s.next_snd (S := S) (d := d); ⟨.fst s', fun k => h (.fst k)⟩
  | _, _, _, .snd s => let ⟨s', h⟩ := s.next_snd (S := S) (d := d); ⟨.snd s', fun k => h (.snd k)⟩

/-- **A consumer whose result isn't a bit is a position**: nothing else of the grammar returns a pair. -/
theorem Client.spot {S : Bool} {a : Ty} : ∀ {b : Ty} (k : Client S a b), b = .bit ∨ ∃ s : Spot a b, k = s.at .hole
  | _, .hole => .inr ⟨.here, rfl⟩
  | _, .fst k => by
    obtain h | ⟨s, rfl⟩ := k.spot
    · cases h
    · obtain ⟨s', h⟩ := s.next_fst (S := S) (d := a)
      exact .inr ⟨s', (h .hole).symm⟩
  | _, .snd k => by
    obtain h | ⟨s, rfl⟩ := k.spot
    · cases h
    · obtain ⟨s', h⟩ := s.next_snd (S := S) (d := a)
      exact .inr ⟨s', (h .hole).symm⟩
  | _, .post _ _ => .inl rfl
  | _, .const _ => .inl rfl
  | _, .seen _ _ => .inl rfl

/-- **The basis**: at each position the whole of what is there, and with `S`, at each position of a pair type, the
constructor. -/
structure Basis (S : Bool) {a : Ty} (e e' : Tm [] a) : Prop where
  at_spot : ∀ {c : Ty} (s : Spot a c), SameFor (S := S) (s.at .hole) e e'
  seen_at : ∀ (h : S = true) {b c : Ty} (s : Spot a (.pair b c)), SameFor (.seen h (s.at .hole)) e e'

variable {S : Bool} {a : Ty} {e e' : Tm [] a}

/-- A truth table keeps agreement. -/
theorem SameFor.post (f : Bool → Bool) {k : Client S a .bit} (h : SameFor k e e') : SameFor (.post f k) e e' := by
  intro lvl ks
  have key : ∀ e : Tm [] a, (Client.post f k).obs e lvl ks = (k.obs e lvl ks).bind fun v D ks => .ok (f v) D ks :=
    fun e => (Walk.bind_assoc ..).trans (Walk.bind_assoc (k.read (target e lvl) [] ks) (below .bit) _).symm
  rw [key, key]
  exact (h lvl ks).bind fun _ _ _ _ _ ⟨hv, hD⟩ => ⟨rfl, congrArg f hv, hD⟩

/-- **The basis is enough for every consumer**, by induction on the consumer. -/
theorem Basis.client (h : Basis S e e') : ∀ {b : Ty} (k : Client S a b), SameFor k e e'
  | _, .hole => h.at_spot .here
  | _, .fst k => by
    obtain hk | ⟨s, rfl⟩ := k.spot
    · cases hk
    · obtain ⟨s', hs⟩ := s.next_fst (S := S) (d := a)
      rw [← hs]
      exact h.at_spot s'
  | _, .snd k => by
    obtain hk | ⟨s, rfl⟩ := k.spot
    · cases hk
    · obtain ⟨s', hs⟩ := s.next_snd (S := S) (d := a)
      rw [← hs]
      exact h.at_spot s'
  | _, .post f k => (h.client k).post f
  | _, .const _ => fun _ _ => ⟨rfl, rfl, rfl⟩
  | _, .seen hS k => by
    obtain hk | ⟨s, rfl⟩ := k.spot
    · cases hk
    · exact h.seen_at hS s

/-- **The first grammar**: two programs agree for every consumer if and only if they agree for the basis. -/
theorem client_iff : (∀ {b : Ty} (k : Client S a b), SameFor k e e') ↔ Basis S e e' :=
  ⟨fun h => ⟨fun _ => h _, fun _ _ _ _ => h _⟩, Basis.client⟩

/-- For a pair of bits, without `seen`: the whole pair and the two projections, as programs. -/
theorem client_bits {e e' : Tm [] (.pair .bit .bit)} : (∀ {b : Ty} (k : Client false (.pair .bit .bit) b),
    Agree (k.plug e) (k.plug e')) ↔ Agree e e' ∧ Agree (.fst e) (.fst e') ∧ Agree (.snd e) (.snd e') := by
  constructor
  · exact fun h => ⟨h .hole, h (.fst .hole), h (.snd .hole)⟩
  · rintro ⟨h, h₁, h₂⟩ b k
    refine (sameFor_iff k e e').mp (Basis.client ⟨fun s => (sameFor_iff _ e e').mpr ?_, nofun⟩ k)
    cases s with
    | here => exact h
    | fst s => cases s; exact h₁
    | snd s => cases s; exact h₂

/-- With `seen`: that is the fourth test. -/
theorem seen_bits {e e' : Tm [] (.pair .bit .bit)} : (∀ {b : Ty} (k : Client true (.pair .bit .bit) b),
    SameFor k e e') ↔ (Agree e e' ∧ Agree (.fst e) (.fst e') ∧ Agree (.snd e) (.snd e')) ∧
      SameFor (S := true) (.seen rfl .hole) e e' := by
  constructor
  · intro h
    exact ⟨⟨(sameFor_iff .hole e e').mp (h .hole), (sameFor_iff (.fst .hole) e e').mp (h (.fst .hole)),
      (sameFor_iff (.snd .hole) e e').mp (h (.snd .hole))⟩, h _⟩
  · rintro ⟨⟨h, h₁, h₂⟩, h₃⟩ b k
    refine Basis.client ⟨fun s => ?_, fun _ _ _ s => ?_⟩ k
    · cases s with
      | here => exact (sameFor_iff .hole e e').mpr h
      | fst s => cases s; exact (sameFor_iff (.fst .hole) e e').mpr h₁
      | snd s => cases s; exact (sameFor_iff (.snd .hole) e e').mpr h₂
    · cases s with
      | here => exact h₃
      | fst s => cases s
      | snd s => cases s

end Cleap.Trace.Obs
