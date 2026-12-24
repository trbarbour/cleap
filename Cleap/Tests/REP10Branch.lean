import Cleap.Bridge.REP10Exact

/-!
# Cleap.Tests.REP10Branch: two branches side by side (step REP10)

The controls of doc/TASK-LEAN-AFTER-476.md, "REP10", on the search as it is. `true` and `false` below are the constructors 1
and 0 without arguments; `p n` is the unknown with the path `[n]`.
-/

namespace Cleap.Tests.REP10Branch

open KicsLean KicsLean.DecisionMap
open Cleap.REP10
open Cleap.Tests.REP4Map (p ij ji directions directions_models SameModels const two two_coherent Possible alone_agree equal
  oneZero oneZero_coherent)

def yes : Decision := .ctor 1 0
def no : Decision := .ctor 0 0

/-- `1 = 0`: no valuation makes it true. -/
def never : LinAtom := ⟨[], 1, .eq⟩
theorem never_false (σ : Valuation) : never.truth σ = false := rfl

/-- `0 = 0`: true under every valuation. -/
def always : LinAtom := ⟨[], 0, .eq⟩

def start : BResult N.L := ⟨[], Flags.none, [], 0⟩
/-- No typing context is needed for what follows, except where one is named. -/
def none' : TypingCtx := fun _ => none

theorem const_coherent (k : Nat) : Coherent (const k) := fun _ _ h => absurd h (Nat.not_lt_zero _)

/-! ## Both directions of an alias, with one log -/

/-- The log `x = y` under the key `p 9`. -/
def log : AtomLog := [(p 9, equal)]

theorem alias_same : SameBranch ⟨ij, log⟩ ⟨ji, log⟩ := ⟨directions.1, by decide, by decide, fun _ => rfl⟩

/-- A choice on the first unknown, whose alternatives are the numbers 0 and 1. -/
def pick : N.L := .choice (p 0) [0, 0] fun | 0 => .zero | _ => .succ .zero
theorem pick_good : N.L.Good [] pick := .choice trivial fun k _ _ => by
  split
  · exact .zero
  · exact .succ .zero

/-- **The probes print different representatives**, -/
example : (match N.L.bprobe ⟨ij, log⟩ pick, N.L.bprobe ⟨ji, log⟩ pick with
    | .need c _, .need d _ => (c, d) | _, _ => (p 7, p 7)) = (p 1, p 0) := by decide +kernel
/-- and so do the values of a hole, -/
example : (match N.L.bprobe ⟨ij, log⟩ (.hole (p 0)), N.L.bprobe ⟨ji, log⟩ (.hole (p 0)) with
    | .value (.hole c), .value (.hole d) => (c, d) | _, _ => (p 7, p 7)) = (p 1, p 0) := by decide
/-- while the step is the same: two children on each side, related place by place. -/
example : Pointwise SameBranch (bchildren none' ⟨ij, log⟩ (N.L.bprobe ⟨ij, log⟩ pick))
    (bchildren none' ⟨ji, log⟩ (N.L.bprobe ⟨ji, log⟩ pick)) := by
  have := (step_same none' alias_same pick_good).2.children
  rw [bdecide_eq, bdecide_eq] at this; exact this
/-- A whole round agrees, by the client theorem; and the round isn't empty. -/
example (k : Nat) : SameResult (bbfs none' pick k [⟨ij, log⟩] [] start) (bbfs none' pick k [⟨ji, log⟩] [] start) :=
  replace_branch none' alias_same pick_good k
example : (bbfs none' pick 5 [⟨ij, log⟩] [] start).answers.length = 2 ∧ (bbfs none' pick 5 [⟨ij, log⟩] [] start).nodes = 3 ∧
    (bbfs none' pick 5 [⟨ij, log⟩] [] start).flags = Flags.none := by decide +kernel

/-! ## Equal marginals, different correlations -/

/-- With and without the equation, each unknown alone has the same possible values (`alone_agree`, constructors without
arguments), but there is a joint model on one side only. -/
theorem correlation : ¬ SameJoint ⟨ij, []⟩ ⟨[], []⟩ := fun h => by
  have := ((h.joint (two 1 0) (two_coherent 1 0)).mpr ⟨sat_none _, AtomLog.true_nil _⟩).1
  have := Decision.holds_alias_iff.mp (this _ List.mem_cons_self)
  exact absurd (congrArg GTerm.index this) (by decide)
/-- Two bindings show it. -/
example : ij.addBinds [(p 0, yes), (p 1, no)] = none ∧ addBinds [] [(p 0, yes), (p 1, no)] = some [(p 1, no), (p 0, yes)] := by
  decide

/-! ## Equal maps, different logs -/

/-- One map and two logs with different models. -/
theorem logs_differ : ¬ SameJoint ⟨[], []⟩ ⟨[], log⟩ := fun h => by
  have := ((h.joint oneZero oneZero_coherent).mp ⟨sat_none _, AtomLog.true_nil _⟩).2 _ List.mem_cons_self
  exact absurd this (by decide)

/-- **Equal joint models, and a different key**: the same atom under another guard's key. -/
theorem keys_joint : SameJoint ⟨[], [(p 8, equal)]⟩ ⟨[], log⟩ :=
  SameJoint.append (b := ⟨[], []⟩) (c := ⟨[], []⟩)
    ⟨wellScoped_sound (by decide), wellScoped_sound (by decide), fun _ _ => .rfl⟩ (p 8) (p 9) equal
/-- The guard `p 9` with another atom clashes on the right only, and a round that meets the clash isn't exhaustive. -/
theorem keys_seen : kind (N.L.bprobe ⟨[], [(p 8, equal)]⟩ (.guard (p 9) (.atom always) .zero)) = .post ∧
    kind (N.L.bprobe ⟨[], log⟩ (.guard (p 9) (.atom always) .zero)) = .clash := by decide
theorem keys_differ : ¬ SameBranch ⟨[], [(p 8, equal)]⟩ ⟨[], log⟩ := fun h => absurd (h.look (p 9)) (by decide)

/-- The order of the log isn't observed by the step. -/
example : SameBranch ⟨[], [(p 8, always), (p 9, equal)]⟩ ⟨[], [(p 9, equal), (p 8, always)]⟩ :=
  ⟨⟨wellScoped_sound (by decide), wellScoped_sound (by decide), fun _ _ => .rfl⟩, by decide, by decide, fun g => by
    simp only [List.lookup]
    by_cases h : g = p 8
    · subst h; rfl
    · by_cases h' : g = p 9
      · subst h'; rfl
      · rw [beq_false_of_ne h, beq_false_of_ne h']⟩

/-! ## An inconsistent addition -/

/-- Both directions refuse bindings that split the class, -/
example : ij.addBinds [(p 0, yes), (p 1, no)] = none ∧ ji.addBinds [(p 0, yes), (p 1, no)] = none := by decide
/-- and both accept bindings that don't. The maps that result differ as lists. -/
example : ij.addBinds [(p 0, yes), (p 1, yes)] = some ((p 1, yes) :: ij) ∧
    ji.addBinds [(p 0, yes), (p 1, yes)] = some ((p 0, yes) :: ji) := by decide

/-! ## The obstruction: two empty model sets, two outcomes -/

/-- Two branches of one choice on a Boolean, after the atom `1 = 0` has been posted on each. -/
def left : Branch := ⟨[(p 0, no)], [(p 9, never)]⟩
def right : Branch := ⟨[(p 0, yes)], [(p 9, never)]⟩

/-- The first unknown is a Boolean. -/
def ctx : TypingCtx := fun q => if q = [0] then some (.data .bool) else none

theorem dead_of_never {D : DecisionMap} : Dead ⟨D, [(p 9, never)]⟩ := fun _ _ j =>
  nomatch j.2 _ List.mem_cons_self
/-- They have the same joint models, namely none, and the same log. -/
theorem empty_joint : SameJoint left right :=
  ⟨wellScoped_sound (by decide), wellScoped_sound (by decide), fun σ k => iff_of_false (dead_of_never σ k) (dead_of_never σ k)⟩
/-- Both are valid, so nothing about them is malformed. -/
theorem empty_valid : left.Valid ctx ∧ right.Valid ctx := by
  refine ⟨⟨wellScoped_sound (by decide), ?_, ?_, by decide⟩, ⟨wellScoped_sound (by decide), ?_, ?_, by decide⟩⟩
  · exact fun e m => (decisionOKB_iff _ _ _).mp (by cases List.mem_singleton.mp m; decide)
  · exact fun e m x h => by cases List.mem_singleton.mp m; cases h
  · exact fun e m => (decisionOKB_iff _ _ _).mp (by cases List.mem_singleton.mp m; decide)
  · exact fun e m x h => by cases List.mem_singleton.mp m; cases h
/-- **One refuses `x = true`, and the other accepts it.** So joint agreement alone doesn't settle a refusal. -/
theorem empty_refusal : left.map.addBinds [(p 0, yes)] = none ∧ right.map.addBinds [(p 0, yes)] = some [(p 0, yes)] := by decide

/-- The guard, and behind it a place where the fuel has run out. -/
def guarded : N.L := .guard (p 5) (.bind [(p 0, yes)]) .cut
/-- **A client sees it**: the round is exhaustive on the left, and reports a cut on the right. -/
theorem empty_seen : (bbfs ctx guarded 5 [left] [] start).flags = Flags.none ∧
    (bbfs ctx guarded 5 [right] [] start).flags = { Flags.none with narrowingCut := true } := by decide
/-- So they are not related by `SameBranch`. -/
theorem empty_apart : ¬ SameBranch left right := fun h => by
  have ok : N.L.Good [] guarded := .guard ⟨⟨trivial, (fun _ e => nomatch e), trivial⟩,
    fun _ e _ _ _ => by cases e; exact ⟨⟨trivial, fun _ e => nomatch e⟩, fun _ _ => trivial⟩⟩ .cut
  exact absurd ((step_same ctx h ok).1.kind) (by decide)
/-- And `JointStep` says what is left: the side that goes on has a dead branch. -/
example : Dead ⟨[(p 0, yes)], right.log⟩ := by
  have := SameJoint.addBinds (bs := [(p 0, yes)]) empty_joint ⟨⟨trivial, fun _ e => nomatch e⟩, fun _ _ => trivial⟩
    ⟨⟨trivial, fun _ e => nomatch e⟩, fun _ _ => trivial⟩
  rw [empty_refusal.1, empty_refusal.2] at this; exact this
/-- Two dead branches with `SameBranch` do have identical outcomes: an empty model set isn't the trouble. -/
example (k : Nat) : SameResult (bbfs none' pick k [⟨ij, [(p 9, never)]⟩] [] start) (bbfs none' pick k [⟨ji, [(p 9, never)]⟩] [] start) :=
  replace_branch none' (b := ⟨ij, _⟩) (c := ⟨ji, _⟩) ⟨directions.1, by decide, by decide, fun _ => rfl⟩ pick_good k

/-! ## An unexamined sibling -/

/-- The heads are related, and the siblings behind them aren't. -/
def queue : List Branch := [⟨ij, []⟩, ⟨[(p 0, no)], []⟩]
def queue' : List Branch := [⟨ji, []⟩, ⟨[(p 0, no), (p 1, yes)], []⟩]
/-- One visit agrees, and leaves the sibling in the queue. A longer round finds one answer more on the left, where the sibling
allows `y = false`. -/
def ask : N.L := .guard (p 5) (.bind [(p 1, no)]) .zero
theorem sibling_needed :
    (bbfs none' ask 1 queue [] start).answers.length = (bbfs none' ask 1 queue' [] start).answers.length ∧
    (bbfs none' ask 1 queue [] start).nodes = (bbfs none' ask 1 queue' [] start).nodes ∧
    (bbfs none' ask 9 queue [] start).answers.length = 2 ∧ (bbfs none' ask 9 queue' [] start).answers.length = 1 := by decide
/-- With the sibling itself on both sides, the rounds agree at every budget. -/
example (s : Branch) (h : SameBranch s s) {t : N.L} (ht : N.L.Good [] t) (k : Nat) :
    SameResult (bbfs none' t k [⟨ij, []⟩, s] [] start) (bbfs none' t k [⟨ji, []⟩, s] [] start) :=
  bbfs_same none' ht k (.cons ⟨directions.1, by decide, by decide, fun _ => rfl⟩ (.cons h .nil)) .nil ⟨.nil, rfl, rfl, rfl⟩

/-! ## A private name that collides -/

/-- Each branch has decided one unknown of its own: `p 2` on one side, and `p 3` on the other. -/
def mine : Branch := ⟨[(p 2, no)], []⟩
def yours : Branch := ⟨[(p 3, no)], []⟩

/-- What a client that doesn't know the private path `q` can learn of a map: some model agrees with `σ` elsewhere. -/
def Shown (q : Path) (D : DecisionMap) (σ : Valuation) : Prop :=
  ∃ τ, Coherent τ ∧ (τ ⊨ D) ∧ ∀ i : ID, i.root ≠ q → τ i = σ i

/-- **Hidden, they agree**: each shows every coherent valuation. -/
theorem hidden_agree (σ : Valuation) (c : Coherent σ) : Shown [2] mine.map σ ∧ Shown [3] yours.map σ := by
  have one : ∀ n, Shown [n] [(p n, no)] σ := fun n =>
    ⟨fun i => if i.root = [n] then .app 0 [] else σ i, by
      intro i t h
      by_cases e : i.root = [n]
      · simp only [e, ite_true] at h; exact absurd h (Nat.not_lt_zero _)
      · have e' : ¬ (ID.arg t i).root = [n] := e
        simp only [e, e', ite_false] at h ⊢; exact c i t h,
      fun e m => by cases List.mem_singleton.mp m; exact holds_ctor_of (by simp [p, ID.root, GTerm.index_app]) (by simp [p, ID.root]),
      fun i h => by simp only [h, ite_false]⟩
  exact ⟨one 2, one 3⟩
/-- **A binding that a client makes with the name `p 2`** is refused by the first, where the name was taken, and accepted by the
second. So hiding is sound only if the client's later names are fresh for both sides. -/
theorem collision : mine.map.addBinds [(p 2, yes)] = none ∧ (yours.map.addBinds [(p 2, yes)]).isSome = true := by decide
/-- A guard's key collides in the same way: a post on one side, and a clash on the other. -/
example : kind (N.L.bprobe ⟨[], [(p 2, never)]⟩ (.guard (p 2) (.atom always) .zero)) = .clash ∧
    kind (N.L.bprobe ⟨[], [(p 3, never)]⟩ (.guard (p 2) (.atom always) .zero)) = .post := by decide

/-! ## A limit: maps that agree only on well-typed valuations -/

/-- The first unknown is a pair of numbers. -/
def pairs : TypingCtx := fun q => if q = [0] then some (.data (.prod .nat .nat)) else none
/-- Its first field, `= 0`. -/
def field : LinAtom := ⟨[(.arg 0 (p 0), 1)], 0, .eq⟩
/-- The post opens the pair, -/
example : preparePost pairs [] field = .ok [(p 0, .ctor 0 2)] := by decide
/-- which loses no well-typed valuation (`preparePost_spec`), -/
theorem opened_holds (σ : Valuation) : Branch.Holds pairs σ ⟨[], []⟩ ↔ Branch.Holds pairs σ ⟨[(p 0, .ctor 0 2)], []⟩ :=
  (preparePost_spec (b := ⟨[], []⟩) (g := p 9) (a := field)
    ⟨wellScoped_sound (by decide), (fun _ m => absurd m List.not_mem_nil), (fun _ m => absurd m List.not_mem_nil), List.nodup_nil⟩
    rfl (by decide)).2.2.2.1 σ
/-- **but a choice tells the two maps apart**: it is asked before the opening, and answered after it. So agreement on
well-typed valuations alone isn't kept by the step either. -/
theorem opened_seen : kind (N.L.bprobe ⟨[], []⟩ (.choice (p 0) [2] fun _ => .zero)) = .need ∧
    kind (N.L.bprobe ⟨[(p 0, .ctor 0 2)], []⟩ (.choice (p 0) [2] fun _ => .zero)) = .value := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.REP10.SameJoint.addBinds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP10.SameJoint.addBinds
/-- info: 'Cleap.REP10.SameJoint.append' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.REP10.SameJoint.append
/-- info: 'Cleap.REP10.SameBranch.joint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP10.SameBranch.joint
/-- info: 'Cleap.REP10.grow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP10.grow
/-- info: 'Cleap.REP10.probe_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP10.probe_same
/-- info: 'Cleap.REP10.preparePost_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP10.preparePost_same
/-- info: 'Cleap.REP10.step_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP10.step_same
/-- info: 'Cleap.REP10.bbfs_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP10.bbfs_same
/-- info: 'Cleap.REP10.replace_branch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP10.replace_branch
/-- info: 'Cleap.REP10.sameModels_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP10.sameModels_iff
/-- info: 'Cleap.REP10.sameBranch_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP10.sameBranch_iff
/-- info: 'Cleap.Tests.REP10Branch.alias_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms alias_same
/-- info: 'Cleap.Tests.REP10Branch.correlation' depends on axioms: [propext] -/
#guard_msgs in #print axioms correlation
/-- info: 'Cleap.Tests.REP10Branch.empty_joint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms empty_joint
/-- info: 'Cleap.Tests.REP10Branch.empty_refusal' does not depend on any axioms -/
#guard_msgs in #print axioms empty_refusal
/-- info: 'Cleap.Tests.REP10Branch.empty_seen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms empty_seen
/-- info: 'Cleap.Tests.REP10Branch.sibling_needed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sibling_needed
/-- info: 'Cleap.Tests.REP10Branch.hidden_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hidden_agree
/-- info: 'Cleap.Tests.REP10Branch.collision' does not depend on any axioms -/
#guard_msgs in #print axioms collision
/-- info: 'Cleap.Tests.REP10Branch.opened_seen' does not depend on any axioms -/
#guard_msgs in #print axioms opened_seen

end Cleap.Tests.REP10Branch
