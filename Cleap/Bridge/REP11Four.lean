import Cleap.Bridge.REP11Rounds
import Cleap.Bridge.REP6Match
library_module bridge

/-!
# Cleap.Bridge.REP11Four: REP5's four tests, as generated queries (step REP11)

doc/TASK-LEAN-AFTER-476.md, REP11.2; doc/DESIGN.md D24, D33, Q22. `bits_iff` (step REP5) says that four tests of a
closed pair of bits decide every client of the source language. `Queries e n` holds four generated queries for `e`,
**each with a proof of its own** that it follows its test.

* `Queries.same_iff`: what each of the four shows, one by one, is agreement of that test alone.
* **`queries_iff_clients`**: the four together are seen the same if and only if the two sources agree under every
  client of C6, with the pair shared or run at each use. This is about clients in the source language. No generated
  context is quantified over.
* `rounds_iff_clients`: the same from the answers of four complete rounds.
* `follows_swap`: `match p with | (a, b) => (b, a)` is the reverse test, with one scrutinee.
* `round_level`: rounds don't change with the level.
* `Alike.branch`: the rule for a generated `if`, which the witnesses of REP5 need.
-/

namespace Cleap.Trace.See

open KicsLean
open Cleap.Trace.Obs

/-- A pair of bits. -/
abbrev TwoBits : Ty := .pair .bit .bit

/-- **Four queries for a closed pair of bits**, at the level `n`, each with its own premise. None of the proofs is
derived from another: `whole_follows` says nothing of the other three programs. -/
structure Queries (e : Tm [] TwoBits) (n : Nat) where
  whole : Program (Own.L TwoBits)
  first : Program (Own.L .bit)
  second : Program (Own.L .bit)
  reverse : Program (Own.L TwoBits)
  whole_follows : Follows (Own.outputs TwoBits) (whole n Supply.root) e n
  first_follows : Follows (Own.outputs .bit) (first n Supply.root) (.fst e) n
  second_follows : Follows (Own.outputs .bit) (second n Supply.root) (.snd e) n
  reverse_follows : Follows (Own.outputs TwoBits) (reverse n Supply.root) (.letS e backward) n

/-! ## One map of places for the four -/

theorem Origins.fst {P : ID → Option Nat} {e : Tm [] TwoBits} (h : Origins P e) : Origins P (.fst e) := h
theorem Origins.snd {P : ID → Option Nat} {e : Tm [] TwoBits} (h : Origins P e) : Origins P (.snd e) := h

/-- The reverse test has no choice of its own, so its places are those of `e`. -/
theorem Origins.reverse {P : ID → Option Nat} {e : Tm [] TwoBits} (h : Origins P e) :
    Origins P (.letS e backward) := fun i site hi => h i site <| by
  match i, hi with
  | .prog p, hi =>
    unfold placeOf at hi ⊢
    dsimp only at hi ⊢
    match p.reverse, hi with
    | k :: rest, hi =>
      dsimp only at hi ⊢
      unfold Tm.place at hi
      split at hi
      · exact hi
      · rw [Tm.place_outside backward _ rest (.inr (by show 0 + e.sites + 0 ≤ k; omega))] at hi
        cases hi

/-! ## The transfer -/

section Transfer

variable {e e' : Tm [] TwoBits} {n n' : Nat} {P P' : ID → Option Nat}

/-- The four queries are seen the same, each in its place. -/
structure Queries.Same (q : Queries e n) (P : ID → Option Nat) (q' : Queries e' n') (P' : ID → Option Nat) :
    Prop where
  whole : SeesSame (Own.outputs TwoBits) P (q.whole n Supply.root) (Own.outputs TwoBits) P' (q'.whole n' Supply.root)
  first : SeesSame (Own.outputs .bit) P (q.first n Supply.root) (Own.outputs .bit) P' (q'.first n' Supply.root)
  second : SeesSame (Own.outputs .bit) P (q.second n Supply.root) (Own.outputs .bit) P' (q'.second n' Supply.root)
  reverse : SeesSame (Own.outputs TwoBits) P (q.reverse n Supply.root) (Own.outputs TwoBits) P'
    (q'.reverse n' Supply.root)

/-- **What each query shows, one by one**: agreement of its own test, in both directions. -/
theorem Queries.same_iff (q : Queries e n) (q' : Queries e' n') (hP : Origins P e) (hP' : Origins P' e') :
    q.Same P q' P' ↔ Agree e e' ∧ Agree (.fst e) (.fst e') ∧ Agree (.snd e) (.snd e') ∧
      Agree (.letS e backward) (.letS e' backward) := by
  have h₀ := sees_iff_agree q.whole_follows q'.whole_follows hP hP'
  have h₁ := sees_iff_agree q.first_follows q'.first_follows hP.fst hP'.fst
  have h₂ := sees_iff_agree q.second_follows q'.second_follows hP.snd hP'.snd
  have h₃ := sees_iff_agree q.reverse_follows q'.reverse_follows hP.reverse hP'.reverse
  exact ⟨fun h => ⟨h₀.mp h.whole, h₁.mp h.first, h₂.mp h.second, h₃.mp h.reverse⟩,
    fun ⟨a, b, c, d⟩ => ⟨h₀.mpr a, h₁.mpr b, h₂.mpr c, h₃.mpr d⟩⟩

/-- **The conditional transfer.** Premises: four proofs for each side, inside `q` and `q'`, and the places of each
source, fixed apart. Then the four generated queries are seen the same if and only if every client of the source
language that shares the pair, or runs it at each use, has the same outcomes on both. -/
theorem queries_iff_clients (q : Queries e n) (q' : Queries e' n') (hP : Origins P e) (hP' : Origins P' e') :
    q.Same P q' P' ↔
      (∀ {b : Ty} (t : Tm [.shared TwoBits] b), Agree (.letS e t) (.letS e' t)) ∧
      (∀ {b : Ty} (t : Tm [.code TwoBits] b), Agree (.letN e t) (.letN e' t)) :=
  (q.same_iff q' hP hP').trans bits_iff

/-! ### From rounds -/

/-- Each of the four rounds has visited its whole tree, at the budget `b`. Four premises, and none follows from
another. -/
structure Queries.Complete (q : Queries e n) (b : Nat) : Prop where
  whole : (searchAt q.whole n b).flags.budgetCut = false
  first : (searchAt q.first n b).flags.budgetCut = false
  second : (searchAt q.second n b).flags.budgetCut = false
  reverse : (searchAt q.reverse n b).flags.budgetCut = false

/-- The answers of the four rounds, seen, are the same: as sets, whatever the order. -/
structure Queries.SameAnswers (q : Queries e n) (P : ID → Option Nat) (b : Nat) (q' : Queries e' n')
    (P' : ID → Option Nat) (b' : Nat) : Prop where
  whole : ∀ x, x ∈ (searchAt q.whole n b).answers.map (viewAnswer (Own.outputs TwoBits) P) ↔
    x ∈ (searchAt q'.whole n' b').answers.map (viewAnswer (Own.outputs TwoBits) P')
  first : ∀ x, x ∈ (searchAt q.first n b).answers.map (viewAnswer (Own.outputs .bit) P) ↔
    x ∈ (searchAt q'.first n' b').answers.map (viewAnswer (Own.outputs .bit) P')
  second : ∀ x, x ∈ (searchAt q.second n b).answers.map (viewAnswer (Own.outputs .bit) P) ↔
    x ∈ (searchAt q'.second n' b').answers.map (viewAnswer (Own.outputs .bit) P')
  reverse : ∀ x, x ∈ (searchAt q.reverse n b).answers.map (viewAnswer (Own.outputs TwoBits) P) ↔
    x ∈ (searchAt q'.reverse n' b').answers.map (viewAnswer (Own.outputs TwoBits) P')

/-- **Four complete rounds decide every client of the source language.** -/
theorem rounds_iff_clients (q : Queries e n) (q' : Queries e' n') (hP : Origins P e) (hP' : Origins P' e') {b b' : Nat}
    (hb : q.Complete b) (hb' : q'.Complete b') : q.SameAnswers P b q' P' b' ↔
      (∀ {b : Ty} (t : Tm [.shared TwoBits] b), Agree (.letS e t) (.letS e' t)) ∧
      (∀ {b : Ty} (t : Tm [.code TwoBits] b), Agree (.letN e t) (.letN e' t)) := by
  refine Iff.trans ?_ (queries_iff_clients q q' hP hP')
  have h₀ := complete_iff_sees (P := P) (P' := P') (Follows.plain q.whole_follows) (Follows.finishes q.whole_follows)
    (Follows.plain q'.whole_follows) hb.whole hb'.whole
  have h₁ := complete_iff_sees (P := P) (P' := P') (Follows.plain q.first_follows) (Follows.finishes q.first_follows)
    (Follows.plain q'.first_follows) hb.first hb'.first
  have h₂ := complete_iff_sees (P := P) (P' := P') (Follows.plain q.second_follows)
    (Follows.finishes q.second_follows) (Follows.plain q'.second_follows) hb.second hb'.second
  have h₃ := complete_iff_sees (P := P) (P' := P') (Follows.plain q.reverse_follows)
    (Follows.finishes q.reverse_follows) (Follows.plain q'.reverse_follows) hb.reverse hb'.reverse
  exact ⟨fun h => ⟨h₀.mp h.whole, h₁.mp h.first, h₂.mp h.second, h₃.mp h.reverse⟩,
    fun h => ⟨h₀.mpr h.whole, h₁.mpr h.first, h₂.mpr h.second, h₃.mpr h.reverse⟩⟩

end Transfer

/-- **One query at equal budgets**: if the two sources agree, the two generated programs have the same round at every
budget, cut or not. The premises are the steps of these two programs at the maps that their own searches reach. -/
theorem agree_equal_budget {α α' : Type} [Normalize α] [Normalize α'] {a : Ty} {o : Outputs α a} {o' : Outputs α' a}
    {T : Program α} {T' : Program α'} {e e' : Tm [] a} {n n' : Nat} {P P' : ID → Option Nat}
    (h : Follows o (T n Supply.root) e n) (h' : Follows o' (T' n' Supply.root) e' n') (hP : Origins P e)
    (hP' : Origins P' e') (hA : Agree e e') (b : Nat) :
    viewRound o P (searchAt T n b) = viewRound o' P' (searchAt T' n' b) :=
  sees_equal_budget (Follows.plain h) (Follows.plain h') ((sees_iff_agree h h' hP hP').mpr hA) b

/-! ## A generated `if` -/

/-- **What the generator's function for an `if` satisfies**, with its two branches. Nothing is said of a condition that
is an unknown: no closed term gives one. -/
structure Branches {γ : Type} [NonDet γ] (e₀ e₁ : γ) (m : _root_.Bool.L → γ) : Prop where
  no : m .false = e₀
  yes : m .true = e₁
  choice : ∀ i ars alts, m (.choice i ars alts) = NonDet.choice i ars fun j => m (alts j)
  fail : m .fail = NonDet.fail
  cut : m .cut = NonDet.cut

/-- **A generated `if` keeps the shape of the reference's**, at any level of either. -/
theorem Alike.branch {a : Ty} (n : Nat) {e₀ e₁ : Own.L a} {e₀' e₁' : Unit → L a} {m : _root_.Bool.L → Own.L a}
    (hm : Branches e₀ e₁ m) (h₀ : Alike a e₀ (e₀' ())) (h₁ : Alike a e₁ (e₁' ())) {c : _root_.Bool.L}
    {c' : KicsLean.Bool.L} (h : AlikeBit c c') : Alike a (m c) (kics.ite n e₀' e₁' c') := by
  have key : ∀ k : KicsLean.Bool.L → L a, Alike a (m c) (iteG k e₀' e₁' c') := fun k => by
    induction h with
    | false => rw [hm.no]; exact h₀
    | true => rw [hm.yes]; exact h₁
    | fail => rw [hm.fail]; exact .fail a
    | cut => rw [hm.cut]; exact .cut a
    | choice i ars _ ih => rw [hm.choice]; exact .choice a i ars ih
  cases n <;> exact key _

/-! ## The reverse test as one `match` -/

/-- Two questions about one constructor are one question about it. -/
theorem seq2_andThen {α β γ δ : Type} (f : α → β → γ) (p : Probe δ) (g : δ → Probe α) (h : δ → Probe β) :
    Probe.seq2 f (Demand.andThen p g) (Demand.andThen p h) =
      Demand.andThen p fun x => Probe.seq2 f (g x) (h x) := by cases p <;> rfl

/-- **`match p with | (a, b) => (b, a)` asks what the reverse test asks**, at every map: for the constructor of `p`,
then for its second field, then for the first. The generated function takes `p` once. The two values needn't have one
shape: a choice outside stays outside here, and stands in both fields of the reference. -/
theorem swap_step {p : BitPair} {p' : Pair.L KicsLean.Bool.L KicsLean.Bool.L} (h : AlikePair AlikeBit AlikeBit p p')
    {m : BitPair → BitPair} (hm : Demand.Reads (fun x y => .mk y x) m) (n : Nat) (D : DecisionMap) :
    InStep (SameValue (Own.outputs TwoBits)) (Normalize.probe D (m p))
      (Pair.L.probe D (Pair.L.mk (sndL n p') (KicsLean.fst.L n p'))) := by
  have e : Pair.L.probe D (Pair.L.mk (sndL n p') (KicsLean.fst.L n p')) =
      Demand.andThen (Demand.exposeRef D p') fun x => Pair.L.probe D (Pair.L.mk x.2 x.1) := by
    show Probe.seq2 Pair.L.mk (KicsLean.Bool.L.probe D _) (KicsLean.Bool.L.probe D _) = _
    rw [(Demand.reads_snd n).obs_eq Demand.follow_refBit D p' h.knownRef,
      (Demand.reads_fst n).obs_eq Demand.follow_refBit D p' h.knownRef, seq2_andThen]
    rfl
  have hq := hm.obs_eq (Demand.follow_prod (α := _root_.Bool.L) (β := _root_.Bool.L)) D p (.inl h.known)
  refine (congr (congrArg (InStep (SameValue (Own.outputs TwoBits))) hq) e).mpr ?_
  exact Demand.inStep_andThen (h.exposes D) fun _ _ hx => Alike.inStep D TwoBits (AlikePair.mk hx.2 hx.1)

/-- So such a query follows the reverse test, if its scrutinee is alike to the term. -/
theorem follows_swap {e : Tm [] TwoBits} {p : BitPair} {m : BitPair → BitPair} {n : Nat}
    (h : Alike TwoBits p (target e n)) (hm : Demand.Reads (fun x y => .mk y x) m) :
    Follows (Own.outputs TwoBits) (m p) (.letS e backward) n := fun _ D _ => swap_step h hm n D

/-! ## One program at two levels -/

/-- **The rounds of a query don't change with the level**, if it follows one term at every level. So a round can be
computed at level zero. -/
theorem round_level {α : Type} [Normalize α] {a : Ty} {o : Outputs α a} {T : Program α} {e : Tm [] a}
    (h : ∀ n, Follows o (T n Supply.root) e n) (n b : Nat) :
    viewRound o (placeOf e) (searchAt T n b) = viewRound o (placeOf e) (searchAt T 0 b) :=
  agree_equal_budget (h n) (h 0) (origins_placeOf e) (origins_placeOf e) (Agree.refl e) b

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.See.queries_iff_clients' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms queries_iff_clients
/-- info: 'Cleap.Trace.See.rounds_iff_clients' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rounds_iff_clients
/-- info: 'Cleap.Trace.See.agree_equal_budget' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms agree_equal_budget

end Cleap.Trace.See
