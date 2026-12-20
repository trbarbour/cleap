import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.FaithfulProd

/-!
# Cleap.Bridge.G1Mutant: the query that returns its free bit, and its complement (step G1.4)

doc/TASK-G1.md G1.4, T1, Y5; X5. The brief's check: `(∃ x : Bool, r = x) ↔ (∃ x : Bool, r = !x)`, and
not `∀ x r, (r = x ↔ r = !x)`. Here the same at the level of queries, programs and claims:

* `idB := let x : Bool := free; x` and its mutant `notB := let x : Bool := free; match x with
  | true => false | false => true`, both generated (`@[logic]`, with goodness and typing).
* **Closed claims equal** (`closed_same`, `closed_claims_equal`): the two source terms have the same
  observations, so every closed claim (source soundness, coverage, the pairing) of one is the claim
  of the other; and the closed soundness claim of each source term holds for the other's program
  (`closed_accepts_mutant`).
* **Graphs differ** (`graph_differs`): at the public root's value `x`, `v = x` against `v = !x`.
* **The graph theorem of one refuses the program of the other, in both directions**: each program
  meets its own graph at every coherent, well-typed valuation (`idB_sem`, `notB_sem`), so its
  candidates are graph-sound (`idB_graphSound`, `notB_graphSound`, Y5). Each program's meaning
  fails the other's graph (`idB_refuses`, `notB_refuses`), and so does the graph theorem itself, at
  a candidate of a computed round (`idB_refused`, `notB_refused`).
* **Y5**: the evidence at the public domain with positive part the graph, for a Boolean public root,
  and the soundness of the run's answers against it.

The Boolean pairing is not generated (V4's fragment is numbers), so the graph for a bit root and the
programs' meanings are stated by hand here.
-/

open KicsLean (Valuation ID GTerm Supply Coherent WellTypedValuation BranchTerm)
open KicsLean.NegProjection (Interface)
open KicsLean.Graph (Query GraphSound closed)
open Cleap.Bridge.Graph (iface Dom CandRep)
open Cleap.Source (Val Total Derives Tm Obs)

namespace Cleap.Bridge.G1Mutant

/-- The query that returns its free bit. -/
@[logic] def idB : Bool := let x : Bool := free; x

/-- The mutant: the complement of the free bit. -/
@[logic] def notB : Bool := let x : Bool := free; match x with | true => false | false => true

/-- The two bodies, as the reader extracts them. -/
def idBody : Tm [.bit] .bit := .var .here
def notBody : Tm [.bit] .bit := .caseBit (.var .here) .one .zero

example : source% idB = .let_ .free idBody := rfl
example : source% notB = .let_ .free notBody := rfl

/-! ## The graph of a Boolean public root (G1.1 for a bit; X2, X9; Y3) -/

/-- The bit a ground term denotes; anything else is `⊥`. -/
def bval : GTerm → Val .bit
  | .app 0 [] => .zero
  | .app 1 [] => .one
  | _ => .bot

/-- **The source graph of a bit query** (X2, X9): `v` is total, and the body derives it with its free
variable bound to the bit of the public root under `ρ`. -/
def bitGraph (body : Tm [.bit] .bit) (p : List Nat) (ρ : Valuation) (v : Val .bit) : Prop :=
  Total v ∧ Derives (.cons (bval (ρ (.prog p))) .nil) body v

/-- **Y3**: the graph reads only the public root. -/
theorem bitGraph_invariant (body : Tm [.bit] .bit) (p : List Nat) (v : Val .bit) :
    (iface p).Invariant (bitGraph body p · v) := by
  intro σ τ hag ⟨ht, hd⟩
  refine ⟨ht, ?_⟩
  rw [← hag _ (Cleap.Bridge.Graph.mem_iface_prog p)]
  exact hd

/-- The query of a bit body with public root `p`. -/
def bitQuery (body : Tm [.bit] .bit) (p : List Nat) : Query (Val .bit) where
  sign := true
  iface := iface p
  graph := bitGraph body p
  invariant := bitGraph_invariant body p

/-- The two queries, with the public root `[0]` of both programs. -/
def qId : Query (Val .bit) := bitQuery idBody [0]
def qNot : Query (Val .bit) := bitQuery notBody [0]

/-- The graph of `idB`: `v = x`. -/
theorem qId_graph (ρ : Valuation) (v : Val .bit) :
    qId.graph ρ v ↔ Total v ∧ v = bval (ρ (.prog [0])) := by
  show Total v ∧ Derives _ (.var .here) v ↔ _
  rw [Cleap.Source.Derives.var_iff]
  constructor
  · rintro ⟨ht, hv⟩; exact ⟨ht, ht.le_eq hv⟩
  · rintro ⟨ht, rfl⟩; exact ⟨ht, Cleap.Source.Le.refl _⟩

/-- The graph of `notB`: `v = !x`. -/
theorem qNot_graph (ρ : Valuation) (v : Val .bit) :
    qNot.graph ρ v ↔ Total v ∧
      ((bval (ρ (.prog [0])) = .zero ∧ v = .one) ∨ (bval (ρ (.prog [0])) = .one ∧ v = .zero)) := by
  show Total v ∧ Derives _ (.caseBit (.var .here) .one .zero) v ↔ _
  rw [Cleap.Source.Derives.caseBit_iff]
  constructor
  · rintro ⟨ht, h⟩
    refine ⟨ht, ?_⟩
    rcases h with rfl | ⟨hs, hv⟩ | ⟨hs, hv⟩
    · exact absurd rfl ht.ne_bot
    · rw [Cleap.Source.Derives.var_iff] at hs
      rw [Cleap.Source.Derives.one_iff] at hv
      exact .inl ⟨(Cleap.Source.Total.le_eq (by constructor) hs).symm, ht.le_eq hv⟩
    · rw [Cleap.Source.Derives.var_iff] at hs
      rw [Cleap.Source.Derives.zero_iff] at hv
      exact .inr ⟨(Cleap.Source.Total.le_eq (by constructor) hs).symm, ht.le_eq hv⟩
  · rintro ⟨ht, ⟨hs, rfl⟩ | ⟨hs, rfl⟩⟩
    · exact ⟨ht, .inr (.inl ⟨Derives.var (by rw [← hs]; exact Cleap.Source.Le.refl _),
        Derives.one⟩)⟩
    · exact ⟨ht, .inr (.inr ⟨Derives.var (by rw [← hs]; exact Cleap.Source.Le.refl _),
        Derives.zero⟩)⟩


/-! ## T1: closed claims equal (X5) -/

theorem obs_idB (v : Val .bit) : Obs (source% idB) v ↔ Total v := by
  refine ⟨fun h => h.1, fun ht => ⟨ht, Derives.let_ (u := v) Derives.free
    (Derives.var (Cleap.Source.Le.refl _))⟩⟩

theorem obs_notB (v : Val .bit) : Obs (source% notB) v ↔ Total v := by
  refine ⟨fun h => h.1, fun ht => ⟨ht, ?_⟩⟩
  rcases Cleap.Source.Total.bit_iff.mp ht with rfl | rfl
  · exact Derives.let_ (u := .one) Derives.free
      (Derives.caseOne (Derives.var (Cleap.Source.Le.refl _)) Derives.zero)
  · exact Derives.let_ (u := .zero) Derives.free
      (Derives.caseZero (Derives.var (Cleap.Source.Le.refl _)) Derives.one)

/-- **T1, closed claims equal**: the query and its mutant have the same observations. -/
theorem closed_same (v : Val .bit) : Obs (source% idB) v ↔ Obs (source% notB) v :=
  (obs_idB v).trans (obs_notB v).symm

/-- **T1**: so every closed claim of one source term is the claim of the other, for every program,
view, typing context and schedule. -/
theorem closed_claims_equal {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α]
    [KicsLean.Semantics α β] [KicsLean.Simulates α β] [KicsLean.TermTyping α β]
    [KicsLean.BranchTerm α β] (S : KicsLean.TypingCtx) (sch : KicsLean.ISchedule)
    (view : Valuation → β → Option (Val .bit)) (P : KicsLean.Program α) :
    (Cleap.Bridge.SourceSound S (source% idB) view P ↔
      Cleap.Bridge.SourceSound S (source% notB) view P) ∧
    (Cleap.Bridge.Covered S sch (source% idB) view P ↔
      Cleap.Bridge.Covered S sch (source% notB) view P) := by
  refine ⟨⟨fun h a b c d e σ w v f g k => (closed_same v).mp (h a b c d e σ w v f g k),
    fun h a b c d e σ w v f g k => (closed_same v).mpr (h a b c d e σ w v f g k)⟩,
    ⟨fun h v hv => h v ((closed_same v).mpr hv), fun h v hv => h v ((closed_same v).mp hv)⟩⟩

/-- **T1**: the closed soundness claim against the mutant's source term holds for the original
program, and conversely. No closed claim refuses the mutant. -/
theorem closed_accepts_mutant :
    Cleap.Bridge.SourceSound idB.ctx (source% notB) Cleap.Bridge.scalarView idB.L ∧
      Cleap.Bridge.SourceSound notB.ctx (source% idB) Cleap.Bridge.scalarView notB.L := by
  refine ⟨fun _ _ _ _ _ _ b v _ _ hv => ?_, fun _ _ _ _ _ _ b v _ _ hv => ?_⟩
  · cases hv; exact (obs_notB _).mpr (Cleap.Bridge.Faithful.total b)
  · cases hv; exact (obs_idB _).mpr (Cleap.Bridge.Faithful.total b)

/-! ## T1: the graphs differ (X5) -/

/-- The valuation whose every root holds the bit `b`. -/
def allBit (b : Bool) : Valuation := Cleap.Tests.AtomSurface.val fun _ => .app (if b then 1 else 0) []

/-- **T1, graphs differ**: at a public root holding `true`, `1` is in the graph of `idB` and not in
the graph of `notB`. -/
theorem graph_differs : ¬ ∀ ρ v, qId.graph ρ v ↔ qNot.graph ρ v := by
  intro h
  have h1 : qId.graph (allBit true) .one := (qId_graph _ _).mpr ⟨.one, rfl⟩
  obtain ⟨-, h2⟩ := (qNot_graph _ _).mp ((h _ _).mp h1)
  rcases h2 with ⟨h3, -⟩ | ⟨-, h3⟩ <;> cases h3

/-! ## T1: each program against each graph (Y5) -/

/-- **A program meets a graph**: every successful run's value, under every coherent valuation
well-typed in `S`, is in the graph at that valuation, read by the registered encoding. The premise
of `graphSound_of_semA`. -/
def SemGraph (S : KicsLean.TypingCtx)
    (P : KicsLean.Program Bool.L) (q : Query (Val .bit)) : Prop :=
  ∀ n σ b, Coherent σ → WellTypedValuation S σ → BranchTerm.semA σ (P n Supply.root) = .value b →
    q.graph σ (Cleap.Bridge.Faithful.enc b)

theorem bool_shape : ∀ {g : GTerm}, KicsLean.matchesTypeCode .bool g = true →
    g = .app 0 [] ∨ g = .app 1 []
  | .app 0 [], _ => .inl rfl
  | .app 1 [], _ => .inr rfl
  | .app 0 (_ :: _), h => nomatch h
  | .app 1 (_ :: _), h => nomatch h
  | .app (_ + 2) _, h => nomatch h

theorem root_id : (Cleap.Supply.site 0 Supply.root).id = .prog [0] := rfl

/-- The public root of a valuation well-typed for `idB` holds a bit. -/
theorem idB_root {σ : Valuation} (hw : WellTypedValuation idB.ctx σ) :
    σ (.prog [0]) = .app 0 [] ∨ σ (.prog [0]) = .app 1 [] :=
  bool_shape (hw (.prog [0]) .bool (by decide))

theorem notB_root {σ : Valuation} (hw : WellTypedValuation notB.ctx σ) :
    σ (.prog [0]) = .app 0 [] ∨ σ (.prog [0]) = .app 1 [] :=
  bool_shape (hw (.prog [0]) .bool (by decide))

/-- The meaning of `idB` at every fuel: the bit at its root. The lift `Bool.L` is generated, its
`BranchTerm` instance transported from the reference `KicsLean.Bool.L`. -/
theorem idB_semA (σ : Valuation) (n : Nat) :
    BranchTerm.semA σ (idB.L n Supply.root) =
      KicsLean.Sem.map Bool.L.valIso.fwd (.ofOption (KicsLean.Bool.L.decode (σ (.prog [0])))) := by
  show KicsLean.Sem.map Bool.L.valIso.fwd
    (KicsLean.Bool.L.semA σ (KicsLean.Bool.L.hole (.prog [0]))) = _
  rw [KicsLean.Bool.L.semA]

/-- The meaning of `notB` from fuel 1: the complement of the bit at its root. -/
theorem notB_semA (σ : Valuation) (n : Nat) :
    BranchTerm.semA σ (notB.L (n + 1) Supply.root) =
      match KicsLean.choose σ (.prog [0]) [0, 0] with
      | some 0 => .value true
      | some 1 => .value false
      | _ => .fail := by
  show KicsLean.Sem.map Bool.L.valIso.fwd (KicsLean.Bool.L.semA σ
    (KicsLean.Bool.L.choice (.prog [0]) [0, 0] (fun j => Bool.L.refIso.toRef (match j with
      | 0 => notB.M1.L n (fun _ => Bool.L.true) (fun _ => Bool.L.false) Bool.L.false
      | 1 => notB.M1.L n (fun _ => Bool.L.true) (fun _ => Bool.L.false) Bool.L.true
      | _ => KicsLean.NonDet.fail)))) = _
  rw [KicsLean.Bool.L.semA]
  rcases KicsLean.choose σ (.prog [0]) [0, 0] with _ | _ | _ | k <;> cases n <;> rfl

/-- At fuel 0, `notB` has no value: both alternatives are cut. -/
theorem notB_semA_zero (σ : Valuation) (b : Bool) :
    BranchTerm.semA σ (notB.L 0 Supply.root) ≠ .value b := by
  show KicsLean.Sem.map Bool.L.valIso.fwd (KicsLean.Bool.L.semA σ
    (KicsLean.Bool.L.choice (.prog [0]) [0, 0] (fun j => Bool.L.refIso.toRef (match j with
      | 0 => (KicsLean.NonDet.cut : Bool.L)
      | 1 => KicsLean.NonDet.cut
      | _ => KicsLean.NonDet.fail)))) ≠ _
  rw [KicsLean.Bool.L.semA]
  rcases KicsLean.choose σ (.prog [0]) [0, 0] with _ | _ | _ | k <;> exact fun h => nomatch h

/-- **`idB` meets its own graph.** -/
theorem idB_sem : SemGraph idB.ctx idB.L qId := by
  intro n σ b _ hw h
  rw [idB_semA] at h
  rw [qId_graph]
  refine ⟨Cleap.Bridge.Faithful.total b, ?_⟩
  rcases idB_root hw with h0 | h0 <;> rw [h0] at h ⊢ <;> cases h <;> rfl

/-- **`notB` meets its own graph.** -/
theorem notB_sem : SemGraph notB.ctx notB.L qNot := by
  intro n σ b _ hw h
  cases n with
  | zero => exact absurd h (notB_semA_zero σ b)
  | succ n =>
    rw [notB_semA] at h
    rw [qNot_graph]
    refine ⟨Cleap.Bridge.Faithful.total b, ?_⟩
    rcases notB_root hw with h0 | h0
    · have hc : KicsLean.choose σ (.prog [0]) [0, 0] = some 0 := by
        simp [KicsLean.choose, h0, GTerm.index, GTerm.arity]
      rw [hc] at h; cases h
      exact .inl ⟨by rw [h0]; rfl, rfl⟩
    · have hc : KicsLean.choose σ (.prog [0]) [0, 0] = some 1 := by
        simp [KicsLean.choose, h0, GTerm.index, GTerm.arity]
      rw [hc] at h; cases h
      exact .inr ⟨by rw [h0]; rfl, rfl⟩

/-- The type codes of `idB`'s and `notB`'s contexts: the root `[0]` alone, a bit. -/
theorem typeCode_bit {S : KicsLean.TypingCtx}
    (hS : ∀ p s, S p = some (.data s) → p = [0] ∧ s = .bool) :
    ∀ i s, KicsLean.typeCodeOf S i = some s → i = .prog [0] ∧ s = .bool
  | .prog p, s, h => by
    have hd : S p = some (.data s) := by
      revert h; simp only [KicsLean.typeCodeOf]; split
      · intro h; cases h; assumption
      · intro h; cases h
    obtain ⟨rfl, rfl⟩ := hS p s hd
    exact ⟨rfl, rfl⟩
  | .arg t j, s, h => by
    rw [KicsLean.typeCodeOf_arg] at h
    cases hj : KicsLean.typeCodeOf S j with
    | none => rw [hj] at h; cases h
    | some s₀ =>
      rw [hj] at h
      obtain ⟨-, rfl⟩ := typeCode_bit hS j s₀ hj
      cases h

/-- `allBit b` is coherent and well-typed for a context whose one data root is the bit `[0]`. -/
theorem allBit_admissible {S : KicsLean.TypingCtx}
    (hS : ∀ p s, S p = some (.data s) → p = [0] ∧ s = .bool) (b : Bool) :
    Coherent (allBit b) ∧ WellTypedValuation S (allBit b) := by
  refine ⟨Cleap.Bridge.AtomPaired.coherent_val _, fun i s h => ?_⟩
  obtain ⟨rfl, rfl⟩ := typeCode_bit hS i s h
  cases b <;> rfl

theorem idB_ctx (p : List Nat) (s : KicsLean.TypeCode) (h : idB.ctx p = some (.data s)) :
    p = [0] ∧ s = .bool := by
  revert h
  show idB.ctxR p.reverse = _ → _
  match hp : p.reverse with
  | [] => intro h; cases h
  | [0] => intro h; cases h; exact ⟨by simpa using congrArg List.reverse hp, rfl⟩
  | 0 :: _ :: _ => intro h; cases h
  | (_ + 1) :: _ => intro h; cases h

theorem notB_ctx (p : List Nat) (s : KicsLean.TypeCode) (h : notB.ctx p = some (.data s)) :
    p = [0] ∧ s = .bool := by
  revert h
  show notB.ctxR p.reverse = _ → _
  match hp : p.reverse with
  | [] => intro h; cases h
  | [0] => intro h; cases h; exact ⟨by simpa using congrArg List.reverse hp, rfl⟩
  | 0 :: _ :: _ => intro h; cases h
  | (_ + 1) :: _ => intro h; cases h

/-- **T1, the graph theorem of the mutant refuses the original program**: where the public bit is
true, `idB` returns `true`, which is not in `notB`'s graph. -/
theorem idB_refuses : ¬ SemGraph idB.ctx idB.L qNot := by
  intro h
  have ha := allBit_admissible idB_ctx true
  obtain ⟨-, h2⟩ := (qNot_graph _ _).mp (h 0 (allBit true) true ha.1 ha.2 rfl)
  rcases h2 with ⟨h3, -⟩ | ⟨-, h3⟩ <;> cases h3

/-- **T1, the graph theorem of the original refuses the mutant**: where the public bit is true,
`notB` returns `false` from fuel 1, which is not in `idB`'s graph. -/
theorem notB_refuses : ¬ SemGraph notB.ctx notB.L qId := by
  intro h
  have ha := allBit_admissible notB_ctx true
  have hs : BranchTerm.semA (allBit true) (notB.L 1 Supply.root) = .value false := by
    rw [notB_semA]; rfl
  obtain ⟨-, h2⟩ := (qId_graph _ _).mp (h 1 (allBit true) false ha.1 ha.2 hs)
  cases h2

/-- A candidate of a computed round, read off a computed summary: one candidate, whose branch has
the decisions `D` and an empty log, and whose value is `b` at `σ`. -/
theorem candRep_of_summary {S : KicsLean.TypingCtx} {P : KicsLean.Program Bool.L} {slice j : Nat}
    {sch : KicsLean.ISchedule} {σ : Valuation} {D : KicsLean.DecisionMap} {b : Bool}
    (hσ : KicsLean.Coherent σ ∧ KicsLean.WellTypedValuation S σ) (hD : KicsLean.satB σ D = true)
    (h : (KicsLean.roundI S slice sch P j).candidates.map
      (fun c => (c.answer.branch.map, c.answer.branch.log.length,
        KicsLean.Semantics.sem σ c.answer.value)) = [(D, 0, .value b)]) :
    CandRep S P Cleap.Bridge.scalarView σ (Cleap.Bridge.Faithful.enc b) := by
  obtain ⟨c, hc, he⟩ := List.map_eq_singleton_iff.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨hm, hl, hs⟩ := he
  refine ⟨slice, sch, j, c, b, by rw [hc]; exact List.mem_singleton_self _, ⟨hσ.1, hσ.2, ?_, ?_⟩, hs, rfl⟩
  · rw [hm]; intro e he; exact List.all_eq_true.mp hD e he
  · rw [List.length_eq_zero_iff.mp hl]; exact KicsLean.AtomLog.true_nil σ

/-- The original program's round 0 represents `true` where the public bit is true. -/
theorem idB_candRep : CandRep idB.ctx idB.L Cleap.Bridge.scalarView (allBit true)
    (Cleap.Bridge.Faithful.enc true) :=
  candRep_of_summary (slice := 0) (sch := Cleap.Bridge.defaultSchedule) (j := 0) (D := [])
    (allBit_admissible idB_ctx true) rfl (by decide +kernel)

/-- The mutant's round 1 represents `true` where the public bit is false. -/
theorem notB_candRep : CandRep notB.ctx notB.L Cleap.Bridge.scalarView (allBit false)
    (Cleap.Bridge.Faithful.enc true) :=
  candRep_of_summary (slice := 0) (sch := Cleap.Bridge.defaultSchedule) (j := 1)
    (D := [(.prog [0], .ctor 0 0)]) (allBit_admissible notB_ctx false) rfl (by decide +kernel)

/-- **T1, at the graph theorem itself**: the graph soundness of the mutant's query fails for the
original program. Round 0 at the default schedule has a candidate, the root's hole, which reads
`true` where the public bit is true; `notB`'s graph there holds only `false`. -/
theorem idB_refused : ¬ KicsLean.Graph.GraphSound qNot (CandRep idB.ctx idB.L Cleap.Bridge.scalarView) := by
  intro h
  obtain ⟨-, h2⟩ := (qNot_graph _ _).mp (h _ _ _ (KicsLean.NegProjection.Interface.Agree.refl _ _) idB_candRep)
  rcases h2 with ⟨h3, -⟩ | ⟨-, h3⟩ <;> cases h3

/-- **T1, at the graph theorem itself, the other direction**: round 1 of the mutant has the
candidate `true` on the branch that decides the public bit `false`; `idB`'s graph there holds only
`false`. -/
theorem notB_refused : ¬ KicsLean.Graph.GraphSound qId (CandRep notB.ctx notB.L Cleap.Bridge.scalarView) := by
  intro h
  obtain ⟨-, h2⟩ := (qId_graph _ _).mp (h _ _ _ (KicsLean.NegProjection.Interface.Agree.refl _ _) notB_candRep)
  cases h2
/-- **Y5, the graph theorem of each program** (X3, soundness), from its own meaning. -/
theorem idB_graphSound : GraphSound qId (CandRep idB.ctx idB.L Cleap.Bridge.scalarView) :=
  Cleap.Bridge.Graph.graphSound_of_semA idB.good idB.typed fun n σ b v hc hw hs hv => by
    cases hv; exact idB_sem n σ b hc hw hs

theorem notB_graphSound : GraphSound qNot (CandRep notB.ctx notB.L Cleap.Bridge.scalarView) :=
  Cleap.Bridge.Graph.graphSound_of_semA notB.good notB.typed fun n σ b v hc hw hs hv => by
    cases hv; exact notB_sem n σ b hc hw hs

/-! ## Y5: the evidence of a Boolean public root -/

/-- The evidence at the public domain whose positive part is `idB`'s graph at `true`. -/
def idB_evidence : KicsLean.EvidenceOn (KicsLean.NegProjection.Public (Dom idB.ctx (iface [0])) qId.iface) :=
  KicsLean.Graph.graphEvidence _ qId (Cleap.Bridge.Faithful.enc true)

/-- **Y5**: the answers of `idB`'s run, at every schedule, are sound against its graph (X9). -/
theorem idB_resultsSound (sch : KicsLean.ISchedule) :
    KicsLean.Graph.ResultsSound (Dom idB.ctx (iface [0])) qId
      (Cleap.Bridge.Graph.candResults idB.ctx sch idB.L Cleap.Bridge.scalarView) :=
  Cleap.Bridge.Graph.resultsSound_of_graphSound rfl idB_graphSound _

/-- **Y5**: and the mutant's, against its own graph. -/
theorem notB_resultsSound (sch : KicsLean.ISchedule) :
    KicsLean.Graph.ResultsSound (Dom notB.ctx (iface [0])) qNot
      (Cleap.Bridge.Graph.candResults notB.ctx sch notB.L Cleap.Bridge.scalarView) :=
  Cleap.Bridge.Graph.resultsSound_of_graphSound rfl notB_graphSound _

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.G1Mutant.closed_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms closed_same
/-- info: 'Cleap.Bridge.G1Mutant.graph_differs' depends on axioms: [propext] -/
#guard_msgs in #print axioms graph_differs
/-- info: 'Cleap.Bridge.G1Mutant.idB_refuses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms idB_refuses
/-- info: 'Cleap.Bridge.G1Mutant.notB_refuses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms notB_refuses
/-- info: 'Cleap.Bridge.G1Mutant.idB_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms idB_refused
/-- info: 'Cleap.Bridge.G1Mutant.notB_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms notB_refused
/-- info: 'Cleap.Bridge.G1Mutant.idB_graphSound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms idB_graphSound
/-- info: 'Cleap.Bridge.G1Mutant.notB_graphSound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms notB_graphSound

/-- info: 'Cleap.Bridge.G1Mutant.closed_claims_equal' depends on axioms: [propext] -/
#guard_msgs in #print axioms closed_claims_equal
/-- info: 'Cleap.Bridge.G1Mutant.closed_accepts_mutant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms closed_accepts_mutant
/-- info: 'Cleap.Bridge.G1Mutant.idB_sem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms idB_sem
/-- info: 'Cleap.Bridge.G1Mutant.notB_sem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms notB_sem
/-- info: 'Cleap.Bridge.G1Mutant.idB_resultsSound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms idB_resultsSound
/-- info: 'Cleap.Bridge.G1Mutant.notB_resultsSound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms notB_resultsSound

end Cleap.Bridge.G1Mutant
