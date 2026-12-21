import KicsLean.Prepare
theorem CleapLibraryModule.KicsLean.BranchSearch.runtime : True := trivial

/-!
# KicsLean.BranchSearch: the reference search over branches, the leaf check, and S1–S4, A1, A2

doc/TASK-C3a.md C3a.2–C3a.4, K7–K12, S1–S4, A1, A2; doc/DESIGN.md D37, D12, D23, D36.

**The search (K7, K11).** `bbfs` is the breadth-first search of `KicsLean.Search` over branches
instead of maps: a node is a branch, a visit is one `bprobe`. A `need` gives one child per branch
of the choice, an `assume` the extended map, a `post` the branch with the atom logged and the map
**prepared** (step S9, X1: `preparePost` opens each undecided single-constructor parent on a
reference's path, top-down, so a number field of an unopened pair is posted; with every reference
already reachable, the map is unchanged, `preparePost_of_refsOK`). A post that `preparePost`
refuses, and a clash, are **refused**: the key goes in `refused` with its reason (`RefusalReason`: a clash, a dead field,
or a wrong type, decided where the probe is refused; R9 of doc/TASK-B1.md), the node has no
child, and the round can't be exhaustive.
One self-contained round; no accumulation and no deduplication (D23). **One preparation per
visited post** (step S11): `bvisit` evaluates `preparePost` once at a post and takes the child and
the refusal from that one result; as a whole pair it is the children and the record of the probe
(`bvisit_eq`, W1), so no theorem about the round changed its statement (`bbfs_succ_cons`,
`bbfs_succ_nil`, W2).

**The leaf check (K8).** At a value, the candidate's log is checked once: the exact store of
step C1b is built afresh from the map and the references of the **canonized** log (`Branch.clog`,
the log read through the representatives of the map; step S7, X4), the canonized log's atoms are
renamed to its columns through the checked table (`AtomLog.toAtoms`), and the checked driver
runs (`solve`). All leaves closed: the candidate is dropped (`closed_no_truth`). A checked model:
**witnessed**, with the model **expanded** to the raw log's columns (`AtomLog.expand`, X1), so the
public model is a vector over the raw columns. Otherwise **unresolved**. An empty log has nothing to check and is witnessed. Each
candidate keeps its own log (K9).

**Flags (K10).** `undecided` is computed from the candidates that survive unresolved, nothing is
set at a guard: a guarded `failed` whose solver call would be inconclusive leaves nothing behind
(test B7). Budget and narrowing cuts keep their meaning.

**Theorems.** Over a term that is good (`Simulates.Good []`, step P6) and typed (`TermTyping.Typed S`):

* **S1** `searchB_sound`: every valuation that holds for a candidate's branch and gives its
  value an instance gives that instance as a value of the joint semantics `semA` of the term:
  an answer of the program in which every demanded atom is true;
* **S2** `searchB_covers`: without a budget cut and with nothing refused, every coherent well-typed
  valuation under which `semA` has a value is covered by a candidate, witnessed or unresolved;
* **S3** `searchB_witnessed`: a witnessed candidate has an instance under one valuation that holds
  for its branch (the joint model of the map pinned to the solver's numbers, `smodel`);
* **S4** `searchB_exhaustive`: an exhaustive round has only witnessed candidates.
* **A1** `searchB_noAtom`: on a term without atom guards, the branch search reports the answers and
  flags of `bfs` at the same budget.
* **A2** `searchB_root_iff`: for one unconditional atom guard at the root, per valuation, the branch
  search covers exactly what step C1b's `bridgeX` covers for the same atom over a binding-only round
  with one node less of budget.
-/

namespace KicsLean

open Linear

/-! ## Results -/

/-- An answer of the branch search: a value and the branch that produced it (K9). -/
structure BAnswer (α : Type) where
  value : α
  branch : Branch

/-- A refused guard key, with the reason it was refused. -/
structure Refusal where
  key : ID
  reason : RefusalReason
  deriving DecidableEq, Repr, Inhabited

/-- The result of a round of `bbfs`. -/
structure BResult (α : Type) where
  /-- Answers, newest first while the search runs. -/
  answers : List (BAnswer α)
  flags : Flags
  /-- Guard keys whose atom was refused, each with its reason (K5, K7; R9). -/
  refused : List Refusal
  nodes : Nat

section Search

variable {α : Type} (S : TypingCtx)

/-- The children of a branch node. -/
def bchildren (b : Branch) : BProbe α → List Branch
  | .need i ars => (branchMaps i b.map 0 ars).map fun D => ⟨D, b.log⟩
  | .assume _ D' => [⟨D', b.log⟩]
  | .post g a => match preparePost S b.map a with
    | .ok D' => [⟨D', (g, a) :: b.log⟩]
    | .refused _ => []
  | _ => []

/-- Whether a probe is refused. -/
def refusedP (b : Branch) : BProbe α → Bool
  | .post _ a => (preparePost S b.map a).isRefused
  | .clash _ _ => true
  | _ => false

/-- **The reason a probe is refused**, if it is (R9): decided where the probe is refused, by the one
operation that prepares a post (step S9, X1): a dead field if the walk of a reference's path
fails, otherwise a wrong type. -/
def refusalOf (b : Branch) : BProbe α → Option RefusalReason
  | .post _ a => (preparePost S b.map a).reason?
  | .clash _ _ => some .clash
  | _ => none

/-- A probe is refused exactly when it has a reason. -/
theorem refusalOf_isSome (b : Branch) (p : BProbe α) : (refusalOf S b p).isSome = refusedP S b p := by
  cases p with
  | post g a =>
    simp only [refusalOf, refusedP]
    cases preparePost S b.map a <;> rfl
  | _ => rfl

/-- **Q4, clash.** -/
theorem refusalOf_clash_iff {b : Branch} {p : BProbe α} :
    refusalOf S b p = some .clash ↔ ∃ g a, p = .clash g a := by
  cases p with
  | post g a =>
    refine iff_of_false (fun h => ?_) (fun ⟨_, _, h⟩ => BProbe.noConfusion h)
    simp only [refusalOf] at h
    cases hp : preparePost S b.map a with
    | ok _ => rw [hp] at h; cases h
    | refused r =>
      rw [hp] at h
      cases h
      rcases preparePost_refused hp with ⟨h', _⟩ | ⟨h', _⟩ <;> cases h'
  | clash g a => exact iff_of_true rfl ⟨g, a, rfl⟩
  | _ =>
    refine iff_of_false (fun h => ?_) (fun ⟨_, _, h⟩ => BProbe.noConfusion h)
    cases h

/-- **Q4, dead field**: a post whose walk of a reference's path fails (step S9: a field neither
justified by a constructor nor openable as the field of an undecided single-constructor parent). -/
theorem refusalOf_deadField_iff {b : Branch} {p : BProbe α} :
    refusalOf S b p = some .deadField ↔
      ∃ g a, p = .post g a ∧ (prepareRefs S a.refs b.map).isRefused = true := by
  cases p with
  | post g a =>
    simp only [refusalOf, BProbe.post.injEq]
    cases h : preparePost S b.map a with
    | ok D' =>
      refine iff_of_false (fun h' => by cases h') ?_
      rintro ⟨_, _, ⟨rfl, rfl⟩, hr⟩
      rw [preparePost_ok_refs h] at hr
      cases hr
    | refused r =>
      rcases preparePost_refused h with ⟨rfl, hr⟩ | ⟨rfl, D', hD', _⟩
      · exact iff_of_true rfl ⟨g, a, ⟨rfl, rfl⟩, hr⟩
      · refine iff_of_false (fun h' => by cases h') ?_
        rintro ⟨_, _, ⟨rfl, rfl⟩, hr⟩
        rw [hD'] at hr
        cases hr
  | clash _ _ =>
    refine iff_of_false (fun h => by cases h) (fun ⟨_, _, h, _⟩ => BProbe.noConfusion h)
  | _ =>
    refine iff_of_false (fun h => by cases h) (fun ⟨_, _, h, _⟩ => BProbe.noConfusion h)

/-- **Q4, wrong type**: a post whose walk succeeds, one of whose references is not a number. -/
theorem refusalOf_wrongType_iff {b : Branch} {p : BProbe α} :
    refusalOf S b p = some .wrongType ↔
      ∃ g a, p = .post g a ∧ (∃ D', prepareRefs S a.refs b.map = .ok D') ∧
        ∃ x ∈ a.refs, typeCodeOf S x ≠ some .nat := by
  cases p with
  | post g a =>
    simp only [refusalOf, BProbe.post.injEq]
    cases h : preparePost S b.map a with
    | ok D' =>
      refine iff_of_false (fun h' => by cases h') ?_
      rintro ⟨_, _, ⟨rfl, rfl⟩, -, x, hx, hn⟩
      exact hn (preparePost_ok_types h x hx)
    | refused r =>
      rcases preparePost_refused h with ⟨rfl, hr⟩ | ⟨rfl, D', hD', hx⟩
      · refine iff_of_false (fun h' => by cases h') ?_
        rintro ⟨_, _, ⟨rfl, rfl⟩, ⟨D₁, hD₁⟩, _⟩
        rw [hD₁] at hr
        cases hr
      · exact iff_of_true rfl ⟨g, a, ⟨rfl, rfl⟩, ⟨D', hD'⟩, hx⟩
  | clash _ _ =>
    refine iff_of_false (fun h => by cases h) (fun ⟨_, _, h, _⟩ => BProbe.noConfusion h)
  | _ =>
    refine iff_of_false (fun h => by cases h) (fun ⟨_, _, h, _⟩ => BProbe.noConfusion h)

/-- The key of a probe that posts or clashes. -/
def keyOf : BProbe α → ID
  | .post g _ => g
  | .clash g _ => g
  | _ => .prog []

/-- Record a node's probe. -/
def brecord (b : Branch) (r : BResult α) (p : BProbe α) : BResult α :=
  let refused := (refusalOf S b p).toList.map (⟨keyOf p, ·⟩) ++ r.refused
  match p with
  | .value v => ⟨⟨v, b⟩ :: r.answers, r.flags, refused, r.nodes + 1⟩
  | .cut => ⟨r.answers, { r.flags with narrowingCut := true }, refused, r.nodes + 1⟩
  | _ => ⟨r.answers, r.flags, refused, r.nodes + 1⟩

/-- **The decision at a node** (step S12, F1): the children of a probe and the refusal it records,
if any, from one function shared by the reference visit `bvisit` and the pruned visit `pvisit`. At a
post, `preparePost S b.map a` is evaluated once, and its one result gives both the child (an
admitted post) and the refusal with its key (a refused one). Every other probe is decided by
`bchildren` and `refusalOf`. It knows nothing of credit, pruning or accounting (F2). As a pair it is
the children and the keyed refusal of the probe (`bdecide_eq`). Nothing here is a claim about what
the compiler shares or how often anything is evaluated (F5). -/
def bdecide (b : Branch) : BProbe α → List Branch × Option Refusal
  | .post g a =>
    match preparePost S b.map a with
    | .ok D' => ([⟨D', (g, a) :: b.log⟩], none)
    | .refused why => ([], some ⟨g, why⟩)
  | p => (bchildren S b p, (refusalOf S b p).map (⟨keyOf p, ·⟩))

/-- The decision is the children and the keyed refusal of the probe. -/
theorem bdecide_eq (b : Branch) (p : BProbe α) :
    bdecide S b p = (bchildren S b p, (refusalOf S b p).map (⟨keyOf p, ·⟩)) := by
  cases p with
  | post g a =>
    simp only [bdecide, bchildren, refusalOf, keyOf]
    cases preparePost S b.map a <;> rfl
  | _ => rfl

/-- Record a node's probe with a decided refusal: `brecord` with the refusal given. -/
def bnote (b : Branch) (r : BResult α) (p : BProbe α) (x : Option Refusal) : BResult α :=
  let refused := x.toList ++ r.refused
  match p with
  | .value v => ⟨⟨v, b⟩ :: r.answers, r.flags, refused, r.nodes + 1⟩
  | .cut => ⟨r.answers, { r.flags with narrowingCut := true }, refused, r.nodes + 1⟩
  | _ => ⟨r.answers, r.flags, refused, r.nodes + 1⟩

/-- `brecord` is `bnote` with the probe's keyed refusal. -/
theorem brecord_eq_bnote (b : Branch) (r : BResult α) (p : BProbe α) :
    brecord S b r p = bnote b r p ((refusalOf S b p).map (⟨keyOf p, ·⟩)) := by
  unfold brecord bnote
  generalize refusalOf S b p = o
  cases o <;> rfl

variable [NonDet α] [Normalize α] {β : Type} [Semantics α β] [Simulates α β]
  [TermTyping α β] [BranchTerm α β]

/-- **Visit one node, preparing a post once** (step S11; on the shared decision since step S12).
The children and the recorded refusal come from one `bdecide`, so at a post `preparePost` is
evaluated once. As a whole pair, the visit is the children and the record of the probe
(`bvisit_eq`, W1), so every theorem about the search keeps its statement. Nothing here is a claim
about what the compiler shares or how often anything is evaluated (U3). -/
def bvisit (t : α) (b : Branch) (r : BResult α) : List Branch × BResult α :=
  let p := BranchProbe.bprobe b t
  let d := bdecide S b p
  (d.1, bnote b r p d.2)

/-- **W1** (step S11). The visit that prepares a post once is the visit before step S11, the
children and the record of the probe, as a whole pair: the children in order, and the result with
its answers, flags, refusals (each with its reason, in order) and node count. -/
theorem bvisit_eq (t : α) (b : Branch) (r : BResult α) :
    bvisit S t b r =
      (bchildren S b (BranchProbe.bprobe b t), brecord S b r (BranchProbe.bprobe b t)) := by
  simp only [bvisit, bdecide_eq, brecord_eq_bnote]

/-- **The search over branches**: `bfs`, node for node, over branches. -/
def bbfs (t : α) : Nat → List Branch → List Branch → BResult α → BResult α
  | 0, [], [], r => r
  | 0, _, _, r => { r with flags := { r.flags with budgetCut := true } }
  | b + 1, B :: front, back, r =>
    let (cs, r') := bvisit S t B r
    bbfs t b front (cs.reverse ++ back) r'
  | b + 1, [], back, r =>
    match back.reverse with
    | [] => r
    | B :: front =>
      let (cs, r') := bvisit S t B r
      bbfs t b front cs.reverse r'

/-- **W2** (step S11), one step of the round with a front: by `bvisit_eq`, the step the round took
before step S11, the children of the probe queued behind and its record. Every round (`searchB`)
and every search built from rounds (the staged and refining searches) is `bbfs` over these steps,
so each is unchanged by rewriting with this and `bbfs_succ_nil`. -/
theorem bbfs_succ_cons (t : α) (k : Nat) (b : Branch) (F B : List Branch) (r : BResult α) :
    bbfs S t (k + 1) (b :: F) B r =
      bbfs S t k F ((bchildren S b (BranchProbe.bprobe b t)).reverse ++ B)
        (brecord S b r (BranchProbe.bprobe b t)) := by
  simp only [bbfs, bvisit_eq]

/-- **W2** (step S11), one step of the round with an empty front. -/
theorem bbfs_succ_nil (t : α) (k : Nat) (B : List Branch) (r : BResult α) :
    bbfs S t (k + 1) [] B r =
      match B.reverse with
      | [] => r
      | b :: F => bbfs S t k F (bchildren S b (BranchProbe.bprobe b t)).reverse
          (brecord S b r (BranchProbe.bprobe b t)) := by
  simp only [bbfs, bvisit_eq]

end Search

/-! ## The leaf check (K8) -/

/-- The label of a surviving candidate. -/
inductive BLabel where
  /-- A checked model of the exact store and the canonized log's column atoms, expanded to the raw
  log's columns (`AtomLog.expand`): entry `k` is raw column `k`'s value. -/
  | witnessed (m : List Int)
  /-- The solver neither closed nor modelled the store. -/
  | unresolved
  deriving DecidableEq, Repr

def BLabel.isUnresolved : BLabel → Bool
  | .unresolved => true
  | _ => false

/-- **K8.** Check a branch at a value: `none` drops it (a checked refutation). -/
def leafLabel (S : TypingCtx) (solver : List Atom → Verdict) (credit : Nat) (b : Branch) :
    Option BLabel :=
  if b.log.isEmpty then some (.witnessed [])
  else match exactStore S b.map b.clog.cols with
    | none => some .unresolved
    | some E =>
      let ls := solve solver credit (E.atoms ++ b.clog.toAtoms)
      if ls.all Leaf.isClosed then none
      else match ls.findSome? Leaf.modelOf with
        | some m => some (.witnessed (b.log.expand b.map m))
        | none => some .unresolved

/-- A candidate: an answer of the search and its label. -/
structure Candidate (α : Type) where
  answer : BAnswer α
  label : BLabel

/-- The result of a round with the leaf check. -/
structure BSearchResult (α : Type) where
  /-- Candidates, in the order found; each carries its own log (K9). -/
  candidates : List (Candidate α)
  flags : Flags
  refused : List Refusal
  nodes : Nat

/-- Exhaustive: no cut, nothing undecided, nothing refused. -/
def BSearchResult.exhaustive {α : Type} (r : BSearchResult α) : Bool :=
  r.flags.exhaustive && r.refused.isEmpty

section Round

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β]
  [TermTyping α β] [BranchTerm α β]

/-- **One round of the branch search (K11)**, with the leaf check. `undecided` is computed from
the surviving unresolved candidates (K10). -/
def searchB (S : TypingCtx) (solver : List Atom → Verdict) (credit : Nat) (t : α)
    (budget : Nat := defaultBudget) : BSearchResult α :=
  let r := bbfs S t budget [Branch.root] [] ⟨[], Flags.none, [], 0⟩
  let cs := r.answers.reverse.filterMap fun x => (leafLabel S solver credit x.branch).map (⟨x, ·⟩)
  ⟨cs, { r.flags with undecided := r.flags.undecided || cs.any (·.label.isUnresolved) },
    r.refused, r.nodes⟩

end Round

/-! ## Generic laws of `bbfs` -/

section Laws

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β]
  [TermTyping α β] [BranchTerm α β] (S : TypingCtx)

omit [NonDet α] [Normalize α] in
theorem brecord_answers (b : Branch) (r : BResult α) (p : BProbe α) {x : BAnswer α}
    (h : x ∈ (brecord S b r p).answers) :
    x ∈ r.answers ∨ (x.branch = b ∧ p = .value x.value) := by
  cases p <;> simp only [brecord, List.mem_cons] at h
  case value v =>
    rcases h with rfl | h
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl h
  all_goals exact .inl h

omit [NonDet α] [Normalize α] in
theorem brecord_answers_mono (b : Branch) (r : BResult α) (p : BProbe α) {x : BAnswer α}
    (h : x ∈ r.answers) : x ∈ (brecord S b r p).answers := by
  cases p <;> simp [brecord, h]

omit [NonDet α] [Normalize α] in
theorem brecord_value (b : Branch) (r : BResult α) {a : α} :
    ⟨a, b⟩ ∈ (brecord S b r (.value a)).answers := by
  simp [brecord]

omit [NonDet α] [Normalize α] in
theorem brecord_refused_mono (b : Branch) (r : BResult α) (p : BProbe α) {g : Refusal}
    (h : g ∈ r.refused) : g ∈ (brecord S b r p).refused := by
  cases p <;> simp [brecord, h]

omit [NonDet α] [Normalize α] in
theorem brecord_refused (b : Branch) (r : BResult α) {p : BProbe α} (h : refusedP S b p = true) :
    (brecord S b r p).refused ≠ [] := by
  rw [← refusalOf_isSome] at h
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  cases p <;> simp [brecord, hw]

omit [NonDet α] [Normalize α] in
/-- **Q4, one reason per entry**: a new entry of `refused` is the node's key with the reason
`refusalOf` decided for its probe. -/
theorem brecord_refused_reason (b : Branch) (r : BResult α) (p : BProbe α) {x : Refusal}
    (h : x ∈ (brecord S b r p).refused) :
    x ∈ r.refused ∨ (x.key = keyOf p ∧ refusalOf S b p = some x.reason) := by
  have : x ∈ (refusalOf S b p).toList.map (⟨keyOf p, ·⟩) ++ r.refused := by
    cases p <;> simpa [brecord] using h
  rcases List.mem_append.mp this with h | h
  · right
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
    exact ⟨rfl, by simpa using hw⟩
  · exact .inl h

theorem bbfs_mono (t : α) : ∀ (k : Nat) (F B : List Branch) (r : BResult α),
    (∀ x ∈ r.answers, x ∈ (bbfs S t k F B r).answers) ∧
    (∀ g ∈ r.refused, g ∈ (bbfs S t k F B r).refused) := by
  intro k
  induction k with
  | zero => intro F B r; cases F <;> cases B <;> simp [bbfs]
  | succ k ih =>
    intro F B r
    cases F with
    | cons b F =>
      simp only [bbfs, bvisit_eq]
      exact ⟨fun x hx => (ih _ _ _).1 x (brecord_answers_mono S b r _ hx),
        fun g hg => (ih _ _ _).2 g (brecord_refused_mono S b r _ hg)⟩
    | nil =>
      simp only [bbfs, bvisit_eq]
      split
      · exact ⟨fun x hx => hx, fun g hg => hg⟩
      · rename_i b F _
        exact ⟨fun x hx => (ih _ _ _).1 x (brecord_answers_mono S b r _ hx),
          fun g hg => (ih _ _ _).2 g (brecord_refused_mono S b r _ hg)⟩

/-- **Q4 of doc/TASK-B1.md, over a round**: every entry of `refused` that the round adds is the key
of a node it visited, with the one reason `refusalOf` decided for that node's probe. -/
theorem bbfs_refused_reason (t : α) : ∀ (k : Nat) (F B : List Branch) (r : BResult α),
    ∀ x ∈ (bbfs S t k F B r).refused, x ∈ r.refused ∨
      ∃ b, x.key = keyOf (BranchProbe.bprobe b t) ∧
        refusalOf S b (BranchProbe.bprobe b t) = some x.reason := by
  intro k
  induction k with
  | zero => intro F B r x hx; left; cases F <;> cases B <;> simpa [bbfs] using hx
  | succ k ih =>
    have step : ∀ b F' B' (r : BResult α) (x : Refusal),
        x ∈ (bbfs S t k F' B' (bvisit S t b r).2).refused → x ∈ r.refused ∨
          ∃ b, x.key = keyOf (BranchProbe.bprobe b t) ∧
            refusalOf S b (BranchProbe.bprobe b t) = some x.reason := by
      intro b F' B' r x hx
      rcases ih _ _ _ x hx with h | h
      · rw [bvisit_eq] at h
        rcases brecord_refused_reason S b r _ h with h | ⟨hk, hw⟩
        · exact .inl h
        · exact .inr ⟨b, hk, hw⟩
      · exact .inr h
    intro F B r x hx
    cases F with
    | cons b F => exact step b _ _ r x hx
    | nil =>
      simp only [bbfs] at hx
      split at hx
      · exact .inl hx
      · exact step _ _ _ r x hx

/-- **Q4 for a round of `searchB`**: each refused entry is a visited node's key with its one
reason. -/
theorem searchB_refused_reason (solver : List Atom → Verdict) (credit : Nat) (t : α) (budget : Nat)
    (x : Refusal) (hx : x ∈ (searchB S solver credit t budget).refused) :
    ∃ b, x.key = keyOf (BranchProbe.bprobe b t) ∧
      refusalOf S b (BranchProbe.bprobe b t) = some x.reason := by
  rcases bbfs_refused_reason S t _ _ _ _ x hx with h | h
  · simp at h
  · exact h

/-- **Coverage over branches.** Let `I` be an invariant of nodes such that every node with `I`
has a value, a child with `I`, or is refused. If `bbfs` ends without a budget cut and with nothing
refused, every queued node with `I` leads to a recorded answer whose branch has `I`. -/
theorem bbfs_covers (t : α) (I : Branch → Prop)
    (hstep : ∀ b, I b → (∃ a, BranchProbe.bprobe b t = .value a) ∨
      (∃ b' ∈ bchildren S b (BranchProbe.bprobe b t), I b') ∨
      refusedP S b (BranchProbe.bprobe b t) = true) :
    ∀ (k : Nat) (F B : List Branch) (r : BResult α),
      (bbfs S t k F B r).flags.budgetCut = false → (bbfs S t k F B r).refused = [] →
      ∀ b ∈ F ++ B.reverse, I b →
        ∃ x ∈ (bbfs S t k F B r).answers, I x.branch ∧
          BranchProbe.bprobe x.branch t = .value x.value := by
  have hone : ∀ (k : Nat) (b₀ : Branch) (rest back : List Branch) (r : BResult α),
      (∀ (F' B' : List Branch) (r' : BResult α),
        (bbfs S t k F' B' r').flags.budgetCut = false → (bbfs S t k F' B' r').refused = [] →
        ∀ b ∈ F' ++ B'.reverse, I b →
          ∃ x ∈ (bbfs S t k F' B' r').answers, I x.branch ∧
            BranchProbe.bprobe x.branch t = .value x.value) →
      (bbfs S t k rest ((bvisit S t b₀ r).1.reverse ++ back) (bvisit S t b₀ r).2).flags.budgetCut =
        false →
      (bbfs S t k rest ((bvisit S t b₀ r).1.reverse ++ back) (bvisit S t b₀ r).2).refused = [] →
      ∀ b ∈ b₀ :: (rest ++ back.reverse), I b →
        ∃ x ∈ (bbfs S t k rest ((bvisit S t b₀ r).1.reverse ++ back) (bvisit S t b₀ r).2).answers,
          I x.branch ∧ BranchProbe.bprobe x.branch t = .value x.value := by
    intro k b₀ rest back r ih hcut href b hb hI
    rcases List.mem_cons.mp hb with rfl | hb
    · rcases hstep b hI with ⟨a, ha⟩ | ⟨b', hb', hI'⟩ | hr
      · refine ⟨⟨a, b⟩, (bbfs_mono S t _ _ _ _).1 _ ?_, hI, ha⟩
        simp only [bvisit_eq, ha]; exact brecord_value S b r
      · exact ih _ _ _ hcut href b' (by simp [bvisit_eq, hb']) hI'
      · exfalso
        have hne := brecord_refused S b r hr
        obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ hne
        have := (bbfs_mono S t k rest ((bvisit S t b r).1.reverse ++ back) (bvisit S t b r).2).2 g
          (by simpa [bvisit_eq] using hg)
        rw [href] at this; cases this
    · exact ih _ _ _ hcut href b (by
        simp only [List.reverse_append, List.reverse_reverse, List.mem_append] at hb ⊢
        rcases hb with h | h <;> simp [h]) hI
  intro k
  induction k with
  | zero =>
    intro F B r hcut _ b hb _
    cases F <;> cases B <;> simp_all [bbfs]
  | succ k ih =>
    intro F B r hcut href b hb hI
    cases F with
    | cons b₀ F => exact hone k b₀ F B r ih hcut href b (by simpa using hb) hI
    | nil =>
      simp only [List.nil_append] at hb
      rcases hbr : B.reverse with _ | ⟨b₀, F⟩
      · rw [hbr] at hb; cases hb
      · rw [hbr] at hb
        simp only [bbfs, hbr] at hcut href ⊢
        have := hone k b₀ F [] r ih (by simpa using hcut) (by simpa using href) b
          (by simpa using hb) hI
        simp only [List.append_nil] at this
        exact this

/-- The branches of recorded answers keep any property the queue keeps, and the recorded answers
are values of their branch's probe. -/
theorem bbfs_answers_inv (t : α) (I : Branch → Prop)
    (hch : ∀ b, I b → ∀ b' ∈ bchildren S b (BranchProbe.bprobe b t), I b') :
    ∀ (k : Nat) (F B : List Branch) (r : BResult α),
      (∀ b ∈ F ++ B.reverse, I b) →
      (∀ x ∈ r.answers, I x.branch ∧ BranchProbe.bprobe x.branch t = .value x.value) →
      ∀ x ∈ (bbfs S t k F B r).answers, I x.branch ∧
        BranchProbe.bprobe x.branch t = .value x.value := by
  have hvis : ∀ (b : Branch) (r : BResult α), I b →
      (∀ x ∈ r.answers, I x.branch ∧ BranchProbe.bprobe x.branch t = .value x.value) →
      ∀ x ∈ (brecord S b r (BranchProbe.bprobe b t)).answers, I x.branch ∧
        BranchProbe.bprobe x.branch t = .value x.value := by
    intro b r hb hr x hx
    rcases brecord_answers S b r _ hx with h | ⟨h1, h2⟩
    · exact hr x h
    · rw [h1]; exact ⟨hb, h2⟩
  intro k
  induction k with
  | zero => intro F B r _ hr; cases F <;> cases B <;> simpa [bbfs] using hr
  | succ k ih =>
    intro F B r hq hr
    cases F with
    | cons b F =>
      simp only [bbfs, bvisit_eq]
      refine ih _ _ _ ?_ (hvis b r (hq b (by simp)) hr)
      intro b' hb'
      simp only [List.reverse_append, List.reverse_reverse, List.mem_append] at hb'
      rcases hb' with h | h | h
      · exact hq b' (by simp [h])
      · exact hq b' (by simp [h])
      · exact hch b (hq b (by simp)) b' (by simpa using h)
    | nil =>
      simp only [bbfs, bvisit_eq]
      split
      · exact hr
      · rename_i b F hbr
        have hq' : ∀ b' ∈ b :: F, I b' := fun b' h => hq b' (by simp [hbr, h])
        refine ih _ _ _ ?_ (hvis b r (hq' b (by simp)) hr)
        intro b' hb'
        simp only [List.reverse_reverse, List.mem_append] at hb'
        rcases hb' with h | h
        · exact hq' b' (by simp [h])
        · exact hch b (hq' b (by simp)) b' (by simpa using h)

end Laws

/-! ## V1 through the search: every queued branch is valid -/

section Valid

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β]
  [TermTyping α β] [BranchTerm α β] {S : TypingCtx}

theorem extends_sub {D D' : DecisionMap} (h : Extends D' D) : ∀ e ∈ D, e ∈ D' := by
  obtain ⟨E, rfl⟩ := h; exact fun e he => List.mem_append_right _ he

theorem branchMaps_extends {c : ID} {D : DecisionMap} :
    ∀ (k : Nat) (ars : List Nat), ∀ D' ∈ branchMaps c D k ars, Extends D' D
  | _, [], _, h => by simp [branchMaps] at h
  | k, a :: ars, D', h => by
    simp only [branchMaps, List.mem_cons] at h
    rcases h with rfl | h
    · exact Extends.cons _
    · exact branchMaps_extends (k + 1) ars D' h

/-- **V1.** The children of a valid branch of a good, typed term are valid. -/
theorem bchildren_valid {t : α} (hG : Simulates.Good [] t) (ht : TermTyping.Typed S t)
    {b : Branch} (hb : b.Valid S) : ∀ b' ∈ bchildren S b (BranchProbe.bprobe b t), b'.Valid S := by
  intro b' hb'
  rcases BranchTerm.bprobe_cases b t with ⟨g, a, h, hl⟩ | ⟨g, a, a', h, _, _⟩ | h
  · rw [h] at hb'
    simp only [bchildren] at hb'
    split at hb'
    · rename_i D' hr
      rw [List.mem_singleton.mp hb']
      exact (preparePost_spec hb hl hr).1
    · cases hb'
  · rw [h] at hb'; cases hb'
  · rw [h] at hb'
    generalize hq : Normalize.probe b.map (BranchTerm.erase t) = q at h hb'
    have hws := Simulates.children_ws hb.ws (BranchTerm.erase_good hG) (ScopeIn.nil _)
    have hok := TermTyping.probe_ok hb.compat (BranchTerm.erase_typed (S := S) ht)
    rw [hq] at hws hok
    have hC := children_compatible hb.compat hok
    cases q with
    | need i ars =>
      simp only [BProbe.lift, bchildren, List.mem_map] at hb'
      obtain ⟨D', hD', rfl⟩ := hb'
      exact hb.extend (hws D' (by simpa [children] using hD'))
        (hC D' (by simpa [children] using hD')) (extends_sub (branchMaps_extends 0 ars D' hD'))
    | assume j D' =>
      simp only [BProbe.lift, bchildren, List.mem_singleton] at hb'
      subst hb'
      exact hb.extend (hws D' (by simp [children])) (hC D' (by simp [children]))
        (extends_sub (BranchTerm.assume_extends b h))
    | value _ => simp [BProbe.lift, bchildren] at hb'
    | fail => simp [BProbe.lift, bchildren] at hb'
    | cut => simp [BProbe.lift, bchildren] at hb'

/-- Every answer of a round of a good, typed term has a valid branch and is the value of its
branch's probe. -/
theorem bbfs_valid {t : α} (hG : Simulates.Good [] t) (ht : TermTyping.Typed S t) (k : Nat) :
    ∀ x ∈ (bbfs S t k [Branch.root] [] ⟨[], Flags.none, [], 0⟩).answers,
      x.branch.Valid S ∧ BranchProbe.bprobe x.branch t = .value x.value :=
  bbfs_answers_inv S t (Branch.Valid S) (fun _ hb => bchildren_valid hG ht hb) k _ _ _
    (by simp [Branch.valid_root]) (fun _ h => by cases h)

end Valid

/-! ## S1–S4 -/

section Theorems

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β]
  [TermTyping α β] [BranchTerm α β] {S : TypingCtx}

theorem mem_searchB {solver : List Atom → Verdict} {credit : Nat} {t : α} {budget : Nat}
    {c : Candidate α} (hc : c ∈ (searchB S solver credit t budget).candidates) :
    c.answer ∈ (bbfs S t budget [Branch.root] [] ⟨[], Flags.none, [], 0⟩).answers ∧
      leafLabel S solver credit c.answer.branch = some c.label := by
  simp only [searchB, List.mem_filterMap, List.mem_reverse] at hc
  obtain ⟨x, hx, hxc⟩ := hc
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hxc
  exact ⟨hx, hl⟩

/-- A branch's value, under a valuation that holds for it, is the realized term's value. -/
theorem value_realize {b : Branch} {t a : α} {σ : Valuation} (hA : b.log.AllTrue σ)
    (h : BranchProbe.bprobe b t = .value a) :
    Normalize.probe b.map (BranchTerm.realize σ t) = .value a :=
  (BranchTerm.bprobe_realize hA t).1 (.value a) h

/-- S1 for one branch: a valid branch whose probe is a value. -/
theorem branch_sound {t : α} (hG : Simulates.Good [] t) {b : Branch} {a : α} (hV : b.Valid S)
    (hp : BranchProbe.bprobe b t = .value a) {σ : Valuation} {v : β} (hH : b.Holds S σ)
    (hI : Instance σ a v) : BranchTerm.semA σ t = .value v := by
  have hr := value_realize hH.atoms hp
  have := Simulates.agree (hV.ws.models hH.coherent hH.sat)
    (Simulates.good_scoped (BranchTerm.realize_good σ hG)) (ScopeSat.nil σ) hr
  rw [BranchTerm.semA_realize, this]
  exact hI

/-- **S1, soundness of instances.** For a candidate with branch `b`, every valuation that holds for
`b` and gives the candidate's value an instance `v` gives `v` as a value of the joint semantics of
the term: an answer of the program in which every demanded atom is true. -/
theorem searchB_sound (solver : List Atom → Verdict) (credit : Nat) {t : α} (budget : Nat)
    (hG : Simulates.Good [] t) (ht : TermTyping.Typed S t) {c : Candidate α}
    (hc : c ∈ (searchB S solver credit t budget).candidates) {σ : Valuation} {v : β}
    (hH : c.answer.branch.Holds S σ) (hI : Instance σ c.answer.value v) :
    BranchTerm.semA σ t = .value v := by
  obtain ⟨hx, _⟩ := mem_searchB hc
  obtain ⟨hV, hp⟩ := bbfs_valid hG ht budget _ hx
  exact branch_sound hG hV hp hH hI

/-- The leaf check keeps every branch that holds under some valuation. -/
theorem leafLabel_some_of {solver : List Atom → Verdict} {credit : Nat} {b : Branch} {σ : Valuation}
    (hws : b.map.WellScoped) (hR : ∀ e ∈ b.log, ∀ x ∈ e.2.refs, b.map.Reach [] x)
    (hσ : Coherent σ) (hD : σ ⊨ b.map) (hA₀ : b.log.AllTrue σ) :
    ∃ l, leafLabel S solver credit b = some l := by
  have hA := (allTrue_canonize_iff hws hR hσ hD).mpr hA₀
  unfold leafLabel
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · rename_i E hE
      dsimp only
      split
      · rename_i hall; exact absurd hA (closed_no_truth solver credit hE hall hσ hD)
      · split
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩

/-- The leaf check keeps every valid branch that holds under some valuation. -/
theorem leafLabel_some {solver : List Atom → Verdict} {credit : Nat} {b : Branch} {σ : Valuation}
    (hV : b.Valid S) (hσ : Coherent σ) (hD : σ ⊨ b.map) (hA : b.log.AllTrue σ) :
    ∃ l, leafLabel S solver credit b = some l :=
  leafLabel_some_of hV.ws (fun e he x hx => (hV.refs e he x hx).1) hσ hD hA

/-- The step of S2's induction: a valid branch that holds under `σ`, where the joint semantics has
a value, has a value, a child that is valid and holds, or is refused. -/
theorem covers_step {t : α} (hG : Simulates.Good [] t) (ht : TermTyping.Typed S t) {σ : Valuation}
    {v : β} (hv : BranchTerm.semA σ t = .value v) :
    ∀ b : Branch, b.Valid S ∧ b.Holds S σ → (∃ a, BranchProbe.bprobe b t = .value a) ∨
      (∃ b' ∈ bchildren S b (BranchProbe.bprobe b t), b'.Valid S ∧ b'.Holds S σ) ∨
      refusedP S b (BranchProbe.bprobe b t) = true := by
  have hv' : Semantics.sem σ (BranchTerm.realize σ t) = .value v := by
    rw [← BranchTerm.semA_realize]; exact hv
  have hGr := BranchTerm.realize_good σ hG
  intro b ⟨hV, hH⟩
  have hsim := Simulates.simulate hV.ws hH.coherent hH.sat hGr (ScopeIn.nil _) (ScopeSat.nil σ) hv'
  have hreal := BranchTerm.bprobe_realize hH.atoms t
  rcases BranchTerm.bprobe_cases b t with ⟨g, a, h, hl⟩ | ⟨g, a, a', h, _, _⟩ | h
  · -- a fresh post: the atom is true, since the realized term does not fail here
    have htr : a.truth σ = true := by
      rcases hreal.2 g a h with h1 | h1
      · exact h1
      · exfalso
        rw [h1] at hsim
        rcases hsim with ⟨_, h2⟩ | ⟨_, h2, _⟩
        · cases h2
        · simp [children] at h2
    cases hr : preparePost S b.map a with
    | ok D' =>
      obtain ⟨hV', -, -, hHo, -⟩ := preparePost_spec hV hl hr
      have hH' := (hHo σ).mp hH
      refine .inr (.inl ⟨⟨D', (g, a) :: b.log⟩, by simp [h, bchildren, hr], hV',
        ⟨hH'.coherent, hH'.wellTyped, hH'.sat, AtomLog.true_cons.mpr ⟨htr, hH.atoms⟩⟩⟩)
    | refused _ => exact .inr (.inr (by simp [h, refusedP, hr, Prep.isRefused]))
  · exact .inr (.inr (by simp [h, refusedP]))
  · have hp := hreal.1 _ h
    rcases hsim with ⟨a, ha⟩ | ⟨D', hD', hws', hsD'⟩
    · rw [hp] at ha
      exact .inl ⟨a, by rw [h, ha]; rfl⟩
    · rw [hp] at hD'
      refine .inr (.inl ⟨⟨D', b.log⟩, ?_, ?_, hH.coherent, hH.wellTyped, hsD', hH.atoms⟩)
      · rw [h]
        generalize Normalize.probe b.map (BranchTerm.erase t) = q at hD'
        cases q <;> simp_all [BProbe.lift, bchildren, children]
      · have hch := bchildren_valid hG ht hV
        refine hch ⟨D', b.log⟩ ?_
        rw [h]
        generalize Normalize.probe b.map (BranchTerm.erase t) = q at hD'
        cases q <;> simp_all [BProbe.lift, bchildren, children]

/-- The end of S2: the value of a valid branch that holds is an instance of the program's value. -/
theorem branch_instance {t : α} (hG : Simulates.Good [] t) {b : Branch} {a : α} (hV : b.Valid S)
    (hp : BranchProbe.bprobe b t = .value a) {σ : Valuation} {v : β} (hH : b.Holds S σ)
    (hv : BranchTerm.semA σ t = .value v) : Instance σ a v := by
  have hv' : Semantics.sem σ (BranchTerm.realize σ t) = .value v := by
    rw [← BranchTerm.semA_realize]; exact hv
  have hGr := BranchTerm.realize_good σ hG
  have hr := value_realize hH.atoms hp
  have := Simulates.agree (hV.ws.models hH.coherent hH.sat) (Simulates.good_scoped hGr)
    (ScopeSat.nil σ) hr
  unfold Instance; rw [← this]; exact hv'

/-- **S2, coverage of candidates.** If the round has no budget cut and refuses nothing, every
coherent well-typed valuation under which the joint semantics of the term has a value `v` is covered
by a candidate, witnessed or unresolved: its branch holds and `v` is an instance of its value. -/
theorem searchB_covers (solver : List Atom → Verdict) (credit : Nat) {t : α} (budget : Nat)
    (hG : Simulates.Good [] t) (ht : TermTyping.Typed S t)
    (hcut : (searchB S solver credit t budget).flags.budgetCut = false)
    (href : (searchB S solver credit t budget).refused = [])
    {σ : Valuation} {v : β} (hσ : Coherent σ) (hs : WellTypedValuation S σ)
    (hv : BranchTerm.semA σ t = .value v) :
    ∃ c ∈ (searchB S solver credit t budget).candidates, c.answer.branch.Holds S σ ∧
      Instance σ c.answer.value v := by
  let I : Branch → Prop := fun b => b.Valid S ∧ b.Holds S σ
  have hstep := covers_step (S := S) hG ht hv
  have hcut' : (bbfs S t budget [Branch.root] [] ⟨[], Flags.none, [], 0⟩).flags.budgetCut =
      false := by simpa [searchB] using hcut
  have href' : (bbfs S t budget [Branch.root] [] ⟨[], Flags.none, [], 0⟩).refused = [] := by
    simpa [searchB] using href
  obtain ⟨x, hx, ⟨hV, hH⟩, hpx⟩ := bbfs_covers S t I hstep budget _ _ _ hcut' href'
    Branch.root (by simp) ⟨Branch.valid_root S, hσ, hs, (fun _ h => by cases h),
      AtomLog.true_nil σ⟩
  obtain ⟨l, hl⟩ := leafLabel_some (S := S) (solver := solver) (credit := credit) hV hH.coherent hH.sat
    hH.atoms
  refine ⟨⟨x, l⟩, ?_, hH, ?_⟩
  · simp only [searchB, List.mem_filterMap, List.mem_reverse]
    exact ⟨x, hx, by simp [hl]⟩
  · exact branch_instance hG hV hpx hH hv

/-- Numeral pins fit the number type code. -/
theorem numBinds_ok {u : ID} (hu : typeCodeOf S u = some .nat) :
    ∀ (n : Nat), ∀ e ∈ numBinds u n, BindOK S e := by
  intro n
  induction n generalizing u with
  | zero =>
    intro e he
    simp only [numBinds, List.mem_singleton] at he; subst he
    show CtorOK S u 0 0
    simp [CtorOK, hu, TypeCode.ctors]
  | succ n ih =>
    intro e he
    simp only [numBinds, List.mem_cons] at he
    rcases he with rfl | he
    · show CtorOK S u 1 1
      simp [CtorOK, hu, TypeCode.ctors]
    · exact ih (by simp [typeCodeOf_arg, hu, TypeCode.field]) e he

/-- The pins of an exact store fit the number type code. -/
theorem pins_ok {D : DecisionMap} {vars : List ID} {E : ExactStore}
    (h : exactStore S D vars = some E) (ρ : Nat → Int) :
    ∀ e ∈ pinsOf D E.cols ρ, BindOK S e := by
  obtain ⟨hok, hc, _⟩ := exactStore_spec h
  intro e he
  simp only [pinsOf, List.mem_flatMap] at he
  obtain ⟨u, hu, he⟩ := he
  simp only [undecidedIn, List.mem_filter, mem_nubID] at hu
  have hall : (interned D vars).all (fun u => typeCodeOf S u == some .nat) = true := by
    simp only [exactOK, Bool.and_eq_true] at hok; exact hok.1.2
  rw [hc] at hu
  have := List.all_eq_true.mp hall u hu.1
  exact numBinds_ok (beq_iff_eq.mp this) _ e he

/-- S3 for one branch. -/
theorem branch_witnessed {solver : List Atom → Verdict} {credit : Nat} {t : α}
    (ht : TermTyping.Typed S t) {b₀ : Branch} {a₀ : α} (hV : b₀.Valid S)
    (hp : BranchProbe.bprobe b₀ t = .value a₀) {l : BLabel}
    (hlab : leafLabel S solver credit b₀ = some l) {m : List Int} (hl : l = .witnessed m) :
    ∃ (σ : Valuation) (v : β), b₀.Holds S σ ∧ Instance σ a₀ v := by
  -- the value is typed: the probe is the binding-only probe of the erased term
  have hpe : Normalize.probe b₀.map (BranchTerm.erase t) = .value a₀ := by
    rcases BranchTerm.bprobe_cases b₀ t with ⟨g, a, h, _⟩ | ⟨g, a, _, h, _, _⟩ | h
    · rw [hp] at h; cases h
    · rw [hp] at h; cases h
    · rw [hp] at h
      generalize Normalize.probe b₀.map (BranchTerm.erase t) = q at h ⊢
      cases q <;> simp_all [BProbe.lift]
  have hvt := TermTyping.probe_value hV.compat (BranchTerm.erase_typed (S := S) ht) hpe
  generalize hb : b₀ = b at hV hlab hpe
  unfold leafLabel at hlab
  split at hlab
  · -- an empty log: the joint well-typed model of the map
    rename_i hemp
    obtain ⟨hc', hs', hso⟩ := smodel_spec hV.ws hV.compat
    obtain ⟨v, hv⟩ := TermTyping.sem_value hso hvt
    refine ⟨smodel S b.map, v, ⟨hc', hso, hs', ?_⟩, hv⟩
    intro e he
    rw [List.isEmpty_iff] at hemp; rw [hemp] at he; cases he
  · split at hlab
    · rw [hl] at hlab; cases hlab
    · rename_i E hE
      dsimp only at hlab
      split at hlab
      · cases hlab
      · split at hlab
        · rename_i m' hm
          obtain ⟨Δ, hΔ⟩ := findSome_modelOf _ hm
          have hmod := solve_model_sound solver credit _ _ Δ hΔ
          obtain ⟨hmE, hmA⟩ := models_append.mp hmod
          obtain ⟨hbs, D', hadd, hws'⟩ := exact_pins_add hV.ws hE (envOf m')
          have hC' := addBinds_compatible hV.compat (pins_ok hE (envOf m')) hadd
          obtain ⟨hc', hs', hso⟩ := smodel_spec hws' hC'
          obtain ⟨hsD, hsP⟩ := (DecisionMap.addBinds_sat_iff hV.ws hbs hadd hc').mp hs'
          obtain ⟨hN, henv⟩ := pinned_env hV.ws hE hmE hc' hsD hsP
          have hA : b.log.AllTrue (smodel S D') :=
            (hV.allTrue_clog hc' hsD).mp
              (AtomLog.true_iff.mpr ⟨hN, (models_congr b.clog.atomsWithin henv).mpr hmA⟩)
          obtain ⟨v, hv⟩ := TermTyping.sem_value hso hvt
          exact ⟨smodel S D', v, ⟨hc', hso, hsD, hA⟩, hv⟩
        · rw [hl] at hlab; cases hlab

/-- **S3, presence.** A witnessed candidate has an instance under one valuation that holds for its
branch: the joint well-typed model of its map pinned to the solver's numbers. -/
theorem searchB_witnessed (solver : List Atom → Verdict) (credit : Nat) {t : α} (budget : Nat)
    (hG : Simulates.Good [] t) (ht : TermTyping.Typed S t) {c : Candidate α}
    (hc : c ∈ (searchB S solver credit t budget).candidates) {m : List Int}
    (hl : c.label = .witnessed m) :
    ∃ (σ : Valuation) (v : β), c.answer.branch.Holds S σ ∧ Instance σ c.answer.value v := by
  obtain ⟨hx, hlab⟩ := mem_searchB hc
  obtain ⟨hV, hp⟩ := bbfs_valid hG ht budget _ hx
  exact branch_witnessed ht hV hp hlab hl

/-- **S4.** An exhaustive round has only witnessed candidates; with S2 and S3, its candidates
are exactly the solutions. -/
theorem searchB_exhaustive {solver : List Atom → Verdict} {credit : Nat} {t : α} {budget : Nat}
    (h : (searchB S solver credit t budget).exhaustive = true) :
    ∀ c ∈ (searchB S solver credit t budget).candidates, ∃ m, c.label = .witnessed m := by
  intro c hc
  simp only [BSearchResult.exhaustive, Flags.exhaustive, Bool.and_eq_true, Bool.not_eq_true',
    searchB, Bool.or_eq_false_iff] at h
  have hany := h.1.2.2
  cases hl : c.label with
  | witnessed m => exact ⟨m, rfl⟩
  | unresolved =>
    exfalso
    have : (searchB S solver credit t budget).candidates.any (·.label.isUnresolved) = true :=
      List.any_eq_true.mpr ⟨c, hc, by simp [hl, BLabel.isUnresolved]⟩
    simp only [searchB] at this
    rw [this] at hany; cases hany

end Theorems


/-! ## A1 and A2: agreement with the binding-only search and with step C1b's bridge -/

section Agreement

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β]
  [TermTyping α β] [BranchTerm α β] (S : TypingCtx)

/-- The branch with map `D` and log `A`. -/
def wrapB (A : AtomLog) (D : DecisionMap) : Branch := ⟨D, A⟩

/-- A binding-only result as a branch result, every branch with the log `A`. -/
def embR (A : AtomLog) (r : Result α) : BResult α :=
  ⟨r.answers.map fun x => ⟨x.value, ⟨x.map, A⟩⟩, r.flags, [], r.nodes⟩

/-- One visit, when the branch probe under the log `A` is the binding-only probe of `u`. -/
theorem bvisit_sim {t u : α} {A : AtomLog}
    (h : ∀ D, BranchProbe.bprobe ⟨D, A⟩ t = .lift (Normalize.probe D u)) (D : DecisionMap)
    (r : Result α) :
    bvisit S t ⟨D, A⟩ (embR A r) = ((visit u D r).1.map (wrapB A), embR A (visit u D r).2) := by
  simp only [bvisit_eq, visit, h]
  cases Normalize.probe D u <;>
    simp [BProbe.lift, bchildren, brecord, refusalOf, children, record, embR, wrapB]

/-- **The simulation.** If the branch probe under the log `A` is the binding-only probe of `u` at
every map, `bbfs` on `t` is `bfs` on `u`, node for node, with every branch carrying `A`. -/
theorem bbfs_sim {t u : α} {A : AtomLog}
    (h : ∀ D, BranchProbe.bprobe ⟨D, A⟩ t = .lift (Normalize.probe D u)) :
    ∀ (k : Nat) (F B : List DecisionMap) (r : Result α),
      bbfs S t k (F.map (wrapB A)) (B.map (wrapB A)) (embR A r) = embR A (bfs u k F B r) := by
  intro k
  induction k with
  | zero => intro F B r; cases F <;> cases B <;> rfl
  | succ k ih =>
    intro F B r
    cases F with
    | cons D F =>
      simp only [List.map_cons, bbfs, bfs]
      rw [show wrapB A D = ⟨D, A⟩ from rfl, bvisit_sim S h D r]
      simp only
      rw [← ih F ((visit u D r).1.reverse ++ B) (visit u D r).2]
      simp [List.map_reverse]
    | nil =>
      simp only [List.map_nil, bbfs, bfs, ← List.map_reverse]
      cases hB : B.reverse with
      | nil => rfl
      | cons D F =>
        simp only [List.map_cons]
        rw [show wrapB A D = ⟨D, A⟩ from rfl, bvisit_sim S h D r]
        simp only
        rw [← ih F (visit u D r).1.reverse (visit u D r).2]
        simp [List.map_reverse]

/-- **A1.** On a term without atom guards, the branch search reports the answers of `bfs` at the
same budget, in the same order, each with an empty log and witnessed, and the same flags; nothing
is refused. -/
theorem searchB_noAtom (solver : List Atom → Verdict) (credit : Nat) {t : α}
    (hN : BranchTerm.NoAtom t) (budget : Nat) :
    let r := bfs t budget [[]] [] ⟨[], Flags.none, 0⟩
    (searchB S solver credit t budget).candidates =
      r.answers.reverse.map (fun x => ⟨⟨x.value, ⟨x.map, []⟩⟩, .witnessed []⟩) ∧
    (searchB S solver credit t budget).flags = r.flags ∧
    (searchB S solver credit t budget).refused = [] := by
  intro r
  have hsim := bbfs_sim S (A := []) (u := t) (fun D => BranchTerm.noAtom_bprobe ⟨D, []⟩ hN)
    budget [[]] [] ⟨[], Flags.none, 0⟩
  have e1 : bbfs S t budget [Branch.root] [] ⟨[], Flags.none, [], 0⟩ = embR [] r := hsim
  have hc : (searchB S solver credit t budget).candidates =
      r.answers.reverse.map (fun x => ⟨⟨x.value, ⟨x.map, []⟩⟩, .witnessed []⟩) := by
    have key : ∀ l : List (Answer α),
        (l.map fun x => (⟨x.value, ⟨x.map, []⟩⟩ : BAnswer α)).filterMap
            (fun x => (leafLabel S solver credit x.branch).map (fun l => (⟨x, l⟩ : Candidate α))) =
          l.map (fun x => (⟨⟨x.value, ⟨x.map, []⟩⟩, .witnessed []⟩ : Candidate α)) := by
      intro l; induction l with
      | nil => rfl
      | cons x l ih => rw [List.map_cons, List.filterMap_cons, ih]; simp [leafLabel]
    simp only [searchB, e1, embR, ← List.map_reverse]
    exact key _
  refine ⟨hc, ?_, by simp [searchB, e1, embR]⟩
  have hany : (searchB S solver credit t budget).candidates.any (·.label.isUnresolved) = false := by
    rw [hc]; simp [BLabel.isUnresolved]
  simp only [searchB] at hany ⊢
  rw [hany, e1]
  simp only [embR, Bool.or_false]

omit [NonDet α] in
theorem bfs_shift {u : α} : ∀ (k : Nat) (F B : List DecisionMap) (r : Result α) (m : Nat),
    bfs u k F B { r with nodes := r.nodes + m } =
      { bfs u k F B r with nodes := (bfs u k F B r).nodes + m } := by
  have hrec : ∀ (D : DecisionMap) (r : Result α) (m : Nat) (p : Probe α),
      record D { r with nodes := r.nodes + m } p = { record D r p with nodes := (record D r p).nodes + m } := by
    intro D r m p
    cases p <;> simp [record] <;> omega
  intro k
  induction k with
  | zero => intro F B r m; cases F <;> cases B <;> rfl
  | succ k ih =>
    intro F B r m
    cases F with
    | cons D F =>
      simp only [bfs, visit]
      rw [hrec]; exact ih _ _ _ m
    | nil =>
      simp only [bfs]
      split
      · rfl
      · simp only [visit]; rw [hrec]; exact ih _ _ _ m

omit [NonDet α] in
theorem bfs_front_back {u : α} (k : Nat) (D : DecisionMap) (r : Result α) :
    bfs u k [] [D] r = bfs u k [D] [] r := by
  cases k with
  | zero => rfl
  | succ k => simp [bfs]

/-- **A2.** For one unconditional atom guard at the root of a term without other atom guards, per
coherent well-typed valuation, the branch search covers exactly what step C1b's `bridgeX` covers for the
same atom over a binding-only round of the body with one node less of budget (the root's post), for
every solver credit and solver fuel. -/
theorem searchB_root_iff (solver : List Atom → Verdict) (credit fuel : Nat) {g : ID} {a : LinAtom}
    {u : α} (hN : BranchTerm.NoAtom u) (hG : Simulates.Good [] u) (hr : a.refsOK S [] = true) (k : Nat)
    {σ : Valuation} (v : β) (hσ : Coherent σ) (hs : WellTypedValuation S σ) :
    let A : AtomLog := [(g, a)]
    let R := searchAt (fun _ _ => u) 0 k
    (∃ c ∈ (searchB S solver credit (NonDet.guard g (.atom a) u) (k + 1)).candidates,
        c.answer.branch.Holds S σ ∧ Instance σ c.answer.value v) ↔
      ∃ c ∈ (bridgeX S solver fuel A.cols A.toAtoms u ⟨R.answers, R.flags, []⟩).answers,
        (σ ⊨ c.answer.map) ∧ Instance σ c.answer.value v ∧ NatAt σ A.cols ∧
          Linear.Models (envAt σ A.cols) A.toAtoms := by
  intro A R
  have hl : A.lookup g = some a := by simp [A, List.lookup]
  have hsimP : ∀ D, BranchProbe.bprobe ⟨D, A⟩ (NonDet.guard g (.atom a) u) =
      .lift (Normalize.probe D u) := fun D => by
    rw [BranchTerm.guard_logged _ u hl]; exact BranchTerm.noAtom_bprobe _ hN
  -- the root posts the guard, then the search is `bfs` on the body
  have hroot : bbfs S (NonDet.guard g (.atom a) u) (k + 1) [Branch.root] []
      ⟨[], Flags.none, [], 0⟩ = embR A (bfs u k [[]] [] ⟨[], Flags.none, 1⟩) := by
    have hpost : BranchProbe.bprobe (⟨[], []⟩ : Branch) (NonDet.guard g (.atom a) u) = .post g a :=
      BranchTerm.guard_fresh _ u (by simp)
    simp only [bbfs, bvisit_eq, Branch.root, hpost, bchildren, preparePost_of_refsOK hr, brecord,
      refusalOf, Prep.reason?,
      Option.toList, List.map_nil, List.nil_append, List.reverse_cons, List.reverse_nil]
    rw [← bfs_front_back]
    exact bbfs_sim S hsimP k [] [[]] ⟨[], Flags.none, 1⟩
  have hans : (bfs u k [[]] [] ⟨[], Flags.none, 1⟩).answers =
      (bfs u k [[]] [] ⟨[], Flags.none, 0⟩).answers := by
    have := bfs_shift k [[]] [] (u := u) ⟨[], Flags.none, 0⟩ 1
    simp only [Nat.zero_add] at this
    rw [this]
  have hR : R.answers = (bfs u k [[]] [] ⟨[], Flags.none, 0⟩).answers.reverse := rfl
  have hw := A.atomsWithin
  constructor
  · rintro ⟨c, hc, hH, hI⟩
    obtain ⟨hx, _⟩ := mem_searchB hc
    rw [hroot] at hx
    simp only [embR, List.mem_map] at hx
    obtain ⟨x, hx, hcx⟩ := hx
    have hb : c.answer.branch = ⟨x.map, A⟩ := by rw [← hcx]
    have hv : c.answer.value = x.value := by rw [← hcx]
    rw [hb] at hH
    obtain ⟨hN', hM⟩ := AtomLog.true_iff.mp hH.atoms
    have hxR : x ∈ (⟨R.answers, R.flags, []⟩ : SearchResult α).answers := by
      simp only [hR, List.mem_reverse, ← hans]; exact hx
    obtain ⟨c', hc', hc'x⟩ := bridgeX_keeps S solver fuel A.cols A.toAtoms u hw hxR hσ hH.sat hN' hM
    refine ⟨c', hc', ?_, ?_, hN', hM⟩
    · rw [hc'x]; exact hH.sat
    · rw [hc'x, ← hv]; exact hI
  · rintro ⟨c, hc, hsD, hI, hN', hM⟩
    have hx := mem_bridgeX S solver fuel A.cols A.toAtoms u hc
    have hws : c.answer.map.WellScoped := searchAt_wellScoped_sim (fun _ _ => u) 0 k hG c.answer hx
    simp only [hR, List.mem_reverse, ← hans] at hx
    have hA : A.AllTrue σ := AtomLog.true_iff.mpr ⟨hN', hM⟩
    obtain ⟨l, hl'⟩ := leafLabel_some_of (S := S) (solver := solver) (credit := credit)
      (b := ⟨c.answer.map, A⟩) hws (fun e he x hx => by
        simp only [A, List.mem_singleton] at he; subst he
        exact DecisionMap.Reach.extends DecisionMap.wellScoped_nil hws (fun _ h => by cases h)
          (LinAtom.refsOK_spec hr x hx).1) hσ hsD hA
    refine ⟨⟨⟨c.answer.value, ⟨c.answer.map, A⟩⟩, l⟩, ?_, ⟨hσ, hs, hsD, hA⟩, hI⟩
    simp only [searchB, List.mem_filterMap, List.mem_reverse, hroot, embR, List.mem_map]
    exact ⟨_, ⟨c.answer, hx, rfl⟩, by simp [hl']⟩

end Agreement

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.searchB_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchB_sound
/-- info: 'KicsLean.searchB_covers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchB_covers
/-- info: 'KicsLean.searchB_witnessed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchB_witnessed
/-- info: 'KicsLean.searchB_exhaustive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchB_exhaustive
/-- info: 'KicsLean.searchB_noAtom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchB_noAtom
/-- info: 'KicsLean.searchB_root_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchB_root_iff
/-- info: 'KicsLean.searchB_refused_reason' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchB_refused_reason
/-- info: 'KicsLean.refusalOf_deadField_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms refusalOf_deadField_iff
/-- info: 'KicsLean.refusalOf_wrongType_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms refusalOf_wrongType_iff
/-- info: 'KicsLean.refusalOf_clash_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms refusalOf_clash_iff

end KicsLean
