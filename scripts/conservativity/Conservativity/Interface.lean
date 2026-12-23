/-!
# The interface of well-founded recursion, and its constructive realisation (step I17B, part 1)

Lean 4.37.1 defines `WellFounded.fixF` by `Classical.choice`. Three declarations of `Init/WF.lean` see
that definition: `fixF` itself, `fixGraph_fixF` and `fixF_eq`. Everything else, `WellFounded.fix` and
`fix_eq` included, is built from these three. This module gives the three a realisation without axioms,
of the same types, by the eliminator of `Acc` (as Lean 4.36.0 defined them), and proves that the laws
leave no freedom: any two operators that satisfy them agree.

Nothing here mentions the stock operator before the section "The stock operator", and nothing of that
section is used by the realisation.
-/

namespace Conservativity

universe u v

variable {α : Sort u} {r : α → α → Prop} {C : α → Sort v}

/-! ## The realisation -/

/-- `WellFounded.fixF`, by recursion on the proof of accessibility. -/
def fixF (F : (x : α) → ((y : α) → r y x → C y) → C x) (x : α) (a : Acc r x) : C x :=
  Acc.rec (motive := fun x _ => C x) (fun x _ ih => F x ih) a

/-- `WellFounded.fixGraph_fixF`: the value is the one obtained by unfolding `F` along the tree. -/
theorem fixGraph_fixF (F : (x : α) → ((y : α) → r y x → C y) → C x) (x : α) (acx : Acc r x) :
    WellFounded.FixGraph F x (fixF F x acx) :=
  Acc.rec (motive := fun x a => WellFounded.FixGraph F x (fixF F x a))
    (fun x _ ih => WellFounded.FixGraph.mk x _ ih) acx

/-- `WellFounded.fixF_eq`: the recursion equation, at every accessible point. -/
theorem fixF_eq (F : ∀ x, (∀ y, r y x → C y) → C x) (x : α) (acx : Acc r x) :
    fixF F x acx = F x (fun (y : α) (p : r y x) => fixF F y (Acc.inv acx p)) :=
  Acc.rec (motive := fun x a => fixF F x a = F x (fun y p => fixF F y (Acc.inv a p)))
    (fun _ _ _ => rfl) acx

/-- The reference for `WellFounded.fix`: what core's definition becomes over this `fixF`. -/
def fix (wf : WellFounded r) (F : ∀ x, (∀ y, r y x → C y) → C x) (x : α) : C x :=
  fixF F x (wf.apply x)

/-- The contract of doc/TASK-I17B.md, for the reference. -/
theorem fix_eq (wf : WellFounded r) (F : ∀ x, (∀ y, r y x → C y) → C x) (x : α) :
    fix wf F x = F x (fun y _ => fix wf F y) :=
  fixF_eq F x (wf.apply x)

/-! ## Uniqueness, for arbitrary solutions -/

/-- `f` satisfies the recursion equation of `F` everywhere. -/
def Solves (F : ∀ x, (∀ y, r y x → C y) → C x) (f : ∀ x, C x) : Prop :=
  ∀ x, f x = F x (fun y _ => f y)

/-- **Uniqueness.** Two solutions over a well-founded relation agree. Neither is assumed to be the
reference or the stock operator. By well-founded induction they agree at every predecessor; then
function extensionality over the predecessor and its proof, and congruence of `F x`. -/
theorem Solves.unique (wf : WellFounded r) {F : ∀ x, (∀ y, r y x → C y) → C x} {f g : ∀ x, C x}
    (hf : Solves F f) (hg : Solves F g) (x : α) : f x = g x :=
  Acc.rec (motive := fun x _ => f x = g x)
    (fun x _ ih =>
      (hf x).trans <|
        (congrArg (F x) (funext fun y => funext fun p => ih y p)).trans (hg x).symm)
    (wf.apply x)

/-- Uniqueness for the operator that takes a proof of accessibility. A solution may depend on the proof
only through its type, which is a proposition, so nothing is asked about different proofs. -/
theorem unique_acc {F : ∀ x, (∀ y, r y x → C y) → C x} {f g : ∀ x, Acc r x → C x}
    (hf : ∀ x a, f x a = F x (fun y p => f y (a.inv p)))
    (hg : ∀ x a, g x a = F x (fun y p => g y (a.inv p))) (x : α) (a : Acc r x) : f x a = g x a :=
  Acc.rec (motive := fun x a => f x a = g x a)
    (fun x h ih =>
      (hf x ⟨x, h⟩).trans <|
        (congrArg (F x) (funext fun y => funext fun p => ih y p)).trans (hg x ⟨x, h⟩).symm)
    a

/-- The reference is a solution. -/
theorem fix_solves (wf : WellFounded r) (F : ∀ x, (∀ y, r y x → C y) → C x) : Solves F (fix wf F) :=
  fix_eq wf F

/-- **The graph has exactly one value at each accessible point, and it is constructed.** The stock
definition chooses a value of this graph. Here the value is data. -/
theorem graph_iff (F : (x : α) → ((y : α) → r y x → C y) → C x) (x : α) (a : Acc r x) (c : C x) :
    WellFounded.FixGraph F x c ↔ c = fixF F x a :=
  ⟨fun h => WellFounded.FixGraph.unique F a c _ h (fixGraph_fixF F x a),
   fun h => h ▸ fixGraph_fixF F x a⟩

/-! ## Substitution, stated inside Lean

A client that uses recursion only through its laws is a function of an operator with those laws. The
structure below is the interface as an abstract operator, at fixed universes (Lean has no quantifier over
universes, so a client at several universe levels takes one interface for each). Instantiating the client
with `reference` gives its constructive reading. The rebuilt proofs do the same for whole proof terms, at
all levels, by checking them over a `fixF` whose body is the reference (`REPORT-I17B.md`, section 3). -/

/-- The three declarations of `Init/WF.lean` that see how the operator is made, as an abstract operator
and its laws. -/
structure Interface where
  fixF : ∀ {α : Sort u} {r : α → α → Prop} {C : α → Sort v}
    (_ : (x : α) → ((y : α) → r y x → C y) → C x) (x : α), Acc r x → C x
  graph : ∀ {α : Sort u} {r : α → α → Prop} {C : α → Sort v}
    (F : (x : α) → ((y : α) → r y x → C y) → C x) (x : α) (a : Acc r x),
    WellFounded.FixGraph F x (fixF F x a)
  eq : ∀ {α : Sort u} {r : α → α → Prop} {C : α → Sort v}
    (F : (x : α) → ((y : α) → r y x → C y) → C x) (x : α) (a : Acc r x),
    fixF F x a = F x (fun y p => fixF F y (a.inv p))

/-- The constructive instance. -/
def reference : Interface.{u, v} := ⟨fixF, fixGraph_fixF, fixF_eq⟩

/-- Any two instances agree. So the laws determine the operator, and what a client proves from the laws
about one instance it proves about every other. -/
theorem Interface.unique (I J : Interface.{u, v}) (F : (x : α) → ((y : α) → r y x → C y) → C x) (x : α)
    (a : Acc r x) : I.fixF F x a = J.fixF F x a :=
  unique_acc (I.eq F) (J.eq F) x a

/-! ### A dependent client

Its motive depends on the point of recursion: at `n` it returns a list of length `n`. Both the
operator's value and the law occur in its statement. -/

namespace Client

/-- One step: a list of length `n`, from lists for the smaller numbers. -/
def step (n : Nat) (ih : ∀ m, m < n → { l : List Nat // l.length = m }) :
    { l : List Nat // l.length = n } :=
  match n, ih with
  | 0, _ => ⟨[], rfl⟩
  | m + 1, ih => ⟨m :: (ih m (Nat.lt_succ_self m)).1, congrArg Nat.succ (ih m (Nat.lt_succ_self m)).2⟩

/-- The countdown, over any instance of the interface. -/
def countdown (I : Interface.{1, 1}) (n : Nat) : { l : List Nat // l.length = n } :=
  I.fixF step n (Nat.lt_wfRel.wf.apply n)

/-- A theorem about the client that uses the law, and mentions the operator. -/
theorem countdown_succ (I : Interface.{1, 1}) (n : Nat) :
    (countdown I (n + 1)).1 = n :: (countdown I n).1 :=
  congrArg Subtype.val (I.eq step (n + 1) (Nat.lt_wfRel.wf.apply (n + 1)))

/-- A theorem that uses the operator inside its proof only. Its statement is in the language without the
operator, so it isn't changed by the substitution at all. -/
theorem exists_length (I : Interface.{1, 1}) (n : Nat) : ∃ l : List Nat, l.length = n :=
  ⟨(countdown I n).1, (countdown I n).2⟩

/-- The constructive reading of `countdown_succ`: the statement is about the reference operator. -/
theorem countdown_succ_reference (n : Nat) :
    (countdown reference (n + 1)).1 = n :: (countdown reference n).1 :=
  countdown_succ reference n

/-- The constructive proof of the unchanged statement. -/
theorem exists_length_reference (n : Nat) : ∃ l : List Nat, l.length = n :=
  exists_length reference n

end Client
end Conservativity
