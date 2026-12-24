import Cleap.Bridge.TraceGenerated
library_module bridge

/-!
# Cleap.Bridge.REP2Alike: lifted values of the same shape (step REP2)

doc/TASK-REP2.md; doc/DESIGN.md D24, D33, Q22. `Follows` (step REP1.2) compares what two probes of a
**whole** value ask. `Alike` compares the values themselves, constructor by constructor: the same choices with the same identities, and under a pair the two fields apart. So

* it implies `Follows` (`Alike.inStep`, `follows_of_alike`);
* the operations of the translation keep it, projections and `if` included.

The translation `tr` into the owners' types (`owners`) is therefore alike to the reference, for
**every** source term, at every level (`program_alike`). A generated program that is this translation by
computation needs no proof of its own: `follows_of_eq`.

There is no rule for a hole or a guard, since the language of `Cleap/Source/Trace.lean` has neither: a
generated program that contains one isn't alike to any reference.

Two programs in step can also be told apart: `differAt` looks at the maps after a number of decisions,
and `not_follows` turns a difference into a refutation.
-/

namespace Cleap.Trace

open KicsLean

/-! ## The owners' types in the place of the runtime's own -/

namespace Own

/-- The lifted types that generated programs have: the derived bits and the product's owner. -/
def L : Ty → Type
  | .bit => _root_.Bool.L
  | .pair a b => Prod.L (L a) (L b)

instance instNonDet : (a : Ty) → NonDet (L a)
  | .bit => inferInstanceAs (NonDet _root_.Bool.L)
  | .pair a b => inferInstanceAs (NonDet (Prod.L (L a) (L b)))

/-- The owners' own normalizers. -/
instance instNormalize : (a : Ty) → Normalize (L a)
  | .bit => inferInstanceAs (Normalize _root_.Bool.L)
  | .pair a b =>
    have := instNormalize a
    have := instNormalize b
    inferInstanceAs (Normalize (Prod.L (L a) (L b)))

/-- The law for counts, from the two owners. -/
instance instOpenSteps : (a : Ty) → OpenSteps (L a)
  | .bit => inferInstanceAs (OpenSteps _root_.Bool.L)
  | .pair a b =>
    have := instOpenSteps a
    have := instOpenSteps b
    inferInstanceAs (OpenSteps (Prod.L (L a) (L b)))

/-- How their finished values are written and read. -/
def outputs : (a : Ty) → Outputs (L a) a
  | .bit => .bit
  | .pair a b => .pair (outputs a) (outputs b)

/-- The owners' own semantics. -/
instance instSemantics : (a : Ty) → Semantics (L a) (Val a)
  | .bit => inferInstanceAs (Semantics _root_.Bool.L Bool)
  | .pair a b =>
    have := instSemantics a
    have := instSemantics b
    inferInstanceAs (Semantics (Prod.L (L a) (L b)) (Val a × Val b))

/-- **A written value means the value**, by the owners' semantics and under every valuation. The round trip
`Outputs.read_lit` doesn't say so: a writer and a reader that both exchange the bits satisfy it too. -/
theorem outputs_sem (σ : Valuation) : (a : Ty) → (v : Val a) → Semantics.sem σ ((outputs a).lit v) = .value v
  | .bit, v => Outputs.sem_bit σ v
  | .pair a b, (v, w) => by
    show Cleap.Std.ProdJoint.sem σ (Prod.L.mk ((outputs a).lit v) ((outputs b).lit w)) = _
    rw [Cleap.Std.ProdJoint.sem, outputs_sem σ a v, outputs_sem σ b w]
    rfl

/-- `if`, structural on the condition. A hole, which no closed program has, is cut. -/
def ite {α : Type} [NonDet α] (e₀ e₁ : Unit → α) : _root_.Bool.L → α
  | .false => e₀ ()
  | .true => e₁ ()
  | .choice i ars alts => NonDet.choice i ars fun q => ite e₀ e₁ (alts q)
  | .fail => NonDet.fail
  | .hole _ => NonDet.cut
  | .guard g c x => NonDet.guard g c (ite e₀ e₁ x)
  | .cut => NonDet.cut

end Own

/-- **The owners' types and operations as a runtime.** The projections are those that the generator
writes for `p.1` and `p.2`; they take no level. For a `match` it writes a function of its own, which
isn't one of these. -/
def owners : Runtime where
  L := Own.L
  lit := fun
    | false => _root_.Bool.L.false
    | true => _root_.Bool.L.true
  choice2 := Cleap.choice2
  ite _ := Own.ite
  pair := Prod.L.mk
  fst _ := Prod.L.fstO
  snd _ := Prod.L.sndO

/-! ## Alike -/

/-- Two bits of the same shape. -/
inductive AlikeBit : _root_.Bool.L → KicsLean.Bool.L → Prop
  | false : AlikeBit .false .false
  | true : AlikeBit .true .true
  | fail : AlikeBit .fail .fail
  | cut : AlikeBit .cut .cut
  | choice (i : ID) (ars : List Nat) {f : Nat → _root_.Bool.L} {g : Nat → KicsLean.Bool.L}
      (h : ∀ k, AlikeBit (f k) (g k)) : AlikeBit (.choice i ars f) (.choice i ars g)

/-- Two pairs of the same shape: **how the constructor is exposed**, and under it each field by its own
relation. -/
inductive AlikePair {α β α' β' : Type} (R : α → α' → Prop) (S : β → β' → Prop) :
    Prod.L α β → Pair.L α' β' → Prop
  | mk {x : α} {y : β} {x' : α'} {y' : β'} (hx : R x x') (hy : S y y') : AlikePair R S (.mk x y) (.mk x' y')
  | fail : AlikePair R S .fail .fail
  | cut : AlikePair R S .cut .cut
  | choice (i : ID) (ars : List Nat) {f : Nat → Prod.L α β} {g : Nat → Pair.L α' β'}
      (h : ∀ k, AlikePair R S (f k) (g k)) : AlikePair R S (.choice i ars f) (.choice i ars g)

/-- **A generated value and a reference value of the same shape.** -/
def Alike : (a : Ty) → Own.L a → L a → Prop
  | .bit => AlikeBit
  | .pair a b => AlikePair (Alike a) (Alike b)

namespace Alike

theorem fail : (a : Ty) → Alike a NonDet.fail NonDet.fail
  | .bit => AlikeBit.fail
  | .pair _ _ => AlikePair.fail

theorem cut : (a : Ty) → Alike a NonDet.cut NonDet.cut
  | .bit => AlikeBit.cut
  | .pair _ _ => AlikePair.cut

theorem choice : (a : Ty) → (i : ID) → (ars : List Nat) → {f : Nat → Own.L a} → {g : Nat → L a} →
    (∀ k, Alike a (f k) (g k)) → Alike a (NonDet.choice i ars f) (NonDet.choice i ars g)
  | .bit, i, ars, _, _, h => AlikeBit.choice i ars h
  | .pair _ _, i, ars, _, _, h => AlikePair.choice i ars h

/-- A choice between two alternatives. -/
theorem choice2 {a : Ty} (i : ID) {x y : Unit → Own.L a} {x' y' : Unit → L a}
    (hx : Alike a (x ()) (x' ())) (hy : Alike a (y ()) (y' ())) :
    Alike a (Cleap.choice2 i x y) (kics.choice2 i x' y') :=
  .choice a i [0, 0] fun
    | 0 => hx
    | 1 => hy
    | _ + 2 => .fail a

theorem lit : (b : Bool) → Alike .bit (owners.lit b) (kics.lit b)
  | false => .false
  | true => .true

/-- **A projection keeps it**, whatever the other field does: nothing is asked of that field here. -/
theorem fstO {a b : Ty} (n : Nat) {p : Own.L (.pair a b)} {p' : L (.pair a b)} (h : Alike (.pair a b) p p') :
    Alike a (Prod.L.fstO (β := Own.L b) p) (kics.fst n p') := by
  have key : ∀ k : Pair.L (L a) (L b) → L a,
      Alike a (Prod.L.fstO (β := Own.L b) p) (KicsLean.fst.G k p') := fun k => by
    induction h with
    | mk hx _ => exact hx
    | fail => exact .fail a
    | cut => exact .cut a
    | choice i ars _ ih => exact .choice a i ars ih
  cases n <;> exact key _

theorem sndO {a b : Ty} (n : Nat) {p : Own.L (.pair a b)} {p' : L (.pair a b)} (h : Alike (.pair a b) p p') :
    Alike b (Prod.L.sndO (α := Own.L a) p) (kics.snd n p') := by
  have key : ∀ k : Pair.L (L a) (L b) → L b,
      Alike b (Prod.L.sndO (α := Own.L a) p) (sndG k p') := fun k => by
    induction h with
    | mk _ hy => exact hy
    | fail => exact .fail b
    | cut => exact .cut b
    | choice i ars _ ih => exact .choice b i ars ih
  cases n <;> exact key _

/-- `if`. Both branches are related; only the selected one stands in the result. -/
theorem ite {a : Ty} (n : Nat) {x y : Unit → Own.L a} {x' y' : Unit → L a} {c : _root_.Bool.L}
    {c' : KicsLean.Bool.L} (hx : Alike a (x ()) (x' ())) (hy : Alike a (y ()) (y' ())) (h : AlikeBit c c') :
    Alike a (Own.ite x y c) (kics.ite n x' y' c') := by
  have key : ∀ k : KicsLean.Bool.L → L a, Alike a (Own.ite x y c) (iteG k x' y' c') := fun k => by
    induction h with
    | false => exact hx
    | true => exact hy
    | fail => exact .fail a
    | cut => exact .cut a
    | choice i ars _ ih => exact .choice a i ars ih
  cases n <;> exact key _

/-! ### Alike values ask the same -/

theorem probe_bit {D : DecisionMap} {t : _root_.Bool.L} {t' : KicsLean.Bool.L} (h : AlikeBit t t') :
    InStep (SameValue .bit) (Normalize.probe D t) (KicsLean.Bool.L.probe D t') := by
  induction h with
  | false => exact .value ⟨false, rfl, rfl⟩
  | true => exact .value ⟨true, rfl, rfl⟩
  | fail => exact .fail
  | cut => exact .cut
  | choice i ars _ ih =>
    show InStep _ ((KicsLean.Bool.L.probe D (.choice i ars _)).map _) _
    rw [InStep.probe_choice, InStep.probe_choice]
    cases D.lookup (D.canon i) with
    | none => exact .need _ _
    | some d =>
      dsimp only
      cases d.pick ars with
      | none => exact .fail
      | some k => exact ih k

/-- **A choice between pairs** (doc/TASK-REP2.md, item 3): the owner's probe against the reference pair's,
at any map. A choice that isn't decided is asked for under the same identity and with the same alternatives;
a decision that picks none of them fails on both sides; otherwise the picked alternatives are compared,
whatever their number, so one that no source has fails or not by `h`. -/
theorem choice_pairs {α β α' β' : Type} [NonDet α] [Normalize α] [NonDet β] [Normalize β] [NonDet α']
    [Normalize α'] [NonDet β'] [Normalize β'] {R : Prod.L α β → Pair.L α' β' → Prop} {D : DecisionMap}
    (i : ID) (ars : List Nat) {f : Nat → Prod.L α β} {g : Nat → Pair.L α' β'}
    (h : ∀ k, InStep R (Prod.L.probe D (f k)) (Pair.L.probe D (g k))) :
    InStep R (Prod.L.probe D (.choice i ars f)) (Pair.L.probe D (.choice i ars g)) := by
  rw [Prod.L.probe, Pair.L.probe]
  cases D.lookup (D.canon i) with
  | none => exact .need _ _
  | some d =>
    dsimp only
    cases d.pick ars with
    | none => exact .fail
    | some k => exact h k

theorem probe_pair {α β : Type} [NonDet α] [Normalize α] [NonDet β] [Normalize β] {a b : Ty}
    {o : Outputs α a} {o' : Outputs β b} {R : α → L a → Prop} {S : β → L b → Prop} {D : DecisionMap}
    (hR : ∀ {x x'}, R x x' → InStep (SameValue o) (Normalize.probe D x) (Normalize.probe D x'))
    (hS : ∀ {y y'}, S y y' → InStep (SameValue o') (Normalize.probe D y) (Normalize.probe D y'))
    {t : Prod.L α β} {t' : Pair.L (L a) (L b)} (h : AlikePair R S t t') :
    InStep (SameValue (o.pair o')) (Prod.L.probe D t) (Pair.L.probe D t') := by
  induction h with
  | mk hx hy => exact InStep.pair (hR hx) (hS hy)
  | fail => exact .fail
  | cut => exact .cut
  | choice i ars _ ih => exact choice_pairs i ars ih

/-- **Values of the same shape are in step at every map**, for the owners' normalizers. -/
theorem inStep (D : DecisionMap) : (a : Ty) → {t : Own.L a} → {t' : L a} → Alike a t t' →
    InStep (SameValue (Own.outputs a)) (Normalize.probe D t) (Normalize.probe D t')
  | .bit, _, _, h => probe_bit h
  | .pair a b, _, _, h => probe_pair (inStep D a) (inStep D b) h

end Alike

/-! ## The translation into the owners' types -/

/-- One row of names alike to another: values, and code at every supply. -/
inductive RowAlike : {Γ : Ctx} → Row owners.Name Γ → Row kics.Name Γ → Prop
  | nil : RowAlike .nil .nil
  | shared {Γ : Ctx} {a : Ty} {τ : Row owners.Name Γ} {τ' : Row kics.Name Γ} {x : Own.L a} {x' : L a}
      (hx : Alike a x x') (h : RowAlike τ τ') :
      RowAlike (.cons (b := .shared a) x τ) (.cons (b := .shared a) x' τ')
  | code {Γ : Ctx} {a : Ty} {τ : Row owners.Name Γ} {τ' : Row kics.Name Γ} {f : Supply → Own.L a}
      {f' : Supply → L a} (hf : ∀ s, Alike a (f s) (f' s)) (h : RowAlike τ τ') :
      RowAlike (.cons (b := .code a) f τ) (.cons (b := .code a) f' τ')

theorem RowAlike.get_shared {Γ : Ctx} {τ : Row owners.Name Γ} {τ' : Row kics.Name Γ} (h : RowAlike τ τ')
    {a : Ty} (x : Var Γ (.shared a)) : Alike a (τ.get x) (τ'.get x) := by
  induction h with
  | nil => cases x
  | shared hx _ ih => cases x with
    | here => exact hx
    | there x => exact ih x
  | code _ _ ih => cases x with
    | there x => exact ih x

theorem RowAlike.get_code {Γ : Ctx} {τ : Row owners.Name Γ} {τ' : Row kics.Name Γ} (h : RowAlike τ τ')
    {a : Ty} (x : Var Γ (.code a)) (s : Supply) : Alike a (τ.get x s) (τ'.get x s) := by
  induction h with
  | nil => cases x
  | code hf _ ih => cases x with
    | here => exact hf s
    | there x => exact ih x
  | shared _ _ ih => cases x with
    | there x => exact ih x

/-- **The two translations of a term are alike**, in any environment: by the term, one operation at a
time. A name of code is related at every supply, so each of its uses has its own identities. -/
theorem tr_alike (n : Nat) : ∀ {Γ : Ctx} {a : Ty} (e : Tm Γ a) {τ : Row owners.Name Γ} {τ' : Row kics.Name Γ},
    RowAlike τ τ' → ∀ (s : Supply) (i : Nat), Alike a (tr owners n e τ s i) (tr kics n e τ' s i)
  | _, _, .lit b, _, _, _, _, _ => .lit b
  | _, a, .choice _ e₀ e₁, τ, τ', h, s, i =>
    Alike.choice2 (a := a) (.prog ((i + e₀.sites + e₁.sites) :: s)) (x := fun _ => tr owners n e₀ τ s i)
      (y := fun _ => tr owners n e₁ τ s (i + e₀.sites)) (x' := fun _ => tr kics n e₀ τ' s i)
      (y' := fun _ => tr kics n e₁ τ' s (i + e₀.sites)) (tr_alike n e₀ h s _) (tr_alike n e₁ h s _)
  | _, _, .ite c e₀ e₁, _, _, h, s, i =>
    .ite n (tr_alike n e₀ h s _) (tr_alike n e₁ h s _) (tr_alike n c h s i)
  | _, _, .pair e₁ e₂, _, _, h, s, i => AlikePair.mk (tr_alike n e₁ h s i) (tr_alike n e₂ h s _)
  | _, _, .fst e, _, _, h, s, i => .fstO n (tr_alike n e h s i)
  | _, _, .snd e, _, _, h, s, i => .sndO n (tr_alike n e h s i)
  | _, _, .var x, _, _, h, _, _ => h.get_shared x
  | _, _, .call x, _, _, h, s, i => h.get_code x (i :: s)
  | _, _, .letS e e', _, _, h, s, i => tr_alike n e' (.shared (tr_alike n e h s i) h) s _
  | _, _, .letN e e', _, _, h, s, i => tr_alike n e' (.code (fun s' => tr_alike n e h s' 0) h) s i

theorem program_alike {a : Ty} (e : Tm [] a) (n : Nat) (s : Supply) :
    Alike a (program owners e n s) (program kics e n s) := tr_alike n e .nil s 0

/-! ## What a generated program follows -/

/-- **A value of the same shape as the reference follows it.** -/
theorem follows_of_alike {a : Ty} {e : Tm [] a} {n : Nat} {t : Own.L a} (h : Alike a t (target e n)) :
    Follows (Own.outputs a) t e n := fun _ D _ => h.inStep D a

/-- **A program that is the translation of `e` follows `e`.** The equation is one of values at a level and
at the root supply, and is meant to hold by computation. -/
theorem follows_of_eq {a : Ty} (e : Tm [] a) (n : Nat) {t : Own.L a}
    (h : t = program owners e n Supply.root) : Follows (Own.outputs a) t e n :=
  follows_of_alike (h ▸ program_alike e n Supply.root)

/-! ## A difference -/

/-- Whether two outcomes ask the same, or are finished with the same value. Assumptions never
agree here; `differAt` leaves out the maps at which `t` makes one. -/
def agree {α : Type} {a : Ty} (o : Outputs α a) : Probe α → Probe (L a) → Bool
  | .value x, .value y => match o.read x, GroundRead.read y with
    | some v, some w => decide (v = w)
    | _, _ => false
  | .fail, .fail => true
  | .cut, .cut => true
  | .need i ars, .need j ars' => decide (i = j) && decide (ars = ars')
  | _, _ => false

/-- **After `d` decisions the two ask for different things**, at one of the maps that the search of `t`
reaches. Only a program with unknowns makes assumptions, and a map at which `t` makes one shows nothing. -/
def differAt {α : Type} [Normalize α] {a : Ty} (o : Outputs α a) (t : α) (t' : L a) (d : Nat) : Bool :=
  (levels t d).any fun D => match Normalize.probe D t, Normalize.probe D t' with
    | .assume _ _, _ => false
    | p, q => !agree o p q

theorem InStep.agree {α : Type} {a : Ty} {o : Outputs α a} {p : Probe α} {q : Probe (L a)}
    (h : InStep (SameValue o) p q) (hp : ∀ i D, p ≠ .assume i D) : Trace.agree o p q = true := by
  cases h with
  | value h =>
    obtain ⟨v, rfl, rfl⟩ := h
    dsimp only [Trace.agree]
    rw [o.read_lit, read_emb]
    exact decide_eq_true rfl
  | fail => rfl
  | cut => rfl
  | need i ars =>
    dsimp only [Trace.agree]
    rw [decide_eq_true rfl, decide_eq_true rfl]
    rfl
  | assume i D => exact absurd rfl (hp i D)

/-- **A difference refutes the correspondence.** -/
theorem not_follows {α : Type} [Normalize α] {a : Ty} {o : Outputs α a} {t : α} {e : Tm [] a} {n : Nat}
    (d : Nat) (h : differAt o t (target e n) d = true) : ¬ Follows o t e n := fun hf => by
  obtain ⟨D, hD, hd⟩ := List.any_eq_true.mp h
  have hs := hf d D hD
  revert hd
  generalize Normalize.probe D t = p at hs
  generalize Normalize.probe D (target e n) = q at hs
  cases p with
  | assume => exact Bool.false_ne_true
  | _ =>
    dsimp only
    rw [hs.agree (fun _ _ h => nomatch h)]
    exact Bool.false_ne_true

/-! ## The places that a term gives -/

/-- **The labels of a term's choices**, in the order in which their identities are numbered; those of named
code come with the name. A report shows them: they belong to the term, and no generated program can say
whether they are right. -/
def Tm.labels : {Γ : Ctx} → {a : Ty} → Tm Γ a → List Nat
  | _, _, .lit _ => []
  | _, _, .choice i e₀ e₁ => e₀.labels ++ e₁.labels ++ [i]
  | _, _, .ite c e₀ e₁ => c.labels ++ e₀.labels ++ e₁.labels
  | _, _, .pair e₁ e₂ => e₁.labels ++ e₂.labels
  | _, _, .fst e => e.labels
  | _, _, .snd e => e.labels
  | _, _, .var _ => []
  | _, _, .call _ => []
  | _, _, .letS e e' => e.labels ++ e'.labels
  | _, _, .letN e e' => e.labels ++ e'.labels

/-- **Whether a term is built from literals, choices, pairs and names only.** The theorems above hold of every
term. The command takes these, and leaves projections and `if` to step REP3. -/
def Tm.plain : {Γ : Ctx} → {a : Ty} → Tm Γ a → Bool
  | _, _, .lit _ => true
  | _, _, .choice _ e₀ e₁ => e₀.plain && e₁.plain
  | _, _, .ite _ _ _ => false
  | _, _, .pair e₁ e₂ => e₁.plain && e₂.plain
  | _, _, .fst _ => false
  | _, _, .snd _ => false
  | _, _, .var _ => true
  | _, _, .call _ => true
  | _, _, .letS e e' => e.plain && e'.plain
  | _, _, .letN e e' => e.plain && e'.plain

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.program_alike' does not depend on any axioms -/
#guard_msgs in #print axioms program_alike
/-- info: 'Cleap.Trace.follows_of_eq' does not depend on any axioms -/
#guard_msgs in #print axioms follows_of_eq
/-- info: 'Cleap.Trace.not_follows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms not_follows

end Cleap.Trace
