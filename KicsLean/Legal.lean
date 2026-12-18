import KicsLean.AtomGuard

/-!
# KicsLean.Legal: legality of atom references, generic over the shape (step S5.1, C2)

doc/TASK-S5.md, A2/A3, with Fable's design (REPORT-S5). The reference premise of the derivation
(`RefsLegal`, in `KicsLean.Derive`) asks that every atom posted at a branch passes `refsOK` there:
each referenced ID is live under the branch's map and has the type code of numbers. Goodness and
typing say nothing about atom references (A1: they stay unchanged), so legality is a predicate of
its own, shaped like goodness (`ScopeShape.SW`):

* `AtomRefs S Γ a`: every ID the atom refers to is in scope `Γ` and has the type code of numbers;
* `N.L.Legal S Γ t`, `Bool.L.Legal S Γ t`: every choice ID is in scope (the choice extends the
  scope for its alternatives), every hole is in scope with its type's code, every guard is an
  atom guard with `AtomRefs`. There is **no rule for a binding guard** (`=:=`): a legal term never
  asks the search for an assumption, so the branch's map has no alias (A4; Fable's ruling, see
  `Legal.noAssume` and `DInv.noAlias`). No `ChoiceOK` and no `GuardOK`: those are typing's and
  goodness's;
* `LegalShape`: the class the generated proofs are stated over (`LegalS S Γ t`), with weakening
  and the extra constructors; `KLG` continuations; the per-construct lemmas the walker composes:
  `N.L.narrow_lg`, `Bool.L.narrow_lg`, `ensure.L_lg`, `linAtom_lg`;
* `N.L.Legal.probe`, `Bool.L.Legal.probe`: at a branch whose map has no alias and decides the
  scope (`ScopeIn`), every post or clash the probe reaches passes `refsOK`; and the probe never
  asks for an assumption (`noAssume`).
-/

namespace KicsLean

/-! ## Atom references -/

/-- Every ID the atom refers to is in scope and has the type code of numbers. A structure, not a
definition: the walker treats a hypothesis by its conclusion, and would unfold a `∀`. -/
structure AtomRefs (S : TypingCtx) (Γ : Scope) (a : LinAtom) : Prop where
  refs : ∀ x ∈ a.refs, InScope Γ x ∧ typeCodeOf S x = some .nat

theorem AtomRefs.mono {S : TypingCtx} {Γ Γ' : Scope} {a : LinAtom} (hs : Scope.Sub Γ Γ')
    (h : AtomRefs S Γ a) : AtomRefs S Γ' a :=
  ⟨fun x hx => ⟨InScope.mono hs (h.refs x hx).1, (h.refs x hx).2⟩⟩

/-! ## The reference types -/

/-- Legal `N.L` terms. -/
inductive N.L.Legal (S : TypingCtx) : Scope → N.L → Prop
  | zero {Γ : Scope} : N.L.Legal S Γ .zero
  | succ {Γ : Scope} {x : N.L} : N.L.Legal S Γ x → N.L.Legal S Γ (.succ x)
  | choice {Γ : Scope} {i : ID} {ars : List Nat} {alts : Nat → N.L} : InScope Γ i →
      (∀ k a, ars[k]? = some a → N.L.Legal S ((i, a) :: Γ) (alts k)) →
      N.L.Legal S Γ (.choice i ars alts)
  | fail {Γ : Scope} : N.L.Legal S Γ .fail
  | hole {Γ : Scope} {i : ID} : InScope Γ i → typeCodeOf S i = some .nat → N.L.Legal S Γ (.hole i)
  | guard {Γ : Scope} {g : ID} {a : LinAtom} {x : N.L} : AtomRefs S Γ a → N.L.Legal S Γ x →
      N.L.Legal S Γ (.guard g (.atom a) x)
  | cut {Γ : Scope} : N.L.Legal S Γ .cut

theorem N.L.Legal.weaken {S : TypingCtx} {Γ Γ' : Scope} {t : N.L} (hs : Scope.Sub Γ Γ')
    (h : N.L.Legal S Γ t) : N.L.Legal S Γ' t := by
  induction h generalizing Γ' with
  | zero => exact .zero
  | succ _ ih => exact .succ (ih hs)
  | choice hi _ ih => exact .choice (InScope.mono hs hi) fun k a h => ih k a h (hs.cons _)
  | fail => exact .fail
  | hole hi hc => exact .hole (InScope.mono hs hi) hc
  | guard ha _ ih => exact .guard (ha.mono hs) (ih hs)
  | cut => exact .cut

/-- Legal `Bool.L` terms. -/
inductive Bool.L.Legal (S : TypingCtx) : Scope → Bool.L → Prop
  | false {Γ : Scope} : Bool.L.Legal S Γ .false
  | true {Γ : Scope} : Bool.L.Legal S Γ .true
  | choice {Γ : Scope} {i : ID} {ars : List Nat} {alts : Nat → Bool.L} : InScope Γ i →
      (∀ k a, ars[k]? = some a → Bool.L.Legal S ((i, a) :: Γ) (alts k)) →
      Bool.L.Legal S Γ (.choice i ars alts)
  | fail {Γ : Scope} : Bool.L.Legal S Γ .fail
  | hole {Γ : Scope} {i : ID} : InScope Γ i → typeCodeOf S i = some .bool →
      Bool.L.Legal S Γ (.hole i)
  | guard {Γ : Scope} {g : ID} {a : LinAtom} {x : Bool.L} : AtomRefs S Γ a → Bool.L.Legal S Γ x →
      Bool.L.Legal S Γ (.guard g (.atom a) x)
  | cut {Γ : Scope} : Bool.L.Legal S Γ .cut

theorem Bool.L.Legal.weaken {S : TypingCtx} {Γ Γ' : Scope} {t : Bool.L} (hs : Scope.Sub Γ Γ')
    (h : Bool.L.Legal S Γ t) : Bool.L.Legal S Γ' t := by
  induction h generalizing Γ' with
  | false => exact .false
  | true => exact .true
  | choice hi _ ih => exact .choice (InScope.mono hs hi) fun k a h => ih k a h (hs.cons _)
  | fail => exact .fail
  | hole hi hc => exact .hole (InScope.mono hs hi) hc
  | guard ha _ ih => exact .guard (ha.mono hs) (ih hs)
  | cut => exact .cut

/-! ## The class -/

/-- Lifted types whose terms can be legal: the predicate, weakening, and the extra constructors
(as `ScopeShape`, with an atom guard only). -/
class LegalShape (L : Type) [NonDet L] where
  /-- `LG S Γ t`: `t` is legal in scope `Γ` under the typing context `S`. -/
  LG : TypingCtx → Scope → L → Prop
  weaken : ∀ {S : TypingCtx} {Γ Γ' : Scope} {t : L}, Scope.Sub Γ Γ' → LG S Γ t → LG S Γ' t
  choice : ∀ {S : TypingCtx} {Γ : Scope} {i : ID} {ars : List Nat} {alts : Nat → L}, InScope Γ i →
    (∀ k a, ars[k]? = some a → LG S ((i, a) :: Γ) (alts k)) → LG S Γ (NonDet.choice i ars alts)
  fail : ∀ {S : TypingCtx} {Γ : Scope}, LG S Γ (NonDet.fail : L)
  cut : ∀ {S : TypingCtx} {Γ : Scope}, LG S Γ (NonDet.cut : L)
  guard : ∀ {S : TypingCtx} {Γ : Scope} {g : ID} {a : LinAtom} {x : L}, AtomRefs S Γ a →
    LG S Γ x → LG S Γ (NonDet.guard g (.atom a) x)

instance : LegalShape N.L := ⟨N.L.Legal, N.L.Legal.weaken, .choice, .fail, .cut, .guard⟩

instance : LegalShape Bool.L := ⟨Bool.L.Legal, Bool.L.Legal.weaken, .choice, .fail, .cut, .guard⟩

section Generic

variable {A R : Type} [NonDet R] [LegalShape R]

/-- A legal term, generically (the walker's goal form). -/
abbrev LegalS (S : TypingCtx) (Γ : Scope) (t : R) : Prop := LegalShape.LG S Γ t

/-- Weakening a legal term to a larger scope (same argument order as `GoodS.weaken`). -/
theorem LegalS.weaken {S : TypingCtx} {Γ Γ' : Scope} {t : R} (h : Scope.Sub Γ Γ')
    (ht : LegalS S Γ t) : LegalS S Γ' t :=
  LegalShape.weaken h ht

theorem LegalS.fail {S : TypingCtx} {Γ : Scope} : LegalS S Γ (NonDet.fail : R) := LegalShape.fail

theorem LegalS.cut {S : TypingCtx} {Γ : Scope} : LegalS S Γ (NonDet.cut : R) := LegalShape.cut

theorem LegalS.choice {S : TypingCtx} {Γ : Scope} {i : ID} {ars : List Nat} {alts : Nat → R}
    (hi : InScope Γ i) (h : ∀ k a, ars[k]? = some a → LegalS S ((i, a) :: Γ) (alts k)) :
    LegalS S Γ (NonDet.choice i ars alts) := LegalShape.choice hi h

theorem LegalS.guard {S : TypingCtx} {Γ : Scope} {g : ID} {a : LinAtom} {x : R}
    (ha : AtomRefs S Γ a) (hx : LegalS S Γ x) : LegalS S Γ (NonDet.guard g (.atom a) x) :=
  LegalShape.guard ha hx

/-- A continuation legal in every scope containing `Γ`, on arguments legal there (`G`). -/
def KLG (G : Scope → A → Prop) (S : TypingCtx) (Γ : Scope) (k : A → R) : Prop :=
  ∀ Γ', Scope.Sub Γ Γ' → ∀ t, G Γ' t → LegalS S Γ' (k t)

theorem KLG.mono {G : Scope → A → Prop} {S : TypingCtx} {Γ Γ' : Scope} {k : A → R}
    (hk : KLG G S Γ k) (h : Scope.Sub Γ Γ') : KLG G S Γ' k :=
  fun Γ'' h' t ht => hk Γ'' (h.trans h') t ht

theorem cutK_lg (G : Scope → A → Prop) (S : TypingCtx) (Γ : Scope) : KLG G S Γ (cutK : A → R) :=
  fun _ _ _ _ => LegalShape.cut

/-- A child ID of a number-typed ID is number-typed. -/
theorem typeCodeOf_child_nat {S : TypingCtx} {i : ID} (h : typeCodeOf S i = some .nat) :
    typeCodeOf S (i.child 0) = some .nat := by
  show (typeCodeOf S i).bind (·.field 0) = _
  rw [h]; rfl

/-- **Narrowing a number hole** is legal when the hole is in scope with the type code of numbers
and the continuation is legal on legal arguments in the extended scope. -/
theorem N.L.narrow_lg {S : TypingCtx} {Γ : Scope} {i : ID} (hi : InScope Γ i)
    (hc : typeCodeOf S i = some .nat) {k : N.L → R}
    (hk : ∀ a t, N.L.Legal S ((i, a) :: Γ) t → LegalS S ((i, a) :: Γ) (k t)) :
    LegalS S Γ (N.L.narrow i k) := by
  refine LegalShape.choice hi fun q a h => ?_
  match q, h with
  | 0, h => cases h; exact hk _ _ .zero
  | 1, h =>
    cases h
    exact hk _ _ (.succ (.hole ⟨InScope.cons _ hi, 1, List.mem_cons_self, Nat.zero_lt_one⟩
      (typeCodeOf_child_nat hc)))

/-- **Narrowing a Boolean hole** is legal when the hole is in scope. -/
theorem Bool.L.narrow_lg {S : TypingCtx} {Γ : Scope} {i : ID} (hi : InScope Γ i) {k : Bool.L → R}
    (hk : ∀ a t, Bool.L.Legal S ((i, a) :: Γ) t → LegalS S ((i, a) :: Γ) (k t)) :
    LegalS S Γ (Bool.L.narrow i k) := by
  refine LegalShape.choice hi fun q a h => ?_
  match q, h with
  | 0, h => cases h; exact hk _ _ .false
  | 1, h => cases h; exact hk _ _ .true

/-- The body of `ensure · x` at any legal result type. -/
theorem ensure.G_lg {S : TypingCtx} {x : R} {k : Bool.L → R} {Γ : Scope} {b : Bool.L}
    (hb : Bool.L.Legal S Γ b) : LegalS S Γ x → KLG (Bool.L.Legal S) S Γ k →
      LegalS S Γ (ensure.G x k b) := by
  induction hb with
  | false => intro _ _; exact LegalShape.fail
  | true => intro hx _; exact hx
  | choice hi _ ih =>
    intro hx hk
    exact LegalShape.choice hi fun q a hq =>
      ih q a hq (hx.weaken (Scope.Sub.choice _ _)) (hk.mono (Scope.Sub.choice _ _))
  | fail => intro _ _; exact LegalShape.fail
  | hole hi _ =>
    intro _ hk
    exact Bool.L.narrow_lg hi fun _ t ht => hk _ (Scope.Sub.choice _ _) t ht
  | guard ha _ ih => intro hx hk; exact LegalShape.guard ha (ih hx hk)
  | cut => intro _ _; exact LegalShape.cut

theorem ensure.L_lg' : ∀ (n : Nat) {S : TypingCtx} {Γ : Scope} {b : Bool.L} {x : R},
    Bool.L.Legal S Γ b → LegalS S Γ x → LegalS S Γ (ensure.L n b x)
  | 0, S, Γ, _, _, hb, hx => ensure.G_lg hb hx (cutK_lg _ S Γ)
  | n + 1, _, _, _, _, hb, hx =>
    ensure.G_lg hb hx fun _ h _ ht => ensure.L_lg' n ht (hx.weaken h)

/-- **`&>`** at any legal result type, at every fuel, in the walker's form. -/
theorem ensure.L_lg (n : Nat) {S : TypingCtx} {Γ : Scope} {b : Bool.L} {x : R}
    (hb : LegalS S Γ b) (hx : LegalS S Γ x) : LegalS S Γ (ensure.L n b x) :=
  ensure.L_lg' n hb hx

end Generic

/-! ## `atom!` -/

/-- The terms collected so far are legal references: in scope, of number type. -/
def TermsLegal (S : TypingCtx) (Γ : Scope) (ts : List (ID × Int)) : Prop :=
  ∀ e ∈ ts, InScope Γ e.1 ∧ typeCodeOf S e.1 = some .nat

theorem TermsLegal.mono {S : TypingCtx} {Γ Γ' : Scope} {ts : List (ID × Int)}
    (hs : Scope.Sub Γ Γ') (h : TermsLegal S Γ ts) : TermsLegal S Γ' ts :=
  fun e he => ⟨InScope.mono hs (h e he).1, (h e he).2⟩

theorem TermsLegal.snoc {S : TypingCtx} {Γ : Scope} {ts : List (ID × Int)} {i : ID} {c : Int}
    (h : TermsLegal S Γ ts) (hi : InScope Γ i) (hc : typeCodeOf S i = some .nat) :
    TermsLegal S Γ (ts ++ [(i, c)]) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact h e he
  · cases List.mem_singleton.mp he; exact ⟨hi, hc⟩

/-- A continuation of an atom that is legal in every larger scope on legal terms. -/
def LKLG (S : TypingCtx) (Γ : Scope) (k : LinK) : Prop :=
  ∀ Γ', Scope.Sub Γ Γ' → ∀ ts k0, TermsLegal S Γ' ts → Bool.L.Legal S Γ' (k ts k0)

theorem LKLG.mono {S : TypingCtx} {Γ Γ' : Scope} {k : LinK} (hk : LKLG S Γ k)
    (h : Scope.Sub Γ Γ') : LKLG S Γ' k :=
  fun Γ'' h' => hk Γ'' (h.trans h')

theorem linK_lg (c : Int) {S : TypingCtx} {Γ : Scope} {a : N.L} (ha : N.L.Legal S Γ a) :
    ∀ {ts : List (ID × Int)} {k0 : Int} {k : LinK}, TermsLegal S Γ ts → LKLG S Γ k →
      Bool.L.Legal S Γ (N.L.linK c a ts k0 k) := by
  induction ha with
  | zero => intro _ _ _ hts hk; exact hk _ (.refl _) _ _ hts
  | succ _ ih => intro _ _ _ hts hk; exact ih hts hk
  | choice hi _ ih =>
    intro _ _ _ hts hk
    exact .choice hi fun q a hq =>
      ih q a hq (hts.mono (Scope.Sub.choice _ _)) (hk.mono (Scope.Sub.choice _ _))
  | fail => intro _ _ _ _ _; exact .fail
  | hole hi hc => intro _ _ _ hts hk; exact hk _ (.refl _) _ _ (hts.snoc hi hc)
  | guard ha _ ih => intro _ _ _ hts hk; exact .guard ha (ih hts hk)
  | cut => intro _ _ _ _ _; exact .cut

/-- Each operand of an `atom!` is legal (the walker's form, as `OpsGoodS`). -/
inductive OpsLegal (S : TypingCtx) (Γ : Scope) : List (Int × N.L) → Prop
  | nil : OpsLegal S Γ []
  | cons {c : Int} {a : N.L} {ops : List (Int × N.L)} :
      LegalS S Γ a → OpsLegal S Γ ops → OpsLegal S Γ ((c, a) :: ops)

theorem OpsLegal.mono {S : TypingCtx} {Γ Γ' : Scope} (hs : Scope.Sub Γ Γ') :
    ∀ {ops : List (Int × N.L)}, OpsLegal S Γ ops → OpsLegal S Γ' ops
  | _, .nil => .nil
  | _, .cons ha hops => .cons (N.L.Legal.weaken hs ha) (hops.mono hs)

theorem linOps_lg {S : TypingCtx} : ∀ {ops : List (Int × N.L)} {Γ : Scope}, OpsLegal S Γ ops →
    ∀ {ts : List (ID × Int)} {k0 : Int} {k : LinK}, TermsLegal S Γ ts → LKLG S Γ k →
      Bool.L.Legal S Γ (linOps ops ts k0 k)
  | [], _, _, _, _, _, hts, hk => hk _ (.refl _) _ _ hts
  | (c, _) :: _, _, .cons ha hops, _, _, _, hts, hk => by
    simp only [linOps]
    exact linK_lg c ha hts fun Γ' h ts' k0' hts' => linOps_lg (hops.mono h) hts' (hk.mono h)

/-- **`atom!` is legal** when its operands are: the one atom guard it emits refers only to the
operands' holes. -/
theorem linAtom_lg (s : Supply) (rel : LinRel) {S : TypingCtx} {Γ : Scope}
    {ops : List (Int × N.L)} (hops : OpsLegal S Γ ops) (k : Int) :
    LegalS S Γ (linAtom s rel ops k) :=
  linOps_lg hops (fun _ h => nomatch h) fun _ _ ts _ hts =>
    .guard ⟨fun x hx => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact hts e he⟩ .true

/-! ## The probe of a legal term (the bridge's per-type part) -/

/-- Without aliases, `canon` is the identity. -/
theorem canon_noAlias {D : DecisionMap} (h : D.hasAlias = false) (i : ID) : D.canon i = i := by
  simp [DecisionMap.canon, h]

/-- An ID in scope of a map without aliases that decides the scope is live (`scopedInB`). -/
theorem scopedInB_of_scope {D : DecisionMap} {Γ : Scope} (hA : D.hasAlias = false)
    (hΓ : ScopeIn D Γ) : ∀ {x : ID}, InScope Γ x → D.scopedInB x = true
  | .prog _, _ => rfl
  | .arg t p, ⟨hp, a, hm, ht⟩ => by
    obtain ⟨k, hk⟩ := hΓ p a hm
    rw [DecisionMap.decision, canon_noAlias hA] at hk
    have hmem := DecisionMap.lookup_mem hk
    simp only [DecisionMap.scopedInB, scopedInB_of_scope hA hΓ hp, Bool.true_and, List.any_eq_true]
    exact ⟨_, hmem, by simp [ht]⟩

/-- The references of an atom legal in a scope decided by an alias-free map pass `refsOK`. -/
theorem AtomRefs.refsOK {S : TypingCtx} {Γ : Scope} {a : LinAtom} (h : AtomRefs S Γ a)
    {D : DecisionMap} (hA : D.hasAlias = false) (hΓ : ScopeIn D Γ) : a.refsOK S D = true := by
  simp only [LinAtom.refsOK, List.all_eq_true]
  intro x hx
  simp [scopedInB_of_scope hA hΓ (h.refs x hx).1, (h.refs x hx).2]

/-- A decided choice: the branch the map picks extends the scope with the decision's arity. -/
theorem ScopeIn.pick {D : DecisionMap} {Γ : Scope} (hΓ : ScopeIn D Γ) (hA : D.hasAlias = false)
    {i : ID} {d : Decision} (hd : D.lookup i = some d) {ars : List Nat} {k : Nat}
    (hk : d.pick ars = some k) : ∃ a, ars[k]? = some a ∧ ScopeIn D ((i, a) :: Γ) := by
  match d, hk with
  | .ctor k' a, hk =>
    simp only [Decision.pick] at hk
    split at hk
    · cases hk
      refine ⟨a, ‹_›, fun p a' hm => ?_⟩
      rcases List.mem_cons.mp hm with he | hm
      · cases he
        exact ⟨k, by rw [DecisionMap.decision, canon_noAlias hA, hd]⟩
      · exact hΓ p a' hm
    · cases hk

theorem Decision.pick_some {d : Decision} {ars : List Nat} {k : Nat} (h : d.pick ars = some k) :
    ∃ a, ars[k]? = some a := by
  match d, h with
  | .ctor k' a, h =>
    simp only [Decision.pick] at h
    split at h
    · cases h; exact ⟨a, ‹_›⟩
    · cases h

theorem N.L.resolve_ne_assume' (D : DecisionMap) :
    ∀ (f : Nat) (i : ID) (j : ID) (D' : DecisionMap), N.L.resolve D f i ≠ .assume j D'
  | 0, _, _, _ => by simp [resolve]
  | f + 1, i, j, D' => by
    simp only [resolve]
    split
    · simp
    · simp
    · have := N.L.resolve_ne_assume' D f (i.child 0) j D'
      cases h : N.L.resolve D f (i.child 0) <;> simp_all [Probe.map]
    · simp

theorem BProbe.map_eq_postOrClash {γ δ : Type} {f : γ → δ} {q : BProbe γ} {g : ID} {a : LinAtom}
    (h : q.map f = .post g a ∨ q.map f = .clash g a) : q = .post g a ∨ q = .clash g a := by
  cases q <;> simp_all [BProbe.map]

/-- **The probe of a legal number term**: at a branch whose map has no alias and decides the
scope, every post or clash it reaches passes `refsOK`. -/
theorem N.L.Legal.probe {S : TypingCtx} {Γ : Scope} {t : N.L} (hL : N.L.Legal S Γ t)
    {b : Branch} (hA : b.map.hasAlias = false) :
    ScopeIn b.map Γ → ∀ {g : ID} {a : LinAtom},
      (N.L.bprobe b t = .post g a ∨ N.L.bprobe b t = .clash g a) → a.refsOK S b.map = true := by
  induction hL with
  | zero => intro _ _ _ h; simp [N.L.bprobe] at h
  | succ _ ih => intro hΓ _ _ h; exact ih hΓ (BProbe.map_eq_postOrClash (f := N.L.succ) (by simpa only [N.L.bprobe] using h))
  | choice _ _ ih =>
    rename_i i ars alts _ _
    intro hΓ _ _ h
    simp only [N.L.bprobe, canon_noAlias hA] at h
    split at h
    · simp at h
    · rename_i d hd
      split at h
      · rename_i k hk
        obtain ⟨a, ha, hΓ'⟩ := hΓ.pick hA hd hk
        exact ih k a ha hΓ' h
      · simp at h
  | fail => intro _ _ _ h; simp [N.L.bprobe] at h
  | hole =>
    rename_i i _ _
    intro _ _ _ h
    simp only [N.L.bprobe] at h
    rcases h with h | h <;>
      cases hr : N.L.resolve b.map (b.map.length + 1) i <;> simp [hr, BProbe.lift] at h
  | guard ha _ ih =>
    rename_i g a' x _
    intro hΓ _ _ h
    simp only [N.L.bprobe] at h
    split at h
    · rcases h with h | h <;> cases h; exact ha.refsOK hA hΓ
    · split at h
      · exact ih hΓ h
      · rcases h with h | h <;> cases h; exact ha.refsOK hA hΓ
  | cut => intro _ _ _ h; simp [N.L.bprobe] at h

/-- **A legal number term never asks for an assumption.** -/
theorem N.L.Legal.noAssume {S : TypingCtx} {Γ : Scope} {t : N.L} (hL : N.L.Legal S Γ t)
    (b : Branch) (j : ID) (D' : DecisionMap) : N.L.bprobe b t ≠ .assume j D' := by
  induction hL with
  | zero => simp [N.L.bprobe]
  | succ _ ih =>
    intro h
    exact ih (Transport.BProbe.map_eq_assume h)
  | choice _ _ ih =>
    rename_i i ars alts _ _
    simp only [N.L.bprobe]
    split
    · simp
    · split
      · rename_i d _ k hk
        obtain ⟨a, ha⟩ := Decision.pick_some hk
        exact ih k a ha
      · simp
  | fail => simp [N.L.bprobe]
  | hole =>
    rename_i i _ _
    simp only [N.L.bprobe]
    cases hr : N.L.resolve b.map (b.map.length + 1) i with
    | assume j' D'' => exact absurd hr (N.L.resolve_ne_assume' _ _ _ _ _)
    | _ => simp [BProbe.lift]
  | guard _ _ ih =>
    simp only [N.L.bprobe]
    split
    · simp
    · split
      · exact ih
      · simp
  | cut => simp [N.L.bprobe]

/-- **The probe of a legal Boolean term** (as `N.L.Legal.probe`). -/
theorem Bool.L.Legal.probe {S : TypingCtx} {Γ : Scope} {t : Bool.L} (hL : Bool.L.Legal S Γ t)
    {b : Branch} (hA : b.map.hasAlias = Bool.false) :
    ScopeIn b.map Γ → ∀ {g : ID} {a : LinAtom},
      (Bool.L.bprobe b t = .post g a ∨ Bool.L.bprobe b t = .clash g a) →
        a.refsOK S b.map = Bool.true := by
  induction hL with
  | false => intro _ _ _ h; simp [Bool.L.bprobe] at h
  | true => intro _ _ _ h; simp [Bool.L.bprobe] at h
  | choice _ _ ih =>
    rename_i i ars alts _ _
    intro hΓ _ _ h
    simp only [Bool.L.bprobe, canon_noAlias hA] at h
    split at h
    · simp at h
    · rename_i d hd
      split at h
      · rename_i k hk
        obtain ⟨a, ha, hΓ'⟩ := hΓ.pick hA hd hk
        exact ih k a ha hΓ' h
      · simp at h
  | fail => intro _ _ _ h; simp [Bool.L.bprobe] at h
  | hole =>
    rename_i i _ _
    intro _ _ _ h
    simp only [Bool.L.bprobe] at h
    rcases h with h | h <;>
      cases hr : Bool.L.resolve b.map i <;> simp [hr, BProbe.lift] at h
  | guard ha _ ih =>
    intro hΓ _ _ h
    simp only [Bool.L.bprobe] at h
    split at h
    · rcases h with h | h <;> cases h; exact ha.refsOK hA hΓ
    · split at h
      · exact ih hΓ h
      · rcases h with h | h <;> cases h; exact ha.refsOK hA hΓ
  | cut => intro _ _ _ h; simp [Bool.L.bprobe] at h

/-- **A legal Boolean term never asks for an assumption.** -/
theorem Bool.L.Legal.noAssume {S : TypingCtx} {Γ : Scope} {t : Bool.L} (hL : Bool.L.Legal S Γ t)
    (b : Branch) (j : ID) (D' : DecisionMap) : Bool.L.bprobe b t ≠ .assume j D' := by
  induction hL with
  | false => simp [Bool.L.bprobe]
  | true => simp [Bool.L.bprobe]
  | choice _ _ ih =>
    rename_i i ars alts _ _
    simp only [Bool.L.bprobe]
    split
    · simp
    · split
      · rename_i d _ k hk
        obtain ⟨a, ha⟩ := Decision.pick_some hk
        exact ih k a ha
      · simp
  | fail => simp [Bool.L.bprobe]
  | hole =>
    rename_i i _ _
    simp only [Bool.L.bprobe]
    cases hr : Bool.L.resolve b.map i with
    | assume j' D'' => exact absurd hr (Bool.L.resolve_ne_assume _)
    | _ => simp [BProbe.lift]
  | guard _ _ ih =>
    simp only [Bool.L.bprobe]
    split
    · simp
    · split
      · exact ih
      · simp
  | cut => simp [Bool.L.bprobe]

/-- info: 'KicsLean.N.L.Legal.probe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms N.L.Legal.probe

/-! ## The class of the bridge -/

/-- **The probe of a legal term** (step S5.1, C2): the per-type part of the bridge from legality
to `RefsLegal`. At a branch whose map has no alias and decides the scope, every post or clash
passes `refsOK`; and a legal term never asks for an assumption. -/
class LegalProbe (α : Type) {β : Type} [NonDet α] [Normalize α] [Semantics α β] [Agrees α β]
    [Completes α β] [TermTyping α β] [BranchTerm α β] [LegalShape α] : Prop where
  probe : ∀ {S : TypingCtx} {Γ : Scope} {t : α} {b : Branch}, LegalS S Γ t →
    b.map.hasAlias = false → ScopeIn b.map Γ → ∀ {g : ID} {a : LinAtom},
      (BranchTerm.bprobe b t = .post g a ∨ BranchTerm.bprobe b t = .clash g a) →
        a.refsOK S b.map = true
  noAssume : ∀ {S : TypingCtx} {Γ : Scope} {t : α}, LegalS S Γ t →
    ∀ (b : Branch) (j : ID) (D' : DecisionMap), BranchTerm.bprobe b t ≠ .assume j D'

instance : LegalProbe N.L (β := Nat) := ⟨fun hL hA hΓ _ _ h => N.L.Legal.probe hL hA hΓ h,
  fun hL => N.L.Legal.noAssume hL⟩

instance : LegalProbe Bool.L (β := Bool) := ⟨fun hL hA hΓ _ _ h => Bool.L.Legal.probe hL hA hΓ h,
  fun hL => Bool.L.Legal.noAssume hL⟩

/-- **Transport** to a lifted type whose branch probe is the reference's, mapped, and whose
legality gives the reference's of the image. -/
theorem LegalProbe.ofRef {α ρ β β' : Type} [NonDet α] [Normalize α] [Semantics α β] [Agrees α β]
    [Completes α β] [TermTyping α β] [BranchTerm α β] [LegalShape α] [NonDet ρ] [Normalize ρ]
    [Semantics ρ β'] [Agrees ρ β'] [Completes ρ β'] [TermTyping ρ β'] [BranchTerm ρ β']
    [LegalShape ρ] [LegalProbe ρ (β := β')] (toRef : α → ρ) (ofRef : ρ → α)
    (hb : ∀ (b : Branch) (t : α), BranchTerm.bprobe b t = (BranchTerm.bprobe b (toRef t)).map ofRef)
    (hlg : ∀ {S : TypingCtx} {Γ : Scope} {t : α}, LegalS S Γ t → LegalS S Γ (toRef t)) :
    LegalProbe α (β := β) where
  probe hL hA hΓ _ _ h := by
    rw [hb] at h
    exact LegalProbe.probe (β := β') (hlg hL) hA hΓ (BProbe.map_eq_postOrClash h)
  noAssume hL b j D' h := by
    rw [hb] at h
    exact LegalProbe.noAssume (β := β') (hlg hL) b j D' (Transport.BProbe.map_eq_assume h)

end KicsLean
