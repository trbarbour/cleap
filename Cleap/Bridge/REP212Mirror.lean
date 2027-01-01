import Cleap.Bridge.REP199Inner

/-!
# Cleap.Bridge.REP212Mirror: two environments that nobody can tell apart (step REP212)

Brief REP212 of the work packages after #1635 (#1702); doc/DESIGN.md D24, D33, Q22. An environment of step REP199 has
three stages as its states. An environment that a client program makes has maps of decisions as its states.

* **`Mirror W W' R`**: states that `R` links are read with the same choices, values and links after that.
* `Mirror.look_eq`, `Mirror.shows_eq`, `Mirror.onward_eq`, `Mirror.held`: so linked states show the same.
* **`InnerRun.mirror`**: a balanced tree of one piece with a run that waits goes from one environment to the other.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

open Tr

variable {S S' : Type}

/-- **Linked states are read alike**: the same choices at the same places, the same values, and linked states then. -/
def Mirror (W : World S) (W' : World S') (R : S → S' → Prop) : Prop :=
  ∀ ⦃s s'⦄, R s s' → ∀ l, Rel (fun x y => x.1 = y.1 ∧ R x.2 y.2) (W.ask l s) (W'.ask l s')

theorem Rel.wsum {β γ : Type} {R : β → γ → Prop} {ω : Wt} {f : β → Nat} {g : γ → Nat} : ∀ {t : Tr β} {u : Tr γ},
    Rel R t u → (∀ x y, t.Mem x → u.Mem y → R x y → f x = g y) → wsum ω f t = wsum ω g u
  | .leaf _, .leaf _, h, hi => hi _ _ rfl rfl h
  | .leaf _, .node _ _ _, h, _ => h.elim
  | .node _ _ _, .leaf _, h, _ => h.elim
  | .node _ _ _, .node _ _ _, ⟨e, h₁, h₂⟩, hi => by
    cases e
    show _ * _ + _ * _ = _ * _ + _ * _
    rw [Rel.wsum h₁ fun x y hx hy => hi x y (.inl hx) (.inl hy),
      Rel.wsum h₂ fun x y hx hy => hi x y (.inr hx) (.inr hy)]

theorem Rel.both {β γ β' γ' : Type} {R : β → γ → Prop} {R' : β' → γ' → Prop} {f : β → Tr β'} {g : γ → Tr γ'} :
    ∀ {t : Tr β} {u : Tr γ}, Rel R t u → (∀ x y, R x y → Rel R' (f x) (g y)) → Rel R' (t.bind f) (u.bind g)
  | .leaf _, .leaf _, h, hi => hi _ _ h
  | .leaf _, .node _ _ _, h, _ => h.elim
  | .node _ _ _, .leaf _, h, _ => h.elim
  | .node _ _ _, .node _ _ _, ⟨e, h₁, h₂⟩, hi => ⟨e, Rel.both h₁ hi, Rel.both h₂ hi⟩

/-- A part on one side has a partner on the other one. -/
theorem Rel.piece {β γ : Type} {R : β → γ → Prop} : ∀ {t : Tr β} {u : Tr γ}, Rel R t u → ∀ y ∈ pieces u,
    ∃ x ∈ pieces t, Rel R x y
  | .leaf _, .leaf _, h, y, hy => ⟨_, List.mem_singleton_self _, by rw [List.mem_singleton.mp hy]; exact h⟩
  | .leaf _, .node _ _ _, h, _, _ => h.elim
  | .node _ _ _, .leaf _, h, _, _ => h.elim
  | .node _ _ _, .node _ _ _, h, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, h⟩
    · rcases List.mem_append.mp hy with hy | hy
      · have ⟨x, hx, r⟩ := Rel.piece h.2.1 y hy
        exact ⟨x, List.mem_cons_of_mem _ (List.mem_append_left _ hx), r⟩
      · have ⟨x, hx, r⟩ := Rel.piece h.2.2 y hy
        exact ⟨x, List.mem_cons_of_mem _ (List.mem_append_right _ hx), r⟩

namespace Mirror

variable {W : World S} {W' : World S'} {R : S → S' → Prop} {s : S} {s' : S'} (m : Mirror W W' R) (r : R s s')

include m r

theorem look_eq : look W s = look W' s' :=
  Rel.bind (m r false) fun x y _ _ h => Rel.bind (m h.2 true) fun z w _ _ k =>
    congrArg Tr.leaf (show (x.1, z.1) = (y.1, w.1) by rw [h.1, k.1])

omit r in
theorem shows_of {t : Tr (Bool × S)} {u : Tr (Bool × S')} (h : Rel (fun x y => x.1 = y.1 ∧ R x.2 y.2) t u) :
    shows W t = shows W' u :=
  Rel.bind h fun _ _ _ _ h => congrArg Tr.leaf (look_eq m h.2)

theorem shows_eq (l : Bool) : shows W (W.ask l s) = shows W' (W'.ask l s') := m.shows_of (m r l)

theorem knows {l : Bool} (h : Knows W l s) : Knows W' l s' := by
  obtain ⟨v, h⟩ := h
  have e := m r l
  rw [show W.ask l s = _ from h] at e
  cases k : W'.ask l s' with
  | leaf y =>
    have q := W'.still k
    exact ⟨y.1, k.trans (by rw [← q])⟩
  | node _ _ _ => rw [k] at e; exact e.elim

theorem knows_back {l : Bool} (h : Knows W' l s') : Knows W l s := by
  obtain ⟨v, h⟩ := h
  have e := m r l
  rw [show W'.ask l s' = _ from h] at e
  cases k : W.ask l s with
  | leaf y =>
    have q := W.still k
    exact ⟨y.1, k.trans (by rw [← q])⟩
  | node _ _ _ => rw [k] at e; exact e.elim

theorem late (h : Late W' s') : Late W s where
  wait k := h.wait (m.knows r k)
  settle _ ht :=
    have ⟨_, hy, q⟩ := (m r false).partner ht
    m.knows_back q.2 (h.settle _ hy)

theorem one {w : Bool} (h : One W' s' w) : One W s w := fun _ ht =>
  have ⟨y, hy, q⟩ := (m r true).partner ht
  q.1.trans (h y hy)

theorem fair {ω : Wt} (h : Fair W' s' ω) : Fair W s ω := fun v =>
  (Rel.wsum (m r true) fun _ _ _ _ q => Rel.wsum (m q.2 false) fun _ _ _ _ k => by rw [k.1]).trans
    ((h v).trans (Rel.wsum (m r false) fun _ _ _ _ k => by rw [k.1]).symm)

omit r in
theorem shown_eq {w : Bool} : ∀ {a : Tr (Bool × S)} {b : Tr (Bool × S')},
    Rel (fun x y => x.1 = y.1 ∧ R x.2 y.2) a b → shown W w a = shown W' w b
  | .leaf _, .leaf _, h => by unfold shown; rw [h.1, look_eq m h.2]
  | .leaf _, .node _ _ _, h => h.elim
  | .node _ _ _, .leaf _, h => h.elim
  | .node _ _ _, .node _ _ _, h => by unfold shown; rw [shown_eq h.2.1, shown_eq h.2.2]

theorem onward_eq (w : Bool) : onward W s w = onward W' s' w := by
  unfold onward covers
  rw [m.look_eq r, m.shown_eq (m r true)]

omit r in
theorem common_eq : ∀ {a : Tr (Bool × S)} {b : Tr (Bool × S')}, Rel (fun x y => x.1 = y.1 ∧ R x.2 y.2) a b →
    ∀ D, common W a D = common W' b D
  | .leaf _, .leaf _, h, D => by unfold common; rw [look_eq m h.2]
  | .leaf _, .node _ _ _, h, _ => h.elim
  | .node _ _ _, .leaf _, h, _ => h.elim
  | .node _ _ _, .node _ _ _, _, .leaf _ => rfl
  | .node _ _ _, .node _ _ _, h, .node _ _ _ => by unfold common; rw [common_eq h.2.1, common_eq h.2.2]

theorem held {D : Tr (Tr (Bool × Bool))} (h : Held W' s' D) : Held W s D :=
  have ⟨y, hy, c⟩ := h
  have ⟨x, hx, q⟩ := Rel.piece (m r true) y hy
  ⟨x, hx, by rw [m.common_eq q]; exact c⟩

omit r in
/-- A piece runs alike. -/
theorem runs : ∀ (N : Pc) {t : S} {t' : S'}, R t t' → Rel (fun x y => x.1 = y.1 ∧ R x.2 y.2) (run W N t) (run W' N t')
  | .done _, _, _, r => ⟨rfl, r⟩
  | .toss _ A B, _, _, r => ⟨rfl, runs A r, runs B r⟩
  | .ask l A B, _, _, r => Rel.both (m r l) fun x y h => by
    rw [h.1]
    cases y.1
    · exact runs A h.2
    · exact runs B h.2

end Mirror

/-- **A balanced tree of one piece, with a run that waits, is there in every mirror of the environment.** -/
theorem InnerRun.mirror {W : World S} {W' : World S'} {R : S → S' → Prop} {s : S} {s' : S'} (m : Mirror W W' R)
    (r : R s s') {w : Bool} {q : Tr (Bool × Bool)} {D : Tr (Tr (Bool × Bool))} (h : InnerRun W' s' w q D) :
    InnerRun W s w q D where
  late := m.late r h.late
  fair p := m.fair r (h.fair p)
  one := m.one r h.one
  goes := by rw [m.onward_eq r]; exact h.goes
  waits := h.waits
  single := by rw [m.shows_eq r]; exact h.single
  held := m.held r h.held
  balanced := by rw [m.shows_eq r]; exact h.balanced

end Cleap.Trace.Obs.FieldsEnv.Nine
