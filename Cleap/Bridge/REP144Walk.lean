import Cleap.Bridge.REP77Source
import Cleap.Bridge.REP133Text

/-!
# Cleap.Bridge.REP144Walk: the failing paths of a text with unknowns of nested types (step REP144, an experiment)

doc/TASK-LEAN-AFTER-1258.md, "REP144"; doc/DESIGN.md D23, D24, Q22; doc/reports/REPORT-REP144.md. Step REP133 walks through a text
over bits. Here the unknowns have the nested finite types of step REP41, so also products, and the text is that of step REP77. A
match on an unknown names its fields, and every name of a field is the same place, however often it is taken out.

* `post`: one more entry on a path, by the runtime's `addBind`. The entry may be about a field, if the path has the constructor
  above it (`post_part`). REP123's `meet` can't do that, because there each path must fit the types alone.
* `opens`: a part for each constructor of an unknown.
* **`differ`**: the assignments for which two unknowns of one type are **not** equal, as disjoint paths. The constructors differ,
  or they are the same and the fields differ, first at one place. The fields in front of it are made equal.
* **`walk`**, **`walk_part`**: the leaves of a text. Each assignment of a path is on one leaf, which says what the text gives.
* **`failures`**, **`failures_iff`**, `failures_apart`, `failures_fit`: the paths on which the text gives nothing. They are
  exactly its failures, and disjoint.

`Cleap/Bridge/REP144Runs.lean` says what the runtime makes of them. **No command, rule or table reads this module.**
-/

namespace Cleap.REP144

open KicsLean KicsLean.DecisionMap Cleap.REP51 Cleap.REP59 Cleap.REP107 Cleap.REP123
open Cleap.REP37 (val val_coherent)
open Cleap.REP41 (Ty Val Var Env Kind)
open Cleap.REP77 (Ctx Src Locs Means inside enter below arities world top decode)
open Cleap.REP133 (Leaf Walk Part Fine tidy)

/-! ## The walk -/

/-- **Go on with one more entry**, if it agrees with the path. -/
def post (D : DecisionMap) (b : ID × Decision) (f : Walk) : List Leaf := match D.addBind b with
  | none => []
  | some M => f M

/-- Nothing comes of this path. -/
def stop : Walk := fun D => [(D, .none)]

/-- **One part for each constructor** of an unknown, by its arities. -/
def opens (i : ID) (ars : List Nat) (f : Nat → Walk) : Walk := fun D =>
  (List.range ars.length).flatMap fun k => post D (i, .ctor k ((nth ars k).getD 0)) (f k)

/-- Two places, with a constructor's number for a list of constructors, and a field's number for a list of fields. -/
abbrev Differs : Kind → Type
  | .type => ID → ID → Walk
  | .alts => Nat → ID → ID → Walk
  | .fields => Nat → ID → ID → Walk

/-- **The paths on which two unknowns differ**, by recursion on their type. -/
def differ : {k : Kind} → Ty k → Differs k
  | _, .data cs => fun i j => opens i (arities cs) fun k => opens j (arities cs) fun k' =>
      if k = k' then differ cs k i j else stop
  | _, .none => fun _ _ _ _ => []
  | _, .alt fs cs => fun
    | 0 => differ fs 0
    | k + 1 => differ cs k
  | _, .nil => fun _ _ _ _ => []
  | _, .field t fs => fun q i j D =>
      differ t (.arg q i) (.arg q j) D ++ post D (.arg q i, .alias (.arg q j)) (differ fs (q + 1) i j)

/-- A walk, or a walk for each constructor of the place that is matched. -/
abbrev Walks : Option (Ty .alts) → Type
  | none => Walk
  | some _ => ID → Nat → Walk

/-- **The leaves of a text below a path.** -/
def walk : {Γ : Ctx} → {g : Option (Ty .alts)} → Src Γ g → Locs Γ → Walks g
  | _, _, .ret b, _ => fun D => [(D, .bit b)]
  | _, _, .fail, _ => stop
  | _, _, .same (t := t) x y p, L => fun D =>
      tidy D (post D (L x, .alias (L y)) (walk p L) ++ differ t (L x) (L y) D)
  | _, _, .case (cs := cs) x arms, L => fun D => tidy D (opens (L x) (arities cs) (walk arms L (L x)) D)
  | _, _, .done, _ => fun _ _ _ => []
  | _, _, .arm (fs := fs) p arms, L => fun i k => match k with
    | 0 => walk p (below i fs 0 L)
    | k + 1 => walk arms L i k

/-! ## One more entry -/

section Right

variable {W : REP51.World}

/-- The value of a place under an assignment. -/
abbrev at' (x : Point W) (i : ID) : GTerm := val (assign x) i

/-- The number of the constructor of a place. -/
def tag (x : Point W) (i : ID) : Nat := match at' x i with
  | .app k _ => k

/-- Two places have different values. -/
def apart (x : Point W) (i j : ID) : Bool := decide (at' x i ≠ at' x j)

/-- More is known: every type stays, and every constructor. -/
structure Keeps (W : REP51.World) (K K' : DecisionMap) : Prop where
  types : Ext W K K'
  ctors : ∀ {i : ID} {k a : Nat}, K.lookup i = some (.ctor k a) → K'.lookup i = some (.ctor k a)

theorem Keeps.refl (K : DecisionMap) : Keeps W K K := ⟨fun h => h, fun h => h⟩

/-- What a path has decided can be known. -/
theorem grow {K M : DecisionMap} (hK : Holds K M) {i : ID} {k a : Nat} (h : M.decision i = some (.ctor k a)) :
    ∃ K', Keeps W K K' ∧ Holds K' M ∧ K'.lookup i = some (.ctor k a) := by
  have new : (∀ k a, K.lookup i ≠ some (.ctor k a)) → ∃ K', Keeps W K K' ∧ Holds K' M ∧ K'.lookup i = some (.ctor k a) :=
    fun hn => ⟨(i, .ctor k a) :: K, ⟨REP77.ext_new hn, fun {j k' a'} hj => by
        have hne : j ≠ i := fun e => hn k' a' (e ▸ hj)
        simp only [DecisionMap.lookup, List.lookup]
        rw [beq_eq_false_iff_ne.mpr hne]; exact hj⟩, holds_cons hK h, by simp [DecisionMap.lookup, List.lookup]⟩
  cases hq : K.lookup i with
  | none => exact new fun _ _ h => nomatch hq.symm.trans h
  | some e => cases e with
    | alias j => exact new fun _ _ h => nomatch hq.symm.trans h
    | ctor k' a' =>
      cases (hK i k' a' hq).symm.trans h
      exact ⟨K, .refl K, hK, hq⟩

/-- **What a path has decided is so for its assignments.** -/
theorem decided {M : DecisionMap} (hM : Good W M) {x : Point W} (hx : on M x = true) {i : ID} (hi : Defined (val (assign x)) i)
    {k a : Nat} (h : M.decision i = some (.ctor k a)) : ∃ as, at' x i = .app k as ∧ as.length = a := by
  have hs := (satB_iff _ _).mp hx
  have := hs _ (lookup_mem h)
  obtain ⟨as, e, hl⟩ := Decision.holds_ctor_iff.mp this
  exact ⟨as, (canon_agree (hM.1.models (val_coherent _) hs) hi).2.symm.trans e, hl⟩

/-- An argument is the value of its place. -/
theorem arg_at (x : Point W) {i : ID} {k q : Nat} {as : List GTerm} (h : at' x i = .app k as) (hq : q < as.length) :
    nth as q = some (at' x (.arg q i)) := by
  have := val_coherent (assign x) i q (by rw [show val (assign x) i = _ from h]; exact hq)
  show nth as q = some (val (assign x) (.arg q i))
  rw [← this, REP37.nth_get hq]
  have e : ∀ {g : GTerm} (hg : g = .app k as) (h : q < g.arity), as[q] = g.args[q] := fun hg h => by subst hg; rfl
  exact congrArg some (e h _)

/-- **A place with a type has a value of that type**, under each assignment of the path. -/
theorem typed_at {K D : DecisionMap} (hD : Good W D) (hK : Holds K D) {x : Point W} (hx : on D x = true) :
    ∀ {i : ID} {t : Ty .type}, typeAt W K i = some t → Defined (val (assign x)) i ∧ ∃ v : Val t, at' x i = (code v : GTerm)
  | .prog p, t, h => ⟨trivial, assign_root x h⟩
  | .arg q i, t, h => by
    obtain ⟨cs, k, a, fs, h₁, h₂, h₃, h₄⟩ := typeAt_arg h
    obtain ⟨hd, v, hv⟩ := typed_at hD hK hx h₁
    obtain ⟨as, e, _⟩ := decided hD hx hd (hK _ _ _ h₂)
    cases v with
    | con v =>
      have e' : GTerm.app (code v).1 (code v).2 = .app k as := hv.symm.trans e
      obtain ⟨rfl, rfl⟩ := GTerm.app.inj e'
      obtain ⟨w, hw⟩ := nth_alt v h₃ h₄
      have hq := REP77.nth_lt hw
      exact ⟨⟨hd, by rw [show val (assign x) i = _ from e]; exact hq⟩, w, Option.some.inj ((arg_at x e hq).symm.trans hw)⟩

/-- **One more entry is right.** It may be about a place below a constructor that the path has. -/
theorem post_part {K D : DecisionMap} (hD : Good W D) (hK : Holds K D) {b : ID × Decision} (hb : fitsB W K b = true) {f : Walk}
    {e : Point W → Bool} {m : Point W → Option Bool}
    (h : ∀ M, D.addBind b = some M → Good W M → Holds K M → (∀ x : Point W, on M x = (on D x && b.2.holds (val (assign x)) b.1)) →
      Part (f M) (fun x => on M x && e x) m) :
    Part (post D b f) (fun x => (on D x && b.2.holds (val (assign x)) b.1) && e x) m := by
  have hs := step_spec hD.1 (known_ok hD.2 hK hb)
  unfold post
  split
  · next hn =>
    refine .nil fun x => ?_
    cases hx : on D x && b.2.holds (val (assign x)) b.1 with
    | false => rfl
    | true =>
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hx
      obtain ⟨M, hM⟩ := hs.complete _ (val_coherent _) ((satB_iff _ _).mp h₁) h₂
      exact nomatch hn.symm.trans hM
  · next M hM =>
    have hW := hs.ws M hM
    have hsat : ∀ x : Point W, on M x = (on D x && b.2.holds (val (assign x)) b.1) := fun x => by
      rw [Bool.eq_iff_iff, Bool.and_eq_true, satB_iff, satB_iff]; exact hs.sat M hM _ (val_coherent _)
    exact (h M hM ⟨hW, addBind_type hD.2 hK hb hM⟩ (fun i k a h => decision_extends hD.1 hW (Extends.sub (addBind_extends hM))
      (hK i k a h)) hsat).congr (fun x => by rw [hsat]) fun _ _ => rfl

/-- A place with a type has one of its constructors. -/
theorem tag_lt {x : Point W} {i : ID} {cs : Ty .alts} : (∃ v : Val (.data cs), at' x i = (code v : GTerm)) →
    ∃ as, at' x i = .app (tag x i) as ∧ nth (arities cs) (tag x i) = some as.length
  | ⟨.con v, h⟩ => by
    have h : at' x i = .app (code v).1 (code v).2 := h
    have : tag x i = (code v).1 := by unfold tag; rw [h]
    exact ⟨(code v).2, by rw [this]; exact h, by rw [this]; exact REP77.arities_code v⟩

/-- **The parts of the constructors are right.** -/
theorem opens_part {K D : DecisionMap} (hD : Good W D) (hK : Holds K D) {i : ID} {cs : Ty .alts}
    (hi : typeAt W K i = some (.data cs)) {f : Nat → Walk} {e : Point W → Bool} {m : Point W → Option Bool}
    (h : ∀ k a M K', nth (arities cs) k = some a → Good W M → Keeps W K K' → Holds K' M → K'.lookup i = some (.ctor k a) →
      (∀ x : Point W, on M x = (on D x && decide (tag x i = k))) → Part (f k M) (fun x => on M x && e x) m) :
    Part (opens i (arities cs) f D) (fun x => on D x && e x) m := by
  have val' : ∀ x, on D x = true → _ := fun x hx => tag_lt (typed_at hD hK hx hi).2
  have go : ∀ n, n ≤ (arities cs).length → Part ((List.range n).flatMap fun k => post D (i, .ctor k ((nth (arities cs) k).getD 0))
      (f k)) (fun x => (on D x && decide (tag x i < n)) && e x) m := by
    intro n
    induction n with
    | zero => exact fun _ => .nil fun x => by simp
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hk : nth (arities cs) n = some (arities cs)[n] := REP37.nth_get hn
      generalize (arities cs)[n] = a at hk
      rw [hk, Option.getD_some]
      have same : ∀ x : Point W, (on D x && (Decision.ctor n a).holds (val (assign x)) i) = (on D x && decide (tag x i = n)) := by
        intro x
        cases hx : on D x with
        | false => rfl
        | true =>
          obtain ⟨as, h₁, h₂⟩ := val' x hx
          rw [Bool.true_and, Bool.true_and, Bool.eq_iff_iff, decide_eq_true_iff, Decision.holds_ctor_iff]
          constructor
          · rintro ⟨_, h', _⟩; exact (GTerm.app.inj (h₁.symm.trans h')).1
          · intro e
            rw [e] at h₁ h₂
            exact ⟨as, h₁, Option.some.inj (h₂.symm.trans hk)⟩
      have part := post_part hD hK (b := (i, .ctor n a)) (f := f n) (e := e) (m := m) (fits_ctor hi (REP77.arities_ok cs n a hk))
        fun M hM hG hH hs => by
          obtain ⟨K', h₁, h₂, h₃⟩ := grow (W := W) hH (addBind_ctor_decides hD.1 (known_ok hD.2 hK
            (fits_ctor hi (REP77.arities_ok cs n a hk))).1 hM)
          exact h n a M K' hk hG h₁ h₂ h₃ fun x => (hs x).trans (same x)
      refine ((ih (Nat.le_of_succ_le hn)).append (part.congr (fun x => by rw [same]) fun _ _ => rfl) fun x hx => ?_).congr
        (fun x => ?_) fun _ _ => rfl
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
        rw [decide_eq_false (Nat.ne_of_lt hx.1.2), Bool.and_false, Bool.false_and]
      · rw [← Bool.and_or_distrib_right, ← Bool.and_or_distrib_left, ← Bool.decide_or]
        exact congrArg (on D x && · && e x) (decide_eq_decide.mpr Nat.lt_succ_iff_lt_or_eq.symm)
  refine (go _ (Nat.le_refl _)).congr (fun x => ?_) fun _ _ => rfl
  cases hx : on D x with
  | false => rfl
  | true =>
    obtain ⟨as, _, h₂⟩ := val' x hx
    rw [decide_eq_true (REP77.nth_lt h₂)]; rfl

/-! ## Two unknowns that differ -/

/-- What `differ` has to do. For constructors, `cs` are those from some number on in the type `cs'` of both places, and both have
the constructor `c`. For fields, `fs` are those from `q` on, and the ones in front are equal. -/
def Tells (W : REP51.World) : {k : Kind} → (t : Ty k) → Differs k → Prop
  | .type, t, w => ∀ ⦃i j : ID⦄ ⦃K D : DecisionMap⦄, Good W D → Holds K D → typeAt W K i = some t → typeAt W K j = some t →
      Part (W := W) (w i j D) (fun x => on D x && apart x i j) fun _ => none
  | .alts, cs, w => ∀ ⦃i j : ID⦄ ⦃K D : DecisionMap⦄ ⦃cs' : Ty .alts⦄ ⦃c k a : Nat⦄, Good W D → Holds K D →
      typeAt W K i = some (.data cs') → typeAt W K j = some (.data cs') → K.lookup i = some (.ctor c a) →
      K.lookup j = some (.ctor c a) → altAt cs' c = altAt cs k → nth (arities cs) k = some a →
      Part (W := W) (w k i j D) (fun x => on D x && apart x i j) fun _ => none
  | .fields, fs, w => ∀ ⦃i j : ID⦄ ⦃K D : DecisionMap⦄ ⦃cs' : Ty .alts⦄ ⦃fs' : Ty .fields⦄ ⦃c q : Nat⦄, Good W D → Holds K D →
      typeAt W K i = some (.data cs') → typeAt W K j = some (.data cs') → K.lookup i = some (.ctor c (q + len fs)) →
      K.lookup j = some (.ctor c (q + len fs)) → altAt cs' c = some fs' →
      (∀ {r t}, fieldAt fs r = some t → fieldAt fs' (q + r) = some t) →
      (∀ x : Point W, on D x = true → ∀ r, r < q → at' x (.arg r i) = at' x (.arg r j)) →
      Part (W := W) (w q i j D) (fun x => on D x && apart x i j) fun _ => none

theorem stop_part {D : DecisionMap} (hD : Good W D) : Part (W := W) (stop D) (on D) fun _ => none :=
  REP133.none_says D hD

theorem ext_args : ∀ {l l' : List GTerm}, l.length = l'.length → (∀ r, r < l.length → nth l r = nth l' r) → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h
  | a :: l, b :: l', h, h' => by
    cases Option.some.inj (h' 0 (Nat.succ_pos _))
    rw [ext_args (Nat.succ.inj h) fun r hr => h' (r + 1) (Nat.succ_lt_succ hr)]

/-- **The paths of `differ` are right.** -/
theorem differ_part : ∀ {k : Kind} (t : Ty k), Tells W t (differ t)
  | _, .data cs => fun i j K D hD hK hi hj => by
    refine opens_part hD hK hi fun k a M K₁ hk hM h₁ hK₁ hl₁ _ => ?_
    refine opens_part hM hK₁ (h₁.types hj) fun k' a' N K₂ hk' hN h₂ hK₂ hl₂ hn => ?_
    split
    · next e =>
      subst e
      cases hk.symm.trans hk'
      exact differ_part cs hN hK₂ (h₂.types (h₁.types hi)) (h₂.types (h₁.types hj)) (h₂.ctors hl₁) hl₂ rfl hk
    · next hne =>
      refine (stop_part hN).congr (fun x => ?_) fun _ _ => rfl
      cases hx : on N x with
      | false => rfl
      | true =>
        have hi' := h₂.types (h₁.types hi)
        obtain ⟨as, e₁, _⟩ := decided hN hx (typed_at hN hK₂ hx hi').1 (hK₂ _ _ _ (h₂.ctors hl₁))
        obtain ⟨bs, e₂, _⟩ := decided hN hx (typed_at hN hK₂ hx (h₂.types (h₁.types hj))).1 (hK₂ _ _ _ hl₂)
        have : at' x i ≠ at' x j := fun e => hne (GTerm.app.inj (e₁.symm.trans (e.trans e₂))).1
        exact (decide_eq_true this).symm
  | _, .none => fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => nomatch h
  | _, .alt fs cs => fun i j K D cs' c k a hD hK hi hj hl hl' hc ha => match k with
    | 0 => by
      cases ha
      exact differ_part fs hD hK hi hj (by rw [Nat.zero_add]; exact hl) (by rw [Nat.zero_add]; exact hl') hc
        (fun h => by rw [Nat.zero_add]; exact h) fun _ _ _ h => absurd h (Nat.not_lt_zero _)
    | k + 1 => differ_part cs hD hK hi hj hl hl' hc ha
  | _, .nil => fun i j K D cs' fs' c q hD hK hi hj hl hl' _ _ he => .nil fun x => by
    cases hx : on D x with
    | false => rfl
    | true =>
      obtain ⟨as, e₁, l₁⟩ := decided hD hx (typed_at hD hK hx hi).1 (hK _ _ _ hl)
      obtain ⟨bs, e₂, l₂⟩ := decided hD hx (typed_at hD hK hx hj).1 (hK _ _ _ hl')
      have l₁ : as.length = q := l₁
      have l₂ : bs.length = q := l₂
      have : as = bs := ext_args (l₁.trans l₂.symm) fun r hr => by
        rw [arg_at x e₁ hr, arg_at x e₂ (by omega), he x hx r (by omega)]
      rw [Bool.true_and]
      exact decide_eq_false fun h => h (by rw [e₁, e₂, this])
  | _, .field t fs => fun i j K D cs' fs' c q hD hK hi hj hl hl' hc hf he => by
    have ti : typeAt W K (.arg q i) = some t := typeAt_field hi hl hc (hf (r := 0) rfl)
    have tj : typeAt W K (.arg q j) = some t := typeAt_field hj hl' hc (hf (r := 0) rfl)
    have here := differ_part t hD hK ti tj
    have rest := post_part hD hK (b := (.arg q i, .alias (.arg q j))) (f := differ fs (q + 1) i j) (e := fun x => apart x i j)
      (m := fun _ => none) (by simp only [fitsB, ti]; exact decide_eq_true tj) fun M _ hM hH hs =>
        differ_part fs hM hH hi hj (by rw [hl]; congr 2; show q + (len fs + 1) = _; omega)
          (by rw [hl']; congr 2; show q + (len fs + 1) = _; omega) hc
          (fun {r t} h => by have := hf (r := r + 1) h; rwa [show q + 1 + r = q + (r + 1) by omega]) fun x hx r hr => by
            rw [hs x, Bool.and_eq_true] at hx
            rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
            · exact he x hx.1 r hr
            · exact Decision.holds_alias_iff.mp hx.2
    refine (here.append rest fun x hx => ?_).congr (fun x => ?_) fun _ _ => rfl
    · obtain ⟨_, hx⟩ := Bool.and_eq_true_iff.mp hx
      have : (Decision.alias (.arg q j)).holds (val (assign x)) (.arg q i) = false :=
        Bool.eq_false_iff.mpr fun h => of_decide_eq_true hx (Decision.holds_alias_iff.mp h)
      rw [this, Bool.and_false, Bool.false_and]
    · cases hx : on D x with
      | false => rfl
      | true =>
        simp only [Bool.true_and]
        cases ha : (Decision.alias (.arg q j)).holds (val (assign x)) (.arg q i) with
        | true =>
          have : apart x (.arg q i) (.arg q j) = false := decide_eq_false fun h => h (Decision.holds_alias_iff.mp ha)
          rw [this]; rfl
        | false =>
          have hne : at' x (.arg q i) ≠ at' x (.arg q j) := fun h =>
            Bool.eq_false_iff.mp ha (Decision.holds_alias_iff.mpr h)
          have h₁ : apart x (.arg q i) (.arg q j) = true := decide_eq_true hne
          have h₂ : apart x i j = true := decide_eq_true fun h => hne (by
            obtain ⟨as, e₁, l₁⟩ := decided hD hx (typed_at hD hK hx hi).1 (hK _ _ _ hl)
            have hq : q < as.length := by rw [l₁]; show q < q + (len fs + 1); omega
            exact Option.some.inj ((arg_at x e₁ hq).symm.trans (arg_at x (h.symm.trans e₁) hq)))
          rw [h₁, h₂]; rfl

/-! ## The walk is right -/

/-- What `walk` has to do: under each assignment of the path the leaves say what the text gives for the values of its names. An
arm of a match gets the place that is matched, and `cs` are the constructors from some number on. -/
def Follows (W : REP51.World) {Γ : Ctx} (L : Locs Γ) : {g : Option (Ty .alts)} → (Env Γ → Means g) → Walks g → Prop
  | none, p, w => ∀ ⦃K D : DecisionMap⦄ ⦃m : Point W → Option Bool⦄, Good W D → Holds K D →
      (∀ {t} (x : Var Γ t), typeAt W K (L x) = some t) →
      (∀ x, on D x = true → ∃ ρ : Env Γ, REP77.Gives (val (assign x)) L ρ ∧ m x = p ρ) → Part (w D) (on D) m
  | some cs, p, w => ∀ ⦃i : ID⦄ ⦃K D : DecisionMap⦄ ⦃cs' : Ty .alts⦄ ⦃c k a : Nat⦄ ⦃m : Point W → Option Bool⦄, Good W D →
      Holds K D → (∀ {t} (x : Var Γ t), typeAt W K (L x) = some t) → typeAt W K i = some (.data cs') →
      K.lookup i = some (.ctor c a) → altAt cs' c = altAt cs k → nth (arities cs) k = some a →
      (∀ x, on D x = true → ∃ (ρ : Env Γ) (v : Val cs), REP77.Gives (val (assign x)) L ρ ∧ (code v).1 = k ∧
        (∀ r g, nth (code v).2 r = some g → at' x (.arg r i) = g) ∧ m x = p ρ v) → Part (w i k D) (on D) m

/-- **Every leaf says what the text gives**, and each assignment is on one of them. -/
theorem walk_part : ∀ {Γ : Ctx} {g : Option (Ty .alts)} (p : Src Γ g) {L : Locs Γ}, Follows W L p.eval (walk p L)
  | _, _, .ret b, _ => fun K D m hD _ _ hm => (REP133.bit_says b D hD).congr (fun _ => rfl) fun x hx => by
    obtain ⟨_, _, h⟩ := hm x hx; exact h.symm
  | _, _, .fail, _ => fun K D m hD _ _ hm => (stop_part hD).congr (fun _ => rfl) fun x hx => by
    obtain ⟨_, _, h⟩ := hm x hx; exact h.symm
  | _, _, .same (t := t) x y p, L => fun K D m hD hK hL hm => by
    have eq : ∀ z : Point W, (Decision.alias (L y)).holds (val (assign z)) (L x) = !apart z (L x) (L y) := fun z => by
      unfold apart
      rw [Bool.eq_iff_iff, Decision.holds_alias_iff, Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not]
    have tells : ∀ z ρ, REP77.Gives (val (assign z)) L ρ →
        REP41.same (ρ.get x) (ρ.get y) = !apart z (L x) (L y) := fun z ρ h => by
      rw [← eq, Bool.eq_iff_iff, Decision.holds_alias_iff, h x, h y, REP41.same_iff]
      exact ⟨fun h => by rw [h], code_inj _ _⟩
    have yes := post_part hD hK (b := (L x, .alias (L y))) (f := walk p L) (e := fun _ => true) (m := m)
      (by simp only [fitsB, hL x]; exact decide_eq_true (hL y)) fun M _ hM hH hs =>
        (walk_part p hM hH hL fun z hz => by
          rw [hs z, Bool.and_eq_true] at hz
          obtain ⟨ρ, hρ, h⟩ := hm z hz.1
          refine ⟨ρ, hρ, h.trans ?_⟩
          show (if REP41.same _ _ = true then _ else _) = _
          rw [tells z ρ hρ, ← eq]; exact ite_eq_left hz.2).congr (fun _ => (Bool.and_true _).symm) fun _ _ => rfl
    have no : Part (differ t (L x) (L y) D) (fun z => on D z && apart z (L x) (L y)) m :=
      (differ_part t hD hK (hL x) (hL y)).congr (fun _ => rfl) fun z hz => by
        rw [Bool.and_eq_true] at hz
        obtain ⟨ρ, hρ, h⟩ := hm z hz.1
        refine Eq.trans ?_ h.symm
        show _ = (if REP41.same _ _ = true then _ else _)
        rw [tells z ρ hρ, hz.2]; rfl
    refine ((yes.append no fun z hz => ?_).congr (fun z => ?_) fun _ _ => rfl).tidy hD
    · rw [Bool.and_true, eq, Bool.and_eq_true, Bool.not_eq_true'] at hz
      rw [hz.2, Bool.and_false]
    · rw [Bool.and_true, eq]
      cases on D z <;> cases apart z (L x) (L y) <;> rfl
  | _, _, .case (cs := cs) x arms, L => fun K D m hD hK hL hm => by
    refine ((opens_part (e := fun _ => true) hD hK (hL x) fun k a M K' hk hM h' hK' hl hs =>
      (walk_part arms hM hK' (fun y => h'.types (hL y)) (h'.types (hL x)) hl rfl hk fun z hz => ?_).congr
        (fun _ => (Bool.and_true _).symm) fun _ _ => rfl).congr (fun _ => Bool.and_true _) fun _ _ => rfl).tidy hD
    rw [hs z, Bool.and_eq_true] at hz
    obtain ⟨ρ, hρ, h⟩ := hm z hz.1
    have hx := hρ x
    have he : m z = arms.eval ρ (ρ.get x).body := h
    cases hv : ρ.get x with
    | con w =>
      rw [hv] at hx he
      have hx : at' z (L x) = .app (code w).1 (code w).2 := hx
      refine ⟨ρ, w, hρ, ?_, fun r g hr => ?_, he⟩
      · rw [← of_decide_eq_true hz.2]; unfold tag; rw [hx]
      · exact Option.some.inj ((arg_at z hx (REP77.nth_lt hr)).symm.trans hr)
  | _, _, .done, _ => fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ => nomatch h
  | _, _, .arm (fs := fs) p arms, L => fun i K D cs' c k a m hD hK hL hi hl hc ha hm => match k with
    | 0 => by
      cases ha
      refine walk_part p hD hK (REP77.below_all (P := fun j t => typeAt W K j = some t) fs 0 hL fun {r t} hr => ?_) fun z hz => ?_
      · rw [Nat.zero_add]; exact typeAt_field hi hl hc hr
      · obtain ⟨ρ, v, hρ, hk, hg, he⟩ := hm z hz
        cases v with
        | here w => exact ⟨enter w ρ, REP77.below_gives hρ w 0 fun r g hr => by rw [Nat.zero_add]; exact hg r g hr, he⟩
        | there w => cases hk
    | k + 1 => walk_part arms hD hK hL hi hl hc ha fun z hz => by
      obtain ⟨ρ, v, hρ, hk, hg, he⟩ := hm z hz
      cases v with
      | here w => cases hk
      | there w => exact ⟨ρ, w, hρ, Nat.succ.inj hk, hg, he⟩

end Right

/-! ## The failures of a text -/

section Source

variable {Γ : Ctx} (p : Src Γ none)

/-- The leaves of a whole text. -/
def leaves : List Leaf := walk p (top 0) []

/-- **The paths on which the text gives nothing.** -/
def failures : List DecisionMap := (leaves p).filterMap fun e => if e.2 = .none then some e.1 else none

/-- What the text gives under an assignment. -/
abbrev gives (x : Point (world 0 Γ)) : Option Bool := p.eval (decode Γ 0 x)

/-- **Each assignment is on one leaf**, which says what the text gives. -/
theorem leaves_part : Part (W := world 0 Γ) (leaves p) (fun _ => true) (gives p) :=
  (walk_part (W := world 0 Γ) p (L := top 0) (K := []) (D := []) good_nil nothing_held
    (fun x => REP77.world_root 0 x) fun x _ => ⟨_, REP77.top_gives 0 x, rfl⟩).congr (fun _ => rfl) fun _ _ => rfl

theorem failures_good : ∀ D ∈ failures p, Good (world 0 Γ) D := fun D hD => by
  obtain ⟨e, he, h⟩ := List.mem_filterMap.mp hD
  split at h
  · cases h; exact ((leaves_part p).fine e he).1
  · cases h

theorem failures_fit : ∀ D ∈ failures p, Fits (world 0 Γ) D := fun D hD => (failures_good p D hD).fits

/-- **An assignment is on one path if the text fails there, and on none otherwise.** -/
theorem failures_count (x : Point (world 0 Γ)) : (failures p).countP (on · x) = if gives p x = none then 1 else 0 := by
  have h := (leaves_part p).seen x
  rw [ite_eq_left rfl] at h
  have : (failures p).countP (on · x) = (REP133.seen x (leaves p)).countP (· == none) := by
    unfold failures REP133.seen
    clear h
    induction leaves p with
    | nil => rfl
    | cons e l ih =>
      obtain ⟨D, v⟩ := e
      simp only [List.filterMap_cons]
      cases v <;> cases hx : on D x <;>
        simp only [ite_true, reduceCtorEq, ite_false, Bool.false_eq_true, List.countP_cons, hx, ih, REP133.Gives.at] <;> rfl
  rw [this, h]
  cases gives p x <;> rfl

/-- **The list is exactly the failures of the text.** -/
theorem failures_iff (x : Point (world 0 Γ)) : (failures p).any (on · x) = true ↔ gives p x = none := by
  have h := failures_count p x
  rw [List.any_eq_true, ← List.countP_pos_iff, h]
  split
  · next e => exact ⟨fun _ => e, fun _ => Nat.one_pos⟩
  · next e => exact ⟨fun h => absurd h (Nat.lt_irrefl _), fun h => absurd h e⟩

/-- **No assignment is on two of them.** -/
theorem failures_apart : Apart (world 0 Γ) (failures p) :=
  REP133.apart_of (REP77.world_nodup Γ 0) (failures_fit p) fun x => by
    rw [failures_count p x]; split
    · exact Nat.le_refl _
    · exact Nat.zero_le _

end Source

end Cleap.REP144
