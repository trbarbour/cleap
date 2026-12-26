import Cleap.Bridge.REP51Bits

/-!
# Cleap.Bridge.REP51Search: the runtime's search over nested types (step REP51)

doc/TASK-LEAN-AFTER-726.md, "REP51"; doc/DESIGN.md D24, Q22. `Cleap.Bridge.REP51Read` counts the completions of one path whose
entries fit the types of a world. This module says which terms have only such paths, and counts their values.

* `Within W K t`: the term `t` asks only for the unknowns of `W` and what is below them, at their types. `K` holds the
  constructors that the matches around `t` have taken. An argument has a type only where `K` has its constructor.
* `addAlias_type`: the runtime's merge of two constructors makes their fields equal, one by one and to any depth, at equal types.
* `linkedTree`: every path in the search of such a term fits the types.
* **`searchAt_nested`**: the assignments under which the term means `v` are the products over the unread places, added up over
  the answers `v`. `answer_pattern`: each of these products is the count of a pattern of step REP41.
* `ways_patterns`: for the programs of step REP37, the source's count is a sum of counts of patterns.
-/

namespace Cleap.REP51

open KicsLean KicsLean.DecisionMap
open Cleap.REP24 (occurrences Reads)
open Cleap.REP41 (Ty Val Pat)
open Cleap.REP37 (val val_coherent)

variable {W : World}

/-! ## New entries -/

/-- `D'` gives every ID the type that `D` gives it. -/
def Ext (W : World) (D D' : DecisionMap) : Prop := ∀ {i : ID} {t : Ty .type}, typeAt W D i = some t → typeAt W D' i = some t

theorem lookup_skip {D : DecisionMap} {c i : ID} {d x : Decision} (hc : D.lookup c = none) (h : D.lookup i = some x) :
    List.lookup i ((c, d) :: D) = some x := by
  have hne : i ≠ c := fun e => by rw [e, hc] at h; cases h
  simp only [List.lookup]
  rw [beq_eq_false_iff_ne.mpr hne]; exact h

theorem ext_cons {D : DecisionMap} {c : ID} {d : Decision} (hc : D.lookup c = none) : Ext W D ((c, d) :: D) := by
  intro i
  induction i with
  | prog p => exact fun h => h
  | arg q i ih =>
    intro t h
    obtain ⟨cs, k, a, fs, h₁, h₂, h₃, h₄⟩ := typeAt_arg h
    exact typeAt_field (ih h₁) (lookup_skip hc h₂) h₃ h₄

theorem fits_ext {D D' : DecisionMap} (he : Ext W D D') {e : ID × Decision} (h : fitsB W D e = true) : fitsB W D' e = true := by
  obtain ⟨i, d⟩ := e
  cases ht : typeAt W D i with
  | none => simp only [fitsB, ht] at h; cases h
  | some t =>
    simp only [fitsB, ht] at h
    simp only [fitsB, he ht]
    cases d with
    | ctor k a => exact h
    | alias j => exact decide_eq_true (he (of_decide_eq_true h))

theorem linked_cons {D : DecisionMap} (hl : Linked W D) {e : ID × Decision} (hc : D.lookup e.1 = none) (h : fitsB W D e = true) :
    Linked W (e :: D) := fun x hx =>
  fits_ext (ext_cons hc) ((List.mem_cons.mp hx).elim (fun hx => hx ▸ h) (hl x))

theorem fits_ctor {D : DecisionMap} {i : ID} {cs : Ty .alts} {k a : Nat} (hi : typeAt W D i = some (.data cs))
    (h : (altAt cs k).map (len (k := .fields)) = some a) : fitsB W D (i, .ctor k a) = true := by
  simp only [fitsB, hi]; exact decide_eq_true h

theorem fits_alias {D : DecisionMap} {i j : ID} {t : Ty .type} (hi : typeAt W D i = some t) (hj : typeAt W D j = some t) :
    fitsB W D (i, .alias j) = true := by
  simp only [fitsB, hi]; exact decide_eq_true hj

/-! ## Representatives -/

/-- The IDs above a typed one have constructors, so only the ID itself is looked up. -/
theorem canonStep_type {D : DecisionMap} (r : ID → ID) : ∀ {i : ID} {t : Ty .type}, typeAt W D i = some t →
    canonStep D r i = canonLook D r i
  | .prog _, _, _ => rfl
  | .arg q i, _, h => by
    obtain ⟨_, _, _, _, h₁, h₂, _, _⟩ := typeAt_arg h
    show canonLook D r (.arg q (canonStep D r i)) = _
    rw [canonStep_type r h₁, show canonLook D r i = i by simp only [canonLook, h₂]]

section Map

variable {D : DecisionMap} (hl : Linked W D)
include hl

theorem canonLook_type {r : ID → ID} (hr : ∀ {j t}, typeAt W D j = some t → typeAt W D (r j) = some t) {i : ID} {t : Ty .type}
    (h : typeAt W D i = some t) : typeAt W D (canonLook D r i) = some t := by
  unfold canonLook
  split
  · next hd => exact hr (linked_alias hl h hd)
  · exact h

theorem canonF_type : ∀ (f : Nat) {i : ID} {t : Ty .type}, typeAt W D i = some t → typeAt W D (D.canonF f i) = some t
  | 0, _, _, h => h
  | f + 1, i, t, h => by
    show typeAt W D (canonStep D (D.canonF f) i) = some t
    rw [canonStep_type _ h]
    exact canonLook_type hl (canonF_type f) h

/-- **The representative of an ID has its type.** -/
theorem canon_type {i : ID} {t : Ty .type} (h : typeAt W D i = some t) : typeAt W D (D.canon i) = some t := by
  rw [canon_eq]; exact canonF_type hl _ h

/-- The fields of two IDs with one constructor have the same types. -/
theorem fields_type {i j : ID} {t : Ty .type} {k a : Nat} (hi : typeAt W D i = some t) (hj : typeAt W D j = some t)
    (di : D.lookup i = some (.ctor k a)) (dj : D.lookup j = some (.ctor k a)) {q : Nat} (hq : q < a) :
    ∃ t', typeAt W D (.arg q i) = some t' ∧ typeAt W D (.arg q j) = some t' := by
  cases t with
  | data cs =>
    obtain ⟨fs, hk, hfs⟩ := Option.map_eq_some_iff.mp (linked_ctor hl hi di)
    cases h : fieldAt fs q with
    | none => exact absurd (Nat.lt_of_lt_of_le hq (hfs ▸ field_none h)) (Nat.lt_irrefl q)
    | some t' => exact ⟨t', typeAt_field hi di hk h, typeAt_field hj dj hk h⟩

end Map

/-! ## Making two IDs equal -/

theorem aliasArgs_type {next : DecisionMap → ID → ID → Option DecisionMap}
    (hr : ∀ {D D' : DecisionMap} {i j : ID} {t : Ty .type}, Linked W D → typeAt W D i = some t → typeAt W D j = some t →
      next D i j = some D' → Linked W D' ∧ Ext W D D') {i j : ID} :
    ∀ (qs : List Nat) {D D' : DecisionMap}, Linked W D →
      (∀ q ∈ qs, ∃ t, typeAt W D (.arg q i) = some t ∧ typeAt W D (.arg q j) = some t) → aliasArgs next i j qs D = some D' →
      Linked W D' ∧ Ext W D D'
  | [], _, _, hl, _, h => by cases h; exact ⟨hl, fun h => h⟩
  | q :: qs, D, D', hl, hq, h => by
    simp only [aliasArgs] at h
    split at h
    · next D₁ h₁ =>
      obtain ⟨t, hi, hj⟩ := hq q List.mem_cons_self
      obtain ⟨hl₁, he₁⟩ := hr hl hi hj h₁
      obtain ⟨hl₂, he₂⟩ := aliasArgs_type hr qs hl₁ (fun q' h' => by
        obtain ⟨t, hi, hj⟩ := hq q' (List.mem_cons_of_mem _ h'); exact ⟨t, he₁ hi, he₁ hj⟩) h
      exact ⟨hl₂, fun h => he₂ (he₁ h)⟩
    · cases h

/-- **Making two IDs of one type equal keeps the path typed**, however deep the constructors below them are merged. -/
theorem addAlias_type : ∀ (f : Nat) {D D' : DecisionMap} {i j : ID} {t : Ty .type}, Linked W D → typeAt W D (D.canon i) = some t →
    typeAt W D (D.canon j) = some t → addAliasF f D i j = some D' → Linked W D' ∧ Ext W D D' := by
  intro f
  induction f with
  | zero => intro _ _ _ _ _ _ _ _ h; cases h
  | succ f ih =>
    intro D D' i j t hl hi hj h
    simp only [addAliasF] at h
    split at h
    · cases h; exact ⟨hl, fun h => h⟩
    · split at h
      · next hc =>
        split at h
        · cases h
        · cases h; exact ⟨linked_cons hl hc (fits_alias hi hj), ext_cons hc⟩
      · next hc _ =>
        split at h
        · cases h
        · cases h; exact ⟨linked_cons hl hc (fits_alias hj hi), ext_cons hc⟩
      · next k a k' a' di dj =>
        split at h
        · next e =>
          obtain ⟨rfl, rfl⟩ := e
          exact aliasArgs_type (fun hl hi hj h => ih hl (canon_type hl hi) (canon_type hl hj) h) _ hl
            (fun q hq => fields_type hl hi hj di dj (List.mem_range.mp hq)) h
        · cases h
      · cases h

/-! ## Terms -/

/-- The constructors that are known after a binding. -/
def know (K : DecisionMap) : ID × Decision → DecisionMap
  | (i, .ctor k a) => (i, .ctor k a) :: K
  | (_, .alias _) => K

/-- The bindings of a guard fit the types. A later one may use the constructors that the earlier ones post. -/
def BindsFit (W : World) : DecisionMap → Binds → Prop
  | _, [] => True
  | K, b :: bs => fitsB W K b = true ∧ BindsFit W (know K b) bs

/-- A choice has the arities of a type. -/
def Arities (cs : Ty .alts) (ars : List Nat) : Prop :=
  ∀ k a, nth ars k = some a → (altAt cs k).map (len (k := .fields)) = some a

/-- **The term asks only for the unknowns of `W` and what is below them, at their types.** -/
inductive Within (W : World) : DecisionMap → Bool.L → Prop
  | false {K : DecisionMap} : Within W K .false
  | true {K : DecisionMap} : Within W K .true
  | choice {K : DecisionMap} {i : ID} {cs : Ty .alts} {ars : List Nat} {alts : Nat → Bool.L} : typeAt W K i = some (.data cs) →
      Arities cs ars → (∀ k a, nth ars k = some a → Within W ((i, .ctor k a) :: K) (alts k)) → Within W K (.choice i ars alts)
  | fail {K : DecisionMap} : Within W K .fail
  | hole {K : DecisionMap} {i : ID} : typeAt W K i = some bitTy → Within W K (.hole i)
  | guard {K : DecisionMap} {g : ID} {c : Constraint} {x : Bool.L} : (∀ bs, c = .bind bs → BindsFit W K bs) → Within W K x →
      Within W K (.guard g c x)
  | cut {K : DecisionMap} : Within W K .cut

/-- The path has the constructors that a match has taken. -/
def Holds (K D : DecisionMap) : Prop := ∀ i k a, K.lookup i = some (.ctor k a) → D.decision i = some (.ctor k a)

theorem holds_cons {K D : DecisionMap} (h : Holds K D) {i : ID} {k a : Nat} (hi : D.decision i = some (.ctor k a)) :
    Holds ((i, .ctor k a) :: K) D := fun j k' a' hj => by
  simp only [DecisionMap.lookup, List.lookup] at hj
  split at hj
  · next e => cases hj; rw [eq_of_beq e]; exact hi
  · exact h j k' a' hj

section Under

variable {K D : DecisionMap} (hl : Linked W D) (hK : Holds K D)
include hl hK

/-- **What has a type for the term has the same type on the path**, at its representative. -/
theorem known_type : ∀ {i : ID} {t : Ty .type}, typeAt W K i = some t → typeAt W D (D.canon i) = some t
  | .prog _, _, h => canon_type hl (i := .prog _) h
  | .arg q i, t, h => by
    obtain ⟨cs, k, a, fs, h₁, h₂, h₃, h₄⟩ := typeAt_arg h
    rw [canon_arg]
    exact canonLook_type hl (canonF_type hl _) (typeAt_field (known_type h₁) (hK _ _ _ h₂) h₃ h₄)

theorem known_reach : ∀ {i : ID} {t : Ty .type}, typeAt W K i = some t → D.Reach [] i
  | .prog _, _, _ => trivial
  | .arg q i, t, h => by
    obtain ⟨cs, k, a, fs, h₁, h₂, h₃, h₄⟩ := typeAt_arg h
    refine ⟨known_reach h₁, .inl ⟨k, a, hK _ _ _ h₂, ?_⟩⟩
    have := linked_ctor hl (known_type hl hK h₁) (hK _ _ _ h₂)
    rw [h₃] at this
    exact Option.some.inj this ▸ field_lt h₄

theorem known_ok {b : ID × Decision} (hb : fitsB W K b = true) : D.BindOK b := by
  obtain ⟨i, d⟩ := b
  cases ht : typeAt W K i with
  | none => simp only [fitsB, ht] at hb; cases hb
  | some t =>
    refine ⟨known_reach hl hK ht, fun j e => ?_⟩
    subst e
    simp only [fitsB, ht] at hb
    exact known_reach hl hK (of_decide_eq_true hb)

theorem addBind_type {b : ID × Decision} (hb : fitsB W K b = true) {D' : DecisionMap} (h : D.addBind b = some D') : Linked W
    D' := by
  obtain ⟨i, d⟩ := b
  cases ht : typeAt W K i with
  | none => simp only [fitsB, ht] at hb; cases hb
  | some t =>
    have hi := known_type hl hK ht
    simp only [fitsB, ht] at hb
    cases d with
    | alias j => exact (addAlias_type _ hl hi (known_type hl hK (of_decide_eq_true hb)) h).1
    | ctor k a =>
      cases t with
      | data cs =>
        simp only [addBind] at h
        split at h
        · next hc => cases h; exact linked_cons hl hc (fits_ctor hi (of_decide_eq_true hb))
        · split at h
          · cases h; exact hl
          · cases h
        · cases h

end Under

theorem addBinds_type : ∀ (bs : Binds) {K D D' : DecisionMap}, D.WellScoped → Linked W D → Holds K D → BindsFit W K bs →
    D.addBinds bs = some D' → Linked W D' ∧ D'.WellScoped
  | [], _, _, _, hD, hl, _, _, h => by cases h; exact ⟨hl, hD⟩
  | b :: bs, K, D, D', hD, hl, hK, hb, h => by
    simp only [DecisionMap.addBinds] at h
    split at h
    · next D₁ h₁ =>
      have hok := known_ok hl hK hb.1
      have hD₁ := (step_spec hD hok).ws D₁ h₁
      have hK₁ : Holds K D₁ := fun i k a h => decision_extends hD hD₁ (Extends.sub (addBind_extends h₁)) (hK i k a h)
      refine addBinds_type bs hD₁ (addBind_type hl hK hb.1 h₁) ?_ hb.2 h
      obtain ⟨i, d⟩ := b
      cases d with
      | alias j => exact hK₁
      | ctor k a => exact holds_cons hK₁ (addBind_ctor_decides hD hok.1 h₁)
    · cases h

/-- A guard whose bindings are scoped is good. So `Good` only asks that a term uses what is below an ID after matching on it. -/
theorem guard_good {Γ : Scope} {bs : Binds} (h : BindsScoped Γ bs) : GuardOK Γ (.bind bs) := by
  have go : ∀ (bs : Binds) {Γ : Scope} {D : DecisionMap}, BindsScoped Γ bs → D.WellScoped → ScopeIn D Γ → D.BindsWS' bs := by
    intro bs
    induction bs with
    | nil => exact fun _ _ _ => trivial
    | cons b bs ih =>
      intro Γ D h hD hΓ
      obtain ⟨i, d⟩ := b
      have hb : D.BindOK (i, d) := ⟨InScope.reach hΓ h.1, fun j e => InScope.reach hΓ (h.2.1 j e)⟩
      refine ⟨hb, fun D₁ h₁ => ih h.2.2 ((step_spec hD hb).ws D₁ h₁) ?_⟩
      exact ScopeIn.addBinds [(i, d)] hD ⟨hb, fun _ _ => trivial⟩ hΓ (by simp only [DecisionMap.addBinds, h₁])
  exact ⟨h, fun _ e _ hD hΓ => by cases e; exact go _ h hD hΓ⟩

/-! ## The search -/

/-- What a probe hands to the search. -/
def Hands (W : World) (D : DecisionMap) : Probe Bool.L → Prop
  | .need i ars => D.lookup i = none ∧ ∃ cs, typeAt W D i = some (.data cs) ∧ Arities cs ars
  | .assume _ D' => Linked W D'
  | _ => True

theorem probe_hands {D : DecisionMap} (hD : D.WellScoped) (hl : Linked W D) {K : DecisionMap} {t : Bool.L} (ht : Within W K t) :
    Holds K D → Hands W D (Bool.L.probe D t) := by
  induction ht with
  | false | true | fail | cut => exact fun _ => trivial
  | @choice K i cs ars alts hi ha _ ih =>
    intro hK
    simp only [Bool.L.probe]
    split
    · next hc => exact ⟨hc, cs, known_type hl hK hi, ha⟩
    · next d hd =>
      cases hp : d.pick ars with
      | none => trivial
      | some k =>
        cases d with
        | alias => cases hp
        | ctor k' a =>
          simp only [Decision.pick] at hp
          split at hp
          · next hk => cases hp; exact ih _ _ hk (holds_cons hK hd)
          · cases hp
  | hole => intro _; simp only [Bool.L.probe, Bool.L.resolve]; split <;> trivial
  | @guard K g c x hc _ ih =>
    intro hK
    simp only [Bool.L.probe]
    cases hp : checkConstraint D c with
    | ok => exact ih hK
    | bad | atom => trivial
    | missing j D' =>
      cases c with
      | atom => cases hp
      | bind bs =>
        simp only [checkConstraint] at hp
        split at hp
        · cases hp
        · next D₁ h₁ =>
          have := (addBinds_type bs hD hl hK (hc bs rfl) h₁).1
          split at hp
          · cases hp
          · split at hp
            · cases hp; exact this
            · cases hp

theorem branchMaps_type {D : DecisionMap} (hl : Linked W D) {i : ID} (hc : D.lookup i = none) {cs : Ty .alts}
    (hi : typeAt W D i = some (.data cs)) : ∀ (l : List Nat) (k : Nat),
      (∀ q a, nth l q = some a → (altAt cs (k + q)).map (len (k := .fields)) = some a) → ∀ E ∈ branchMaps i D k l, Linked W E
  | [], _, _, _, h => nomatch h
  | a :: l, k, ha, E, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact linked_cons hl hc (fits_ctor hi (ha 0 a rfl))
    · exact branchMaps_type hl hc hi l (k + 1) (fun q a h => by rw [Nat.add_right_comm]; exact ha (q + 1) a h) E h

/-- **Every path in the search of a typed term fits the types**, at every depth of the search. -/
theorem linkedTree {t : Bool.L} (ht : Within W [] t) (hG : Bool.L.Good [] t) : ∀ d, ∀ D ∈ levels t d, Linked W D := by
  intro d
  induction d with
  | zero => intro D hD; cases List.mem_singleton.mp hD; exact fun _ h => nomatch h
  | succ d ih =>
    intro E hE
    obtain ⟨D, hD, hE⟩ := List.mem_flatMap.mp hE
    have hl := ih D hD
    have hp := probe_hands (REP28.levels_wellScoped (α := Bool.L) hG ⟨d, hD⟩) hl ht fun _ _ _ h => nomatch h
    change E ∈ children D (Bool.L.probe D t) at hE
    cases h : Bool.L.probe D t with
    | need i ars =>
      rw [h] at hE hp
      obtain ⟨hc, cs, hi, ha⟩ := hp
      exact branchMaps_type hl hc hi ars 0 (fun q a h => by rw [Nat.zero_add]; exact ha q a h) E hE
    | assume i D' =>
      rw [h] at hE hp
      cases List.mem_singleton.mp hE; exact hp
    | _ => rw [h] at hE; cases hE

/-! ## Counting -/

/-- The assignments under which a term means `v`, by listing. -/
def valued (W : World) (t : Bool.L) (v : Bool) : Nat :=
  (REP41.all (record W)).countP fun x => decide (Semantics.sem (val (assign x)) t = .value v)

/-- **The runtime's share**: the products over the unread places, added up over a list of answers. -/
def shares (W : World) (l : List (Answer Bool.L)) : Nat := (l.map fun a => size W a.map).sum

section Count

variable (hW : (W.map Prod.fst).Nodup) {P : Program Bool.L} {n budget : Nat} (ht : Within W [] (P n Supply.root))
  (hG : Bool.L.Good [] (P n Supply.root))
include ht hG

/-- The path of an answer is well-scoped and fits the types. -/
theorem answer_path {a : Answer Bool.L} (ha : a ∈ (searchAt P n budget).answers) : a.map.WellScoped ∧ Linked W a.map := by
  rw [(REP24.searchAt_round P n budget).1] at ha
  have h := REP24.round_nodes (P n Supply.root) budget a.map
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_reverse.mp ha))))
  exact ⟨REP28.levels_wellScoped (α := Bool.L) hG h, h.elim fun d hd => linkedTree ht hG d _ hd⟩

include hW

/-- **Each answer has a pattern.** An assignment satisfies the answer's path exactly if its values agree with the pattern, and
the runtime's share is the pattern's count. -/
theorem answer_pattern {a : Answer Bool.L} (ha : a ∈ (searchAt P n budget).answers) : ∃ f p, pattern W a.map f = some p ∧
    (∀ v, satB (val (assign v)) a.map = true ↔ p.agrees v = true) ∧
    size W a.map = (REP41.all (record W)).countP p.agrees ∧ size W a.map = REP41.share (types (leaves a.map W)) p.uses := by
  obtain ⟨hD, hl⟩ := answer_path ht hG ha
  obtain ⟨f, p, hp⟩ := pattern_total hW hD hl
  obtain ⟨_, h₂, h₃⟩ := region_eq hW hD.nodup hl hp
  exact ⟨f, p, hp, sat_iff hW hD.nodup hl hp, h₃.symm.trans h₂.symm, h₃.symm⟩

/-- **The assignments under which a term means `v` are the shares of its answers `v`**, for unknowns nested to any depth, if the
node budget sufficed. No type needs a value. -/
theorem searchAt_nested (hq : (searchAt P n budget).flags.budgetCut = false) {g : Answer Bool.L → Bool}
    (hg : Reads g (searchAt P n budget).answers) (v : Bool) :
    valued W (P n Supply.root) v = shares W (occurrences g v (searchAt P n budget).answers) := by
  refine (REP37.searchAt_family (REP41.all (record W)) (fun x => val (assign x)) (fun _ => val_coherent _) hG hq hg v).trans
    (congrArg List.sum (List.map_congr_left fun a ha => ?_))
  obtain ⟨hD, hl⟩ := answer_path ht hG (List.mem_filter.mp ha).1
  exact region_size hW hD hl

end Count

/-! ## The programs of step REP37 -/

/-- **The source's count of step REP37 is a sum of counts of patterns.** The left side is about the source, and each term on the
right is about step REP41. -/
theorem ways_patterns {Δ : List REP37.Kind} {p : REP37.Src Δ 0} (hS : p.settled = true) {n budget : Nat}
    (hq : (searchAt p.run (n + 1) budget).flags.budgetCut = false) (v : Bool) :
    p.ways v = shares (nest (REP37.world .top 0 Δ)) (occurrences REP31.bit v (searchAt p.run (n + 1) budget).answers) ∧
    ∀ a ∈ (searchAt p.run (n + 1) budget).answers, ∃ f P, pattern (nest (REP37.world .top 0 Δ)) a.map f = some P ∧
      size (nest (REP37.world .top 0 Δ)) a.map = (REP41.all (record (nest (REP37.world .top 0 Δ)))).countP P.agrees := by
  have hW := REP37.world_nodup .top Δ 0
  have path : ∀ a ∈ (searchAt p.run (n + 1) budget).answers, a.map.WellScoped ∧ REP37.Linked (REP37.world .top 0 Δ) a.map := by
    intro a ha
    rw [(REP24.searchAt_round p.run (n + 1) budget).1] at ha
    have h := REP24.round_nodes (p.run (n + 1) Supply.root) budget a.map
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_reverse.mp ha))))
    exact ⟨REP28.levels_wellScoped (α := Bool.L) (REP37.lift_good (n + 1) p fun x => nomatch x) h,
      h.elim fun d hd => REP37.lift_linked p (n + 1) d _ hd⟩
  constructor
  · refine (REP37.count_ways hS hq v).trans (congrArg List.sum (List.map_congr_left fun a ha => ?_))
    exact share_nest hW (path a (List.mem_filter.mp ha).1).2
  · intro a ha
    obtain ⟨f, P, hP, _, h, _⟩ := share_pattern hW (path a ha).1 (path a ha).2
    exact ⟨f, P, hP, (share_nest hW (path a ha).2).symm.trans h⟩

end Cleap.REP51
