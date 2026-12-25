import Cleap.Bridge.REP28Runtime
import KicsLean.Goodness
import KicsLean.Transport
library_module bridge

/-!
# Cleap.Bridge.REP31Linked: terms whose search tree is linked, whatever the fuel (step REP31)

doc/TASK-LEAN-AFTER-625.md, "REP31"; doc/DESIGN.md D24, Q22. Step REP28 counts assignments by the paths of a search under the
premise `LinkedTree`: every map of the tree has only decisions and equalities of the world's choices. It computed the premise
for one program and one fuel at a time. This module replaces the tree by the term.

* `Within W t` reads the term `t` alone: each choice is a choice of the world `W` with its number of alternatives and no
  arguments, each unknown is a bit of `W`, and each guard posts tests and equalities of choices of `W`.
* **`linkedTree_of_within`**: such a term has a linked tree. No bound on the depth, no node budget, no goodness.
* The premises on the world are two: one entry for each ID (`Nodup`), and no ID that is an argument of another (`Roots`).
* `test`, `ensure.L` and `=:=` keep `Within` at every fuel. So a translation that uses only these needs one induction over its
  source, which is `Cleap.Bridge.REP31Source`.
-/

namespace Cleap.REP31

open KicsLean Cleap.REP24 Cleap.REP28

/-! ## The world -/

/-- No ID of the world is an argument of another one. -/
def Roots (W : World) : Prop := ∀ e ∈ W, ∃ p, e.1 = .prog p

/-- An ID has one number of alternatives. -/
theorem size_unique {i : ID} {n m : Nat} : ∀ {W : World}, (W.map Prod.fst).Nodup → (i, n) ∈ W → (i, m) ∈ W → n = m
  | [], _, h, _ => nomatch h
  | e :: W, hW, h, h' => by
    rw [List.map_cons, List.nodup_cons] at hW
    rcases List.mem_cons.mp h with e₁ | h₁ <;> rcases List.mem_cons.mp h' with e₂ | h₂
    · exact congrArg Prod.snd (e₁.trans e₂.symm)
    · exact (hW.1 (e₁ ▸ List.mem_map_of_mem (f := Prod.fst) (a := (i, m)) h₂)).elim
    · exact (hW.1 (e₂ ▸ List.mem_map_of_mem (f := Prod.fst) (a := (i, n)) h₁)).elim
    · exact size_unique hW.2 h₁ h₂

theorem linked_nil (W : World) : Linked W [] := fun _ h => nomatch h

theorem linked_cons {W : World} {e : ID × Decision} {D : DecisionMap} (h : Linked W [e]) (hD : Linked W D) :
    Linked W (e :: D) := fun x hx =>
  (List.mem_cons.mp hx).elim (fun hx => h x (hx ▸ List.mem_singleton_self _)) (hD x)

theorem linked_test {W : World} {i : ID} {n k : Nat} (hi : (i, n) ∈ W) (hk : k < n) : Linked W [(i, .ctor k 0)] :=
  fun _ hx => List.mem_singleton.mp hx ▸ .inl ⟨k, n, rfl, hi, hk⟩

theorem linked_equal {W : World} {i j : ID} {n : Nat} (hi : (i, n) ∈ W) (hj : (j, n) ∈ W) : Linked W [(i, .alias j)] :=
  fun _ hx => List.mem_singleton.mp hx ▸ .inr ⟨j, n, rfl, hi, hj⟩

theorem linked_reverse {W : World} {D : DecisionMap} (h : Linked W D) : Linked W D.reverse :=
  fun e he => h e (List.mem_reverse.mp he)

/-- REP28's check is exact, so a map that fails it is not linked. -/
theorem linkedB_of_linked {W : World} {D : DecisionMap} (h : Linked W D) : linkedB W D = true := by
  refine List.all_eq_true.mpr fun ⟨i, d⟩ he => ?_
  rcases h _ he with ⟨k, n, e, hi, hk⟩ | ⟨j, n, e, hi, hj⟩
  · dsimp only at e hi ⊢
    subst e
    exact List.any_eq_true.mpr ⟨_, hi, Bool.and_eq_true _ _ ▸ ⟨beq_self_eq_true i, decide_eq_true hk⟩⟩
  · dsimp only at e hi ⊢
    subst e
    exact List.any_eq_true.mpr ⟨_, hi, Bool.and_eq_true _ _ ▸ ⟨beq_self_eq_true i,
      List.any_eq_true.mpr ⟨_, hj, Bool.and_eq_true _ _ ▸ ⟨beq_self_eq_true j, Nat.beq_refl n⟩⟩⟩⟩

/-- One bad map refutes the premise. -/
theorem not_linkedTree {α : Type} [Normalize α] {W : World} {t : α} {d : Nat} {D : DecisionMap} (hD : D ∈ levels t d)
    (h : linkedB W D = false) : ¬ LinkedTree W t := fun hL => by
  rw [linkedB_of_linked (hL d D hD)] at h; cases h

/-! ## One step of the runtime's map keeps it linked -/

section Map

variable {W : World} (hW : (W.map Prod.fst).Nodup) (hR : Roots W) {D : DecisionMap} (hD : Linked W D)
include hW hR hD

/-- **A choice's representative is a choice of the world with as many alternatives.** -/
theorem canon_in {i : ID} {n : Nat} (hi : (i, n) ∈ W) : (D.canon i, n) ∈ W := by
  have go : ∀ (f : Nat) {i : ID} {n : Nat}, (i, n) ∈ W → (D.canonF f i, n) ∈ W := by
    intro f
    induction f with
    | zero => intro i n hi; exact hi
    | succ f ih =>
      intro i n hi
      obtain ⟨p, rfl⟩ := hR _ hi
      show (DecisionMap.canonLook D (D.canonF f) (.prog p), n) ∈ W
      unfold DecisionMap.canonLook
      split
      · rename_i j hj
        rcases hD _ (DecisionMap.lookup_mem hj) with ⟨_, _, e, _⟩ | ⟨j', m, e, hp, hj'⟩
        · cases e
        · cases e
          exact ih (size_unique hW hi hp ▸ hj')
      · exact hi
  unfold DecisionMap.canon
  split
  · exact go _ hi
  · exact hi

theorem addAlias_linked {f : Nat} {i j : ID} {n : Nat} (hi : (i, n) ∈ W) (hj : (j, n) ∈ W) {D' : DecisionMap}
    (h : DecisionMap.addAliasF f D i j = some D') : Linked W D' := by
  have ci := canon_in hW hR hD hi
  have cj := canon_in hW hR hD hj
  cases f with
  | zero => cases h
  | succ f =>
    simp only [DecisionMap.addAliasF] at h
    split at h
    · cases h; exact hD
    · split at h
      · split at h
        · cases h
        · cases h; exact linked_cons (linked_equal ci cj) hD
      · split at h
        · cases h
        · cases h; exact linked_cons (linked_equal cj ci) hD
      · rename_i k a k' a' hl _
        split at h
        · rcases hD _ (DecisionMap.lookup_mem hl) with ⟨_, _, e, _⟩ | ⟨_, _, e, _⟩
          · cases e
            cases h; exact hD
          · cases e
        · cases h
      · cases h

theorem addBind_linked {b : ID × Decision} (hb : Linked W [b]) {D' : DecisionMap} (h : D.addBind b = some D') :
    Linked W D' := by
  obtain ⟨i, d⟩ := b
  rcases hb _ (List.mem_singleton_self _) with ⟨k, n, e, hi, hk⟩ | ⟨j, n, e, hi, hj⟩
  · dsimp only at e hi
    subst e
    simp only [DecisionMap.addBind] at h
    split at h
    · cases h; exact linked_cons (linked_test (canon_in hW hR hD hi) hk) hD
    · split at h
      · cases h; exact hD
      · cases h
    · cases h
  · dsimp only at e hi
    subst e
    exact addAlias_linked hW hR hD hi hj h

omit hD in
theorem addBinds_linked : ∀ (bs : Binds) {D D' : DecisionMap}, Linked W D → Linked W bs → D.addBinds bs = some D' →
    Linked W D'
  | [], _, _, hD, _, h => by cases h; exact hD
  | b :: bs, D, D', hD, hb, h => by
    simp only [DecisionMap.addBinds] at h
    split at h
    · rename_i D₁ h₁
      refine addBinds_linked bs (addBind_linked hW hR hD (fun e he => hb e ?_) h₁)
        (fun e he => hb e (List.mem_cons_of_mem _ he)) h
      exact List.mem_singleton.mp he ▸ List.mem_cons_self
    · cases h

theorem missing_linked {bs : Binds} (hb : Linked W bs) {i : ID} {D' : DecisionMap}
    (h : checkConstraint D (.bind bs) = .missing i D') : Linked W D' := by
  simp only [checkConstraint] at h
  split at h
  · cases h
  · rename_i D₁ h₁
    have := addBinds_linked hW hR bs hD hb h₁
    split at h
    · cases h
    · split at h
      · cases h; exact this
      · cases h

end Map

/-! ## Terms within a world -/

/-- **The term asks only for the choices of `W`.** Each choice has the number of alternatives that `W` gives it, and none has
arguments. An unknown is a bit of `W`. A guard posts tests and equalities of choices of `W`; an atom posts nothing in this
search, which cuts there. -/
inductive Within (W : World) : Bool.L → Prop
  | false : Within W .false
  | true : Within W .true
  | choice {i : ID} {n : Nat} {alts : Nat → Bool.L} : (i, n) ∈ W → (∀ k, k < n → Within W (alts k)) →
      Within W (.choice i (List.replicate n 0) alts)
  | fail : Within W .fail
  | hole {i : ID} : (i, 2) ∈ W → Within W (.hole i)
  | guard {g : ID} {c : Constraint} {x : Bool.L} : (∀ bs, c = .bind bs → Linked W bs) → Within W x → Within W (.guard g c x)
  | cut : Within W .cut

theorem nth_replicate : ∀ {n k a : Nat}, nth (List.replicate n 0) k = some a → k < n ∧ a = 0
  | 0, _, _, h => nomatch h
  | _ + 1, 0, _, h => by cases h; exact ⟨Nat.succ_pos _, rfl⟩
  | _ + 1, _ + 1, _, h => have ⟨h, e⟩ := nth_replicate (by exact h); ⟨Nat.succ_lt_succ h, e⟩

/-- What a probe hands to the search: a choice of the world, or a linked map. -/
def Hands (W : World) : Probe Bool.L → Prop
  | .need i ars => ∃ n, (i, n) ∈ W ∧ ars = List.replicate n 0
  | .assume _ D' => Linked W D'
  | _ => True

theorem branchMaps_linked {W : World} {i : ID} {n : Nat} (hi : (i, n) ∈ W) {D : DecisionMap} (hD : Linked W D) :
    ∀ m k, k + m = n → ∀ E ∈ branchMaps i D k (List.replicate m 0), Linked W E
  | 0, _, _, _, h => nomatch h
  | m + 1, k, e, E, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact linked_cons (linked_test hi (e ▸ Nat.lt_add_of_pos_right (Nat.succ_pos m))) hD
    · exact branchMaps_linked hi hD m (k + 1) (by rw [← e, Nat.add_assoc, Nat.add_comm 1]) E h

section Tree

variable {W : World} (hW : (W.map Prod.fst).Nodup) (hR : Roots W)
include hW hR

theorem probe_hands {D : DecisionMap} (hD : Linked W D) {t : Bool.L} (ht : Within W t) : Hands W (Bool.L.probe D t) := by
  induction ht with
  | false | true | fail | cut => trivial
  | @choice i n alts hi _ ih =>
    simp only [Bool.L.probe]
    split
    · exact ⟨n, canon_in hW hR hD hi, rfl⟩
    · rename_i d _
      cases hp : d.pick (List.replicate n 0) with
      | none => trivial
      | some k =>
        refine ih k ?_
        cases d with
        | alias => cases hp
        | ctor k' a =>
          simp only [Decision.pick] at hp
          split at hp
          · cases hp; exact (nth_replicate (by assumption)).1
          · cases hp
  | hole => simp only [Bool.L.probe, Bool.L.resolve]; split <;> trivial
  | @guard g c x hc _ ih =>
    simp only [Bool.L.probe]
    cases hp : checkConstraint D c with
    | ok => exact ih
    | bad | atom => trivial
    | missing j D' =>
      cases c with
      | bind bs => exact missing_linked hW hR hD (hc bs rfl) hp
      | atom => cases hp

/-- **Every node of the tree is linked**, at every depth. The term may come from any fuel. -/
theorem linkedTree_of_within {t : Bool.L} (ht : Within W t) : LinkedTree W t := by
  intro d
  induction d with
  | zero => intro D hD; cases List.mem_singleton.mp hD; exact linked_nil W
  | succ d ih =>
    intro E hE
    obtain ⟨D, hD, hE⟩ := List.mem_flatMap.mp hE
    have hD := ih D hD
    have hp := probe_hands hW hR hD ht
    change E ∈ children D (Bool.L.probe D t) at hE
    cases h : Bool.L.probe D t with
    | need i ars =>
      rw [h] at hE hp
      obtain ⟨n, hi, rfl⟩ := hp
      exact branchMaps_linked hi hD n 0 (Nat.zero_add n) E hE
    | assume i D' =>
      rw [h] at hE hp
      cases List.mem_singleton.mp hE; exact hp
    | _ => rw [h] at hE; cases hE

end Tree

/-- **A lifted type of the generator**: its probe is that of the reference term, so its tree is the reference's. -/
theorem linkedTree_ref {α : Type} (I : RefMaps α Bool.L) {W : World} {t : α} (h : LinkedTree W (I.toRef t)) :
    @LinkedTree α (Transport.normalize I) W t := by
  have : ∀ d, @levels α (Transport.normalize I) t d = levels (I.toRef t) d := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      show (@levels α (Transport.normalize I) t d).flatMap _ = (levels (I.toRef t) d).flatMap _
      rw [ih]
      exact congrArg (fun f => List.flatMap f _) (funext fun D => Transport.children_map D I.ofRef _)
  intro d D hD
  exact h d D (this d ▸ hD)

/-! ## The operations of the translation -/

/-- The body of a match on a bit: `t` for `true`, `f` for `false`, and `k` for an unknown that was narrowed. -/
def test.G (t f : Bool.L) (k : Bool.L → Bool.L) : Bool.L → Bool.L
  | .false => f
  | .true => t
  | .choice i ars alts => .choice i ars fun q => test.G t f k (alts q)
  | .fail => .fail
  | .hole i => Bool.L.narrow i k
  | .guard g c x => .guard g c (test.G t f k x)
  | .cut => .cut

/-- **`match x with | true => t | false => f`**, lifted as the generator lifts it. Without fuel an unknown is cut. -/
def test (t f : Bool.L) : Nat → Bool.L → Bool.L
  | 0 => test.G t f cutK
  | n + 1 => test.G t f (test t f n)

/-- The library's `b &> x` is the match that fails for `false`. -/
theorem ensure_eq (x : Bool.L) : ∀ (n : Nat) (b : Bool.L), ensure.L n b x = test x .fail n b := by
  have body : ∀ (k k' : Bool.L → Bool.L), (∀ b, k b = k' b) → ∀ b, ensure.G x k b = test.G x .fail k' b := by
    intro k k' hk b
    induction b with
    | false | true | fail | cut => rfl
    | choice i ars alts ih => exact congrArg (Bool.L.choice i ars) (funext ih)
    | hole i => exact congrArg (Bool.L.narrow i) (funext hk)
    | guard g c b ih => exact congrArg (Bool.L.guard g c) ih
  intro n
  induction n with
  | zero => exact body _ _ fun _ => rfl
  | succ n ih => exact body _ _ ih

section Within

variable {W : World}

theorem narrow_within {i : ID} (hi : (i, 2) ∈ W) {k : Bool.L → Bool.L} (h₀ : Within W (k .false)) (h₁ : Within W (k .true)) :
    Within W (Bool.L.narrow i k) :=
  .choice (n := 2) hi fun q hq => match q, hq with
    | 0, _ => h₀
    | 1, _ => h₁

theorem testG_within {t f : Bool.L} {k : Bool.L → Bool.L} (ht : Within W t) (hf : Within W f) (h₀ : Within W (k .false))
    (h₁ : Within W (k .true)) {x : Bool.L} (hx : Within W x) : Within W (test.G t f k x) := by
  induction hx with
  | false => exact hf
  | true => exact ht
  | choice hi _ ih => exact .choice hi ih
  | fail => exact .fail
  | hole hi => exact narrow_within hi h₀ h₁
  | guard hc _ ih => exact .guard hc ih
  | cut => exact .cut

/-- **A match stays within the world, at every fuel.** -/
theorem test_within {t f : Bool.L} (ht : Within W t) (hf : Within W f) : ∀ (n : Nat) {x : Bool.L}, Within W x →
    Within W (test t f n x)
  | 0, _, hx => testG_within ht hf .cut .cut hx
  | n + 1, _, hx => testG_within ht hf (test_within ht hf n .false) (test_within ht hf n .true) hx

theorem ensure_within {b x : Bool.L} (hb : Within W b) (hx : Within W x) (n : Nat) : Within W (ensure.L n b x) := by
  rw [ensure_eq]; exact test_within hx .fail n hb

/-- **`=:=` stays within the world**: it posts an equality of two bits, or a test of one. -/
theorem unify_within {a b : Bool.L} (ha : Within W a) (hb : Within W b) (s : Supply) : Within W (unify s a b) := by
  have done : ∀ {bs : Binds}, Linked W bs → Within W (unify.done s.id bs) := fun {bs} h => by
    cases bs with
    | nil => exact .true
    | cons e bs => exact .guard (fun _ e' => by cases e'; exact linked_reverse h) .true
  have const : ∀ {c : Nat}, c < 2 → Within W (Bool.L.unifyConst c b [] (unify.done s.id)) := fun {c} hc => by
    induction hb with
    | false | true => simp only [Bool.L.unifyConst]; split <;> first | exact .true | exact .fail
    | choice hi _ ih => exact .choice hi ih
    | fail => exact .fail
    | hole hi => exact done (linked_test hi hc)
    | guard hc' _ ih => exact .guard hc' ih
    | cut => exact .cut
  show Within W (Bool.L.unifyK a b [] (unify.done s.id))
  induction ha with
  | false => exact const (Nat.succ_pos 1)
  | true => exact const (Nat.lt_succ_self 1)
  | choice hi _ ih => exact .choice hi ih
  | fail => exact .fail
  | @hole i hi =>
    show Within W (Bool.L.bindK i b [] (unify.done s.id))
    clear const
    induction hb with
    | false => exact done (linked_test hi (Nat.succ_pos 1))
    | true => exact done (linked_test hi (Nat.lt_succ_self 1))
    | choice hj _ ih => exact .choice hj ih
    | fail => exact .fail
    | hole hj => simp only [Bool.L.bindK]; split <;> first | exact .true | exact done (linked_equal hi hj)
    | guard hc _ ih => exact .guard hc ih
    | cut => exact .cut
  | guard hc _ ih => exact .guard hc ih
  | cut => exact .cut

end Within

/-! ## Answers that are bits -/

/-- **No unknown is returned**: the term has no unknown in the position of its result. -/
inductive Settled : Bool.L → Prop
  | false : Settled .false
  | true : Settled .true
  | choice {i : ID} {ars : List Nat} {alts : Nat → Bool.L} : (∀ k, Settled (alts k)) → Settled (.choice i ars alts)
  | fail : Settled .fail
  | guard {g : ID} {c : Constraint} {x : Bool.L} : Settled x → Settled (.guard g c x)
  | cut : Settled .cut

/-- The bit of an answer. An open answer reads as `false`, wrongly: hence the premise `Reads`. -/
def bit (a : Answer Bool.L) : Bool := match a.value with
  | .true => true
  | _ => false

theorem probe_settled {D : DecisionMap} {t v : Bool.L} (ht : Settled t) (h : Bool.L.probe D t = .value v) :
    v = .false ∨ v = .true := by
  induction ht with
  | false => cases h; exact .inl rfl
  | true => cases h; exact .inr rfl
  | choice _ ih =>
    simp only [Bool.L.probe] at h
    split at h
    · cases h
    · split at h
      · exact ih _ h
      · cases h
  | fail | cut => cases h
  | guard _ ih =>
    simp only [Bool.L.probe] at h
    split at h
    · exact ih h
    all_goals cases h

/-- **The reader premise**: the answers of a settled term are bits, in every round. -/
theorem reads_of_settled {t : Bool.L} (ht : Settled t) (budget : Nat) : Reads bit (round t budget).1.answers := by
  rintro ⟨v, D⟩ ha σ
  rcases probe_settled ht ((round_honest t budget).answers _ ha) with rfl | rfl <;> rfl

theorem narrow_settled {i : ID} {k : Bool.L → Bool.L} (h₀ : Settled (k .false)) (h₁ : Settled (k .true)) :
    Settled (Bool.L.narrow i k) :=
  .choice fun
    | 0 => h₀
    | 1 => h₁
    | _ + 2 => .fail

/-- A match returns no unknown if its branches don't. The bit that it reads may be unknown. -/
theorem test_settled {t f : Bool.L} (ht : Settled t) (hf : Settled f) : ∀ (n : Nat) (x : Bool.L), Settled (test t f n x) := by
  have body : ∀ {k : Bool.L → Bool.L}, Settled (k .false) → Settled (k .true) → ∀ x, Settled (test.G t f k x) := by
    intro k h₀ h₁ x
    induction x with
    | false => exact hf
    | true => exact ht
    | choice _ _ _ ih => exact .choice ih
    | fail => exact .fail
    | hole => exact narrow_settled h₀ h₁
    | guard _ _ _ ih => exact .guard ih
    | cut => exact .cut
  intro n
  induction n with
  | zero => exact body .cut .cut
  | succ n ih => exact body (ih _) (ih _)

theorem ensure_settled {x : Bool.L} (hx : Settled x) (n : Nat) (b : Bool.L) : Settled (ensure.L n b x) := by
  rw [ensure_eq]; exact test_settled hx .fail n b

theorem unify_settled (s : Supply) (a b : Bool.L) : Settled (unify s a b) := by
  have done : ∀ bs : Binds, Settled (unify.done s.id bs)
    | [] => .true
    | _ :: _ => .guard .true
  have const : ∀ c, Settled (Bool.L.unifyConst c b [] (unify.done s.id)) := fun c => by
    induction b with
    | false | true => simp only [Bool.L.unifyConst]; split <;> first | exact .true | exact .fail
    | choice _ _ _ ih => exact .choice ih
    | fail => exact .fail
    | hole => exact done _
    | guard _ _ _ ih => exact .guard ih
    | cut => exact .cut
  show Settled (Bool.L.unifyK a b [] (unify.done s.id))
  induction a with
  | false | true => exact const _
  | choice _ _ _ ih => exact .choice ih
  | fail => exact .fail
  | hole i =>
    show Settled (Bool.L.bindK i b [] (unify.done s.id))
    clear const
    induction b with
    | false | true => exact done _
    | choice _ _ _ ih => exact .choice ih
    | fail => exact .fail
    | hole => simp only [Bool.L.bindK]; split <;> exact done _
    | guard _ _ _ ih => exact .guard ih
    | cut => exact .cut
  | guard _ _ _ ih => exact .guard ih
  | cut => exact .cut

/-! ## Goodness of a match -/

theorem testG_good {t f : Bool.L} {k : Bool.L → Bool.L}
    (h₀ : ∀ Γ, Bool.L.Good Γ (k .false)) (h₁ : ∀ Γ, Bool.L.Good Γ (k .true)) {Γ : Scope} {x : Bool.L} (hx : Bool.L.Good Γ x)
    (ht : Bool.L.Good Γ t) (hf : Bool.L.Good Γ f) : Bool.L.Good Γ (test.G t f k x) := by
  induction hx with
  | false => exact hf
  | true => exact ht
  | choice hi _ ih => exact .choice hi fun q a hq => ih q a hq (ht.mono (.choice _ _)) (hf.mono (.choice _ _))
  | fail => exact .fail
  | hole hi =>
    refine .choice hi fun q a hq => ?_
    match q with
    | 0 => exact h₀ _
    | 1 => exact h₁ _
    | _ + 2 => cases hq
  | guard hc _ ih => exact .guard hc (ih ht hf)
  | cut => exact .cut

/-- **A match of good terms is good.** The branches are good in every scope, as closed programs are. -/
theorem test_good {t f : Bool.L} (ht : ∀ Γ, Bool.L.Good Γ t) (hf : ∀ Γ, Bool.L.Good Γ f) : ∀ (n : Nat) {Γ : Scope} {x : Bool.L},
    Bool.L.Good Γ x → Bool.L.Good Γ (test t f n x)
  | 0, _, _, hx => testG_good (fun _ => .cut) (fun _ => .cut) hx (ht _) (hf _)
  | n + 1, _, _, hx => testG_good (fun _ => test_good ht hf n .false) (fun _ => test_good ht hf n .true) hx (ht _) (hf _)

end Cleap.REP31
