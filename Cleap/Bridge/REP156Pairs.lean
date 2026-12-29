import Cleap.Bridge.REP144Runs

/-!
# Cleap.Bridge.REP156Pairs: generated queries with unknown pairs, and their typed texts (step REP156, an experiment)

doc/TASK-LEAN-AFTER-1314.md, "REP156"; doc/DESIGN.md D23, D24, Q22; doc/reports/REPORT-REP156.md. Step REP144 lists the failing
paths of a typed text of step REP77. That the generator's program of a query with an unknown pair follows such a text was only
counted there. Here it is proved.

* `Query Γ`: a query over unknown bits and pairs of bits (`Γ` may have more unknowns that it doesn't use). It has projections
  (`p.1`, `p.2`), matches on a bit, a match on a pair, `(a =:= b) &> q` and `(a =:= true) &> q`.
* `Query.eval`: what it means, with no search in it. `Query.src`: its typed text. **`src_eval`**: they agree.
* **`Query.run`**: the generator's term, with the generator's labels. The unknowns have the first ones, in their order. Then each
  equality gets one, and in a match the branch for `false` comes first. A projection has none.
* **The generator's fuel** is only spent at a match, and each branch gets all of it. So the term knows only whether there is any
  (`live`): with none each match is cut, and with 1 nothing is.
* `run_good`, `run_within`, `run_settled`, `run_approx`: the premises about terms. **`run_sem`**: the term means what the query
  means, or `cut` without fuel.

`Cleap/Bridge/REP156Runs.lean` has the generated programs. **No command, rule or table reads this module.**
-/

namespace Cleap.REP156

open KicsLean Cleap.REP51
open Cleap.REP41 (Ty Val Var Env Kind)
open Cleap.REP77 (Ctx Src Locs Gives)
open Cleap.REP31 (Settled)

/-- The search tree of a bit, without evidence. -/
abbrev Ref := KicsLean.Bool.L

/-! ## The queries -/

/-- A pair of bits. -/
abbrev pairTy : Ty .type := .data (.alt (.field bitTy (.field bitTy .nil)) .none)

/-- A bit that a query can look at: an unknown bit, or a projection of an unknown pair. -/
inductive Place (Γ : Ctx) : Type
  | bit (x : Var Γ bitTy)
  | fst (x : Var Γ pairTy)
  | snd (x : Var Γ pairTy)

/-- **A query that gives a bit.** -/
inductive Query : Ctx → Type
  | ret {Γ : Ctx} (b : Bool) : Query Γ
  | fail {Γ : Ctx} : Query Γ
  /-- `match a with | true => t | false => f`. With `fail` for `f` it is `a &> t`. -/
  | test {Γ : Ctx} (a : Place Γ) (t f : Query Γ) : Query Γ
  /-- `(a =:= b) &> q`. -/
  | same {Γ : Ctx} (a b : Place Γ) (q : Query Γ) : Query Γ
  /-- `(a =:= true) &> q` or `(a =:= false) &> q`. -/
  | is {Γ : Ctx} (a : Place Γ) (b : Bool) (q : Query Γ) : Query Γ
  /-- `match x with | (a, b) => q`. In `q` the bits `a` and `b` are the first two names. -/
  | split {Γ : Ctx} (x : Var Γ pairTy) (q : Query (bitTy :: bitTy :: Γ)) : Query Γ

/-! ### What a query means -/

/-- A value of the type of bits as a bit. -/
def asBit : Val bitTy → Bool
  | .con (.here _) => false
  | .con (.there _) => true

/-- The two bits of a pair. -/
def parts : Val pairTy → Val bitTy × Val bitTy
  | .con (.here (.pair a (.pair b _))) => (a, b)

/-- The value of a place. -/
def Place.get {Γ : Ctx} (ρ : Env Γ) : Place Γ → Val bitTy
  | .bit x => ρ.get x
  | .fst x => (parts (ρ.get x)).1
  | .snd x => (parts (ρ.get x)).2

/-- **The meaning of a query**, for values of the unknowns. -/
def Query.eval : {Γ : Ctx} → Query Γ → Env Γ → Option Bool
  | _, .ret b, _ => some b
  | _, .fail, _ => none
  | _, .test a t f, ρ => if asBit (a.get ρ) then t.eval ρ else f.eval ρ
  | _, .same a b q, ρ => if asBit (a.get ρ) = asBit (b.get ρ) then q.eval ρ else none
  | _, .is a b q, ρ => if asBit (a.get ρ) = b then q.eval ρ else none
  | _, .split x q, ρ => q.eval (.cons (parts (ρ.get x)).1 (.cons (parts (ρ.get x)).2 ρ))

/-! ## The typed text -/

/-- Each name of `Γ` as a name of `Δ`. -/
abbrev Ren (Γ Δ : Ctx) := {t : Ty .type} → Var Γ t → Var Δ t

/-- One more name, that stays. -/
def lift {Γ Δ : Ctx} (e : Ren Γ Δ) {u : Ty .type} : Ren (u :: Γ) (u :: Δ)
  | _, .z => .z
  | _, .s y => .s (e y)

/-- **A text that looks at a place**: a projection opens the pair, so `k` gets more names, the old ones moved, and the bit. -/
def look {Γ Δ : Ctx} (e : Ren Γ Δ) (a : Place Γ) (k : (Δ' : Ctx) → Ren Δ Δ' → Var Δ' bitTy → Src Δ' none) : Src Δ none :=
  match a with
  | .bit x => k Δ (fun y => y) (e x)
  | .fst x => .case (e x) (.arm (fs := .field bitTy (.field bitTy .nil)) (k (bitTy :: bitTy :: Δ) (fun y => .s (.s y)) .z) .done)
  | .snd x => .case (e x) (.arm (fs := .field bitTy (.field bitTy .nil))
      (k (bitTy :: bitTy :: Δ) (fun y => .s (.s y)) (.s .z)) .done)

/-- A match on a bit in the text. -/
def onBit {Γ : Ctx} (x : Var Γ bitTy) (f t : Src Γ none) : Src Γ none :=
  .case x (.arm (fs := .nil) f (.arm (fs := .nil) t .done))

/-- **The text of a query**, in the language of step REP77. -/
def Query.text : {Γ Δ : Ctx} → Ren Γ Δ → Query Γ → Src Δ none
  | _, _, _, .ret b => .ret b
  | _, _, _, .fail => .fail
  | _, _, e, .test a t f => look e a fun _ w x => onBit x (f.text fun y => w (e y)) (t.text fun y => w (e y))
  | _, _, e, .same a b q => look e a fun _ w x => look (fun y => w (e y)) b fun _ w' x' =>
      .same (w' x) x' (q.text fun y => w' (w (e y)))
  | _, _, e, .is a true q => look e a fun _ w x => onBit x .fail (q.text fun y => w (e y))
  | _, _, e, .is a false q => look e a fun _ w x => onBit x (q.text fun y => w (e y)) .fail
  | _, _, e, .split x q => .case (e x) (.arm (fs := .field bitTy (.field bitTy .nil))
      (q.text (lift (lift e))) .done)

def Query.src {Γ : Ctx} (q : Query Γ) : Src Γ none := q.text fun x => x

/-- The names keep their values. -/
def Same {Γ Δ : Ctx} (e : Ren Γ Δ) (ρ : Env Γ) (δ : Env Δ) : Prop := ∀ {t : Ty .type} (x : Var Γ t), δ.get (e x) = ρ.get x

theorem same_lift {Γ Δ : Ctx} {e : Ren Γ Δ} {ρ : Env Γ} {δ : Env Δ} {u : Ty .type} (v : Val u) (h : Same e ρ δ) :
    Same (lift e) (.cons v ρ) (.cons v δ)
  | _, .z => rfl
  | _, .s y => h y

theorem look_eval {Γ Δ : Ctx} {e : Ren Γ Δ} {ρ : Env Γ} {δ : Env Δ} (h : Same e ρ δ) (a : Place Γ)
    {k : (Δ' : Ctx) → Ren Δ Δ' → Var Δ' bitTy → Src Δ' none} {r : Option Bool}
    (hk : ∀ Δ' (w : Ren Δ Δ') (x : Var Δ' bitTy) (δ' : Env Δ'), Same w δ δ' → δ'.get x = a.get ρ → (k Δ' w x).eval δ' = r) :
    (look e a k).eval δ = r := by
  cases a with
  | bit x => exact hk _ _ _ δ (fun _ => rfl) (h x)
  | fst x | snd x =>
    simp only [look, Src.eval, h x]
    simp only [Place.get] at hk
    cases hv : ρ.get x with
    | con v => cases v with
      | here v => cases v with
        | pair a v => cases v with
          | pair b v => cases v; rw [hv] at hk; exact hk _ _ _ (.cons a (.cons b δ)) (fun _ => rfl) rfl
      | there v => cases v

theorem onBit_eval {Γ : Ctx} (x : Var Γ bitTy) (f t : Src Γ none) (ρ : Env Γ) :
    (onBit x f t).eval ρ = if asBit (ρ.get x) then t.eval ρ else f.eval ρ := by
  simp only [onBit, Src.eval]
  match ρ.get x with
  | .con (.here .unit) => rfl
  | .con (.there (.here .unit)) => rfl

theorem asBit_inj : ∀ {v w : Val bitTy}, asBit v = asBit w → v = w
  | .con (.here .unit), .con (.here .unit), _ => rfl
  | .con (.there (.here .unit)), .con (.there (.here .unit)), _ => rfl
  | .con (.here _), .con (.there _), h => nomatch h
  | .con (.there _), .con (.here _), h => nomatch h

theorem same_bits (v w : Val bitTy) : REP41.same v w = decide (asBit v = asBit w) := by
  rw [Bool.eq_iff_iff, REP41.same_iff, decide_eq_true_iff]
  exact ⟨fun h => by rw [h], asBit_inj⟩

/-- **The text says what the query means.** -/
theorem text_eval : ∀ {Γ Δ : Ctx} (q : Query Γ) {e : Ren Γ Δ} {ρ : Env Γ} {δ : Env Δ}, Same e ρ δ → (q.text e).eval δ = q.eval ρ
  | _, _, .ret _, _, _, _, _ => rfl
  | _, _, .fail, _, _, _, _ => rfl
  | _, _, .test a t f, _, ρ, _, h => look_eval h a fun _ w x δ' hw hx => by
    rw [onBit_eval, hx, text_eval t fun y => (hw _).trans (h y), text_eval f fun y => (hw _).trans (h y)]; rfl
  | _, _, .same a b q, _, ρ, _, h => look_eval h a fun _ w x δ' hw hx =>
    look_eval (fun y => (hw _).trans (h y)) b fun _ w' x' δ'' hw' hx' => by
      simp only [Src.eval, Query.eval]
      rw [hw' x, hx, hx', same_bits, text_eval q fun y => (hw' _).trans ((hw _).trans (h y))]
      simp only [decide_eq_true_eq]
  | _, _, .is a true q, _, ρ, _, h => look_eval h a fun _ w x δ' hw hx => by
    rw [onBit_eval, hx, text_eval q fun y => (hw _).trans (h y)]; rfl
  | _, _, .is a false q, _, ρ, _, h => look_eval h a fun _ w x δ' hw hx => by
    rw [onBit_eval, hx, text_eval q fun y => (hw _).trans (h y)]
    simp only [Query.eval, Src.eval]
    cases asBit (a.get ρ) <;> rfl
  | _, _, .split x q, _, ρ, δ, h => by
    simp only [Query.text, Src.eval, Query.eval, h x]
    cases ρ.get x with
    | con v => cases v with
      | here v => cases v with
        | pair a v => cases v with
          | pair b v =>
            cases v
            exact text_eval q (same_lift _ (same_lift _ h))
      | there v => cases v

theorem src_eval {Γ : Ctx} (q : Query Γ) (ρ : Env Γ) : q.src.eval ρ = q.eval ρ := text_eval q fun _ => rfl

/-! ## The generator's term -/

/-- The place in the search. -/
def Place.loc {Γ : Ctx} (L : Locs Γ) : Place Γ → ID
  | .bit x => L x
  | .fst x => .arg 0 (L x)
  | .snd x => .arg 1 (L x)

/-- **A projection first asks for the pair**, whose one constructor has two fields. -/
def under {Γ : Ctx} (L : Locs Γ) (a : Place Γ) (t : Ref) : Ref := match a with
  | .bit _ => t
  | .fst x => .choice (L x) [2] fun _ => t
  | .snd x => .choice (L x) [2] fun _ => t

/-- What stands at a match: the term, or `cut` if there is no fuel. -/
def paid (live : Bool) (t : Ref) : Ref := bif live then t else .cut

/-- The names of the fields of a pair, in front of the others. -/
abbrev inner {Γ : Ctx} (L : Locs Γ) (x : Var Γ pairTy) : Locs (bitTy :: bitTy :: Γ) :=
  REP77.below (L x) (.field bitTy (.field bitTy .nil)) 0 L

/-- The next free label after a query that starts with label `k`. Each equality takes one, in a match the branch for `false`
first. -/
def Query.next : {Γ : Ctx} → Query Γ → Nat → Nat
  | _, .ret _, k => k
  | _, .fail, k => k
  | _, .test _ t f, k => t.next (f.next k)
  | _, .same _ _ q, k => q.next (k + 1)
  | _, .is _ _ q, k => q.next (k + 1)
  | _, .split _ q, k => q.next k

/-- **The generator's term** from label `k` on. `ι` gives the names of the labels, and `live` says whether there is fuel. -/
def Query.run (ι : Nat → ID) (live : Bool) : {Γ : Ctx} → Query Γ → Locs Γ → Nat → Ref
  | _, .ret b, _, _ => bif b then .true else .false
  | _, .fail, _, _ => .fail
  | _, .test a t f, L, k => under L a (.choice (a.loc L) [0, 0] fun
      | 0 => paid live (f.run ι live L k)
      | 1 => paid live (t.run ι live L (f.next k))
      | _ + 2 => .fail)
  | _, .same a b q, L, k => under L a (under L b (if a.loc L = b.loc L then q.run ι live L (k + 1) else
      .guard (ι k) (.bind [(a.loc L, .alias (b.loc L))]) (q.run ι live L (k + 1))))
  | _, .is a b q, L, k => under L a (.guard (ι k) (.bind [(a.loc L, .ctor b.toNat 0)]) (q.run ι live L (k + 1)))
  | _, .split x q, L, k => .choice (L x) [2] fun
      | 0 => paid live (q.run ι live (inner L x) k)
      | _ + 1 => .fail

/-! ### Terms -/

section Terms

variable {ι : Nat → ID}

theorem under_all {Γ : Ctx} {L : Locs Γ} {P : Ref → Prop} (hc : ∀ {i ars} {t : Ref}, P t → P (.choice i ars fun _ => t))
    (a : Place Γ) {t : Ref} (h : P t) : P (under L a t) := by cases a <;> first | exact h | exact hc h

/-- **The results are bits.** -/
theorem run_settled (live : Bool) : ∀ {Γ : Ctx} (q : Query Γ) (L : Locs Γ) (k : Nat), Settled (q.run ι live L k)
  | _, .ret b, _, _ => by cases b; exact .false; exact .true
  | _, .fail, _, _ => .fail
  | _, .test a t f, L, k => under_all (fun h => .choice fun _ => h) a (.choice fun
    | 0 => by cases live; exact .cut; exact run_settled _ f L _
    | 1 => by cases live; exact .cut; exact run_settled _ t L _
    | _ + 2 => .fail)
  | _, .same a b q, L, k => under_all (fun h => .choice fun _ => h) a (under_all (fun h => .choice fun _ => h) b (by
      split
      · exact run_settled _ q L _
      · exact .guard (run_settled _ q L _)))
  | _, .is a b q, L, k => under_all (fun h => .choice fun _ => h) a (.guard (run_settled _ q L _))
  | _, .split x q, L, k => .choice fun
    | 0 => by cases live; exact .cut; exact run_settled _ q _ _
    | _ + 1 => .fail

theorem approx_refl : ∀ t : Ref, KicsLean.Bool.L.Approx t t
  | .choice _ _ alts => .choice fun k => approx_refl (alts k)
  | .guard _ _ x => .guard (approx_refl x)
  | .false => .false
  | .true => .true
  | .fail => .fail
  | .hole i => .hole i
  | .cut => .cut _

theorem under_approx {Γ : Ctx} {L : Locs Γ} (a : Place Γ) {t t' : Ref} (h : KicsLean.Bool.L.Approx t t') :
    KicsLean.Bool.L.Approx (under L a t) (under L a t') := by cases a <;> first | exact h | exact .choice fun _ => h

/-- **Without fuel the term says less, and nothing else.** -/
theorem run_approx : ∀ {Γ : Ctx} (q : Query Γ) (L : Locs Γ) (k : Nat),
    KicsLean.Bool.L.Approx (q.run ι false L k) (q.run ι true L k)
  | _, .ret b, _, _ => approx_refl _
  | _, .fail, _, _ => .fail
  | _, .test a t f, L, k => by
    have h : KicsLean.Bool.L.Approx _ _ := .choice (i := a.loc L) (ars := [0, 0]) (alts := fun
        | 0 => paid false (f.run ι false L k)
        | 1 => paid false (t.run ι false L (f.next k))
        | _ + 2 => .fail) (alts' := fun
        | 0 => paid true (f.run ι true L k)
        | 1 => paid true (t.run ι true L (f.next k))
        | _ + 2 => .fail) fun
      | 0 => .cut _
      | 1 => .cut _
      | _ + 2 => .fail
    exact under_approx a h
  | _, .same a b q, L, k => by
    have h : KicsLean.Bool.L.Approx
        (if a.loc L = b.loc L then (q.run ι false L (k + 1)) else
          .guard (ι k) (.bind [(a.loc L, .alias (b.loc L))]) (q.run ι false L (k + 1)))
        (if a.loc L = b.loc L then (q.run ι true L (k + 1)) else
          .guard (ι k) (.bind [(a.loc L, .alias (b.loc L))]) (q.run ι true L (k + 1))) := by
      split
      · exact run_approx q L _
      · exact .guard (run_approx q L _)
    exact under_approx a (under_approx b h)
  | _, .is a b q, L, k => under_approx a (.guard (run_approx q L (k + 1)))
  | _, .split x q, L, k => .choice fun
    | 0 => .cut _
    | _ + 1 => .fail

/-! ### Scopes -/

/-- A place is in scope once its pair is known, whatever else is. -/
theorem under_good {Γ : Ctx} {L : Locs Γ} {S : Scope} (h : ∀ {t} (x : Var Γ t), InScope S (L x)) (a : Place Γ) {t : Ref}
    (ht : ∀ S', (∀ {i}, InScope S i → InScope S' i) → InScope S' (a.loc L) → KicsLean.Bool.L.Good S' t) :
    KicsLean.Bool.L.Good S (under L a t) := by
  cases a with
  | bit x => exact ht S (fun h => h) (h x)
  | fst x | snd x =>
    refine .choice (h x) fun
      | 0, a, e => ?_
      | _ + 1, _, e => nomatch e
    cases e
    exact ht _ (InScope.cons _) ⟨InScope.cons _ (h x), 2, List.mem_cons_self, by decide⟩

/-- **The term is scoped.** -/
theorem run_good (live : Bool) : ∀ {Γ : Ctx} (q : Query Γ) {L : Locs Γ} {S : Scope} (k : Nat),
    (∀ {t} (x : Var Γ t), InScope S (L x)) → KicsLean.Bool.L.Good S (q.run ι live L k)
  | _, .ret b, _, _, _, _ => by cases b; exact .false; exact .true
  | _, .fail, _, _, _, _ => .fail
  | _, .test a t f, L, S, k, h => under_good h a fun S' up ha => .choice ha fun
    | 0, _, _ => by cases live; exact .cut; exact run_good _ f _ fun x => InScope.cons _ (up (h x))
    | 1, _, _ => by cases live; exact .cut; exact run_good _ t _ fun x => InScope.cons _ (up (h x))
    | _ + 2, _, _ => .fail
  | _, .same a b q, L, S, k, h => under_good h a fun S' up ha => under_good (fun x => up (h x)) b fun S'' up' hb => by
    split
    · exact run_good _ q _ fun x => up' (up (h x))
    · exact .guard (guard_good ⟨up' ha, fun _ e => by cases e; exact hb, trivial⟩) (run_good _ q _ fun x => up' (up (h x)))
  | _, .is a b q, L, S, k, h => under_good h a fun S' up ha =>
    .guard (guard_good ⟨ha, fun _ e => (nomatch e), trivial⟩) (run_good _ q _ fun x => up (h x))
  | _, .split x q, L, S, k, h => .choice (h x) fun
    | 0, _, e => by
      cases e
      cases live
      · exact .cut
      · exact run_good _ q _ fun y => match y with
        | .z => ⟨InScope.cons _ (h x), 2, List.mem_cons_self, by decide⟩
        | .s .z => ⟨InScope.cons _ (h x), 2, List.mem_cons_self, by decide⟩
        | .s (.s y) => InScope.cons _ (h y)
    | _ + 1, _, e => nomatch e

/-! ### Types -/

section Types

variable {W : REP51.World}

/-- **Types stay when a bit or a pair becomes known**, even if the path said something about it before. -/
theorem ext_known {K : DecisionMap} {i : ID} {k a : Nat} (h : (typeAt W K i = some bitTy) ∨ (typeAt W K i = some pairTy ∧ k = 0)) :
    Ext W K ((i, .ctor k a) :: K) := by
  intro j
  induction j with
  | prog p => exact fun h => h
  | arg q j ih =>
    intro t ht
    obtain ⟨cs, k', a', fs, h₁, h₂, h₃, h₄⟩ := typeAt_arg ht
    by_cases e : j = i
    · subst e
      rcases h with h | ⟨h, rfl⟩
      · cases h₁.symm.trans h
        match k', h₃ with
        | 0, h₃ => cases h₃; cases q <;> cases h₄
        | 1, h₃ => cases h₃; cases q <;> cases h₄
        | _ + 2, h₃ => cases h₃
      · cases h₁.symm.trans h
        match k', h₃ with
        | 0, h₃ => exact typeAt_field (a := a) (ih h₁) (by simp [DecisionMap.lookup, List.lookup]) h₃ h₄
        | _ + 1, h₃ => cases h₃
    · refine typeAt_field (a := a') (ih h₁) ?_ h₃ h₄
      simp only [DecisionMap.lookup, List.lookup]
      rw [beq_eq_false_iff_ne.mpr e]; exact h₂

theorem pair_field {K : DecisionMap} {i : ID} (h : typeAt W K i = some pairTy) {r : Nat} {t : Ty .type}
    (hr : fieldAt (.field bitTy (.field bitTy .nil)) r = some t) : typeAt W ((i, .ctor 0 2) :: K) (.arg r i) = some t :=
  typeAt_field (k := 0) (a := 2) (ext_known (.inr ⟨h, rfl⟩) h) (by simp [DecisionMap.lookup, List.lookup]) rfl hr

theorem pair_arities : Arities (.alt (.field bitTy (.field bitTy .nil)) .none) [2]
  | 0, _, h => h
  | _ + 1, _, h => nomatch h
theorem bit_arities : Arities (.alt .nil (.alt .nil .none)) [0, 0]
  | 0, _, h => h
  | 1, _, h => h
  | _ + 2, _, h => nomatch h

theorem under_within {Γ : Ctx} {L : Locs Γ} {K : DecisionMap} (h : ∀ {t} (x : Var Γ t), typeAt W K (L x) = some t) (a : Place Γ)
    {t : Ref} (ht : ∀ K', Ext W K K' → typeAt W K' (a.loc L) = some bitTy → Within W K' t) : Within W K (under L a t) := by
  cases a with
  | bit x => exact ht K (fun h => h) (h x)
  | fst x | snd x =>
    refine .choice (h x) pair_arities fun
      | 0, a, e => ?_
      | _ + 1, _, e => nomatch e
    cases e
    exact ht _ (ext_known (.inr ⟨h x, rfl⟩)) (pair_field (h x) rfl)

/-- **The term asks only for the unknowns of the query, at their types.** -/
theorem run_within (live : Bool) : ∀ {Γ : Ctx} (q : Query Γ) {L : Locs Γ} {K : DecisionMap} (k : Nat),
    (∀ {t} (x : Var Γ t), typeAt W K (L x) = some t) → Within W K (q.run ι live L k)
  | _, .ret b, _, _, _, _ => by cases b; exact .false; exact .true
  | _, .fail, _, _, _, _ => .fail
  | _, .test a t f, L, K, k, h => under_within h a fun K' up ha => .choice ha bit_arities fun
    | 0, _, _ => by cases live; exact .cut; exact run_within _ f _ fun x => ext_known (.inl ha) (up (h x))
    | 1, _, _ => by cases live; exact .cut; exact run_within _ t _ fun x => ext_known (.inl ha) (up (h x))
    | _ + 2, _, _ => .fail
  | _, .same a b q, L, K, k, h => under_within h a fun K' up ha => under_within (fun x => up (h x)) b fun K'' up' hb => by
    split
    · exact run_within _ q _ fun x => up' (up (h x))
    · exact .guard (fun _ e => by cases e; exact ⟨fits_alias (up' ha) hb, trivial⟩) (run_within _ q _ fun x => up' (up (h x)))
  | _, .is a b q, L, K, k, h => under_within h a fun K' up ha =>
    .guard (fun _ e => by cases e; exact ⟨fits_ctor ha (by cases b <;> rfl), trivial⟩) (run_within _ q _ fun x => up (h x))
  | _, .split x q, L, K, k, h => .choice (h x) pair_arities fun
    | 0, _, e => by
      cases e
      cases live
      · exact .cut
      · exact run_within _ q _ fun y => match y with
        | .z => pair_field (h x) rfl
        | .s .z => pair_field (h x) rfl
        | .s (.s y) => ext_known (.inr ⟨h x, rfl⟩) (h y)
    | _ + 1, _, e => nomatch e

end Types

/-! ### Meaning -/

section Meaning

variable {σ : Valuation}

theorem code_bit : ∀ v : Val bitTy, (code v : GTerm) = .app (asBit v).toNat []
  | .con (.here .unit) => rfl
  | .con (.there (.here .unit)) => rfl

theorem code_pair : ∀ v : Val pairTy, (code v : GTerm) = .app 0 [code (parts v).1, code (parts v).2]
  | .con (.here (.pair _ (.pair _ .unit))) => rfl

/-- The fields of a pair have their values. -/
theorem pair_args (hσ : Coherent σ) {i : ID} {v : Val pairTy} (h : σ i = (code v : GTerm)) :
    σ (.arg 0 i) = (code (parts v).1 : GTerm) ∧ σ (.arg 1 i) = (code (parts v).2 : GTerm) := by
  have h := h.trans (code_pair v)
  have arg : ∀ r (hr : r < 2), σ (.arg r i) = [code (parts v).1, code (parts v).2][r] := fun r hr => by
    have := hσ i r (by rw [h]; exact hr)
    rw [← this]
    have e : ∀ {g : GTerm} (hg : g = .app 0 [code (parts v).1, code (parts v).2]) (h : r < g.arity),
        g.args[r] = [code (parts v).1, code (parts v).2][r] := fun hg h => by subst hg; rfl
    exact e h _
  exact ⟨arg 0 (by decide), arg 1 (by decide)⟩

theorem choose_pair {i : ID} {v : Val pairTy} (h : σ i = (code v : GTerm)) : choose σ i [2] = some 0 :=
  choose_eq_some_iff.mpr (by rw [h, code_pair]; exact ⟨rfl, rfl⟩)

theorem choose_bit {i : ID} {v : Val bitTy} (h : σ i = (code v : GTerm)) : choose σ i [0, 0] = some (asBit v).toNat :=
  choose_eq_some_iff.mpr (by rw [h, code_bit]; exact ⟨rfl, by cases asBit v <;> rfl⟩)

theorem loc_gives (hσ : Coherent σ) {Γ : Ctx} {L : Locs Γ} {ρ : Env Γ} (h : Gives σ L ρ) :
    ∀ a : Place Γ, σ (a.loc L) = (code (a.get ρ) : GTerm)
  | .bit x => h x
  | .fst x => (pair_args hσ (h x)).1
  | .snd x => (pair_args hσ (h x)).2

theorem under_sem {Γ : Ctx} {L : Locs Γ} {ρ : Env Γ} (h : Gives σ L ρ) (a : Place Γ) (t : Ref) :
    KicsLean.Bool.L.sem σ (under L a t) = KicsLean.Bool.L.sem σ t := by
  cases a with
  | bit x => rfl
  | fst x | snd x => simp only [under, KicsLean.Bool.L.sem, choose_pair (h x)]

/-- What `live` says: with fuel the meaning, and without it the meaning or `cut`. -/
def Says (live : Bool) (s : Sem Bool) (e : Option Bool) : Prop := s = Sem.ofOption e ∨ (live = false ∧ s = .cut)

theorem paid_says {live : Bool} {t : Ref} {e : Option Bool} (h : Says live (KicsLean.Bool.L.sem σ t) e) :
    Says live (KicsLean.Bool.L.sem σ (paid live t)) e := by
  cases live with
  | false => exact .inr ⟨rfl, rfl⟩
  | true => exact h

/-- An equality that holds is passed, and one that doesn't hold fails. -/
theorem gate_says {live : Bool} {g i : ID} {d : Decision} {t : Ref} {e : Option Bool} {P : Prop} [Decidable P]
    (hd : d.holds σ i = true ↔ P) (h : Says live (KicsLean.Bool.L.sem σ t) e) :
    Says live (KicsLean.Bool.L.sem σ (.guard g (.bind [(i, d)]) t)) (if P then e else none) := by
  show Says live ((Constraint.bind [(i, d)]).gate σ (KicsLean.Bool.L.sem σ t)) _
  rw [Constraint.gate_bind]
  have e : (Constraint.bind [(i, d)]).holds σ = d.holds σ i := Bool.and_true _
  rw [e]
  by_cases hP : P
  · rw [ite_eq_left (hd.mpr hP), ite_eq_left hP]; exact h
  · rw [ite_eq_right fun h' => hP (hd.mp h'), ite_eq_right hP]; exact .inl rfl

/-- **The generator's term means what the query means**, or `cut` without fuel. -/
theorem run_sem (hσ : Coherent σ) (live : Bool) : ∀ {Γ : Ctx} (q : Query Γ) {L : Locs Γ} {ρ : Env Γ} (k : Nat), Gives σ L ρ →
    Says live (KicsLean.Bool.L.sem σ (q.run ι live L k)) (q.eval ρ)
  | _, .ret b, _, _, _, _ => .inl (by cases b <;> rfl)
  | _, .fail, _, _, _, _ => .inl rfl
  | _, .test a t f, L, ρ, k, h => by
    have hf := paid_says (run_sem hσ live f k h)
    have ht := paid_says (run_sem hσ live t (f.next k) h)
    simp only [Query.run, under_sem h, KicsLean.Bool.L.sem, choose_bit (loc_gives hσ h a), Query.eval]
    cases asBit (a.get ρ) with
    | false => exact hf
    | true => exact ht
  | _, .same a b q, L, ρ, k, h => by
    have hq := run_sem hσ live q (k + 1) h
    simp only [Query.run, under_sem h, Query.eval]
    have ha := loc_gives hσ h a
    have hb := loc_gives hσ h b
    split
    · next e =>
      rw [e, hb] at ha
      rw [ite_eq_left (congrArg asBit (code_inj _ _ ha).symm)]; exact hq
    · refine gate_says ?_ hq
      rw [Decision.holds_alias_iff, ha, hb]
      exact ⟨fun e => congrArg asBit (code_inj _ _ e), fun e => by rw [asBit_inj e]⟩
  | _, .is a b q, L, ρ, k, h => by
    simp only [Query.run, under_sem h, Query.eval]
    refine gate_says ?_ (run_sem hσ live q (k + 1) h)
    rw [Decision.holds_ctor_iff, loc_gives hσ h a, code_bit]
    constructor
    · rintro ⟨_, e, _⟩
      have := (GTerm.app.inj e).1
      cases b <;> cases h : asBit (a.get ρ) <;> rw [h] at this <;> first | rfl | cases this
    · intro e; exact ⟨[], by rw [e], rfl⟩
  | _, .split x q, L, ρ, k, h => by
    simp only [Query.run, KicsLean.Bool.L.sem, choose_pair (h x)]
    refine paid_says (run_sem hσ live q k fun y => match y with
      | .z => (pair_args hσ (h x)).1
      | .s .z => (pair_args hσ (h x)).2
      | .s (.s y) => h y)

end Meaning

end Terms

end Cleap.REP156
