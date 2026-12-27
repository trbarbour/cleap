import Cleap.Bridge.REP85Count
import Cleap.Bridge.REP91Join

/-!
# Cleap.Bridge.REP101Routes: the generator's labels and the typed world together (step REP101, an experiment)

doc/TASK-LEAN-AFTER-976.md, "REP101"; doc/DESIGN.md D23, D24, Q22; doc/reports/REPORT-REP101.md. Step REP85 reads a generated
query with the labels in the generator's order. Step REP91 counts a query in a typed world, with the labels in the order of the
text. Here both speak of one query.

* **The common fragment is REP91's**: unknown bits in front, then matches, equalities and `&>` without another draw.
* **`late_guards`**: there the two orders give terms that differ in the names of guards only. So **`late_alike`**: a probe can't
  tell the generator's term from the typed text, and `lateQuery_exact`: REP91's client is right for the generator's order too.
* **`draws_stay`**: the labels of the unknowns never change in this fragment, and `late_flat`: nor does the world. Only labels of
  equalities do.
* So a changed label of an unknown needs a text outside, with a draw behind a match or below an operand. **`typed_exact`** says
  what is enough for any generated query: a typed text that a probe can't tell from it.

**No command, rule or table reads this module**, and both languages stay as they are.
-/

namespace Cleap.REP101

open KicsLean Cleap.REP31 Cleap.REP35 Cleap.REP67 Cleap.REP69 Cleap.REP76 Cleap.REP77 Cleap.REP85 Cleap.REP91
open Cleap.REP41 (Var)
open Cleap.REP51 (bitTy)

/-! ## Terms that differ in the names of guards -/

/-- **The same term, but for the names of its guards.** -/
inductive Guards : Ref → Ref → Prop
  | refl (a : Ref) : Guards a a
  | choice {i : ID} {ars : List Nat} {f g : Nat → Ref} : (∀ k, Guards (f k) (g k)) → Guards (.choice i ars f) (.choice i ars g)
  | guard {i j : ID} {c : Constraint} {a b : Ref} : Guards a b → Guards (.guard i c a) (.guard j c b)

theorem Guards.alike {a b : Ref} (h : Guards a b) : Alike a b := by
  induction h with
  | refl => exact fun _ => rfl
  | choice _ ih => exact .choice ih
  | guard _ ih => exact ih.guard

/-- Matches keep it, at every fuel. -/
theorem Guards.test {t t' f f' : Ref} (ht : Guards t t') (hf : Guards f f') : ∀ (n : Nat) {b b' : Ref}, Guards b b' →
    Guards (REP31.test t f n b) (REP31.test t' f' n b') := by
  have body : ∀ {k k' : Ref → Ref}, (∀ b, Guards (k b) (k' b)) → ∀ {b b' : Ref}, Guards b b' →
      Guards (test.G t f k b) (test.G t' f' k' b') := by
    intro k k' hk b b' hb
    induction hb with
    | refl a =>
      induction a with
      | false => exact hf
      | true => exact ht
      | choice _ _ _ ih => exact .choice ih
      | fail | cut => exact .refl _
      | hole i => exact .choice fun
        | 0 => hk _
        | 1 => hk _
        | _ + 2 => .refl _
      | guard _ _ _ ih => exact .guard ih
    | choice _ ih => exact .choice ih
    | guard _ ih => exact .guard ih
  intro n
  induction n with
  | zero => exact fun hb => body (fun _ => .refl _) hb
  | succ n ih => exact fun hb => body (fun b => ih (.refl b)) hb

/-! ## The common fragment -/

/-- A text without a draw keeps none when its labels move. -/
theorem no_draws {n : Nat} (r : Raw n) (k : Nat) (h : (r.alloc k).1.draws = []) : (r.late k).1.draws = [] := by
  rw [late_at r k k (fun x => k + r.move.to (x - k)) fun x _ => by rw [Nat.add_sub_cancel_left], relabel_draws, h]; rfl

theorem matched_guards {Γ : REP77.Ctx} {m : Nat} (ι : Names) (n : Nat) (r : Raw m) : ∀ {V : Fin m → Var Γ bitTy}
    {t f p : REP77.Src Γ none} (env : Fin m → ID) (j k : Nat), matched V r t f = some p →
    Guards (r.lateTrans ι n (fun x => .hole (env x)) j).1 (r.trans ι n (fun x => .hole (env x)) k).1 := by
  induction r with
  | lit | var => exact fun _ _ _ _ => .refl _
  | test e a b ihe iha ihb =>
    intro V t f p env j k h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
    exact (iha env _ _ ha).test (ihb env _ _ hb) n (ihe env _ _ h)
  | post e a ihe iha =>
    intro V t f p env j k h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Raw.lateTrans, Raw.trans, ensure_eq]
    exact (iha env _ _ ha).test (.refl _) n (ihe env _ _ h)
  | eq a b =>
    intro V t f p env j k h
    obtain ⟨x, y, rfl, rfl, _⟩ := matched_eq h
    show Guards (if env x = env y then _ else _) (if env x = env y then _ else _)
    split
    · exact .refl _
    · exact .guard (.refl _)
  | free | pick | or | bind => intro V t f p env j k h; cases h

theorem body_guards {Γ : REP77.Ctx} {m : Nat} (ι : Names) (n : Nat) (r : Raw m) : ∀ {V : Fin m → Var Γ bitTy}
    {p : REP77.Src Γ none} (env : Fin m → ID) (j k : Nat), body V r = some p →
    Guards (r.lateTrans ι n (fun x => .hole (env x)) j).1 (r.trans ι n (fun x => .hole (env x)) k).1 := by
  induction r with
  | lit => exact fun _ _ _ _ => .refl _
  | test e a b _ iha ihb =>
    intro V p env j k h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
    exact (iha env _ _ ha).test (ihb env _ _ hb) n (matched_guards ι n e env _ _ h)
  | post e a _ iha =>
    intro V p env j k h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Raw.lateTrans, Raw.trans, ensure_eq]
    exact (iha env _ _ ha).test (.refl _) n (matched_guards ι n e env _ _ h)
  | eq a b => exact fun env j k h => matched_guards ι n (.eq a b) env j k h
  | var | free | pick | or | bind => intro V p env j k h; cases h

/-- **In the common fragment the two orders of labels differ in the names of guards only**, at every fuel and place. -/
theorem late_guards (ι : Names) (n : Nat) {q : Typed} : ∀ {m : Nat} (r : Raw m) (env : Fin m → ID) (k : Nat),
    opened r = some q → Guards (r.lateTrans ι n (fun x => .hole (env x)) k).1 (r.trans ι n (fun x => .hole (env x)) k).1
  | m, .bind e r, env, k, h => by
    rcases opened_cases _ h with ⟨r', e, h⟩ | ⟨p, hp, _⟩
    · cases e
      have := late_guards ι n r (Fin.cases (ι.id k) env) (k + 1) h
      rw [show (fun x => KicsLean.Bool.L.hole ((Fin.cases (ι.id k) env : Fin (m + 1) → ID) x)) =
        push (.hole (ι.id k)) fun x => .hole (env x) from funext fun x => Fin.cases rfl (fun _ => rfl) x] at this
      exact this
    · cases hp
  | m, .lit b, _, _, h | m, .test e a b, _, _, h | m, .post e a, _, _, h | m, .eq a b, _, _, h | m, .var x, _, _, h
  | m, .free, _, _, h | m, .pick b bs, _, _, h | m, .or a b, _, _, h => by
    rcases opened_cases _ h with ⟨_, e, _⟩ | ⟨p, hp, _⟩
    · cases e
    · exact body_guards ι n _ _ _ _ hp

/-- The two orders give each unknown the same label. -/
theorem opened_late {q : Typed} : ∀ {m : Nat} (r : Raw m) (k : Nat), opened r = some q → (r.late k).1.draws = (r.alloc k).1.draws
  | m, .bind e r, k, h => by
    rcases opened_cases _ h with ⟨r', e, h⟩ | ⟨p, hp, _⟩
    · cases e; exact congrArg ((k, 2) :: ·) (opened_late r (k + 1) h)
    · cases hp
  | m, .lit b, k, h | m, .test e a b, k, h | m, .post e a, k, h | m, .eq a b, k, h | m, .var x, k, h | m, .free, k, h
  | m, .pick b bs, k, h | m, .or a b, k, h => by
    rcases opened_cases _ h with ⟨_, e, _⟩ | ⟨p, hp, _⟩
    · cases e
    · have := body_draws _ k hp; rw [this]; exact no_draws _ k this

/-- **No label of an unknown moves in the common fragment.** The labels that move are those of equalities. -/
theorem draws_stay {r : Raw 0} {q : Typed} (h : opened r = some q) : ∀ d ∈ r.label.draws, r.move.to d.1 = d.1 := by
  have e : r.label.draws.map (fun d => (r.move.to d.1, d.2)) = r.label.draws := by
    rw [← relabel_draws, ← late_move]; exact opened_late r 0 h
  exact fun d hd => congrArg Prod.fst (List.map_inj_left.mp (e.trans (List.map_id _).symm) d hd)

/-- **The result of such a text is read.** Step REP76's check `reads` is part of the translation. -/
theorem opened_settled {q : Typed} : ∀ {m : Nat} (r : Raw m) (s : Fin m → Bool), opened r = some q → r.settledIn s = true := by
  have inner : ∀ {Γ : REP77.Ctx} {m : Nat} (r : Raw m) {V : Fin m → Var Γ bitTy} {p : REP77.Src Γ none} (s : Fin m → Bool),
      body V r = some p → r.settledIn s = true := by
    intro Γ m r
    induction r with
    | lit | eq => exact fun _ _ => rfl
    | test e a b _ iha ihb =>
      intro V p s h
      obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
      exact (Bool.and_eq_true _ _).mpr ⟨iha s ha, ihb s hb⟩
    | post e a _ iha =>
      intro V p s h
      obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
      exact iha s ha
    | var | free | pick | or | bind => intro V p s h; cases h
  intro m r
  induction r with
  | bind e r _ ih =>
    intro s h
    rcases opened_cases _ h with ⟨r', e, h⟩ | ⟨p, hp, _⟩
    · cases e; exact ih _ h
    · cases hp
  | _ =>
    intro s h
    rcases opened_cases _ h with ⟨_, e, _⟩ | ⟨p, hp, _⟩
    · cases e
    · exact inner _ s hp

/-! ## Any query with a typed text -/

section Typed

variable {q : Program _root_.Bool.L} {p : Typed} {n budget : Nat}

/-- **What is enough for an exact count**: a typed text that a probe can't tell from the generated term, whatever its labels are
and wherever its unknowns were declared. -/
theorem typed_exact (h : Alike (refer q (n + 1) .root) p.2.term)
    (he : (count (world 0 (REP91.bits p.1)) bit (refer q) (n + 1) budget).exact = true) (v : Bool) :
    (count (world 0 (REP91.bits p.1)) bit (refer q) (n + 1) budget).low v = p.2.ways v := by
  have e : count (world 0 (REP91.bits p.1)) bit (refer q) (n + 1) budget =
      count (world 0 (REP91.bits p.1)) bit p.2.program 0 budget := by
    unfold count; rw [h.go]; rfl
  rw [e] at he ⊢
  refine (counted_exact p.2 (W := world 0 (REP91.bits p.1)) (budget := budget) ?_ he v).1
  unfold counted; rw [(audit_iff p.2 _).mpr rfl]

end Typed

/-! ## Both steps for one query -/

/-- **The reader's term as a text, without the check of step REP76 on numbers.** REP76 refuses a match with a number in both
branches, and an operator with a number below it, since its labels are in the order of the text. With the generator's labels
nothing needs to be refused. -/
def textOf : {Γ : Source.Ctx} → {a : Source.Ty} → Source.Tm Γ a → Option (Raw Γ.length)
  | _, .bit, .var x => some (.var (ofVar x))
  | _, .bit, .let_ (a := .bit) e body => (textOf e).bind fun e => (textOf body).map (.bind e)
  | _, .bit, .choice e e' => (textOf e).bind fun e => (textOf e').map (.or e)
  | _, _, .zero => some (.lit false)
  | _, _, .one => some (.lit true)
  | _, .bit, .caseBit e f t => (textOf e).bind fun e => (textOf t).bind fun t => (textOf f).map (.test e t)
  | _, .bit, .free => some .free
  | _, _, .eq (a := .bit) e e' => (textOf e).bind fun e => (textOf e').map (.eq e)
  | _, .bit, .guard e e' => (textOf e).bind fun e => (textOf e').map (.post e)
  | _, _, _ => none

/-- **The program follows its text with the generator's labels.** `o` is the text as the reader gives it. This is a premise for
each query, as in step REP85. -/
def LateFollows (q : Program _root_.Bool.L) (o : Option (Raw 0)) : Prop :=
  ∃ r, o = some r ∧ Late _root_.Bool.L.refIso q r.given

section Join

variable {q : Program _root_.Bool.L} {o : Option (Raw 0)} {p : Typed} {W : REP51.World} {n budget : Nat} {c : Count}

/-- **A probe can't tell the generated term from the typed text**, at every positive fuel. -/
theorem late_alike (h : LateFollows q o) (hp : joined o = some p) (n : Nat) : Alike (refer q (n + 1) .root) p.2.term := by
  obtain ⟨r, rfl, hr⟩ := joined_some hp
  obtain ⟨_, e, h⟩ := h
  cases e
  have h₁ := (late_guards .top (n + 1) r.given (fun x => x.elim0) 0 hr).alike
  have h₂ := opened_probe n _ hr
  rw [show holes 0 = nobody from funext fun x => x.elim0] at h₂
  rw [show (fun x : Fin 0 => KicsLean.Bool.L.hole (x.elim0 : ID)) = nobody from funext fun x => x.elim0] at h₁
  exact fun D => (congrArg (KicsLean.Bool.L.probe D) (h (n + 1) .root)).trans ((h₁ D).trans (h₂ D))

/-- **World transport**: the world with the generator's labels is that of the typed text. -/
theorem late_flat {r : Raw 0} (hp : joined (some r) = some p) : r.given.lateWorld .top = flat (world 0 (REP91.bits p.1)) := by
  rw [← joined_world hp]
  obtain ⟨_, e, hr⟩ := joined_some hp
  cases e
  refine Eq.trans ?_ (r.given_world _)
  show Src.worldOf _ (r.given.late 0).1.draws = Src.worldOf _ (r.given.alloc 0).1.draws
  rw [opened_late _ 0 hr]

theorem joined_reads (hp : joined o = some p) : reads o = true := by
  obtain ⟨r, rfl, hr⟩ := joined_some hp
  exact opened_settled _ _ hr

/-- **REP91's client is right for the generator's labels**: an accepted and exact count is that of the text as the user wrote it.
The reader's check is a premise here, so that a later fragment can't lose it. In this one `joined_reads` proves it. -/
theorem lateQuery_exact (h : LateFollows q o) (_ : reads o = true) (hc : countQuery q o W n budget = .ok c) (he : c.exact = true)
    (v : Bool) : c.low v = REP76.ways o v := by
  unfold countQuery at hc
  split at hc
  · cases hc
  · next p hp =>
    split at hc
    · cases hc
    · next ha =>
      cases hc
      cases (audit_iff p.2 W).mp ha
      exact (typed_exact (late_alike h hp n) he v).trans (joined_ways hp v).symm

/-- **The two counts are one**: step REP85's in the world of the generator's labels, from the text's bound on, and step REP91's
in the typed world, once it is exact. -/
theorem lateQuery_total {r : Raw 0} (h : Late _root_.Bool.L.refIso q r.given) (hS : reads (some r) = true)
    (hc : countQuery q (some r) W n budget = .ok c) (he : c.exact = true) {b : Nat} (hb : r.nodes ≤ b) (v : Bool) :
    total _root_.Bool.L.refIso (r.given.lateWorld .top) (started q .root) (n + 1) b v = c.low v :=
  (h.count hS .root n (by rw [r.given_nodes]; exact hb) v).trans
    ((r.given_ways v).trans (lateQuery_exact ⟨r, rfl, h⟩ hS hc he v).symm)

end Join

end Cleap.REP101
