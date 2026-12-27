import Cleap.Bridge.REP76Text
import Cleap.Bridge.REP77Source

/-!
# Cleap.Bridge.REP91Join: one count for a generated query, from its text to its typed world (step REP91, an experiment)

doc/TASK-LEAN-AFTER-928.md, "REP91"; doc/DESIGN.md D23, D24, Q22; doc/reports/REPORT-REP91.md. Step REP76 proves that a generated
query is the translation of its own text. Step REP77 counts for a text of another language, with a world that it derives and
checks. Here the texts that both languages can say are translated from the first language to the second.

* **`opened`**: the translation, for a text that declares its unknown bits in front, matches on them, and equates two of them. A
  match on a match becomes one tree of matches. A result that is an unknown has no translation: nothing reads it.
* **`opened_probe`**: the two terms aren't equal, since the names of the guards differ, and a probe can't tell them apart, at
  every positive fuel. So `joined_search` and `joined_client`: the runtime's search and the client of step REP69 give the same.
* **`joined_world`**, **`joined_ways`**: the two worlds have the same names in the same order, and the two texts the same count.
* **`countQuery`**: a client that takes the generated program, its text and a list of unknowns. **`countQuery_exact`**: with the
  agreement proof of step REP76, an accepted and exact count is that of the text as the user wrote it.

**No command, rule or table reads this module**, and both languages stay as they are.
-/

namespace Cleap.REP91

open KicsLean Cleap.REP31 Cleap.REP35 Cleap.REP67 Cleap.REP69 Cleap.REP76 Cleap.REP77
open Cleap.REP24 (occurrences)
open Cleap.REP41 (Ty Val Var Env)
open Cleap.REP51 (bitTy)

/-- The library's reference bits. A generated query has its own type, with `toRef` to this one. -/
abbrev Ref := KicsLean.Bool.L

/-! ## The translation -/

/-- `n` unknown bits. -/
def bits : Nat → REP77.Ctx
  | 0 => []
  | n + 1 => bitTy :: bits n

/-- The names in scope of the first language, where the last one is variable 0, as names of the second, where it comes last. -/
def names : (n : Nat) → Fin n → Var (bits n) bitTy
  | n + 1, x => if h : x.val < n then .s (names n ⟨x.val, h⟩) else .z

/-- A match on a bit. -/
def onBit {Γ : REP77.Ctx} (x : Var Γ bitTy) (t f : REP77.Src Γ none) : REP77.Src Γ none := .case x (.arm f (.arm t .done))

def asVar : {n : Nat} → Raw n → Option (Fin n)
  | _, .var x => some x
  | _, _ => none

section Text

variable {Γ : REP77.Ctx}

/-- `match r with | true => t | false => f`, for a text `r` that makes no draw. -/
def matched : {n : Nat} → (Fin n → Var Γ bitTy) → Raw n → REP77.Src Γ none → REP77.Src Γ none → Option (REP77.Src Γ none)
  | _, _, .lit b, t, f => some (bif b then t else f)
  | _, V, .var x, t, f => some (onBit (V x) t f)
  | _, V, .test e a b, t, f => (matched V a t f).bind fun a => (matched V b t f).bind fun b => matched V e a b
  | _, V, .post e a, t, f => (matched V a t f).bind fun a => matched V e a .fail
  | _, V, .eq a b, t, _ => (asVar a).bind fun x => (asVar b).map fun y => if x = y then t else .same (V x) (V y) t
  | _, _, _, _, _ => none

/-- The text `r` itself, if it makes no draw and its result is read. -/
def body : {n : Nat} → (Fin n → Var Γ bitTy) → Raw n → Option (REP77.Src Γ none)
  | _, _, .lit b => some (.ret b)
  | _, V, .test e a b => (body V a).bind fun a => (body V b).bind fun b => matched V e a b
  | _, V, .post e a => (body V a).bind fun a => matched V e a .fail
  | _, V, .eq a b => matched V (.eq a b) (.ret true) (.ret false)
  | _, _, _ => none

end Text

/-- A text of the second language over some number of bits. -/
abbrev Typed := (n : Nat) × REP77.Src (bits n) none

/-- **The translation.** First the unknowns, then the rest. -/
def opened : {n : Nat} → Raw n → Option Typed
  | _, .bind .free r => opened r
  | n, r => (body (names n) r).map (⟨n, ·⟩)

/-- The text of a query, after the substitution that the generator makes. -/
def joined (o : Option (Raw 0)) : Option Typed := o.bind fun r => opened r.given

/-! ## Names -/

theorem names_old {n : Nat} {x : Fin (n + 1)} (h : x.val < n) : names (n + 1) x = .s (names n ⟨x.val, h⟩) := by
  rw [names]; exact dite_eq_left h

theorem names_last {n : Nat} {x : Fin (n + 1)} (h : ¬ x.val < n) : names (n + 1) x = .z := by
  rw [names]; exact dite_eq_right h

theorem names_idx : ∀ {n : Nat} (x : Fin n), (names n x).idx + x.val + 1 = n
  | n + 1, x => by
    by_cases h : x.val < n
    · have := names_idx (n := n) ⟨x.val, h⟩
      rw [names_old h]
      show (names n _).idx + 1 + x.val + 1 = _
      dsimp only at this; omega
    · have := x.isLt
      rw [names_last h]
      show 0 + x.val + 1 = _; omega

/-- Where an unknown is, at the root: the first one is number 0. -/
def place (n : Nat) (x : Fin n) : ID := top 0 (names n x)

theorem place_eq {n : Nat} (x : Fin n) : place n x = .prog [n - 1 - x.val] := by
  have := names_idx x
  show ID.prog [0 + (names n x).idx] = _
  rw [show 0 + (names n x).idx = n - 1 - x.val by omega]

theorem place_inj {n : Nat} {x y : Fin n} (h : place n x = place n y) : x = y := by
  rw [place_eq, place_eq] at h
  have := (List.cons.inj (ID.prog.inj h)).1
  exact Fin.ext (by have := x.isLt; have := y.isLt; omega)

/-- What the runtime has for the unknowns in scope. -/
def holes (n : Nat) (x : Fin n) : Ref := .hole (place n x)

theorem holes_push (n : Nat) : push (.hole (Names.top.id n)) (holes n) = holes (n + 1) := by
  funext x
  refine Fin.cases ?_ (fun y => ?_) x
  · show KicsLean.Bool.L.hole (.prog [n]) = .hole _
    rw [place_eq]; rfl
  · show KicsLean.Bool.L.hole (place n y) = .hole _
    rw [place_eq, place_eq, Fin.val_succ, show n + 1 - 1 - (y.val + 1) = n - 1 - y.val by omega]

/-! ## A probe can't tell the terms apart -/

/-- The same for every probe. The names of guards may differ. -/
def Alike (a b : Ref) : Prop := ∀ D, KicsLean.Bool.L.probe D a = KicsLean.Bool.L.probe D b

namespace Alike

theorem choice {i : ID} {ars : List Nat} {f g : Nat → Ref} (h : ∀ k, Alike (f k) (g k)) :
    Alike (.choice i ars f) (.choice i ars g) := fun D => by
  simp only [KicsLean.Bool.L.probe]
  cases D.lookup (D.canon i) with
  | none => rfl
  | some d =>
    dsimp only
    cases d.pick ars with
    | none => rfl
    | some k => exact h k D

theorem guard {g g' : ID} {c : Constraint} {a b : Ref} (h : Alike a b) : Alike (.guard g c a) (.guard g' c b) := fun D => by
  simp only [KicsLean.Bool.L.probe]
  split <;> first | rfl | exact h D

end Alike

/-- A match on a match is a match in each branch, at every fuel. -/
theorem test_test (T F t f : Ref) (n : Nat) (b : Ref) :
    test T F n (test t f n b) = test (test T F n t) (test T F n f) n b := by
  have value : ∀ (T F : Ref) (n : Nat), test T F n .false = F ∧ test T F n .true = T := fun _ _ n => by
    cases n <;> exact ⟨rfl, rfl⟩
  have choice : ∀ (T F : Ref) (n : Nat) (i ars alts), test T F n (.choice i ars alts) =
      .choice i ars fun q => test T F n (alts q) := fun _ _ n _ _ _ => by cases n <;> rfl
  have guard : ∀ (T F : Ref) (n : Nat) (g c x), test T F n (.guard g c x) = .guard g c (test T F n x) :=
    fun _ _ n _ _ _ => by cases n <;> rfl
  induction b with
  | false => rw [(value ..).1, (value ..).1]
  | true => rw [(value ..).2, (value ..).2]
  | choice i ars alts ih => rw [choice, choice, choice]; exact congrArg (KicsLean.Bool.L.choice i ars) (funext ih)
  | fail | cut => cases n <;> rfl
  | guard g c x ih => rw [guard, guard, guard]; exact congrArg (KicsLean.Bool.L.guard g c) ih
  | hole i =>
    cases n with
    | zero =>
      show KicsLean.Bool.L.choice i _ _ = KicsLean.Bool.L.choice i _ _
      exact congrArg (KicsLean.Bool.L.choice i _) (funext fun | 0 | 1 | _ + 2 => rfl)
    | succ n =>
      show KicsLean.Bool.L.choice i [0, 0] _ = KicsLean.Bool.L.choice i [0, 0] _
      refine congrArg (KicsLean.Bool.L.choice i [0, 0]) (funext fun q => ?_)
      match q with
      | 0 =>
        show test T F (n + 1) (test t f n .false) = test _ _ n .false
        rw [(value ..).1, (value ..).1]
      | 1 =>
        show test T F (n + 1) (test t f n .true) = test _ _ n .true
        rw [(value ..).2, (value ..).2]
      | _ + 2 => rfl

theorem test_fail (T F : Ref) (n : Nat) : test T F n .fail = .fail := by cases n <;> rfl

theorem asVar_eq {n : Nat} {r : Raw n} {x : Fin n} (h : asVar r = some x) : r = .var x := by
  cases r <;> cases h; rfl

/-- An equality in the fragment is between two unknowns. -/
theorem matched_eq {Γ : REP77.Ctx} {m : Nat} {V : Fin m → Var Γ bitTy} {a b : Raw m} {t f p : REP77.Src Γ none}
    (h : matched V (.eq a b) t f = some p) :
    ∃ x y, a = .var x ∧ b = .var y ∧ (x = y ∧ p = t ∨ x ≠ y ∧ p = .same (V x) (V y) t) := by
  simp only [matched] at h
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y, hy, h⟩ := Option.map_eq_some_iff.mp h
  refine ⟨x, y, asVar_eq hx, asVar_eq hy, ?_⟩
  by_cases e : x = y
  · rw [ite_eq_left e] at h; exact .inl ⟨e, h.symm⟩
  · rw [ite_eq_right e] at h; exact .inr ⟨e, h.symm⟩

/-- An unknown is a choice between the two bits, once there is fuel. -/
theorem onBit_alike {Γ : REP77.Ctx} {T F : Ref} {t f : REP77.Src Γ none} {L : Locs Γ} (ht : Alike T (t.lift L))
    (hf : Alike F (f.lift L)) (n : Nat) (x : Var Γ bitTy) : Alike (test T F (n + 1) (.hole (L x))) ((onBit x t f).lift L) := by
  refine Alike.choice fun k => ?_
  match k with
  | 0 => cases n <;> exact hf
  | 1 => cases n <;> exact ht
  | _ + 2 => exact fun _ => rfl

theorem matched_alike {m : Nat} {ι : Names} (n : Nat) (r : Raw m) : ∀ {t f p : REP77.Src (bits m) none} (T F : Ref) (k : Nat),
    matched (names m) r t f = some p → Alike T (t.lift (top 0)) → Alike F (f.lift (top 0)) →
    Alike (test T F (n + 1) (r.trans ι (n + 1) (holes m) k).1) (p.lift (top 0)) := by
  induction r with
  | lit b => intro t f p T F k h ht hf; cases h; cases b <;> assumption
  | var x => intro t f p T F k h ht hf; cases h; exact onBit_alike ht hf n _
  | test e a b ihe iha ihb =>
    intro t f p T F k h ht hf
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Raw.trans]
    rw [test_test]
    exact ihe _ _ _ h (iha _ _ _ ha ht hf) (ihb _ _ _ hb ht hf)
  | post e a ihe iha =>
    intro t f p T F k h ht hf
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Raw.trans]
    rw [ensure_eq, test_test]
    exact ihe _ _ _ h (iha _ _ _ ha ht hf) fun D => by rw [test_fail]; rfl
  | eq a b =>
    intro t f p T F k h ht hf
    have ⟨x, y, ha, hb, hp⟩ := matched_eq h
    clear h; subst ha hb
    show Alike (test T F (n + 1) (if place _ x = place _ y then _ else _)) _
    rcases hp with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · rw [ite_eq_left (congrArg _ e)]; exact ht
    · rw [ite_eq_right fun e' => e (place_inj e')]; exact ht.guard
  | free | pick | or | bind => intro t f p T F k h; cases h

theorem body_alike {m : Nat} {ι : Names} (n : Nat) (r : Raw m) : ∀ {p : REP77.Src (bits m) none} (k : Nat),
    body (names m) r = some p → Alike (r.trans ι (n + 1) (holes m) k).1 (p.lift (top 0)) := by
  induction r with
  | lit b => intro p k h; cases h; cases b <;> exact fun _ => rfl
  | test e a b _ iha ihb =>
    intro p k h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
    exact matched_alike n e _ _ _ h (iha _ ha) (ihb _ hb)
  | post e a _ iha =>
    intro p k h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Raw.trans]
    rw [ensure_eq]
    exact matched_alike n e _ _ _ h (iha _ ha) fun _ => rfl
  | eq a b =>
    intro p k h
    have ⟨x, y, ha, hb, hp⟩ := matched_eq h
    clear h; subst ha hb
    show Alike (if place _ x = place _ y then _ else _) _
    rcases hp with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · rw [ite_eq_left (congrArg _ e)]; exact fun _ => rfl
    · rw [ite_eq_right fun e' => e (place_inj e')]; exact Alike.guard fun _ => rfl
  | var | free | pick | or | bind => intro p k h; cases h

/-- Either the text declares an unknown, or it is a body. -/
theorem opened_cases {n : Nat} (r : Raw n) {q : Typed} (h : opened r = some q) :
    (∃ r' : Raw (n + 1), r = .bind .free r' ∧ opened r' = some q) ∨ ∃ p, body (names n) r = some p ∧ q = ⟨n, p⟩ := by
  unfold opened at h
  split at h
  · exact .inl ⟨_, rfl, h⟩
  · obtain ⟨p, hp, h⟩ := Option.map_eq_some_iff.mp h
    exact .inr ⟨p, hp, h.symm⟩

/-- **The two terms are alike** at the root, at every positive fuel. -/
theorem opened_probe (n : Nat) {q : Typed} : ∀ {m : Nat} (r : Raw m), opened r = some q →
    Alike (r.trans .top (n + 1) (holes m) m).1 q.2.term
  | m, .bind e r, h => by
    rcases opened_cases _ h with ⟨r', e, h⟩ | ⟨p, hp, _⟩
    · cases e
      have := opened_probe n r h
      rw [← holes_push] at this; exact this
    · cases hp
  | m, .lit b, h | m, .test e a b, h | m, .post e a, h | m, .eq a b, h | m, .var x, h | m, .free, h | m, .pick b bs, h
  | m, .or a b, h => by
    rcases opened_cases _ h with ⟨_, e, _⟩ | ⟨p, hp, rfl⟩
    · cases e
    · exact body_alike n _ _ hp

/-! ## So every search gives the same -/

theorem Alike.visit {a b : Ref} (h : Alike a b) : KicsLean.visit a = KicsLean.visit b := by
  funext D r
  have e : Normalize.probe D a = Normalize.probe D b := h D
  unfold KicsLean.visit; rw [e]

theorem Alike.bfs {a b : Ref} (h : Alike a b) : ∀ (n : Nat) (F B : List DecisionMap) (r : Result Ref),
    KicsLean.bfs a n F B r = KicsLean.bfs b n F B r
  | 0, [], [], _ | 0, [], _ :: _, _ | 0, _ :: _, _, _ => rfl
  | n + 1, D :: F, B, r => by simp only [KicsLean.bfs, h.visit]; exact h.bfs n _ _ _
  | n + 1, [], B, r => by
    simp only [KicsLean.bfs, h.visit]
    split
    · rfl
    · exact h.bfs n _ _ _

theorem Alike.go {a b : Ref} (h : Alike a b) (W : REP51.World) : ∀ (n : Nat) (s : State), REP69.go W a n s = REP69.go W b n s
  | 0, _ => rfl
  | n + 1, s => by
    have hm : ∀ x F B, s.move W a x F B = s.move W b x F B := fun _ _ _ => by unfold State.move; rw [h.visit]
    simp only [REP69.go, hm]
    split
    · rfl
    · split
      · exact h.go W n _
      · split
        · rfl
        · exact h.go W n _

/-! ## The worlds -/

/-- The world of step REP24 of a typed world of bits. -/
def flat (W : REP51.World) : REP24.World := W.map fun e => (.prog e.1, e.2.size)

theorem matched_draws {Γ : REP77.Ctx} {m : Nat} (r : Raw m) : ∀ {V : Fin m → Var Γ bitTy} {t f p : REP77.Src Γ none} (k : Nat),
    matched V r t f = some p → (r.alloc k).1.draws = [] := by
  induction r with
  | lit | var => exact fun _ _ => rfl
  | test e a b ihe iha ihb =>
    intro V t f p k h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Raw.alloc, REP31.Src.draws, ihe _ h, iha _ ha, ihb _ hb, List.append_nil]
  | post e a ihe iha =>
    intro V t f p k h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Raw.alloc, REP31.Src.draws, ihe _ h, iha _ ha, List.append_nil]
  | eq a b =>
    intro V t f p k h
    obtain ⟨x, y, rfl, rfl, _⟩ := matched_eq h; rfl
  | free | pick | or | bind => intro V t f p k h; cases h

theorem body_draws {Γ : REP77.Ctx} {m : Nat} (r : Raw m) : ∀ {V : Fin m → Var Γ bitTy} {p : REP77.Src Γ none} (k : Nat),
    body V r = some p → (r.alloc k).1.draws = [] := by
  induction r with
  | lit => exact fun _ _ => rfl
  | test e a b _ iha ihb =>
    intro V p k h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Raw.alloc, REP31.Src.draws, matched_draws e _ h, iha _ ha, ihb _ hb, List.append_nil]
  | post e a _ iha =>
    intro V p k h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Raw.alloc, REP31.Src.draws, matched_draws e _ h, iha _ ha, List.append_nil]
  | eq a b => exact fun k h => matched_draws (.eq a b) k h
  | var | free | pick | or | bind => intro V p k h; cases h

theorem flat_bits : ∀ n k, flat (world k (bits n)) = (List.range' k n).map fun j => (ID.prog [j], 2)
  | 0, _ => rfl
  | n + 1, k => congrArg ((ID.prog [k], 2) :: ·) (flat_bits n (k + 1))

theorem opened_draws {q : Typed} : ∀ {m : Nat} (r : Raw m), opened r = some q →
    ∃ j, q.1 = m + j ∧ (r.alloc m).1.draws = (List.range' m j).map (·, 2)
  | m, .bind e r, h => by
    rcases opened_cases _ h with ⟨r', e, h⟩ | ⟨p, hp, _⟩
    · cases e
      obtain ⟨j, hj, hd⟩ := opened_draws r h
      refine ⟨j + 1, by omega, ?_⟩
      show (m, 2) :: (r.alloc (m + 1)).1.draws = _
      rw [hd]; rfl
    · cases hp
  | m, .lit b, h | m, .test e a b, h | m, .post e a, h | m, .eq a b, h | m, .var x, h | m, .free, h | m, .pick b bs, h
  | m, .or a b, h => by
    rcases opened_cases _ h with ⟨_, e, _⟩ | ⟨p, hp, rfl⟩
    · cases e
    · exact ⟨0, rfl, body_draws _ _ hp⟩

/-! ## The counts -/

def toBit : Val bitTy → Bool
  | .con (.here _) => false
  | .con (.there _) => true

theorem same_bit : ∀ v w : Val bitTy, REP41.same v w = (toBit v == toBit w)
  | .con (.here .unit), .con (.here .unit) | .con (.here .unit), .con (.there (.here .unit))
  | .con (.there (.here .unit)), .con (.here .unit) | .con (.there (.here .unit)), .con (.there (.here .unit)) => rfl

/-- The values of the names, as the first language has them. -/
def values {n : Nat} (ρ : Env (bits n)) (x : Fin n) : Option Bool := some (toBit (ρ.get (names n x)))

theorem onBit_eval {Γ : REP77.Ctx} (x : Var Γ bitTy) (t f : REP77.Src Γ none) (ρ : Env Γ) :
    (onBit x t f).eval ρ = bif toBit (ρ.get x) then t.eval ρ else f.eval ρ := by
  show REP77.Src.eval (.arm (fs := .nil) f (.arm (fs := .nil) t .done)) ρ (ρ.get x).body = _
  match ρ.get x with
  | .con (.here .unit) | .con (.there (.here .unit)) => rfl

/-- What a match makes of a result. -/
def pick (o t f : Option Bool) : Option Bool := match o with
  | some true => t
  | some false => f
  | none => none

theorem matched_eval {m : Nat} (r : Raw m) : ∀ (ρ : Env (bits m)) {t f p : REP77.Src (bits m) none},
    matched (names m) r t f = some p → ∃ o, r.outcomes (values ρ) = [o] ∧ p.eval ρ = pick o (t.eval ρ) (f.eval ρ) := by
  induction r with
  | lit b => intro ρ t f p h; cases h; exact ⟨some b, rfl, by cases b <;> rfl⟩
  | var x =>
    intro ρ t f p h; cases h
    refine ⟨_, rfl, (onBit_eval ..).trans ?_⟩
    unfold values pick; cases toBit (ρ.get (names _ x)) <;> rfl
  | test e a b ihe iha ihb =>
    intro ρ t f p h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x, hx, ex⟩ := ihe ρ h
    obtain ⟨y, hy, ey⟩ := iha ρ ha
    obtain ⟨z, hz, ez⟩ := ihb ρ hb
    refine ⟨pick x y z, by simp only [Raw.outcomes, hx, hy, hz]; rfl, ?_⟩
    rw [ex, ey, ez]; rcases x with _ | _ | _ <;> rfl
  | post e a ihe iha =>
    intro ρ t f p h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x, hx, ex⟩ := ihe ρ h
    obtain ⟨y, hy, ey⟩ := iha ρ ha
    refine ⟨pick x y none, ?_, ?_⟩
    · simp only [Raw.outcomes, hx, hy]; rcases x with _ | _ | _ <;> rfl
    · rw [ex, ey]; rcases x with _ | _ | _ <;> rfl
  | eq a b =>
    intro ρ t f p h
    have ⟨x, y, ha, hb, hp⟩ := matched_eq h
    clear h; subst ha hb
    refine ⟨_, rfl, ?_⟩
    dsimp only [values]
    rcases hp with ⟨rfl, rfl⟩ | ⟨e, rfl⟩
    · rw [beq_self_eq_true]; rfl
    · show (if REP41.same _ _ = true then _ else none) = _
      rw [same_bit]
      cases toBit (ρ.get (names _ x)) == toBit (ρ.get (names _ y)) <;> rfl
  | free | pick | or | bind => intro ρ t f p h; cases h

theorem body_eval {m : Nat} (r : Raw m) : ∀ (ρ : Env (bits m)) {p : REP77.Src (bits m) none},
    body (names m) r = some p → r.outcomes (values ρ) = [p.eval ρ] := by
  induction r with
  | lit b => intro ρ p h; cases h; rfl
  | test e a b _ iha ihb =>
    intro ρ p h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x, hx, ex⟩ := matched_eval e ρ h
    simp only [Raw.outcomes, hx, iha ρ ha, ihb ρ hb, ex]; rfl
  | post e a _ iha =>
    intro ρ p h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x, hx, ex⟩ := matched_eval e ρ h
    simp only [Raw.outcomes, hx, iha ρ ha, ex]; rcases x with _ | _ | _ <;> rfl
  | eq a b =>
    intro ρ p h
    obtain ⟨x, hx, ex⟩ := matched_eval (.eq a b) ρ h
    rw [hx, ex]
    -- An equality is true or fails.
    have : x ≠ some false := by
      rintro rfl
      obtain ⟨u, w, rfl, rfl, _⟩ := matched_eq h
      have hx := (List.cons.inj hx).1
      dsimp only [values] at hx
      revert hx
      cases toBit (ρ.get (names _ u)) == toBit (ρ.get (names _ w)) <;> exact fun h => nomatch h
    rcases x with _ | _ | _
    · rfl
    · exact absurd rfl this
    · rfl
  | var | free | pick | or | bind => intro ρ p h; cases h

/-- One more bit, after the others. -/
def snoc : {n : Nat} → Env (bits n) → Val bitTy → Env (bits (n + 1))
  | 0, _, v => .cons v .nil
  | _ + 1, .cons w ρ, v => .cons w (snoc ρ v)

theorem inputs_snoc : ∀ n, inputs (bits (n + 1)) = (inputs (bits n)).flatMap fun ρ => (REP41.all bitTy).map (snoc ρ)
  | 0 => rfl
  | n + 1 => by
    have ih := inputs_snoc n
    have e : ∀ m, inputs (bits (m + 1)) = (REP41.all bitTy).flatMap fun v => (inputs (bits m)).map (Env.cons (Γ := bits m) v) :=
      fun _ => rfl
    refine (e (n + 1)).trans (Eq.trans ?_ (congrArg (List.flatMap _) (e n)).symm)
    refine Eq.trans ?_ List.flatMap_assoc.symm
    refine congrArg (fun g => (REP41.all bitTy).flatMap g) (funext fun v => ?_)
    refine (congrArg (List.map _) ih).trans (List.map_flatMap.trans (Eq.trans ?_ (List.flatMap_map _ _ _).symm))
    refine congrArg (fun g => (inputs (bits n)).flatMap g) (funext fun ρ => ?_)
    exact List.map_map

theorem snoc_get : ∀ {n : Nat} (ρ : Env (bits n)) (v : Val bitTy) (x : Fin (n + 1)),
    (snoc ρ v).get (names (n + 1) x) = Fin.cases v (fun y => ρ.get (names n y)) x
  | 0, _, v, ⟨0, _⟩ => rfl
  | n + 1, .cons w ρ, v, x => by
    show (Env.cons w (snoc ρ v)).get (names (n + 2) x) = _
    refine Fin.cases ?_ (fun y => ?_) x
    · rw [names_old (Nat.succ_pos n)]; exact snoc_get ρ v 0
    · show _ = (Env.cons w ρ).get (names (n + 1) y)
      by_cases h : y.val < n
      · rw [names_old (n := n) h, names_old (n := n + 1) (x := y.succ) (Nat.succ_lt_succ h)]
        exact snoc_get ρ v (Fin.succ ⟨y.val, h⟩)
      · rw [names_last (n := n) h, names_last (n := n + 1) (x := y.succ) fun h' => h (Nat.lt_of_succ_lt_succ h')]
        rfl

theorem values_snoc {n : Nat} (ρ : Env (bits n)) (v : Val bitTy) : values (snoc ρ v) = push (some (toBit v)) (values ρ) := by
  funext x
  unfold values
  rw [snoc_get]
  refine Fin.cases rfl (fun _ => rfl) x

theorem opened_outcomes {q : Typed} : ∀ {m : Nat} (r : Raw m), opened r = some q →
    ((inputs (bits m)).flatMap fun ρ => r.outcomes (values ρ)) = (inputs (bits q.1)).map q.2.eval
  | m, .bind e r, h => by
    rcases opened_cases _ h with ⟨r', e, h⟩ | ⟨p, hp, _⟩
    · cases e
      rw [← opened_outcomes r h, inputs_snoc, List.flatMap_assoc]
      refine congrArg (fun g => (inputs (bits m)).flatMap g) (funext fun ρ => ?_)
      rw [List.flatMap_map]
      simp only [values_snoc]; rfl
    · cases hp
  | m, .lit b, h | m, .test e a b, h | m, .post e a, h | m, .eq a b, h | m, .var x, h | m, .free, h | m, .pick b bs, h
  | m, .or a b, h => by
    rcases opened_cases _ h with ⟨_, e, _⟩ | ⟨p, hp, rfl⟩
    · cases e
    · simp only [body_eval _ _ hp]
      exact List.map_eq_flatMap.symm

/-! ## The two steps together -/

section Join

variable {o : Option (Raw 0)} {p : Typed}

/-- The program of a query over the reference's bits. The runtime's search of the query is this one, carried back
(`REP67.searchAt_ref`). -/
def refer (q : Program _root_.Bool.L) : Program Ref := fun n s => (q n s).toRef

theorem joined_some (hp : joined o = some p) : ∃ r, o = some r ∧ opened r.given = some p := Option.bind_eq_some_iff.mp hp

theorem joined_alike {q : Program _root_.Bool.L} (h : Follows q o) (hp : joined o = some p) (n : Nat) :
    Alike (refer q (n + 1) .root) p.2.term := by
  obtain ⟨r, rfl, hr⟩ := joined_some hp
  obtain ⟨_, e, h⟩ := h
  cases e
  have := opened_probe n _ hr
  rw [show holes 0 = nobody from funext fun x => x.elim0] at this
  intro D
  exact (congrArg (KicsLean.Bool.L.probe D) (h (n + 1) .root)).trans (this D)

/-- **The runtime's search of the generated query is that of the typed text**, at the root, at every positive fuel and budget:
the same answers, flags and nodes. -/
theorem joined_search {q : Program _root_.Bool.L} (h : Follows q o) (hp : joined o = some p) (n budget : Nat) :
    searchAt (refer q) (n + 1) budget = searchAt p.2.program 0 budget := by
  unfold searchAt
  rw [(joined_alike h hp n).bfs]; rfl

/-- **So is the client of step REP69**, in every world, with all that it reports. -/
theorem joined_client {q : Program _root_.Bool.L} (h : Follows q o) (hp : joined o = some p) (W : REP51.World)
    (g : Answer Ref → Bool) (n budget : Nat) : count W g (refer q) (n + 1) budget = count W g p.2.program 0 budget := by
  unfold count
  rw [(joined_alike h hp n).go]; rfl

/-- **The two worlds correspond**: the same names in the same order, each with the number of values of its type. -/
theorem joined_world (hp : joined o = some p) : REP76.world o .root = flat (world 0 (bits p.1)) := by
  obtain ⟨r, rfl, hr⟩ := joined_some hp
  obtain ⟨j, hj, hd⟩ := opened_draws _ hr
  show r.world (.at .root) = _
  rw [← r.given_world, flat_bits, hj, Nat.zero_add]
  show Src.worldOf _ (r.given.alloc 0).1.draws = _
  rw [hd]
  exact List.map_map

/-- **The two texts have the same count.** -/
theorem joined_ways (hp : joined o = some p) (v : Bool) : REP76.ways o v = p.2.ways v := by
  obtain ⟨r, rfl, hr⟩ := joined_some hp
  have h := opened_outcomes _ hr
  show r.ways v = _
  rw [← r.given_ways]
  unfold Raw.ways REP77.Src.ways
  have e : (inputs (bits 0)).flatMap (fun ρ => r.given.outcomes (values ρ)) = r.given.outcomes nobody := by
    show r.given.outcomes (values .nil) ++ [] = _
    rw [List.append_nil]; exact congrArg _ (funext fun x => x.elim0)
  rw [← e, h, List.countP_map]; rfl

/-! ## The client -/

/-- Why a count is refused: the text is outside the shared fragment, or the list of unknowns isn't that of the text. -/
inductive Refusal
  | text
  | world (f : Fault)
  deriving DecidableEq

/-- **The client.** It takes the generated program, the text that the reader made of the query, and a list of unknowns. It checks
the list against the text, and then it searches the generated program, for one round. **The fuel is `n + 1`**: without fuel the
runtime cuts each match on an unknown, nothing waits, and the count would be 0 and called exact. -/
def countQuery (q : Program _root_.Bool.L) (o : Option (Raw 0)) (W : REP51.World) (n budget : Nat) : Except Refusal Count :=
  match joined o with
  | none => .error .text
  | some p => match audit p.2 W with
    | some f => .error (.world f)
    | none => .ok (count W bit (refer q) (n + 1) budget)

variable {q : Program _root_.Bool.L} {W : REP51.World} {n budget : Nat} {c : Count}

/-- With the agreement proof, what the client says is what step REP77's client says of the typed text. -/
theorem countQuery_ok (h : Follows q o) (hc : countQuery q o W n budget = .ok c) :
    ∃ p, joined o = some p ∧ counted p.2 W budget = .ok c := by
  unfold countQuery at hc
  split at hc
  · cases hc
  · next p hp =>
    refine ⟨p, hp, ?_⟩
    unfold counted
    cases ha : audit p.2 W with
    | some f => rw [ha] at hc; cases hc
    | none =>
      rw [ha] at hc; cases hc
      exact congrArg Except.ok (joined_client h hp W bit n budget).symm

/-- **An accepted and exact count is that of the text as the user wrote it.** The premises are the agreement proof of step REP76
and the client's own word. Nothing is said about a path, a type or a world. -/
theorem countQuery_exact (h : Follows q o) (hc : countQuery q o W n budget = .ok c) (he : c.exact = true) (v : Bool) :
    c.low v = REP76.ways o v := by
  obtain ⟨p, hp, hc⟩ := countQuery_ok h hc
  exact (counted_exact p.2 hc he v).1.trans (joined_ways hp v).symm

/-- **The reply is the runtime's** for the generated query, with its raw flags, for the nodes that were visited. -/
theorem countQuery_reply (h : Follows q o) (hc : countQuery q o W n budget = .ok c) :
    searchAt q (n + 1) c.reply.nodes = carried _root_.Bool.L.refIso.toRefMaps c.reply ∧ c.reply.nodes ≤ budget := by
  obtain ⟨p, hp, hc⟩ := countQuery_ok h hc
  have := counted_raw p.2 hc
  refine ⟨?_, this.2⟩
  refine (searchAt_ref _root_.Bool.L.refIso.toRefMaps q (n + 1) _).trans (congrArg _ ?_)
  exact (joined_search h hp n _).trans this.1.symm

/-- **The two counts are one**: step REP76's, from its bound on, and step REP77's, once it is exact. Each has its own world. -/
theorem countQuery_total (h : Follows q o) (hS : reads o = true) (hc : countQuery q o W n budget = .ok c)
    (he : c.exact = true) {b : Nat} (hb : nodes o ≤ b) (v : Bool) :
    total _root_.Bool.L.refIso (REP76.world o .root) (started q .root) (n + 1) b v = c.low v :=
  (h.count hS .root n hb v).trans (countQuery_exact h hc he v).symm

/-- **A wrong list of unknowns is refused**, at every fuel and budget. -/
theorem countQuery_refused (hp : joined o = some p) (hW : W ≠ world 0 (bits p.1)) (n budget : Nat) :
    ∃ f, countQuery q o W n budget = .error (.world f) := by
  unfold countQuery
  rw [hp]; dsimp only
  cases ha : audit p.2 W with
  | some f => exact ⟨f, rfl⟩
  | none => exact absurd ((audit_iff p.2 W).mp ha) hW

end Join

end Cleap.REP91
