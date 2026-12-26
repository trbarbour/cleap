import Cleap.Bridge.REP43Plan

/-!
# Cleap.Bridge.REP43Toss: a client with a choice of its own packs two tests into one (step REP43)

doc/TASK-LEAN-AFTER-692.md; doc/DESIGN.md D24, D33, Q22. The clients of `Cleap/Bridge/REP43Plan.lean` make no choice of
their own. This module shows why that has to be said. The client `t ? t'` tosses a coin and is then one of two clients. A
test looks at every list of alternatives, so it covers both.

**`two_in_one`**: `t ? t'` agrees on two pieces exactly if `t` and `t'` do. Each run still asks the questions of one
client only. So a count of clients says nothing if a client may make a choice.
-/

namespace Cleap.Trace.Obs.FieldsEnv

open KicsLean

namespace Adaptive

section Toss

variable {a : Ty} {e e' : Tm [] a} {n : Nat}

/-- The client that tosses a coin, and is `p₀` or `p₁`. -/
def toss₂ (site : Nat) (p₀ p₁ : Plan a n []) : Tm [.shared a] (Out n) := .choice site p₀.tm p₁.tm

/-- The client's own choice, if the shared program has `m` choices. -/
def ownId (m : Nat) (p₀ p₁ : Plan a n []) : ID := .prog [0 + p₀.tm.sites + p₁.tm.sites, m]

/-- The places of the program, and those of the client beside it. -/
def places (e : Tm [] a) (t : Tm [.shared a] (Out n)) : ID → Option Nat
  | .prog p => match p.reverse with
    | m :: k :: rest => if m = 0 + e.sites then t.place (.cons (b := .shared a) () .nil) 0 k rest else placeOf e (.prog p)
    | _ => placeOf e (.prog p)
  | .arg i k => placeOf e (.arg i k)

theorem places_client (e : Tm [] a) (t : Tm [.shared a] (Out n)) (k : Nat) (q : List Nat) :
    places e t (.prog (q ++ k :: [0 + e.sites])) = t.place (.cons (b := .shared a) () .nil) 0 k q.reverse := by
  unfold places
  dsimp only
  rw [List.reverse_append]
  exact ite_eq_left rfl

theorem places_reg (e : Tm [] a) (t : Tm [.shared a] (Out n)) (i : ID) (h : Reg [] 0 (0 + e.sites) i) :
    places e t i = placeOf e i := by
  obtain ⟨q, k, rfl, _, hk⟩ := h
  unfold places
  dsimp only
  rw [List.reverse_append]
  show (match k :: q.reverse with
    | m :: k :: rest => _
    | _ => _) = _
  cases q.reverse with
  | nil => rfl
  | cons j r => exact ite_eq_right (Nat.ne_of_lt hk)

/-- The run of the client, as readings of the two plans. -/
theorem run_toss (e : Tm [] a) (site : Nat) (p₀ p₁ : Plan a n []) (ks : List Bool) :
    let P := places e (toss₂ site p₀ p₁)
    let i := ownId (0 + e.sites) p₀ p₁
    Same P (Log P) (run (.letS e (toss₂ site p₀ p₁)) ks) (match ks with
      | [] => .need i
      | false :: ks => p₀.follow (copy e 0 []) [(i, dec false)] ks
      | true :: ks => p₁.follow (copy e 0 []) [(i, dec true)] ks) := by
  intro P i
  have h := run_shared e (toss₂ site p₀ p₁) 0 (P := P) (s := []) (s₁ := [0 + e.sites])
    (fun k h₀ hk q => (places_reg e _ _ ⟨q, k, rfl, h₀, hk⟩).trans (placeOf_placed e k h₀ hk q))
    (fun k _ _ q => places_client e _ k q) (fun i ⟨q, k, hi, _⟩ ⟨q', k', hi', _, hk'⟩ => by
      rw [hi] at hi'
      injection hi' with hi'
      rw [List.append_cons] at hi'
      have := (List.append_inj' hi' rfl).2
      cases this
      exact Nat.lt_irrefl _ hk') ks
  have hw : ∀ (p : Plan a n []) (b : Bool) (k : Nat) (ks : List Bool),
      whole (Out n) (tr kics 0 p.tm (.cons (b := .shared a) (copy e 0 []) .nil) [0 + e.sites] k) [(i, dec b)] ks =
        p.follow (copy e 0 []) [(i, dec b)] ks := fun p b k ks =>
    Plan.whole_tm (copy_local e 0 [] (D₀ := [(i, dec b)]) (E₀ := [(i, dec b)])
      (fun x hx => ⟨b, by cases List.mem_singleton.mp hx; rfl⟩) (fun _ _ => rfl)) _ p k (PairEnv.beside_refl ..) ks
  have hc : whole (Out n) (tr kics 0 (toss₂ site p₀ p₁) (.cons (b := .shared a) (copy e 0 []) .nil) [0 + e.sites] 0)
      [] ks = _ := congrArg (Walk.bind · _) (walk_choice (a := Out n) i [0, 0] _ [] ks)
  refine Eq.mp (congrArg (Same P (Log P) (run (.letS e (toss₂ site p₀ p₁)) ks)) (hc.trans ?_)) h
  match ks with
  | [] => rfl
  | false :: ks => exact hw p₀ false _ ks
  | true :: ks => exact hw p₁ true _ ks

/-- A decision of the client is only one more entry of the log. -/
theorem aside (e e' : Tm [] a) (t t' : Tm [.shared a] (Out n)) (p : Plan a n []) {i j : ID}
    (hi : ¬ Reg [] 0 (0 + e.sites) i) (hj : ¬ Reg [] 0 (0 + e'.sites) j) (hij : places e t i = places e' t' j)
    (b : Bool) (ks : List Bool) :
    LikeLog (places e t) (places e' t') (p.follow (copy e 0 []) [(i, dec b)] ks)
        (p.follow (copy e' 0 []) [(j, dec b)] ks) ↔
      LikeLog (placeOf e) (placeOf e') (p.follow (copy e 0 []) [] ks) (p.follow (copy e' 0 []) [] ks) := by
  have key : ∀ (e : Tm [] a) (i : ID), ¬ Reg [] 0 (0 + e.sites) i → Like (fun i j => i = j ∧ Reg [] 0 (0 + e.sites) i)
      (fun v D v' E => v = v' ∧ Beside (Reg [] 0 (0 + e.sites)) [(i, dec b)] [] D E)
      (p.follow (copy e 0 []) [(i, dec b)] ks) (p.follow (copy e 0 []) [] ks) := fun e i hi =>
    Plan.follow_sim (copy_local e 0 [] (D₀ := [(i, dec b)]) (E₀ := [])
      (fun x hx => ⟨b, by cases List.mem_singleton.mp hx; rfl⟩)
      (fun j hj => Grows.lookup_cons_ne (fun h => hi (by cases h; exact hj)) _ _)) p (PairEnv.beside_refl ..) ks
  have h₁ := key e i hi
  have h₂ := key e' j hj
  have view : ∀ (e : Tm [] a) (t : Tm [.shared a] (Out n)) {l : DecisionMap}, (∀ x ∈ l, Reg [] 0 (0 + e.sites) x.1) →
      l.map (decisionView (places e t)) = l.map (decisionView (placeOf e)) := fun e t l hl =>
    List.map_congr_left fun x hx => by
      show (places e t x.1, _) = (placeOf e x.1, _)
      rw [places_reg e t _ (hl x hx)]
  revert h₁ h₂
  generalize p.follow (copy e 0 []) [(i, dec b)] ks = w₁
  generalize p.follow (copy e 0 []) [] ks = w₂
  generalize p.follow (copy e' 0 []) [(j, dec b)] ks = w₃
  generalize p.follow (copy e' 0 []) [] ks = w₄
  cases w₁ <;> cases w₂ <;> intro h₁ <;> first | exact h₁.elim | skip
  all_goals cases w₃ <;> cases w₄ <;> intro h₂ <;> first | exact h₂.elim | exact Iff.rfl | skip
  · obtain ⟨rfl, rfl, l, rfl, rfl, _, hl⟩ := h₁
    obtain ⟨rfl, rfl, l', rfl, rfl, _, hl'⟩ := h₂
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    rw [List.append_nil, List.append_nil, List.map_append, List.map_append, view e t hl, view e' t' hl']
    have hx : [(i, dec b)].map (decisionView (places e t)) = [(j, dec b)].map (decisionView (places e' t')) := by
      show [(places e t i, _)] = [(places e' t' j, _)]
      rw [hij]
    rw [hx]
    exact ⟨List.append_cancel_right, fun h => by rw [h]⟩
  · obtain ⟨rfl, hr⟩ := h₁
    obtain ⟨rfl, hr'⟩ := h₂
    show places e t _ = places e' t' _ ↔ _
    rw [places_reg e t _ hr, places_reg e' t' _ hr']
    exact Iff.rfl

theorem own_apart (e : Tm [] a) (p₀ p₁ : Plan a n []) : ¬ Reg [] 0 (0 + e.sites) (ownId (0 + e.sites) p₀ p₁) := by
  rintro ⟨q, k, h, _, hk⟩
  injection h with h
  have := (List.append_inj' (s₁ := [0 + p₀.tm.sites + p₁.tm.sites]) (t₁ := [0 + e.sites]) h rfl).2
  cases this
  exact Nat.lt_irrefl _ hk

/-- The client's choice has the site that its text gives. -/
theorem own_place (e : Tm [] a) (site : Nat) (p₀ p₁ : Plan a n []) :
    places e (toss₂ site p₀ p₁) (ownId (0 + e.sites) p₀ p₁) = some site := by
  refine (places_client e _ _ []).trans ?_
  show (if _ < _ then _ else if _ < _ then _ else if _ = _ then _ else _) = _
  rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right ..)), ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
  rfl

/-- **Two clients in one.** The client that tosses a coin agrees on two programs exactly if both of its branches do. -/
theorem two_in_one (site : Nat) (p₀ p₁ : Plan a n []) :
    Agree (.letS e (toss₂ site p₀ p₁)) (.letS e' (toss₂ site p₀ p₁)) ↔
      Agree (.letS e p₀.tm) (.letS e' p₀.tm) ∧ Agree (.letS e p₁.tm) (.letS e' p₁.tm) := by
  rw [plan_iff, plan_iff]
  have hP := (own_place e site p₀ p₁).trans (own_place e' site p₀ p₁).symm
  have look := fun ks => outcome_iff (run_toss e site p₀ p₁ ks) (run_toss e' site p₀ p₁ ks)
  have off := fun (p : Plan a n []) b ks => aside e e' (toss₂ site p₀ p₁) (toss₂ site p₀ p₁) p
    (own_apart e p₀ p₁) (own_apart e' p₀ p₁) hP b ks
  constructor
  · exact fun h => ⟨fun ks => (off p₀ false ks).mp ((look (false :: ks)).mp (h (false :: ks))),
      fun ks => (off p₁ true ks).mp ((look (true :: ks)).mp (h (true :: ks)))⟩
  · rintro ⟨h₀, h₁⟩ ks
    refine (look ks).mpr ?_
    match ks with
    | [] => exact hP
    | false :: ks => exact (off p₀ false ks).mpr (h₀ ks)
    | true :: ks => exact (off p₁ true ks).mpr (h₁ ks)

end Toss

/-- **The same for a piece in its environment**: a real client that answers for two plans. -/
theorem two_clients {c : Ty} {d : Tm [] c} {e e' : Tm [.shared c] .bit} {n : Nat} (site : Nat) (p₀ p₁ : Chooser c n) :
    Agree (.letS d (.letS e (packed (toss₂ site p₀ p₁)))) (.letS d (.letS e' (packed (toss₂ site p₀ p₁)))) ↔
      SameBy d e e' p₀ ∧ SameBy d e e' p₁ :=
  Iff.trans ⟨fun h => (packed_agree d e _).trans (h.trans (packed_agree d e' _).symm),
    fun h => (packed_agree d e _).symm.trans (h.trans (packed_agree d e' _))⟩
    ((two_in_one site p₀ p₁).trans (and_congr (plan_iff p₀) (plan_iff p₁)))

end Adaptive

end Cleap.Trace.Obs.FieldsEnv
