import Cleap.Bridge.REP27Follow
library_module bridge

/-!
# Cleap.Bridge.REP27Pair: a piece in a fixed environment that is a pair of bits (step REP27)

doc/TASK-LEAN-AFTER-562.md; doc/DESIGN.md D24, D33, Q22. The language is that of step C6. A closed program `d` is a
pair of bits, a piece `e` that gives a bit may use it, and the client shares both: `let p := d; let y := e; t`.

By steps REP5 and REP18 the clients are decided by the orders in which the three bits `p.1`, `p.2` and `y` can be asked
for, without repetitions: 15 of them. **Eight are enough** (`pair_env_iff`): some of the bits of `p`, then `y`, then
**at most one** bit of `p` more; and if both bits of `p` come first, their order doesn't matter.

* `Touched`: after the piece, a bit of `p` is known, or no choice of `d` has been made (`piece_touches`).
* `cross`: that is why two bits after `y` need no test of their own. If a bit is known in one of the two programs and
  costs nothing, it costs nothing in the other.
* `demands_swap` (`Cleap/Bridge/REP27Follow.lean`): why the order of the two bits before `y` doesn't matter.

None of the eight can be left out, and for three bits one bit after `y` isn't enough (`Cleap/Tests/REP27Env.lean`).
-/

namespace Cleap.Trace.Obs.PairEnv

open KicsLean

/-! ## From demands back to a test -/

theorem flat_inj {a : Ty} : ∀ (ls : List (Leaf a)) {v w : Val (tupTy ls)}, flat ls v = flat ls w → v = w
  | [], _, _, h => (List.cons.inj h).1
  | _ :: ls, (_, _), (_, _), h => by
    obtain ⟨h₁, h₂⟩ := List.cons.inj h
    cases h₁
    cases flat_inj ls h₂
    rfl

/-- **A test, from its demands**, for two programs numbered at the root. -/
theorem test_of_demands {a : Ty} {e e' : Tm [] a} {l : Leaf a} {ls : List (Leaf a)}
    (h : ∀ ks, LikeLog (placeOf e) (placeOf e') (demands (l :: ls) (copy e 0 []) [] ks)
      (demands (l :: ls) (copy e' 0 []) [] ks)) : Agree (.letS e (tup l ls)) (.letS e' (tup l ls)) := fun ks => by
  have h₀ : ∀ {k}, ¬ k < 0 + (tup l ls).sites := fun {k} => by rw [tup_sites]; exact Nat.not_lt_zero k
  refine (outcome_iff
    (run_shared e (tup l ls) 0 (placeOf_placed e) (s₁ := []) (fun _ _ hk => (h₀ hk).elim)
      (fun _ ⟨_, _, _, _, hk⟩ => (h₀ hk).elim) ks)
    (run_shared e' (tup l ls) 0 (placeOf_placed e') (s₁ := []) (fun _ _ hk => (h₀ hk).elim)
      (fun _ ⟨_, _, _, _, hk⟩ => (h₀ hk).elim) ks)).mpr ?_
  have hx : ∀ e : Tm [] a, SimVal _ _ a (copy e 0 []) (copy e 0 []) := fun e =>
    tr_local e 0 [] (D₀ := []) (E₀ := []) (fun _ h => (List.not_mem_nil h).elim) (fun _ _ => rfl)
  have hB : ∀ R, Beside R [] [] [] [] := fun _ => ⟨[], rfl, rfl, fun _ h => (List.not_mem_nil h).elim, fun _ h =>
    (List.not_mem_nil h).elim⟩
  have h := h ks
  rw [← whole_tup (hx e) 0 [] 0 l ls (hB _) ks, ← whole_tup (hx e') 0 [] 0 l ls (hB _) ks] at h
  revert h
  show Like _ _ (Walk.bind (Trace.whole _ (tr kics 0 (tup l ls) (.cons (b := .shared a) (copy e 0 []) .nil) [] 0)
      [] ks) _) (Walk.bind (Trace.whole _ (tr kics 0 (tup l ls) (.cons (b := .shared a) (copy e' 0 []) .nil) [] 0)
      [] ks) _) →
    Like _ _ (Trace.whole _ (tr kics 0 (tup l ls) (.cons (b := .shared a) (copy e 0 []) .nil) [] 0) [] ks)
      (Trace.whole _ (tr kics 0 (tup l ls) (.cons (b := .shared a) (copy e' 0 []) .nil) [] 0) [] ks)
  generalize Trace.whole _ (tr kics 0 (tup l ls) (.cons (b := .shared a) (copy e 0 []) .nil) [] 0) [] ks = w
  generalize Trace.whole _ (tr kics 0 (tup l ls) (.cons (b := .shared a) (copy e' 0 []) .nil) [] 0) [] ks = w'
  cases w <;> cases w' <;> intro h <;> first | exact h.elim | exact h | skip
  exact ⟨h.1, flat_inj ls h.2.1, h.2.2⟩

/-- **A test and its demands say the same.** The demands are much faster to compute. -/
theorem test_iff_demands {a : Ty} {e e' : Tm [] a} {l : Leaf a} {ls : List (Leaf a)} :
    Agree (.letS e (tup l ls)) (.letS e' (tup l ls)) ↔ ∀ ks, LikeLog (placeOf e) (placeOf e')
      (demands (l :: ls) (copy e 0 []) [] ks) (demands (l :: ls) (copy e' 0 []) [] ks) :=
  ⟨fun h => demands_of_test h 0 (placeOf_placed e) (placeOf_placed e'), test_of_demands⟩

/-! ## One demand more -/

section Snoc

variable {a : Ty} {x x' : L a} {P P' : ID → Option Nat} {g : List (Leaf a)} {l : Leaf a}

/-- What a longer test says after the shorter one. -/
theorem after (h : ∀ ks, LikeLog P P' (demands (g ++ [l]) x [] ks) (demands (g ++ [l]) x' [] ks)) {u vs : List Bool}
    {D E : DecisionMap} (h₁ : demands g x [] u = .ok vs D []) (h₂ : demands g x' [] u = .ok vs E []) (r : List Bool) :
    LikeLog P P' (demand l x D r) (demand l x' E r) := by
  have T := h (u ++ r)
  obtain ⟨⟨w₁, hw₁, e₁⟩, _, _⟩ := demands_ends g _ h₁
  obtain ⟨⟨w₂, hw₂, e₂⟩, _, _⟩ := demands_ends g _ h₂
  rw [List.append_nil] at hw₁ hw₂
  subst hw₁
  subst hw₂
  rw [demands_snoc, demands_snoc, e₁, e₂] at T
  change Like _ _ ((demand l _ D r).bind _) ((demand l _ E r).bind _) at T
  cases hr : demand l x D r <;> cases hr' : demand l x' E r <;>
    rw [hr, hr'] at T <;> first | exact T.elim | exact T | skip
  exact ⟨T.1, List.singleton_inj.mp (List.append_cancel_left T.2.1), T.2.2⟩

/-- **A test with one demand more**, from the shorter one and the last demand. -/
theorem snoc (h : ∀ ks, LikeLog P P' (demands g x [] ks) (demands g x' [] ks))
    (hl : ∀ {u vs D E}, demands g x [] u = .ok vs D [] → demands g x' [] u = .ok vs E [] →
      D.map (decisionView P) = E.map (decisionView P') → ∀ r, LikeLog P P' (demand l x D r) (demand l x' E r))
    (ks : List Bool) : LikeLog P P' (demands (g ++ [l]) x [] ks) (demands (g ++ [l]) x' [] ks) := by
  rw [demands_snoc, demands_snoc]
  have T := h ks
  cases hr : demands g x [] ks <;> cases hr' : demands g x' [] ks <;>
    rw [hr, hr'] at T <;> first | exact T.elim | exact T | skip
  rename_i vs D r vs' E r'
  obtain ⟨hrr, hv, hD⟩ := T
  cases hrr
  cases hv
  obtain ⟨⟨u, hu, m₁⟩, _, _⟩ := demands_ends g _ hr
  obtain ⟨⟨u', hu', m₂⟩, _, _⟩ := demands_ends g _ hr'
  cases List.append_cancel_right (hu.symm.trans hu')
  have m₁ := m₁ []
  have m₂ := m₂ []
  rw [List.append_nil] at m₁ m₂
  exact (hl m₁ m₂ hD r).bind fun _ _ _ _ _ ⟨hv, hD⟩ => ⟨rfl, by rw [hv], hD⟩

end Snoc

/-! ## The environment -/

/-- A pair of bits. -/
abbrev EnvTy : Ty := .pair .bit .bit

section Env

variable (d : Tm [] EnvTy)

/-- The choices of the environment. -/
abbrev Env : ID → Prop := Reg [] 0 (0 + d.sites)

/-- The bit `l` of the environment is known, and stays so. -/
def Known (l : Leaf EnvTy) (D : DecisionMap) : Prop :=
  ∃ v, ∀ E, Ext D E → ∀ r, demand l (copy d 0 []) E r = .ok v E r

/-- **What a piece leaves of its environment**: a bit is known, or nothing has been decided. -/
def Touched (D : DecisionMap) : Prop := Known d (.fst .bit) D ∨ Known d (.snd .bit) D ∨ LookOn (Env d) D []

variable {d}

theorem Known.mono {l : Leaf EnvTy} {D E : DecisionMap} (h : Known d l D) (hE : Ext D E) : Known d l E :=
  let ⟨v, h⟩ := h
  ⟨v, fun _ h' => h _ (hE.trans h')⟩

theorem beside_refl (R : ID → Prop) (D E : DecisionMap) : Beside R D E D E :=
  ⟨[], rfl, rfl, fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩

theorem env_local {D E : DecisionMap} (hT : TwoMap D) (h : LookOn (Env d) D E) (l : Leaf EnvTy) (r : List Bool) :
    Like (fun i j => i = j ∧ Env d i) (fun v D' v' E' => v = v' ∧ Beside (Env d) D E D' E')
      (demand l (copy d 0 []) D r) (demand l (copy d 0 []) E r) :=
  copy_local d 0 [] hT h l D E (beside_refl ..) r

theorem known_of_ok {l : Leaf EnvTy} {D D' : DecisionMap} {ks r : List Bool} {v : Bool}
    (h : demand l (copy d 0 []) D ks = .ok v D' r) : Known d l D' := ⟨v, (demand_ends l _ h).settled⟩

/-- The maps between which the piece moves. -/
def Moved (d : Tm [] EnvTy) (D E : DecisionMap) : Prop := D = E ∧ TwoMap D ∧ Touched d D

/-- A choice that isn't the environment's leaves it as it was. -/
theorem moved_free {i : ID} (hi : ¬ Env d i) : Free (· = ·) (Moved d) i := by
  refine ⟨rfl, fun h => by rw [h.1], fun h hd => two_look h.2.1 hd, ?_⟩
  rintro D _ ⟨rfl, hT, h⟩ hl k
  refine ⟨rfl, hT.cons i k, ?_⟩
  rcases h with h | h | h
  · exact .inl (h.mono (Ext.cons hl _))
  · exact .inr (.inl (h.mono (Ext.cons hl _)))
  · refine .inr (.inr fun j hj => ?_)
    exact (Grows.lookup_cons_ne (fun hij => hi (by cases hij; exact hj)) _ _).trans (h j hj)

theorem env_moved : SimVal (· = ·) (Moved d) EnvTy (copy d 0 []) (copy d 0 []) := by
  rintro l D _ ⟨rfl, hT, _⟩ ks
  have h := env_local (d := d) hT (fun _ _ => rfl) l ks
  cases hr : demand l (copy d 0 []) D ks with
  | need i => rfl
  | bad => rw [hr] at h; exact h.elim
  | ok v D' r =>
    rw [hr] at h
    obtain ⟨_, _, n, hn, _, hnT, _⟩ := h
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · rw [hn]; exact two_append hnT hT
    · match l, hr with
      | .fst .bit, hr => exact .inl (known_of_ok hr)
      | .snd .bit, hr => exact .inr (.inl (known_of_ok hr))

/-- The places of the piece, and none for the environment. -/
def pieceOnly (d : Tm [] EnvTy) (e : Tm [.shared EnvTy] .bit) : ID → Option Nat
  | .prog p => match p.reverse with
    | [] => none
    | k :: rest => if k < 0 + d.sites then none else (Tm.letS d e).place .nil 0 k rest
  | .arg _ _ => none

theorem pieceOnly_prog (e : Tm [.shared EnvTy] .bit) (q : List Nat) (k : Nat) :
    pieceOnly d e (.prog (q ++ k :: [])) =
      if k < 0 + d.sites then none else (Tm.letS d e).place .nil 0 k q.reverse := by
  unfold pieceOnly
  dsimp only
  rw [List.reverse_append]
  rfl

/-- The piece, in the environment. -/
def piece (d : Tm [] EnvTy) (e : Tm [.shared EnvTy] .bit) : L .bit :=
  tr kics 0 e (.cons (b := .shared EnvTy) (copy d 0 []) .nil) [] (0 + d.sites)

/-- **After the piece a bit of the environment is known, or nothing of it has been decided.** -/
theorem piece_touches (e : Tm [.shared EnvTy] .bit) {D : DecisionMap} {ks r : List Bool} {v : Bool}
    (h : demand .bit (piece d e) [] ks = .ok v D r) : TwoMap D ∧ Touched d D := by
  have hF : Fits (Free (· = ·) (Moved d)) e (.cons (b := .shared EnvTy) () .nil) [] (0 + d.sites) := by
    refine fits_of_placed (κ := Unit) (P := fun _ => pieceOnly d e) (π := fun _ => .cons (b := .shared EnvTy) () .nil)
      (fun i site hi => moved_free ?_) e (fun _ k hk hk' q => ?_) (.shared .nil)
    · rintro ⟨q, k, rfl, _, hk⟩
      have hi := hi ()
      rw [pieceOnly_prog, ite_eq_left hk] at hi
      cases hi
    · have hk := Nat.not_lt.mpr hk
      exact ((pieceOnly_prog e q k).trans (ite_eq_right hk)).trans (place_body d e .nil _ hk)
  have hs := tr_sim 0 e hF (.shared env_moved .nil) .bit [] []
    ⟨rfl, fun _ h => (List.not_mem_nil h).elim, .inr (.inr fun _ _ => rfl)⟩ ks
  change Like _ _ (demand .bit (piece d e) [] ks) (demand .bit (piece d e) [] ks) at hs
  rw [h] at hs
  exact hs.2.2.2

/-! ## Two bits after the piece -/

variable {P P' : ID → Option Nat} {D E : DecisionMap}

/-- **What costs nothing in one program costs nothing in the other.** -/
theorem known_across (hE : TwoMap E) (hlog : D.map (decisionView P) = E.map (decisionView P')) {l : Leaf EnvTy}
    (h : ∀ r, LikeLog P P' (demand l (copy d 0 []) D r) (demand l (copy d 0 []) E r)) (hk : Known d l D) :
    ∃ v, (∀ r, demand l (copy d 0 []) D r = .ok v D r) ∧ ∀ r, demand l (copy d 0 []) E r = .ok v E r := by
  obtain ⟨v, hv⟩ := hk
  refine ⟨v, hv D (Ext.refl D), fun r => ?_⟩
  have h := h r
  have hl := env_local (d := d) hE (fun _ _ => rfl) l r
  rw [hv D (Ext.refl D)] at h
  cases hr : demand l (copy d 0 []) E r with
  | need i => rw [hr] at h; exact h.elim
  | bad => rw [hr] at h; exact h.elim
  | ok v' E' r' =>
    rw [hr] at h hl
    obtain ⟨rfl, rfl, hD⟩ := h
    obtain ⟨_, _, n, rfl, _⟩ := hl
    have hn : (n ++ E).length = E.length := by
      have := congrArg List.length (hD.symm.trans hlog)
      rwa [List.length_map, List.length_map] at this
    rw [List.length_append] at hn
    cases List.eq_nil_of_length_eq_zero (Nat.add_right_cancel (hn.trans (Nat.zero_add _).symm))
    rfl

theorem swap_log {Q Q' : ID → Option Nat} {α : Type} {r r' : Walk α} (h : LikeLog Q Q' r r') : LikeLog Q' Q r' r := by
  cases r <;> cases r' <;> first | exact h.elim | exact (show _ = _ from h).symm |
    exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

/-- **The second bit after the piece needs no test**: each bit after the piece is the same in both programs, so the
bit `m` after the bit `l` is too. -/
theorem cross (hP : ∀ i, Env d i → P i = P' i) (hD : TwoMap D) (hE : TwoMap E) (tD : Touched d D) (tE : Touched d E)
    (hlog : D.map (decisionView P) = E.map (decisionView P'))
    (h : ∀ l r, LikeLog P P' (demand l (copy d 0 []) D r) (demand l (copy d 0 []) E r)) {l m : Leaf EnvTy}
    (hlm : l ≠ m) {ks s r : List Bool} {v w : Bool} {D₁ E₁ : DecisionMap}
    (h₁ : demand l (copy d 0 []) D ks = .ok v D₁ s) (h₂ : demand l (copy d 0 []) E ks = .ok w E₁ s) :
    LikeLog P P' (demand m (copy d 0 []) D₁ r) (demand m (copy d 0 []) E₁ r) := by
  have hlog₁ : D₁.map (decisionView P) = E₁.map (decisionView P') := by
    have := h l ks
    rw [h₁, h₂] at this
    exact this.2.2
  -- The first bit is known: it changes neither map.
  have first : (∃ v, (∀ r, demand l (copy d 0 []) D r = .ok v D r) ∧ ∀ r, demand l (copy d 0 []) E r = .ok v E r) →
      LikeLog P P' (demand m (copy d 0 []) D₁ r) (demand m (copy d 0 []) E₁ r) := by
    rintro ⟨_, k₁, k₂⟩
    cases (k₁ ks).symm.trans h₁
    cases (k₂ ks).symm.trans h₂
    exact h m r
  -- The second bit is known: it stays so.
  have second : (∃ v, (∀ r, demand m (copy d 0 []) D r = .ok v D r) ∧ ∀ r, demand m (copy d 0 []) E r = .ok v E r) →
      LikeLog P P' (demand m (copy d 0 []) D₁ r) (demand m (copy d 0 []) E₁ r) := by
    rintro ⟨_, k₁, k₂⟩
    rw [(demand_ends m _ (k₁ [])).settled _ (demand_ends l _ h₁).ext,
      (demand_ends m _ (k₂ [])).settled _ (demand_ends l _ h₂).ext]
    exact ⟨rfl, rfl, hlog₁⟩
  have known : ∀ n, Known d n D ∨ Known d n E →
      LikeLog P P' (demand m (copy d 0 []) D₁ r) (demand m (copy d 0 []) E₁ r) := by
    intro n hn
    have hk : ∃ v, (∀ r, demand n (copy d 0 []) D r = .ok v D r) ∧ ∀ r, demand n (copy d 0 []) E r = .ok v E r := by
      rcases hn with hn | hn
      · exact known_across hE hlog (h n) hn
      · obtain ⟨v, k₁, k₂⟩ := known_across hD hlog.symm (fun r => swap_log (h n r)) hn
        exact ⟨v, k₂, k₁⟩
    have two : n = l ∨ n = m := by
      match n, l, m, hlm with
      | .fst .bit, .fst .bit, _, _ => exact .inl rfl
      | .snd .bit, .snd .bit, _, _ => exact .inl rfl
      | .fst .bit, .snd .bit, .fst .bit, _ => exact .inr rfl
      | .snd .bit, .fst .bit, .snd .bit, _ => exact .inr rfl
      | .fst .bit, .snd .bit, .snd .bit, h => exact (h rfl).elim
      | .snd .bit, .fst .bit, .fst .bit, h => exact (h rfl).elim
    rcases two with rfl | rfl
    · exact first hk
    · exact second hk
  rcases tD with k | k | k
  · exact known _ (.inl k)
  · exact known _ (.inl k)
  rcases tE with k' | k' | k'
  · exact known _ (.inr k')
  · exact known _ (.inr k')
  -- Neither program has decided anything of the environment.
  have hDE : LookOn (Env d) D E := fun i hi => (k i hi).trans (k' i hi).symm
  have a₁ := env_local hD hDE l ks
  rw [h₁, h₂] at a₁
  obtain ⟨_, _, n, rfl, rfl, hn, _⟩ := a₁
  have a₂ := env_local (two_append hn hD) (hDE.append n) m r
  revert a₂
  cases demand m (copy d 0 []) (n ++ D) r <;> cases demand m (copy d 0 []) (n ++ E) r <;> intro a₂ <;>
    first | exact a₂.elim | skip
  · obtain ⟨hk, hv, n', rfl, rfl, _, hR⟩ := a₂
    refine ⟨hk, hv, ?_⟩
    rw [List.map_append, List.map_append (l₁ := n'), hlog₁]
    refine congrArg (· ++ _) (List.map_congr_left fun x hx => ?_)
    show (P x.1, _) = (P' x.1, _)
    rw [hP _ (hR x hx)]
  · cases a₂.1
    exact hP _ a₂.2

end Env

/-! ## The fifteen orders, from eight -/

section Main

variable {d : Tm [] EnvTy} {e e' : Tm [.shared EnvTy] .bit}

abbrev p₁ : Leaf (.pair EnvTy .bit) := .fst (.fst .bit)
abbrev p₂ : Leaf (.pair EnvTy .bit) := .fst (.snd .bit)
abbrev res : Leaf (.pair EnvTy .bit) := .snd .bit

/-- The environment and the result, as one value. -/
abbrev both (d : Tm [] EnvTy) (e : Tm [.shared EnvTy] .bit) : L (.pair EnvTy .bit) := copy (pack d e) 0 []

theorem both_env (l : Leaf EnvTy) (D : DecisionMap) (ks : List Bool) :
    demand (.fst l) (both d e) D ks = demand l (copy d 0 []) D ks := rfl
theorem both_res (D : DecisionMap) (ks : List Bool) : demand res (both d e) D ks = demand .bit (piece d e) D ks := rfl

/-- The two programs agree when the bits `g` are asked for in this order. -/
def SameOn (d : Tm [] EnvTy) (e e' : Tm [.shared EnvTy] .bit) (g : List (Leaf (.pair EnvTy .bit))) : Prop :=
  ∀ ks, LikeLog (placeOf (pack d e)) (placeOf (pack d e')) (demands g (both d e) [] ks) (demands g (both d e') [] ks)

/-- The environment has the same places in both programs. -/
theorem env_place (i : ID) (hi : Env d i) : placeOf (pack d e) i = placeOf (pack d e') i := by
  obtain ⟨q, k, rfl, hk, hk'⟩ := hi
  exact ((placeOf_placed (pack d e)).bound k hk hk' q).trans ((placeOf_placed (pack d e')).bound k hk hk' q).symm

/-- **Bits of the environment alone need no test.** -/
theorem env_same : ∀ g : List (Leaf EnvTy), SameOn d e e' (g.map .fst) := fun g ks => by
  have key : ∀ (e : Tm [.shared EnvTy] .bit) (g : List (Leaf EnvTy)) D ks,
      demands (g.map .fst) (both d e) D ks = demands g (copy d 0 []) D ks := by
    intro e g
    induction g with
    | nil => intros; rfl
    | cons l g ih =>
      intro D ks
      show (demand l (copy d 0 []) D ks).bind _ = _
      refine congrArg _ (funext fun v => funext fun D => funext fun ks => ?_)
      exact congrArg (Walk.bind · _) (ih D ks)
  rw [key, key]
  have h := (copy_local d 0 [] (D₀ := []) (E₀ := []) (fun _ h => (List.not_mem_nil h).elim)
    (fun _ _ => rfl)).demands g (beside_refl ..) ks
  revert h
  cases demands g (copy d 0 []) [] ks with
  | bad => exact id
  | need i => exact fun h => env_place i h.2
  | ok v D r =>
    rintro ⟨_, _, n, rfl, _, _, hR⟩
    refine ⟨rfl, rfl, List.map_congr_left fun x hx => ?_⟩
    rw [List.append_nil] at hx
    show (placeOf _ x.1, _) = (placeOf _ x.1, _)
    rw [env_place _ (hR x hx)]

/-- One demand, and the alternatives that it uses. -/
theorem demands_one {a : Ty} {l : Leaf a} {x : L a} {u s : List Bool} {v : Bool} {D : DecisionMap}
    (h : demand l x [] u = .ok v D s) : ∃ u', u = u' ++ s ∧ ∀ r, demands [l] x [] (u' ++ r) = .ok [v] D r := by
  obtain ⟨⟨u', hu, m⟩, _, _⟩ := demand_ends l x h
  refine ⟨u', hu, fun r => ?_⟩
  show (demand l x [] _).bind _ = _
  rw [m]
  rfl

/-- **Both bits after the result**, from each of them after the result. -/
theorem res_two {l m : Leaf EnvTy} (hlm : l ≠ m) (h₀ : SameOn d e e' [res]) (h : ∀ l, SameOn d e e' [res, .fst l]) :
    SameOn d e e' [res, .fst l, .fst m] := by
  refine snoc (g := [res, .fst l]) (h l) fun {u vs D₁ E₁} h₁ h₂ _ r => ?_
  obtain ⟨v, w, D, s, rfl, a₁, a₂⟩ := demands_two h₁
  obtain ⟨v', w', E, s', hvs, b₁, b₂⟩ := demands_two h₂
  cases hvs
  obtain ⟨tD, kD⟩ := piece_touches e a₁
  obtain ⟨tE, kE⟩ := piece_touches e' b₁
  obtain ⟨u₁, hu₁, m₁⟩ := demands_one a₁
  obtain ⟨u₂, hu₂, m₂⟩ := demands_one b₁
  -- The result ends at the same point in both programs, with the same events.
  have r₁ : demands [res] (both d e) [] u = _ := (congrArg _ hu₁).trans (m₁ s)
  have r₂ : demands [res] (both d e') [] u = _ := (congrArg _ hu₂).trans (m₂ s')
  have T := h₀ u
  rw [r₁, r₂] at T
  obtain ⟨rfl, _, hlog⟩ := T
  cases List.append_cancel_right (hu₁.symm.trans hu₂)
  have m₁ := m₁ []
  have m₂ := m₂ []
  rw [List.append_nil] at m₁ m₂
  exact cross env_place tD tE kD kE hlog (fun l r => after (g := [res]) (l := .fst l) (h l) m₁ m₂ r) hlm a₂ b₂

/-- A program numbered at the root has no errors, and decides only between two alternatives. -/
theorem root_run {a : Ty} (e : Tm [] a) (g : List (Leaf a)) (ks : List Bool) :
    Like (fun i j => i = j ∧ Reg [] 0 (0 + e.sites) i)
      (fun v D v' E => v = v' ∧ Beside (Reg [] 0 (0 + e.sites)) [] [] D E)
      (demands g (copy e 0 []) [] ks) (demands g (copy e 0 []) [] ks) :=
  (copy_local e 0 [] (D₀ := []) (E₀ := []) (fun _ h => (List.not_mem_nil h).elim)
    (fun _ _ => rfl)).demands g (beside_refl ..) ks

/-- **Both bits before the result, in the other order.** -/
theorem two_res {l m : Leaf EnvTy} (h : SameOn d e e' [.fst l, .fst m, res]) : SameOn d e e' [.fst m, .fst l, res] := by
  refine snoc (g := [.fst m, .fst l]) (l := res) (env_same [m, l]) fun {u vs D E} h₁ h₂ _ r => ?_
  -- Before the result the two programs are the environment, so there is one map.
  have hDE : D = E := by
    have h₂ : demands [.fst m, .fst l] (both d e) [] u = .ok vs E [] := h₂
    rw [h₁] at h₂
    cases h₂
    rfl
  subst hDE
  have two : TwoMap D := by
    have := root_run (pack d e) [.fst m, .fst l] u
    rw [h₁] at this
    obtain ⟨_, _, n, rfl, _, hn, _⟩ := this
    exact two_append hn fun _ h => (List.not_mem_nil h).elim
  obtain ⟨v, w, u', D', _, k₁, hl⟩ := demands_swap (fun ks => (root_run (pack d e) _ ks).left)
    (fun ks => (root_run (pack d e) _ ks).left) (fun i d hi => two_look two hi) h₁
  have k₂ : demands [.fst l, .fst m] (both d e') [] u' = .ok [w, v] D' [] := k₁
  have T := after (g := [.fst l, .fst m]) (l := res) h k₁ k₂ r
  have hlog : D'.map (decisionView (placeOf (pack d e))) = D'.map (decisionView (placeOf (pack d e'))) := by
    have := env_same (d := d) (e := e) (e' := e') [l, m] u'
    change LikeLog _ _ (demands [.fst l, .fst m] (both d e) [] u') (demands [.fst l, .fst m] (both d e') [] u') at this
    rw [k₁, k₂] at this
    exact this.2.2
  have hlog' : D.map (decisionView (placeOf (pack d e))) = D.map (decisionView (placeOf (pack d e'))) := by
    have := env_same (d := d) (e := e) (e' := e') [m, l] u
    change LikeLog _ _ (demands [.fst m, .fst l] (both d e) [] u) (demands [.fst m, .fst l] (both d e') [] u) at this
    rw [h₁, h₂] at this
    exact this.2.2
  have A := copy_local (pack d e) 0 [] two (fun i _ => (hl i).symm) res D D' (beside_refl ..) r
  have A' := copy_local (pack d e') 0 [] two (fun i _ => (hl i).symm) res D D' (beside_refl ..) r
  revert A A' T
  cases demand res (both d e) D r <;> cases demand res (both d e) D' r <;>
    cases demand res (both d e') D r <;> cases demand res (both d e') D' r <;>
    intro T A A' <;> first | exact A.elim | exact A'.elim | exact T.elim | skip
  · obtain ⟨rfl, rfl, n, rfl, rfl, _⟩ := A
    obtain ⟨rfl, rfl, n', rfl, rfl, _⟩ := A'
    obtain ⟨rfl, rfl, hT⟩ := T
    refine ⟨rfl, rfl, ?_⟩
    rw [List.map_append, List.map_append, hlog] at hT
    rw [List.map_append, List.map_append, hlog', List.append_cancel_right hT]
  · cases A.1
    cases A'.1
    exact T

/-- The orders of the eight tests. -/
def envOrders : List (List (Leaf (.pair EnvTy .bit))) :=
  [[res], [res, p₁], [res, p₂], [p₁, res], [p₂, res], [p₁, res, p₂], [p₂, res, p₁], [p₁, p₂, res]]

/-- **Eight orders decide all.** -/
theorem all_orders (h : ∀ g ∈ envOrders, SameOn d e e' g) (g : List (Leaf (.pair EnvTy .bit))) (hg : g.Nodup) :
    SameOn d e e' g := by
  have hm : g ∈ seqs (Leaf.all (.pair EnvTy .bit)) 3 := mem_seqs Leaf.mem_all hg
    (length_le_of_nodup (xs := Leaf.all _) hg fun x _ => x.mem_all)
  have hs : seqs (Leaf.all (.pair EnvTy .bit)) 3 = [[], [p₁], [p₁, p₂], [p₁, p₂, res], [p₁, res], [p₁, res, p₂],
      [p₂], [p₂, p₁], [p₂, p₁, res], [p₂, res], [p₂, res, p₁], [res], [res, p₁], [res, p₁, p₂], [res, p₂],
      [res, p₂, p₁]] := by decide
  rw [hs] at hm
  have hr : ∀ l : Leaf EnvTy, SameOn d e e' [res, .fst l]
    | .fst .bit => h [res, p₁] (by decide)
    | .snd .bit => h [res, p₂] (by decide)
  have h₀ := h [res] (by decide)
  have all : ∀ g ∈ [[], [p₁], [p₁, p₂], [p₁, p₂, res], [p₁, res], [p₁, res, p₂], [p₂], [p₂, p₁], [p₂, p₁, res],
      [p₂, res], [p₂, res, p₁], [res], [res, p₁], [res, p₁, p₂], [res, p₂], [res, p₂, p₁]], SameOn d e e' g := by
    simp only [List.forall_mem_cons]
    exact ⟨env_same [], env_same [.fst .bit], env_same [.fst .bit, .snd .bit], h _ (by decide), h _ (by decide),
      h _ (by decide), env_same [.snd .bit], env_same [.snd .bit, .fst .bit], two_res (h [p₁, p₂, res] (by decide)),
      h _ (by decide), h _ (by decide), h₀, hr _, res_two (by decide) h₀ hr, hr _, res_two (by decide) h₀ hr,
      fun _ h => (List.not_mem_nil h).elim⟩
  exact all g hm

/-! ## The eight tests -/

/-- The two bits of the environment, and the result, in the client. -/
abbrev askP : Tm [.shared .bit, .shared EnvTy] EnvTy := .var (.there .here)
abbrev askR : Tm [.shared .bit, .shared EnvTy] .bit := .var .here

/-- A client of the environment and the result. -/
abbrev EnvTest : Type := (b : Ty) × Tm [.shared .bit, .shared EnvTy] b

/-- **The eight tests**: the result; one bit of the environment after it, or before it; both around it; and both
before it. -/
def envTests : List EnvTest :=
  [⟨_, askR⟩,
    ⟨_, .pair askR (.fst askP)⟩, ⟨_, .pair askR (.snd askP)⟩,
    ⟨_, .pair (.fst askP) askR⟩, ⟨_, .pair (.snd askP) askR⟩,
    ⟨_, .pair (.fst askP) (.pair askR (.snd askP))⟩, ⟨_, .pair (.snd askP) (.pair askR (.fst askP))⟩,
    ⟨_, .pair (.fst askP) (.pair (.snd askP) askR)⟩]

/-- A test of the two names is a test of the pair of both. -/
theorem test_order {l : Leaf (.pair EnvTy .bit)} {ls : List (Leaf (.pair EnvTy .bit))}
    {t : Tm [.shared .bit, .shared EnvTy] (tupTy ls)}
    (ht : ∀ e : Tm [.shared EnvTy] .bit, Agree (.letS (pack d e) (tup l ls)) (.letS d (.letS e t))) :
    Agree (.letS d (.letS e t)) (.letS d (.letS e' t)) ↔ SameOn d e e' (l :: ls) :=
  Iff.trans ⟨fun h => (ht e).trans (h.trans (ht e').symm), fun h => (ht e).symm.trans (h.trans (ht e'))⟩
    test_iff_demands

/-- **The eight tests and the eight orders**, one by one. -/
theorem envTests_order : ∀ (j : Nat) (h : j < envTests.length),
    Agree (.letS d (.letS e envTests[j].2)) (.letS d (.letS e' envTests[j].2)) ↔ SameOn d e e' (envOrders[j]'h)
  | 0, _ => test_order (l := res) (ls := []) (t := askR)
    fun e => agree_of_target rfl (place_two d e _ _ fun _ _ _ _ => rfl)
  | 1, _ => test_order (l := res) (ls := [p₁]) (t := .pair askR (.fst askP))
    fun e => agree_of_target rfl (place_two d e _ _ fun _ _ _ _ => rfl)
  | 2, _ => test_order (l := res) (ls := [p₂]) (t := .pair askR (.snd askP))
    fun e => agree_of_target rfl (place_two d e _ _ fun _ _ _ _ => rfl)
  | 3, _ => test_order (l := p₁) (ls := [res]) (t := .pair (.fst askP) askR)
    fun e => agree_of_target rfl (place_two d e _ _ fun _ _ _ _ => rfl)
  | 4, _ => test_order (l := p₂) (ls := [res]) (t := .pair (.snd askP) askR)
    fun e => agree_of_target rfl (place_two d e _ _ fun _ _ _ _ => rfl)
  | 5, _ => test_order (l := p₁) (ls := [res, p₂]) (t := .pair (.fst askP) (.pair askR (.snd askP)))
    fun e => agree_of_target rfl (place_two d e _ _ fun _ _ _ _ => rfl)
  | 6, _ => test_order (l := p₂) (ls := [res, p₁]) (t := .pair (.snd askP) (.pair askR (.fst askP)))
    fun e => agree_of_target rfl (place_two d e _ _ fun _ _ _ _ => rfl)
  | 7, _ => test_order (l := p₁) (ls := [p₂, res]) (t := .pair (.fst askP) (.pair (.snd askP) askR))
    fun e => agree_of_target rfl (place_two d e _ _ fun _ _ _ _ => rfl)
  | n + 8, h => (Nat.not_lt.mpr (Nat.le_add_left 8 n) h).elim

/-- **Eight tests for a bit in the scope of a pair of bits.** Two pieces in one fixed environment agree under every
client that shares the result and may ask for the environment too, if and only if they agree under the eight tests. -/
theorem pair_env_iff : (∀ t ∈ envTests, Agree (.letS d (.letS e t.2)) (.letS d (.letS e' t.2))) ↔
    ∀ {b : Ty} (t : Tm [.shared .bit, .shared EnvTy] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t)) := by
  refine ⟨fun h => ?_, fun h t _ => h t.2⟩
  refine fixed_iff.mp (tested_tests.mp fun l ls hn => test_of_demands (all_orders (fun g hg => ?_) _ hn))
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  exact (envTests_order j hj).mp (h _ (List.getElem_mem (l := envTests) hj))

end Main

end Cleap.Trace.Obs.PairEnv
