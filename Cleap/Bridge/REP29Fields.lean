import Cleap.Bridge.REP27Pair
library_module bridge

/-!
# Cleap.Bridge.REP29Fields: a piece in a fixed environment with any fields (step REP29)

doc/TASK-LEAN-AFTER-588.md; doc/DESIGN.md D24, D33, Q22. The language is that of step C6. A closed program `d` gives the
fields, bits in any nesting `c`. A piece `e` that gives a bit may use them, and the client shares both:
`let p := d; let y := e; t`.

A client asks for some fields, for `y`, and for more fields. Two laws make most of these orders unnecessary.

* **`before`**: the order of the fields before `y` doesn't matter (`demands_again`: a run with a result can be made
  again in any order, with the same decisions).
* **`left_out`**: after `y`, an order that asks for every field that is left needs no test of its own, once there are
  two or more. If the piece has made a field known, that field can be left out. If it hasn't, it has decided nothing of
  the environment (`piece_touches`), and the two programs are in the same state.

`fields_iff`: the orders that remain (`orders c`) decide every client. For three fields they are 26 of 64
(`Cleap/Bridge/REP29Three.lean`).
-/

namespace Cleap.Trace.Obs.FieldsEnv

open KicsLean
open PairEnv (Two Traced demands_traced flat_inj test_iff_demands beside_refl root_run swap_log)

/-! ## Lists of demands -/

section Lists

variable {a : Ty} {x x' : L a} {P P' : ID → Option Nat}

theorem demands_append : ∀ (g t : List (Leaf a)) (D : DecisionMap) (ks : List Bool),
    demands (g ++ t) x D ks = (demands g x D ks).bind fun vs D ks =>
      (demands t x D ks).bind fun ws D ks => .ok (vs ++ ws) D ks
  | [], t, D, ks => by
    show demands t x D ks = (demands t x D ks).bind fun ws D ks => .ok ws D ks
    cases demands t x D ks <;> rfl
  | l :: g, t, D, ks => by
    show (demand l x D ks).bind _ = ((demand l x D ks).bind _).bind _
    rw [Walk.bind_assoc]
    refine congrArg _ (funext fun v => funext fun D => funext fun ks => ?_)
    show (demands (g ++ t) x D ks).bind _ = ((demands g x D ks).bind _).bind _
    rw [demands_append g t, Walk.bind_assoc, Walk.bind_assoc]
    refine congrArg _ (funext fun vs => funext fun D => funext fun ks => ?_)
    show ((demands t x D ks).bind _).bind _ = (demands t x D ks).bind _
    rw [Walk.bind_assoc]
    rfl

/-- What a longer order says after a shorter one. -/
theorem after {g t : List (Leaf a)} (h : ∀ ks, LikeLog P P' (demands (g ++ t) x [] ks) (demands (g ++ t) x' [] ks))
    {u vs : List Bool} {D E : DecisionMap} (h₁ : demands g x [] u = .ok vs D []) (h₂ : demands g x' [] u = .ok vs E [])
    (r : List Bool) : LikeLog P P' (demands t x D r) (demands t x' E r) := by
  have T := h (u ++ r)
  obtain ⟨⟨w₁, hw₁, e₁⟩, _, _⟩ := demands_ends g _ h₁
  obtain ⟨⟨w₂, hw₂, e₂⟩, _, _⟩ := demands_ends g _ h₂
  rw [List.append_nil] at hw₁ hw₂
  subst hw₁
  subst hw₂
  rw [demands_append, demands_append, e₁, e₂] at T
  change Like _ _ ((demands t _ D r).bind _) ((demands t _ E r).bind _) at T
  cases hr : demands t x D r <;> cases hr' : demands t x' E r <;>
    rw [hr, hr'] at T <;> first | exact T.elim | exact T | skip
  exact ⟨T.1, List.append_cancel_left T.2.1, T.2.2⟩

/-- **A longer order**, from a shorter one and what comes after it. -/
theorem extend {g t : List (Leaf a)} (h : ∀ ks, LikeLog P P' (demands g x [] ks) (demands g x' [] ks))
    (ht : ∀ {u vs D E}, demands g x [] u = .ok vs D [] → demands g x' [] u = .ok vs E [] →
      D.map (decisionView P) = E.map (decisionView P') → ∀ r, LikeLog P P' (demands t x D r) (demands t x' E r))
    (ks : List Bool) : LikeLog P P' (demands (g ++ t) x [] ks) (demands (g ++ t) x' [] ks) := by
  rw [demands_append, demands_append]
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
  exact (ht m₁ m₂ hD r).bind fun _ _ _ _ _ ⟨hv, hD⟩ => ⟨rfl, by rw [hv], hD⟩

/-- The bit `l` of the value is known, and stays so. -/
def Settled (x : L a) (l : Leaf a) (v : Bool) (D : DecisionMap) : Prop :=
  ∀ E, Ext D E → ∀ r, demand l x E r = .ok v E r

theorem Settled.mono {l : Leaf a} {v : Bool} {D E : DecisionMap} (h : Settled x l v D) (hE : Ext D E) :
    Settled x l v E := fun _ h' => h _ (hE.trans h')

/-- After a run with a result, all its bits are known. -/
theorem settled_of_ok : ∀ {g : List (Leaf a)} {D D' : DecisionMap} {ks r vs : List Bool},
    demands g x D ks = .ok vs D' r → ∀ l ∈ g, ∃ v, Settled x l v D'
  | [], _, _, _, _, _, _, _, hl => (List.not_mem_nil hl).elim
  | m :: g, D, D', ks, r, vs, h, l, hl => by
    change (demand m x D ks).bind _ = _ at h
    cases hr : demand m x D ks with
    | need i => rw [hr] at h; cases h
    | bad => rw [hr] at h; cases h
    | ok v D₁ r₁ =>
      rw [hr] at h
      change (demands g x D₁ r₁).bind _ = _ at h
      cases hr' : demands g x D₁ r₁ with
      | need i => rw [hr'] at h; cases h
      | bad => rw [hr'] at h; cases h
      | ok ws D₂ r₂ =>
        rw [hr'] at h
        cases h
        rcases List.mem_cons.mp hl with rfl | hl
        · exact ⟨v, Settled.mono (demand_ends _ x hr).settled (demands_ends g x hr').ext⟩
        · exact settled_of_ok hr' l hl

/-- Bits that are known are there for nothing. -/
theorem demands_known : ∀ {g : List (Leaf a)} {D : DecisionMap}, (∀ l ∈ g, ∃ v, Settled x l v D) →
    ∃ vs, ∀ r, demands g x D r = .ok vs D r
  | [], _, _ => ⟨[], fun _ => rfl⟩
  | l :: g, D, h => by
    obtain ⟨v, hv⟩ := h l List.mem_cons_self
    obtain ⟨vs, hvs⟩ := demands_known fun m hm => h m (List.mem_cons_of_mem _ hm)
    refine ⟨v :: vs, fun r => ?_⟩
    show (demand l x D r).bind _ = _
    rw [hv D (Ext.refl D)]
    show (demands g x D r).bind _ = _
    rw [hvs]
    rfl

/-- **The same bits in any order**: from no decisions, with a result in one order, there is a run in the other order
whose map says the same of every choice. -/
theorem demands_again {g t : List (Leaf a)} (hg : ∀ ks, demands g x [] ks ≠ .bad) (ht : ∀ ks, demands t x [] ks ≠ .bad)
    (hgt : ∀ l ∈ g, l ∈ t) (htg : ∀ l ∈ t, l ∈ g) {D : DecisionMap} {ks r vs : List Bool} (hT : Two D)
    (h : demands g x [] ks = .ok vs D r) :
    ∃ ws u D', demands t x [] u = .ok ws D' [] ∧ ∀ i, D'.lookup i = D.lookup i := by
  have nil : ∀ E : DecisionMap, Ext [] E := fun _ _ _ h => nomatch h
  obtain ⟨ws, hws⟩ := demands_known fun l hl => settled_of_ok h l (htg l hl)
  obtain ⟨u, D', hD', hu⟩ := (demands_traced t x).follow hT (nil D) ht (hws [])
  have hu := hu []
  rw [List.append_nil] at hu
  -- From the smaller map the first order can be run again, and it is the same run.
  obtain ⟨vs', hvs⟩ := demands_known fun l hl => settled_of_ok hu l (hgt l hl)
  obtain ⟨u', D'', hD'', hu'⟩ := (demands_traced g x).follow (fun i d hi => hT i d (hD' i d hi)) (nil D') hg (hvs [])
  obtain ⟨_, rfl⟩ := (demands_traced g x).same h (hu' []) (Ext.refl D) (hD''.trans hD')
  refine ⟨ws, u, D', hu, fun i => ?_⟩
  cases hi : D'.lookup i with
  | some d => exact (hD' i d hi).symm
  | none =>
    cases hj : D.lookup i with
    | none => rfl
    | some d => rw [hD'' i d hj] at hi; cases hi

/-- `v` at the place after the first `n` members. -/
def putAt (v : Bool) : Nat → List Bool → List Bool
  | 0, vs => v :: vs
  | _ + 1, [] => [v]
  | n + 1, w :: vs => w :: putAt v n vs

/-- **A bit that is known can be left out.** -/
theorem demands_skip {m : Leaf a} {v : Bool} : ∀ (g t : List (Leaf a)) {D : DecisionMap}, Settled x m v D → ∀ r,
    demands (g ++ m :: t) x D r = (demands (g ++ t) x D r).bind fun vs D r => .ok (putAt v g.length vs) D r
  | [], t, D, h, r => by
    show (demand m x D r).bind _ = _
    rw [h D (Ext.refl D)]
    rfl
  | l :: g, t, D, h, r => by
    show (demand l x D r).bind _ = ((demand l x D r).bind _).bind _
    cases hr : demand l x D r with
    | need i => rfl
    | bad => rfl
    | ok w D₁ r₁ =>
      show (demands (g ++ m :: t) x D₁ r₁).bind _ = ((demands (g ++ t) x D₁ r₁).bind _).bind _
      rw [demands_skip g t (h.mono (demand_ends l x hr).ext) r₁, Walk.bind_assoc, Walk.bind_assoc]
      rfl

/-- So two programs that both know the bit agree with it if they agree without it. -/
theorem like_skip {m : Leaf a} {v : Bool} {g t : List (Leaf a)} {D E : DecisionMap} {r : List Bool}
    (hD : Settled x m v D) (hE : Settled x' m v E)
    (h : LikeLog P P' (demands (g ++ t) x D r) (demands (g ++ t) x' E r)) :
    LikeLog P P' (demands (g ++ m :: t) x D r) (demands (g ++ m :: t) x' E r) := by
  rw [demands_skip g t hD, demands_skip g t hE]
  exact Like.bind h fun _ _ _ _ _ ⟨hv, hD⟩ => ⟨rfl, by rw [hv], hD⟩

end Lists

/-! ## The environment -/

section Env

variable {c : Ty} (d : Tm [] c)

/-- The choices of the environment. -/
abbrev Env : ID → Prop := Reg [] 0 (0 + d.sites)

/-- **What a piece leaves of its environment**, in which the fields `g` were known, with the map `D₀`: another field is
known, or nothing more has been decided. -/
def Touched (g : List (Leaf c)) (D₀ D : DecisionMap) : Prop :=
  (∃ l, l ∉ g ∧ ∃ v, Settled (copy d 0 []) l v D) ∨ LookOn (Env d) D D₀

/-- The maps between which the piece moves. -/
def Moved (g : List (Leaf c)) (D₀ D E : DecisionMap) : Prop := D = E ∧ TwoMap D ∧ Ext D₀ D ∧ Touched d g D₀ D

variable {d} {g : List (Leaf c)} {D₀ : DecisionMap}

theorem env_local {D E : DecisionMap} (hT : TwoMap D) (h : LookOn (Env d) D E) (t : List (Leaf c)) (r : List Bool) :
    Like (fun i j => i = j ∧ Env d i) (fun v D' v' E' => v = v' ∧ Beside (Env d) D E D' E')
      (demands t (copy d 0 []) D r) (demands t (copy d 0 []) E r) :=
  (copy_local d 0 [] hT h).demands t (beside_refl ..) r

/-- A choice that isn't the environment's leaves it as it was. -/
theorem moved_free {i : ID} (hi : ¬ Env d i) : Free (· = ·) (Moved d g D₀) i := by
  refine ⟨rfl, fun h => by rw [h.1], fun h hd => two_look h.2.1 hd, ?_⟩
  rintro D _ ⟨rfl, hT, h₀, h⟩ hl k
  refine ⟨rfl, hT.cons i k, h₀.trans (Ext.cons hl _), ?_⟩
  rcases h with ⟨l, hg, v, h⟩ | h
  · exact .inl ⟨l, hg, v, h.mono (Ext.cons hl _)⟩
  · refine .inr fun j hj => ?_
    exact (Grows.lookup_cons_ne (fun hij => hi (by cases hij; exact hj)) _ _).trans (h j hj)

theorem env_moved (hg : ∀ l ∈ g, ∃ v, Settled (copy d 0 []) l v D₀) :
    SimVal (· = ·) (Moved d g D₀) c (copy d 0 []) (copy d 0 []) := by
  rintro l D _ ⟨rfl, hT, h₀, ht⟩ ks
  have h := copy_local d 0 [] hT (fun _ _ => rfl) l D D (beside_refl ..) ks
  by_cases hl : l ∈ g
  · obtain ⟨v, hv⟩ := hg l hl
    show Like _ _ (demand l (copy d 0 []) D ks) (demand l (copy d 0 []) D ks)
    rw [hv D h₀]
    exact ⟨rfl, rfl, rfl, hT, h₀, ht⟩
  change Like _ _ (demand l (copy d 0 []) D ks) (demand l (copy d 0 []) D ks) at h
  show Like _ _ (demand l (copy d 0 []) D ks) (demand l (copy d 0 []) D ks)
  cases hr : demand l (copy d 0 []) D ks with
  | need i => rfl
  | bad => rw [hr] at h; exact h.elim
  | ok v D' r =>
    rw [hr] at h
    obtain ⟨_, _, n, hn, _, hnT, _⟩ := h
    have he := demand_ends l _ hr
    exact ⟨rfl, rfl, rfl, by rw [hn]; exact two_append hnT hT, h₀.trans he.ext, .inl ⟨l, hl, v, he.settled⟩⟩

/-- The places of the piece, and none for the environment. -/
def pieceOnly (d : Tm [] c) (e : Tm [.shared c] .bit) : ID → Option Nat
  | .prog p => match p.reverse with
    | [] => none
    | k :: rest => if k < 0 + d.sites then none else (Tm.letS d e).place .nil 0 k rest
  | .arg _ _ => none

theorem pieceOnly_prog (e : Tm [.shared c] .bit) (q : List Nat) (k : Nat) :
    pieceOnly d e (.prog (q ++ k :: [])) =
      if k < 0 + d.sites then none else (Tm.letS d e).place .nil 0 k q.reverse := by
  unfold pieceOnly
  dsimp only
  rw [List.reverse_append]
  rfl

/-- The piece, in the environment. -/
def piece (d : Tm [] c) (e : Tm [.shared c] .bit) : L .bit :=
  tr kics 0 e (.cons (b := .shared c) (copy d 0 []) .nil) [] (0 + d.sites)

/-- **After the piece another field is known, or nothing more of the environment has been decided.** -/
theorem piece_touches (e : Tm [.shared c] .bit) (hT : TwoMap D₀)
    (hg : ∀ l ∈ g, ∃ v, Settled (copy d 0 []) l v D₀) {D : DecisionMap} {ks r : List Bool} {v : Bool}
    (h : demand .bit (piece d e) D₀ ks = .ok v D r) : TwoMap D ∧ Touched d g D₀ D := by
  have hF : Fits (Free (· = ·) (Moved d g D₀)) e (.cons (b := .shared c) () .nil) [] (0 + d.sites) := by
    refine fits_of_placed (κ := Unit) (P := fun _ => pieceOnly d e) (π := fun _ => .cons (b := .shared c) () .nil)
      (fun i site hi => moved_free ?_) e (fun _ k hk hk' q => ?_) (.shared .nil)
    · rintro ⟨q, k, rfl, _, hk⟩
      have hi := hi ()
      rw [pieceOnly_prog, ite_eq_left hk] at hi
      cases hi
    · have hk := Nat.not_lt.mpr hk
      exact ((pieceOnly_prog e q k).trans (ite_eq_right hk)).trans (place_body d e .nil _ hk)
  have hs := tr_sim 0 e hF (.shared (env_moved hg) .nil) .bit D₀ D₀ ⟨rfl, hT, Ext.refl _, .inr fun _ _ => rfl⟩ ks
  change Like _ _ (demand .bit (piece d e) D₀ ks) (demand .bit (piece d e) D₀ ks) at hs
  rw [h] at hs
  exact ⟨hs.2.2.2.1, hs.2.2.2.2.2⟩

/-! ## Two states of the environment -/

variable {P P' : ID → Option Nat} {D E : DecisionMap}

/-- **What costs nothing in one program costs nothing in the other.** -/
theorem known_across (hE : TwoMap E) (hlog : D.map (decisionView P) = E.map (decisionView P')) {l : Leaf c}
    (h : ∀ r, LikeLog P P' (demand l (copy d 0 []) D r) (demand l (copy d 0 []) E r)) {v : Bool}
    (hv : Settled (copy d 0 []) l v D) : Settled (copy d 0 []) l v E := by
  have h := h []
  have hl := copy_local d 0 [] hE (fun _ _ => rfl) l E E (beside_refl ..) []
  change Like _ _ (demand l (copy d 0 []) E []) (demand l (copy d 0 []) E []) at hl
  rw [hv D (Ext.refl D)] at h
  cases hr : demand l (copy d 0 []) E [] with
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
    exact (demand_ends l _ hr).settled

/-- **In the same state, any demands of the environment are the same.** -/
theorem like_env (hP : ∀ i, Env d i → P i = P' i) (hD : TwoMap D) (hDE : LookOn (Env d) D E)
    (hlog : D.map (decisionView P) = E.map (decisionView P')) (t : List (Leaf c)) (r : List Bool) :
    LikeLog P P' (demands t (copy d 0 []) D r) (demands t (copy d 0 []) E r) := by
  have h := env_local hD hDE t r
  revert h
  cases demands t (copy d 0 []) D r <;> cases demands t (copy d 0 []) E r <;> intro h <;>
    first | exact h.elim | skip
  · obtain ⟨hk, hv, n, rfl, rfl, _, hR⟩ := h
    refine ⟨hk, hv, ?_⟩
    rw [List.map_append, List.map_append (l₁ := n), hlog]
    refine congrArg (· ++ _) (List.map_congr_left fun x hx => ?_)
    show (P x.1, _) = (P' x.1, _)
    rw [hP _ (hR x hx)]
  · cases h.1
    exact hP _ h.2

/-- **All fields that are left need no test**, if there are tests for each of them alone and for all but one. -/
theorem all_left (hP : ∀ i, Env d i → P i = P' i) (hD : TwoMap D) (hE : TwoMap E) (tD : Touched d g D₀ D)
    (tE : Touched d g D₀ E) (hlog : D.map (decisionView P) = E.map (decisionView P')) {t : List (Leaf c)}
    (ht : ∀ l, l ∉ g → l ∈ t)
    (one : ∀ l, l ∉ g → ∀ r, LikeLog P P' (demand l (copy d 0 []) D r) (demand l (copy d 0 []) E r))
    (but : ∀ t₁ l t₂, t = t₁ ++ l :: t₂ → ∀ r,
      LikeLog P P' (demands (t₁ ++ t₂) (copy d 0 []) D r) (demands (t₁ ++ t₂) (copy d 0 []) E r)) (r : List Bool) :
    LikeLog P P' (demands t (copy d 0 []) D r) (demands t (copy d 0 []) E r) := by
  have known : ∀ l, l ∉ g → ∀ v, Settled (copy d 0 []) l v D → Settled (copy d 0 []) l v E →
      LikeLog P P' (demands t (copy d 0 []) D r) (demands t (copy d 0 []) E r) := fun l hl v k₁ k₂ => by
    obtain ⟨t₁, t₂, rfl⟩ := List.append_of_mem (ht l hl)
    exact like_skip k₁ k₂ (but t₁ l t₂ rfl r)
  rcases tD with ⟨l, hl, v, k⟩ | k
  · exact known l hl v k (known_across hE hlog (one l hl) k)
  rcases tE with ⟨l, hl, v, k'⟩ | k'
  · exact known l hl v (known_across hD hlog.symm (fun r => swap_log (one l hl r)) k') k'
  exact like_env hP hD (fun i hi => (k i hi).trans (k' i hi).symm) hlog t r

end Env

/-! ## Orders of the fields and the result -/

section Orders

variable {c : Ty} {d : Tm [] c} {e e' : Tm [.shared c] .bit}

abbrev res : Leaf (.pair c .bit) := .snd .bit
/-- A field of the environment. -/
abbrev field : Leaf c → Leaf (.pair c .bit) := .fst

/-- The environment and the result, as one value. -/
abbrev both (d : Tm [] c) (e : Tm [.shared c] .bit) : L (.pair c .bit) := copy (pack d e) 0 []

theorem both_res (D : DecisionMap) (ks : List Bool) : demand res (both d e) D ks = demand .bit (piece d e) D ks := rfl

theorem both_env : ∀ (g : List (Leaf c)) (D : DecisionMap) (ks : List Bool),
    demands (g.map field) (both d e) D ks = demands g (copy d 0 []) D ks
  | [], _, _ => rfl
  | l :: g, D, ks => by
    show (demand l (copy d 0 []) D ks).bind _ = _
    refine congrArg _ (funext fun v => funext fun D => funext fun ks => ?_)
    exact congrArg (Walk.bind · _) (both_env g D ks)

/-- The two programs agree when the bits `g` are asked for in this order. -/
def SameOn (d : Tm [] c) (e e' : Tm [.shared c] .bit) (g : List (Leaf (.pair c .bit))) : Prop :=
  ∀ ks, LikeLog (placeOf (pack d e)) (placeOf (pack d e')) (demands g (both d e) [] ks) (demands g (both d e') [] ks)

/-- The fields `g`, the result, and the fields `t`. -/
abbrev order (g t : List (Leaf c)) : List (Leaf (.pair c .bit)) := g.map field ++ res :: t.map field

/-- The environment has the same places in both programs. -/
theorem env_place (i : ID) (hi : Env d i) : placeOf (pack d e) i = placeOf (pack d e') i := by
  obtain ⟨q, k, rfl, hk, hk'⟩ := hi
  exact ((placeOf_placed (pack d e)).bound k hk hk' q).trans ((placeOf_placed (pack d e')).bound k hk hk' q).symm

theorem env_two {g : List (Leaf c)} {D : DecisionMap} {ks r vs : List Bool}
    (h : demands g (copy d 0 []) [] ks = .ok vs D r) : TwoMap D := by
  have := root_run d g ks
  rw [h] at this
  obtain ⟨_, _, n, rfl, _, hn, _⟩ := this
  exact two_append hn fun _ h => (List.not_mem_nil h).elim

/-- **Fields alone need no test.** -/
theorem env_same (g : List (Leaf c)) : SameOn d e e' (g.map field) := fun ks => by
  rw [both_env, both_env]
  exact like_env (d := d) (env_place (e := e) (e' := e')) (fun _ h => (List.not_mem_nil h).elim) (fun _ _ => rfl) rfl g ks

/-- After the fields `g` both programs have one map, the environment's. -/
theorem same_map {g : List (Leaf c)} {u vs : List Bool} {D E : DecisionMap}
    (h₁ : demands (g.map field) (both d e) [] u = .ok vs D [])
    (h₂ : demands (g.map field) (both d e') [] u = .ok vs E []) :
    D = E ∧ demands g (copy d 0 []) [] u = .ok vs D [] := by
  rw [both_env] at h₁ h₂
  rw [h₁] at h₂
  cases h₂
  exact ⟨rfl, h₁⟩

/-- **The order of the fields before the result doesn't matter.** -/
theorem before {g g' t : List (Leaf c)} (hg : ∀ l ∈ g, l ∈ g') (hg' : ∀ l ∈ g', l ∈ g)
    (h : SameOn d e e' (order g t)) : SameOn d e e' (order g' t) := by
  refine extend (g := g'.map field) (t := res :: t.map field) (env_same g') fun {u vs D E} h₁ h₂ hlog r => ?_
  obtain ⟨rfl, h₀⟩ := same_map h₁ h₂
  have two := env_two h₀
  obtain ⟨ws, u', D', k, hl⟩ := demands_again (fun ks => (root_run d g' ks).left) (fun ks => (root_run d g ks).left)
    hg' hg (fun i d hi => two_look two hi) h₀
  have k₁ : demands (g.map field) (both d e) [] u' = .ok ws D' [] := (both_env ..).trans k
  have k₂ : demands (g.map field) (both d e') [] u' = .ok ws D' [] := (both_env ..).trans k
  have T := after (g := g.map field) (t := res :: t.map field) h k₁ k₂ r
  have hlog' : D'.map (decisionView (placeOf (pack d e))) = D'.map (decisionView (placeOf (pack d e'))) := by
    have := env_same (d := d) (e := e) (e' := e') g u'
    rw [k₁, k₂] at this
    exact this.2.2
  have A := (copy_local (pack d e) 0 [] two (fun i _ => (hl i).symm)).demands (res :: t.map field)
    (beside_refl _ D D') r
  have A' := (copy_local (pack d e') 0 [] two (fun i _ => (hl i).symm)).demands (res :: t.map field)
    (beside_refl _ D D') r
  revert A A' T
  generalize demands (res :: t.map field) (both d e) D r = w₁
  generalize demands (res :: t.map field) (both d e) D' r = w₂
  generalize demands (res :: t.map field) (both d e') D r = w₃
  generalize demands (res :: t.map field) (both d e') D' r = w₄
  cases w₁ <;> cases w₂ <;> cases w₃ <;> cases w₄ <;>
    intro T A A' <;> first | exact A.elim | exact A'.elim | exact T.elim | skip
  · obtain ⟨rfl, rfl, n, rfl, rfl, _⟩ := A
    obtain ⟨rfl, rfl, n', rfl, rfl, _⟩ := A'
    obtain ⟨rfl, rfl, hT⟩ := T
    refine ⟨rfl, rfl, ?_⟩
    rw [List.map_append, List.map_append, hlog'] at hT
    rw [List.map_append, List.map_append, hlog, List.append_cancel_right hT]
  · cases A.1
    cases A'.1
    exact T

/-- **An order that asks for all fields needs no test**, if the orders without its last part, with one field after the
result, and with all but one, have one. -/
theorem left_out {g t : List (Leaf c)} (ht : ∀ l, l ∉ g → l ∈ t) (h₀ : SameOn d e e' (order g []))
    (one : ∀ l, l ∉ g → SameOn d e e' (order g [l]))
    (but : ∀ t₁ l t₂, t = t₁ ++ l :: t₂ → SameOn d e e' (order g (t₁ ++ t₂))) : SameOn d e e' (order g t) := by
  have split : ∀ t : List (Leaf c), order g t = (g.map field ++ [res]) ++ t.map field := fun t => by
    rw [List.append_assoc]; rfl
  rw [split]
  refine extend (g := g.map field ++ [res]) (t := t.map field) (x := both d e) (x' := both d e') h₀ fun {u vs D E} h₁ h₂ hlog r => ?_
  have aft : ∀ t, SameOn d e e' (order g t) → ∀ r, LikeLog (placeOf (pack d e)) (placeOf (pack d e'))
      (demands t (copy d 0 []) D r) (demands t (copy d 0 []) E r) := fun t ht r => by
    rw [split] at ht
    have := after (g := g.map field ++ [res]) (t := t.map field) (x := both d e) (x' := both d e') ht h₁ h₂ r
    rwa [both_env, both_env] at this
  -- What the piece leaves of the environment, in each program.
  have touch : ∀ {e : Tm [.shared c] .bit} {D : DecisionMap} {ws : List Bool},
      demands (g.map field ++ [res]) (both d e) [] u = .ok ws D [] →
      ∃ D₀ s us, demands g (copy d 0 []) [] u = .ok us D₀ s ∧ TwoMap D ∧ Touched d g D₀ D := by
    intro e D ws h
    rw [demands_append, both_env] at h
    cases hr : demands g (copy d 0 []) [] u with
    | need i => rw [hr] at h; cases h
    | bad => rw [hr] at h; cases h
    | ok us D₀ s =>
      rw [hr] at h
      change (((demand .bit (piece d e) D₀ s).bind _).bind _) = _ at h
      cases hr' : demand .bit (piece d e) D₀ s with
      | need i => rw [hr'] at h; cases h
      | bad => rw [hr'] at h; cases h
      | ok y D₁ s₁ =>
        rw [hr'] at h
        cases h
        exact ⟨D₀, s, us, rfl, piece_touches e (env_two hr) (fun l hl => settled_of_ok hr l hl) hr'⟩
  obtain ⟨D₀, s, us, k, twoD, tD⟩ := touch h₁
  obtain ⟨_, _, _, k', twoE, tE⟩ := touch h₂
  rw [k] at k'
  cases k'
  rw [both_env, both_env]
  refine all_left env_place twoD twoE tD tE hlog ht (fun l hl r => ?_) (fun t₁ l t₂ h => aft _ (but t₁ l t₂ h)) r
  have := aft [l] (one l hl) r
  change LikeLog _ _ ((demand l (copy d 0 []) D r).bind _) ((demand l (copy d 0 []) E r).bind _) at this
  revert this
  cases demand l (copy d 0 []) D r <;> cases demand l (copy d 0 []) E r <;> intro h <;>
    first | exact h.elim | exact h | exact ⟨h.1, List.singleton_inj.mp h.2.1, h.2.2⟩

end Orders

/-! ## The orders that remain -/

section Main

/-- The ways to choose some members, in the order of the list. -/
def parts {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => parts xs ++ (parts xs).map (x :: ·)

theorem filter_parts {α : Type} (p : α → Bool) : ∀ xs : List α, xs.filter p ∈ parts xs
  | [] => List.mem_cons_self
  | x :: xs => by
    rw [List.filter_cons]
    cases p x with
    | false => exact List.mem_append_left _ (filter_parts p xs)
    | true => exact List.mem_append_right _ (List.mem_map.mpr ⟨_, filter_parts p xs, rfl⟩)

/-- The fields that aren't in `g`. -/
def rest {c : Ty} (g : List (Leaf c)) : List (Leaf c) := (Leaf.all c).filter fun l => !decide (l ∈ g)

theorem mem_rest {c : Ty} {g : List (Leaf c)} {l : Leaf c} : l ∈ rest g ↔ l ∉ g := by
  unfold rest
  rw [List.mem_filter]
  constructor
  · intro ⟨_, h⟩ hg
    rw [decide_eq_true hg] at h
    cases h
  · intro h
    exact ⟨l.mem_all, by rw [decide_eq_false h]; rfl⟩

/-- The orders after the result: some of the fields that are left, but not all, unless there is only one. -/
def afters {c : Ty} (g : List (Leaf c)) : List (List (Leaf c)) :=
  (seqs (rest g) (rest g).length).filter fun t => decide (t.length ≤ 1) || decide (t.length < (rest g).length)

/-- **The orders that decide**: some fields, in the order of the environment; the result; and then, in any order, some
of the fields that are left, but not all, unless there is only one. -/
def orders (c : Ty) : List (List (Leaf c) × List (Leaf c)) :=
  (parts (Leaf.all c)).flatMap fun g => (afters g).map (g, ·)

/-- `mem_seqs` for the members of a list. -/
theorem mem_seqs_of {α : Type} [DecidableEq α] {xs : List α} : ∀ {n : Nat} {l : List α}, l.Nodup → (∀ x ∈ l, x ∈ xs) →
    l.length ≤ n → l ∈ seqs xs n
  | 0, [], _, _, _ => List.mem_cons_self
  | _ + 1, [], _, _, _ => List.mem_cons_self
  | n + 1, x :: l, h, hx, hl => by
    obtain ⟨hn, h⟩ := List.nodup_cons.mp h
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x, hx x List.mem_cons_self,
      List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩⟩)
    · exact mem_seqs_of h (fun y hy => hx y (List.mem_cons_of_mem _ hy)) (Nat.le_of_succ_le_succ hl)
    · rw [decide_eq_false hn]; rfl

variable {c : Ty} {d : Tm [] c} {e e' : Tm [.shared c] .bit}

/-- An order with the result: the fields before it and after it. -/
theorem order_of {g : List (Leaf (.pair c .bit))} (hg : g.Nodup) :
    (∃ t : List (Leaf c), g = t.map field) ∨ ∃ g₁ t, g = order g₁ t ∧ (g₁ ++ t).Nodup := by
  have fields : ∀ g : List (Leaf (.pair c .bit)), res ∉ g → ∃ t : List (Leaf c), g = t.map field := by
    intro g
    induction g with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons l g ih =>
      intro h
      obtain ⟨t, rfl⟩ := ih fun hg => h (List.mem_cons_of_mem _ hg)
      match l, h with
      | .fst l, _ => exact ⟨l :: t, rfl⟩
      | .snd .bit, h => exact (h List.mem_cons_self).elim
  by_cases hr : res ∈ g
  · obtain ⟨s, t, rfl⟩ := List.append_of_mem hr
    obtain ⟨hs, ht, hst⟩ := List.nodup_append.mp hg
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp ht
    obtain ⟨s, rfl⟩ := fields s fun h => hst _ h _ List.mem_cons_self rfl
    obtain ⟨t, rfl⟩ := fields t hn
    have down : ∀ {l : List (Leaf c)}, (l.map field).Nodup → l.Nodup := fun h =>
      (List.pairwise_map.mp h).imp fun h e => h (congrArg _ e)
    refine .inr ⟨s, t, rfl, List.nodup_append.mpr ⟨down hs, down ht, fun x hx y hy hxy => ?_⟩⟩
    exact hst _ (List.mem_map.mpr ⟨x, hx, rfl⟩) _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y, hy, rfl⟩))
      (congrArg _ hxy)
  · exact .inl (fields g hr)

/-- **These orders decide all orders.** -/
theorem all_orders (h : ∀ o ∈ orders c, SameOn d e e' (order o.1 o.2)) (g : List (Leaf (.pair c .bit)))
    (hg : g.Nodup) : SameOn d e e' g := by
  rcases order_of hg with ⟨t, rfl⟩ | ⟨s, t, rfl, hst⟩
  · exact env_same t
  obtain ⟨_, ht, hs⟩ := List.nodup_append.mp hst
  -- The fields before the result, in the order of the environment.
  let g := (Leaf.all c).filter fun l => decide (l ∈ s)
  have hgs : ∀ l, l ∈ g ↔ l ∈ s := fun l =>
    ⟨fun h => of_decide_eq_true (List.mem_filter.mp h).2, fun h => List.mem_filter.mpr ⟨l.mem_all, decide_eq_true h⟩⟩
  refine before (fun l => (hgs l).mp) (fun l => (hgs l).mpr) ?_
  have hr : ∀ l ∈ t, l ∈ rest g := fun l hl => mem_rest.mpr fun h => hs l ((hgs l).mp h) l hl rfl
  have use : ∀ t : List (Leaf c), t.Nodup → (∀ l ∈ t, l ∈ rest g) → t.length ≤ 1 ∨ t.length < (rest g).length →
      SameOn d e e' (order g t) := fun t ht hr hl =>
    h (g, t) (List.mem_flatMap.mpr ⟨g, filter_parts _ _, List.mem_map.mpr ⟨t, List.mem_filter.mpr
      ⟨mem_seqs_of ht hr (length_le_of_nodup ht hr), by
        rcases hl with hl | hl
        · rw [decide_eq_true hl]; rfl
        · rw [decide_eq_true hl]; exact Bool.or_true _⟩, rfl⟩⟩)
  by_cases hl : t.length < (rest g).length
  · exact use t ht hr (.inr hl)
  -- All fields that are left are asked for.
  refine left_out (fun l hl' => ?_) (use [] .nil (fun _ h => (List.not_mem_nil h).elim) (.inl (Nat.zero_le _)))
    (fun l hl => use [l] (List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩)
      (fun m hm => by cases List.mem_singleton.mp hm; exact mem_rest.mpr hl) (.inl (Nat.le_refl _)))
    (fun t₁ l t₂ htt => ?_)
  · by_cases hm : l ∈ t
    · exact hm
    · exact (hl (length_le_of_nodup (List.nodup_cons.mpr ⟨hm, ht⟩) fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact mem_rest.mpr hl'
        · exact hr x hx)).elim
  · subst htt
    have sub : (t₁ ++ t₂).Sublist (t₁ ++ l :: t₂) := (List.sublist_cons_self l t₂).append_left t₁
    refine use _ (ht.sublist sub) (fun x hx => hr x (sub.subset hx)) (.inr ?_)
    have := length_le_of_nodup ht hr
    rw [List.length_append, List.length_cons] at this
    rw [List.length_append]
    exact this

/-- The client that asks in this order: `let q := (p, y); …`. -/
def client : (l : Leaf (.pair c .bit)) → (ls : List (Leaf (.pair c .bit))) →
    Tm [.shared .bit, .shared c] (tupTy ls) := fun l ls => packed (tup l ls)

/-- **A test and its order say the same.** -/
theorem client_iff {l : Leaf (.pair c .bit)} {ls : List (Leaf (.pair c .bit))} :
    Agree (.letS d (.letS e (client l ls))) (.letS d (.letS e' (client l ls))) ↔ SameOn d e e' (l :: ls) :=
  Iff.trans ⟨fun h => (packed_agree d e _).trans (h.trans (packed_agree d e' _).symm),
    fun h => (packed_agree d e _).symm.trans (h.trans (packed_agree d e' _))⟩ test_iff_demands

/-- **The orders that remain decide every client** that shares the result of a piece in this environment. -/
theorem fields_iff : (∀ o ∈ orders c, SameOn d e e' (order o.1 o.2)) ↔
    ∀ {b : Ty} (t : Tm [.shared .bit, .shared c] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t)) := by
  constructor
  · intro h
    exact fixed_iff.mp (tested_tests.mp fun l ls hl => test_iff_demands.mpr (all_orders h (l :: ls) hl))
  · intro h o _
    obtain ⟨g, t⟩ := o
    cases g with
    | nil => exact client_iff.mp (h (client res (t.map field)))
    | cons l g => exact client_iff.mp (h (client (.fst l) (order g t)))

end Main

end Cleap.Trace.Obs.FieldsEnv
