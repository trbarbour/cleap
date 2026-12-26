import Cleap.Bridge.REP29Fields
import Cleap.Bridge.REP38Model

/-!
# Cleap.Bridge.REP38Link: what the trees of coins say of the programs (step REP38)

doc/TASK-LEAN-AFTER-654.md; doc/DESIGN.md D24, Q22. Each environment and piece of `Cleap/Bridge/REP38Model.lean` is a
program of step C6's language: `env F` tosses four shared coins and gives the fields, in any nesting of bits `c`, and
`Piece.tm e` asks for fields of its free name and tosses coins of its own. All coins have the place 1.

* `obs_goes`: for each list of alternatives the program's run is the way through the tree `obs F e g t`.
* **`same_iff`**: so two pieces agree in an order exactly if their trees are the same. The nesting `c` has no part in
  the trees, which is why a fact about four named fields holds in every nesting.
-/

namespace Cleap.Trace.Obs.Coins

open KicsLean
open FieldsEnv

/-! ## The programs -/

/-- The context of the four coins. -/
abbrev Four : Ctx := [.shared .bit, .shared .bit, .shared .bit, .shared .bit]

/-- The name of a coin. -/
def coinVar : Fin 4 → Var Four (.shared .bit)
  | 0 => .here
  | 1 => .there .here
  | 2 => .there (.there .here)
  | 3 => .there (.there (.there .here))

/-- A coin. All coins have the place 1. -/
abbrev coin {Γ : Ctx} : Tm Γ .bit := .choice 1 (.lit false) (.lit true)

def Field.tm : Field → Tm Four .bit
  | .out b => .lit b
  | .see j f₀ f₁ => .ite (.var (coinVar j)) f₀.tm f₁.tm

/-- A value of the type `c` from its bits. -/
def tuple {Γ : Ctx} : (c : Ty) → (Leaf c → Tm Γ .bit) → Tm Γ c
  | .bit, f => f .bit
  | .pair a b, f => .pair (tuple a fun l => f (.fst l)) (tuple b fun l => f (.snd l))

/-- **The environment with these fields.** -/
def env {c : Ty} (F : Leaf c → Field) : Tm [] c :=
  .letS coin (.letS coin (.letS coin (.letS coin (tuple c fun l => (F l).tm))))

/-- `c; e`: ask for the bit `c`, and go on as `e`, whatever it is. -/
abbrev thenDo {Γ : Ctx} (c e : Tm Γ .bit) : Tm Γ .bit := .ite (.ite c (.lit false) (.lit false)) e (.lit false)

/-- **The piece**, with the environment as its free name. -/
def Piece.tm {c : Ty} : Piece (Leaf c) → Tm [.shared c] .bit
  | .out b => .lit b
  | .ask l e => thenDo (l.tm (.var .here)) e.tm
  | .toss e₀ e₁ => .ite coin e₀.tm e₁.tm

/-! ## A tree and a run -/

theorem Tree.run_bind {β γ : Type} (f : β → Tree γ) : ∀ (t : Tree β) (ks : List Bool),
    (t.bind f).run ks = (t.run ks).bind fun x => (f x.1).run x.2
  | leaf _, _ => rfl
  | node _ _, [] => rfl
  | node t₀ _, false :: ks => run_bind f t₀ ks
  | node _ t₁, true :: ks => run_bind f t₁ ks

/-- The run goes the way of the tree: both end, with as many alternatives left and results that `R` relates, or both wait
for one, the run at a choice with the place 1. -/
def Goes {ρ β : Type} (P : ID → Option Nat) (R : ρ → β → DecisionMap → List Bool → Prop) (t : Tree ρ) (ks : List Bool)
    (w : Walk β) : Prop :=
  match t.run ks, w with
  | some (x, r), .ok y D r' => r = r' ∧ R x y D r
  | none, .need i => P i = some 1
  | _, _ => False

section Goes

variable {ρ σ β γ : Type} {P : ID → Option Nat} {R : ρ → β → DecisionMap → List Bool → Prop}
  {Q : σ → γ → DecisionMap → List Bool → Prop}

theorem Goes.bind {t : Tree ρ} {ks : List Bool} {w : Walk β} {f : ρ → Tree σ} {f' : β → DecisionMap → List Bool → Walk γ}
    (h : Goes P R t ks w) (hf : ∀ x y D r, R x y D r → Goes P Q (f x) r (f' y D r)) :
    Goes P Q (t.bind f) ks (w.bind f') := by
  unfold Goes at h ⊢
  rw [Tree.run_bind]
  revert h
  cases t.run ks with
  | none => cases w <;> intro h <;> first | exact h | exact h.elim
  | some x => cases w <;> intro h <;> first | exact h.elim | exact h.1 ▸ hf _ _ _ _ h.2

theorem Goes.imp {R' : ρ → β → DecisionMap → List Bool → Prop} {t : Tree ρ} {ks : List Bool} {w : Walk β}
    (h : Goes P R t ks w) (hR : ∀ x y D r, R x y D r → R' x y D r) : Goes P R' t ks w := by
  unfold Goes at h ⊢
  revert h
  cases t.run ks <;> cases w <;> intro h <;> first | exact h | exact h.elim | exact ⟨h.1, hR _ _ _ _ h.2⟩

theorem Goes.not_bad {t : Tree ρ} {ks : List Bool} {w : Walk β} (h : Goes P R t ks w) : w ≠ .bad := by
  rintro rfl
  unfold Goes at h
  revert h
  cases t.run ks <;> exact id

theorem Goes.to {t : Tree ρ} {ks : List Bool} {w w' : Walk β} (e : w = w') (h : Goes P R t ks w') : Goes P R t ks w :=
  e ▸ h

end Goes

/-! ## The coins of the environment -/

/-- The identity of a coin. The first one tossed is the outermost name. -/
def coinId : Fin 4 → ID
  | 0 => .prog [3]
  | 1 => .prog [2]
  | 2 => .prog [1]
  | 3 => .prog [0]

theorem coinId_inj : ∀ {i j : Fin 4}, coinId i = coinId j → i = j := by decide

/-- A coin, lifted. -/
def coinL (i : ID) : L .bit := choice2 i (fun _ => litL false) fun _ => litL true

/-- The four of them. -/
def coins : Row kics.Name Four := .cons (b := .shared .bit) (coinL (coinId 0)) (.cons (b := .shared .bit) (coinL (coinId 1))
  (.cons (b := .shared .bit) (coinL (coinId 2)) (.cons (b := .shared .bit) (coinL (coinId 3)) .nil)))

theorem coins_get : ∀ j : Fin 4, (show L .bit from coins.get (coinVar j)) = coinL (coinId j)
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl

/-- An `if` on a coin that is known, that is open while there are no alternatives, and that takes the next one. -/
theorem ite_known {i : ID} {D : DecisionMap} {b : Bool} (h : D.lookup i = some (dec b)) {x₀ x₁ : Unit → L .bit}
    {ks : List Bool} : demand .bit (iteL 0 x₀ x₁ (coinL i)) D ks = demand .bit (cond b (x₁ ()) (x₀ ())) D ks := by
  have e : demand .bit (coinL i) D ks = .ok b D ks := by
    unfold coinL choice2
    rw [demand_choice]
    unfold atChoice
    rw [h]
    cases b <;> rfl
  rw [demand_ite _ _ _ _ _ _ _ (by rw [e]; exact nofun), e]
  cases b <;> rfl

theorem ite_wait {i : ID} {D : DecisionMap} (h : D.lookup i = none) {x₀ x₁ : Unit → L .bit} :
    demand .bit (iteL 0 x₀ x₁ (coinL i)) D [] = .need i := by
  have e : demand .bit (coinL i) D [] = .need i := by
    unfold coinL choice2
    rw [demand_choice]
    unfold atChoice
    rw [h]
    rfl
  rw [demand_ite _ _ _ _ _ _ _ (by rw [e]; exact nofun), e]
  rfl

theorem ite_open {i : ID} {D : DecisionMap} (h : D.lookup i = none) {x₀ x₁ : Unit → L .bit} {k : Bool}
    {ks : List Bool} : demand .bit (iteL 0 x₀ x₁ (coinL i)) D (k :: ks) =
      demand .bit (cond k (x₁ ()) (x₀ ())) ((i, dec k) :: D) ks := by
  have e : demand .bit (coinL i) D (k :: ks) = .ok k ((i, dec k) :: D) ks := by
    unfold coinL choice2
    rw [demand_choice]
    unfold atChoice
    rw [h]
    cases k <;> rfl
  rw [demand_ite _ _ _ _ _ _ _ (by rw [e]; exact nofun), e]
  cases k <;> rfl

/-- An `if` goes on from the walk of its condition. -/
theorem ite_walk {x : L .bit} {D : DecisionMap} {ks : List Bool} {w : Walk Bool} (e : demand .bit x D ks = w)
    (h : w ≠ .bad) (x₀ x₁ : Unit → L .bit) : demand .bit (iteL 0 x₀ x₁ x) D ks =
      w.bind fun b D ks => demand .bit (cond b (x₁ ()) (x₀ ())) D ks := by
  subst e
  rw [demand_ite _ _ _ _ _ _ _ h]
  exact congrArg _ (funext fun b => funext fun D => funext fun ks => by cases b <;> rfl)

section Link

/- The places, and the list of alternatives that the whole run starts with. -/
variable {P : ID → Option Nat} {ks₀ : List Bool}

/-- What has been used of the list is what the map says, choice by choice, all at the place 1. -/
def Used (P : ID → Option Nat) (ks₀ : List Bool) (D : DecisionMap) (r : List Bool) : Prop :=
  ∃ u : List Bool, ks₀ = u ++ r ∧ D.map (decisionView P) = u.reverse.map (some 1, ·)

theorem Used.cons {D : DecisionMap} {k : Bool} {r : List Bool} (h : Used P ks₀ D (k :: r)) {i : ID} (hi : P i = some 1) :
    Used P ks₀ ((i, dec k) :: D) r := by
  obtain ⟨u, hu, hD⟩ := h
  refine ⟨u ++ [k], by rw [hu, List.append_assoc]; rfl, ?_⟩
  rw [List.reverse_append]
  show (P i, altOf (dec k)) :: D.map (decisionView P) = (some 1, k) :: u.reverse.map (some 1, ·)
  rw [hi, hD]
  cases k <;> rfl

/-- The map says of the environment's coins what `S` does, and no number from `n` on has been decided. -/
structure Holds (P : ID → Option Nat) (ks₀ : List Bool) (n : Nat) (S : St) (D : DecisionMap) (r : List Bool) : Prop where
  coins : ∀ j, D.lookup (coinId j) = (S j).map dec
  free : ∀ k, n ≤ k → D.lookup (.prog [k]) = none
  used : Used P ks₀ D r

/-- A reading of a field or of the result. -/
abbrev Reads (P : ID → Option Nat) (ks₀ : List Bool) (n : Nat) {β : Type} (x : β × St) (y : β) (D : DecisionMap)
    (r : List Bool) : Prop := x.1 = y ∧ Holds P ks₀ n x.2 D r

theorem coin_small : ∀ (j : Fin 4) {k : Nat}, 4 ≤ k → coinId j ≠ .prog [k]
  | 0, _, h, e => by cases e; exact absurd h (by decide)
  | 1, _, h, e => by cases e; exact absurd h (by decide)
  | 2, _, h, e => by cases e; exact absurd h (by decide)
  | 3, _, h, e => by cases e; exact absurd h (by decide)

theorem lookup_ne {D : DecisionMap} {i j : ID} (h : i ≠ j) (d : Decision) :
    DecisionMap.lookup ((i, d) :: D) j = D.lookup j := Grows.lookup_cons_ne (Ne.symm h) d D

theorem Holds.set {n : Nat} {S : St} {D : DecisionMap} {k : Bool} {r : List Bool} (h : Holds P ks₀ n S D (k :: r))
    (hn : 4 ≤ n) {j : Fin 4} (hj : P (coinId j) = some 1) : Holds P ks₀ n (S.set j k) ((coinId j, dec k) :: D) r where
  coins l := by
    unfold St.set
    by_cases e : l = j
    · subst e
      rw [ite_eq_left rfl]
      exact Grows.lookup_cons_self ..
    · rw [ite_eq_right e, lookup_ne fun h => e (coinId_inj h).symm]
      exact h.coins l
  free m hm := (lookup_ne (coin_small j (Nat.le_trans hn hm)) _).trans (h.free m hm)
  used := h.used.cons hj

theorem Holds.toss {n : Nat} {S : St} {D : DecisionMap} {k : Bool} {r : List Bool} (h : Holds P ks₀ n S D (k :: r))
    (hn : 4 ≤ n) {i : ID} (e : i = .prog [n]) (hi : P i = some 1) {m : Nat} (hm : n < m) :
    Holds P ks₀ m S ((i, dec k) :: D) r where
  coins l := (lookup_ne (fun h => coin_small l hn (h.symm.trans e)) _).trans (h.coins l)
  free l hl := by
    refine (lookup_ne (fun h => ?_) _).trans (h.free l (Nat.le_trans (Nat.le_of_lt hm) hl))
    cases e.symm.trans h
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hm hl)
  used := h.used.cons hi

variable (hP : ∀ j, P (coinId j) = some 1) {n : Nat} (hn : 4 ≤ n)
include hP hn

/-- **A field's run goes the way of its tree.** -/
theorem field_goes (s : Supply) : ∀ (f : Field) (m : Nat) {S : St} {D : DecisionMap} {ks : List Bool},
    Holds P ks₀ n S D ks → Goes P (Reads P ks₀ n) (f.read S) ks (demand .bit (tr kics 0 f.tm coins s m) D ks)
  | .out b, _, _, _, _, h => by cases b <;> exact ⟨rfl, rfl, h⟩
  | .see j f₀ f₁, m, S, D, ks, h => by
    have hc := h.coins j
    show Goes P _ _ ks (demand .bit (iteL 0 _ _ (show L .bit from coins.get (coinVar j))) D ks)
    rw [coins_get]
    unfold Field.read
    cases hS : S j with
    | some b =>
      rw [hS] at hc
      refine Goes.to (ite_known hc) ?_
      cases b <;> exact field_goes s _ _ h
    | none =>
      rw [hS] at hc
      cases ks with
      | nil => exact Goes.to (ite_wait hc) (hP j)
      | cons k ks =>
        refine Goes.to (ite_open hc) ?_
        cases k <;> exact field_goes s _ _ (h.set hn (hP j))

omit hP hn in
/-- A tuple has the bits that it was made of. -/
theorem tuple_demand (s : Supply) : ∀ {c : Ty} (f : Leaf c → Tm Four .bit) (l : Leaf c) (m : Nat), ∃ m',
    ∀ D ks, demand l (tr kics 0 (tuple c f) coins s m) D ks = demand .bit (tr kics 0 (f l) coins s m') D ks
  | .bit, _, .bit, m => ⟨m, fun _ _ => rfl⟩
  | .pair _ _, f, .fst l, m => tuple_demand s (fun l => f (.fst l)) l m
  | .pair _ _, f, .snd l, _ => tuple_demand s (fun l => f (.snd l)) l _

variable {c : Ty} {F : Leaf c → Field}

/-- **The environment's bits.** -/
theorem env_goes (l : Leaf c) {S : St} {D : DecisionMap} {ks : List Bool} (h : Holds P ks₀ n S D ks) :
    Goes P (Reads P ks₀ n) ((F l).read S) ks (demand l (copy (env F) 0 []) D ks) := by
  obtain ⟨m, hm⟩ := tuple_demand [] (fun l => (F l).tm) l 4
  exact (hm D ks).symm ▸ field_goes hP hn [] (F l) m h

omit hn in
/-- **The piece's run goes the way of its tree.** -/
theorem piece_goes : ∀ (e : Piece (Leaf c)) {n : Nat}, 4 ≤ n → Placed P e.tm (.cons (b := .shared c) () .nil) [] n →
    ∀ {S : St} {D : DecisionMap} {ks : List Bool}, Holds P ks₀ n S D ks →
    Goes P (fun x y D r => ∃ n', 4 ≤ n' ∧ Reads P ks₀ n' x y D r) (e.read F S) ks
      (demand .bit (tr kics 0 e.tm (.cons (b := .shared c) (copy (env F) 0 []) .nil) [] n) D ks)
  | .out b, n, hn, _, _, _, _, h => by cases b <;> exact ⟨rfl, n, hn, rfl, h⟩
  | .toss e₀ e₁, n, hn, hp, S, D, ks, h => by
    have hi := hp.cond.choice
    have p₀ := hp.ite₀
    have p₁ := hp.ite₁
    show Goes P _ (.node _ _) ks (demand .bit (iteL 0 _ _ (coinL _)) D ks)
    have open_ : D.lookup (.prog [n + 0 + 0]) = none := h.free n (Nat.le_refl n)
    cases ks with
    | nil => exact Goes.to (ite_wait open_) hi
    | cons k ks =>
      refine Goes.to (ite_open open_) ?_
      cases k
      · exact piece_goes e₀ (Nat.le_succ_of_le hn) p₀ (h.toss hn rfl hi (Nat.lt_succ_self n))
      · exact piece_goes e₁ (Nat.le_trans (Nat.le_succ_of_le hn) (Nat.le_add_right ..)) p₁
          (h.toss hn rfl hi (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_add_right ..)))
  | .ask l e, n, hn, hp, S, D, ks, h => by
    have hs : ((l.tm (.var .here) : Tm [.shared c] .bit).sites + 0 + 0) = 0 := l.tm_sites _
    have p := hp.ite₀
    have p : Placed P e.tm (.cons (b := .shared c) () .nil) [] (n + 0) := hs ▸ p
    have hl := env_goes (F := F) hP hn l h
    have ask : demand .bit (tr kics 0 (l.tm (.var .here)) (.cons (b := .shared c) (copy (env F) 0 []) .nil) [] n) D ks =
        demand l (copy (env F) 0 []) D ks := l.tm_demand 0 _ [] n D ks (.var .here) hl.not_bad
    have no : ∀ (b : Bool) (D : DecisionMap) (ks : List Bool),
        demand .bit (cond b (litL false) (litL false)) D ks = .ok false D ks := fun b _ _ => by cases b <;> rfl
    have inner : demand .bit (tr kics 0 (.ite (l.tm (.var .here)) (.lit false) (.lit false))
        (.cons (b := .shared c) (copy (env F) 0 []) .nil) [] n) D ks =
        (demand l (copy (env F) 0 []) D ks).bind fun _ D ks => .ok false D ks :=
      (ite_walk ask hl.not_bad _ _).trans
        (congrArg _ (funext fun b => funext fun D => funext fun ks => no b D ks))
    have nb : (demand l (copy (env F) 0 []) D ks).bind (fun _ D ks => (.ok false D ks : Walk Bool)) ≠ .bad := by
      have := hl.not_bad
      revert this
      cases demand l (copy (env F) 0 []) D ks <;> intro h <;> first | exact absurd rfl h | exact fun h => nomatch h
    refine Goes.to ((ite_walk inner nb _ _).trans (Walk.bind_assoc ..)) (hl.bind fun x y D r hx => ?_)
    show Goes P _ _ r (demand .bit (tr kics 0 e.tm _ [] (n + ((l.tm (.var .here) : Tm [.shared c] .bit).sites + 0 + 0))) D r)
    rw [hs]
    exact piece_goes e hn p hx.2

/-- Several fields of the environment. -/
theorem reads_goes : ∀ (g : List (Leaf c)) {S : St} {D : DecisionMap} {ks : List Bool}, Holds P ks₀ n S D ks →
    Goes P (fun x y D r => x.1 = y ∧ Holds P ks₀ n x.2 D r) (reads F g S) ks (demands g (copy (env F) 0 []) D ks)
  | [], _, _, _, h => ⟨rfl, rfl, h⟩
  | l :: g, _, _, _, h => (env_goes hP hn l h).bind fun _ _ _ _ hx => (reads_goes g hx.2).bind fun _ _ _ _ hy =>
      ⟨rfl, congr (congrArg _ hx.1) hy.1, hy.2⟩

end Link

/-! ## The runs of a client -/

section Runs

variable {c : Ty} (F : Leaf c → Field) (e e' : Piece (Leaf c)) (g t : List (Leaf c))

/-- **The program's run goes the way of the tree**, for every list of alternatives. -/
theorem obs_goes (ks : List Bool) :
    Goes (placeOf (pack (env F) e.tm)) (fun x y D r => x = y ∧ Used (placeOf (pack (env F) e.tm)) ks D r) (obs F e g t) ks
      (demands (order g t) (FieldsEnv.both (env F) e.tm) [] ks) := by
  have all := placeOf_placed (pack (env F) e.tm)
  have penv := all.bound
  have hP : ∀ j, placeOf (pack (env F) e.tm) (coinId j) = some 1
    | 3 => penv.bound.choice
    | 2 => penv.body.bound.choice
    | 1 => penv.body.body.bound.choice
    | 0 => penv.body.body.body.bound.choice
  have none_ : (tuple c fun l => (F l).tm).sites = 0 := tuple_sites c _ fun l => field_sites (F l)
  have sites : 0 + (env F).sites = 4 := by
    show 0 + (1 + (1 + (1 + (1 + (tuple c fun l => (F l).tm).sites)))) = 4
    rw [none_]
  have ppiece : Placed (placeOf (pack (env F) e.tm)) e.tm (.cons (b := .shared c) () .nil) [] 4 := sites ▸ all.body.bound
  have start : Holds (placeOf (pack (env F) e.tm)) ks 4 St.none [] ks := ⟨fun _ => rfl, fun _ _ => rfl, [], rfl, rfl⟩
  have hp : ∀ {S D r}, Holds (placeOf (pack (env F) e.tm)) ks 4 S D r →
      Goes _ _ (e.read F S) r (demand .bit (piece (env F) e.tm) D r) := fun h => by
    unfold piece
    rw [sites]
    exact piece_goes hP (F := F) e (Nat.le_refl 4) ppiece h
  have rest : ∀ {S D r}, Holds (placeOf (pack (env F) e.tm)) ks 4 S D r →
      Goes (placeOf (pack (env F) e.tm)) (fun x y D r => x = y ∧ Used (placeOf (pack (env F) e.tm)) ks D r)
        (later F e t S) r (demands (res :: t.map field) (FieldsEnv.both (env F) e.tm) D r) := fun h =>
    (hp h).bind fun x y D r ⟨n, hn, hy⟩ => by
      refine Goes.bind (Goes.to (both_env (d := env F) (e := e.tm) t D r) (reads_goes hP hn t hy.2)) fun _ _ _ _ hz => ?_
      exact ⟨rfl, congr (congrArg _ hy.1) hz.1, hz.2.used⟩
  refine Goes.to (demands_append ..) (Goes.bind (Goes.to (both_env (d := env F) (e := e.tm) g [] ks) (reads_goes hP (Nat.le_refl 4) g start)) ?_)
  exact fun x vs D r hx => (rest hx.2).bind fun y ws _ _ hy => ⟨rfl, congr (congrArg _ hx.1) hy.1, hy.2⟩
where
  field_sites : ∀ f : Field, f.tm.sites = 0
    | .out _ => rfl
    | .see j f₀ f₁ => by
      show 0 + f₀.tm.sites + f₁.tm.sites = 0
      rw [field_sites f₀, field_sites f₁]
  tuple_sites : ∀ (c : Ty) (f : Leaf c → Tm Four .bit), (∀ l, (f l).sites = 0) → (tuple c f).sites = 0
    | .bit, _, h => h .bit
    | .pair a b, f, h => by
      show (tuple a _).sites + (tuple b _).sites = 0
      rw [tuple_sites a _ fun l => h (.fst l), tuple_sites b _ fun l => h (.snd l)]

/-- Two runs that go the ways of two trees are alike exactly if the trees give the same. -/
theorem like_iff {P P' : ID → Option Nat} {t t' : Tree (List Bool)} {ks : List Bool} {w w' : Walk (List Bool)}
    (h : Goes P (fun x y D r => x = y ∧ Used P ks D r) t ks w)
    (h' : Goes P' (fun x y D r => x = y ∧ Used P' ks D r) t' ks w') : LikeLog P P' w w' ↔ t.run ks = t'.run ks := by
  unfold Goes at h h'
  revert h h'
  cases t.run ks with
  | none =>
    cases w <;> intro h <;> first | exact h.elim | skip
    cases t'.run ks with
    | none =>
      cases w' <;> intro h' <;> first | exact h'.elim | skip
      exact ⟨fun _ => rfl, fun _ => h.trans h'.symm⟩
    | some x =>
      cases w' <;> intro h' <;> first | exact h'.elim | skip
      exact ⟨fun h => h.elim, nofun⟩
  | some x =>
    obtain ⟨x, r⟩ := x
    cases w <;> intro h <;> first | exact h.elim | skip
    obtain ⟨rfl, rfl, u, hu, hD⟩ := h
    cases t'.run ks with
    | none =>
      cases w' <;> intro h' <;> first | exact h'.elim | skip
      exact ⟨fun h => h.elim, nofun⟩
    | some y =>
      obtain ⟨y, s⟩ := y
      cases w' <;> intro h' <;> first | exact h'.elim | skip
      obtain ⟨rfl, rfl, u', hu', hD'⟩ := h'
      constructor
      · intro h
        rw [h.1, h.2.1]
      · intro h
        cases h
        cases List.append_cancel_right (hu.symm.trans hu')
        exact ⟨rfl, rfl, hD.trans hD'.symm⟩

/-- **Two pieces agree in an order exactly if their trees are the same.** -/
theorem same_iff : SameOn (env F) e.tm e'.tm (order g t) ↔ obs F e g t = obs F e' g t :=
  ⟨fun h => Tree.run_ext fun ks => (like_iff (obs_goes F e g t ks) (obs_goes F e' g t ks)).mp (h ks),
    fun h ks => (like_iff (obs_goes F e g t ks) (obs_goes F e' g t ks)).mpr (by rw [h])⟩

end Runs

end Cleap.Trace.Obs.Coins

