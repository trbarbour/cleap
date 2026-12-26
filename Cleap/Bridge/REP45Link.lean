import Cleap.Bridge.REP38Link
import Cleap.Bridge.REP45Model

/-!
# Cleap.Bridge.REP45Link: what the trees say of the programs, with any number of coins (step REP45)

doc/TASK-LEAN-AFTER-692.md; doc/DESIGN.md D24, Q22. `Cleap/Bridge/REP38Link.lean` turns an environment with four coins
into a program of step C6's language. Here it has `n` coins: `env F` tosses `n` shared coins and gives the fields, in any
nesting of bits `c`. The pieces and what is said of one run (`Goes`, `Used`, `like_iff`) are those of step REP38.

* `wrap_tr`, `wrap_placed`: what the `n` coins outside a program do to its run and to its places.
* **`same_iff`**: two pieces agree in an order exactly if their trees are the same.
-/

namespace Cleap.Trace.Obs.Coins.Any

open KicsLean
open FieldsEnv

variable {N : Nat}

/-! ## The programs -/

/-- The context of `n` coins. -/
def ctx : Nat → Ctx
  | 0 => []
  | n + 1 => .shared .bit :: ctx n

/-- The name of a coin. The coin `0` is the last one tossed. -/
def coinVar : {n : Nat} → Fin n → Var (ctx n) (.shared .bit)
  | _ + 1, ⟨0, _⟩ => .here
  | _ + 1, ⟨j + 1, h⟩ => .there (coinVar ⟨j, Nat.lt_of_succ_lt_succ h⟩)

/-- Toss `n` coins, and go on. -/
def wrap {c : Ty} : (n : Nat) → Tm (ctx n) c → Tm [] c
  | 0, t => t
  | n + 1, t => wrap n (.letS coin t)

def Field.tm : Field N → Tm (ctx N) .bit
  | .out b => .lit b
  | .see j f₀ f₁ => .ite (.var (coinVar j)) f₀.tm f₁.tm

/-- **The environment with these fields.** -/
def env {c : Ty} (F : Leaf c → Field N) : Tm [] c := wrap N (tuple c fun l => (F l).tm)

/-! ## The coins of the environment -/

/-- The identity of a coin. The first one tossed is the outermost name. -/
def coinId (j : Fin N) : ID := .prog [N - 1 - j.val]

theorem coinId_inj {i j : Fin N} (h : coinId i = coinId j) : i = j := by
  have h : N - 1 - i.val = N - 1 - j.val := by injection h with h; injection h
  have := i.isLt
  have := j.isLt
  exact Fin.ext (by omega)

theorem coin_small (j : Fin N) {k : Nat} (hk : N ≤ k) : coinId j ≠ .prog [k] := fun h => by
  have h : N - 1 - j.val = k := by injection h with h; injection h
  have := j.isLt
  exfalso; omega

/-- All of them. -/
def coins : (n : Nat) → Row kics.Name (ctx n)
  | 0 => .nil
  | n + 1 => .cons (b := .shared .bit) (coinL (.prog [n])) (coins n)

theorem coins_get : ∀ {n : Nat} (j : Fin n), (show L .bit from (coins _).get (coinVar j)) = coinL (coinId j)
  | _ + 1, ⟨0, _⟩ => rfl
  | n + 1, ⟨j + 1, h⟩ => (coins_get (n := n) ⟨j, Nat.lt_of_succ_lt_succ h⟩).trans (congrArg (fun k => coinL (.prog [k])) (by
      show n - 1 - j = n + 1 - 1 - (j + 1); omega))

/-- **The coins outside a program**: its run is that of the program with the coins as its names. -/
theorem wrap_tr {c : Ty} : ∀ (n : Nat) (t : Tm (ctx n) c), tr kics 0 (wrap n t) .nil [] 0 = tr kics 0 t (coins n) [] n
  | 0, _ => rfl
  | n + 1, t => wrap_tr n (.letS coin t)

theorem wrap_sites {c : Ty} : ∀ (n : Nat) (t : Tm (ctx n) c), (wrap n t).sites = n + t.sites
  | 0, _ => (Nat.zero_add _).symm
  | n + 1, t => (wrap_sites n (.letS coin t)).trans (by show n + (1 + t.sites) = _; omega)

/-- The names of the coins, for the places. -/
def spots : (n : Nat) → Row PlaceName (ctx n)
  | 0 => .nil
  | n + 1 => .cons (b := .shared .bit) () (spots n)

/-- Each coin has the place 1. -/
theorem wrap_placed {c : Ty} {P : ID → Option Nat} : ∀ (n : Nat) (t : Tm (ctx n) c), Placed P (wrap n t) .nil [] 0 →
    (∀ k, k < n → P (.prog [k]) = some 1) ∧ Placed P t (spots n) [] n
  | 0, _, h => ⟨fun _ h => (Nat.not_lt_zero _ h).elim, h⟩
  | n + 1, t, h => by
    obtain ⟨h₁, h₂⟩ := wrap_placed n (.letS coin t) h
    refine ⟨fun k hk => ?_, h₂.body⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact h₁ k hk
    · exact h₂.bound.choice

/-! ## The runs of the fields and of the piece -/

section Link

/- The places, and the list of alternatives that the whole run starts with. -/
variable {P : ID → Option Nat} {ks₀ : List Bool}

/-- The map says of the environment's coins what `S` does, and no number from `n` on has been decided. -/
structure Holds (P : ID → Option Nat) (ks₀ : List Bool) (n : Nat) (S : St N) (D : DecisionMap) (r : List Bool) : Prop where
  coins : ∀ j, D.lookup (coinId j) = (S j).map dec
  free : ∀ k, n ≤ k → D.lookup (.prog [k]) = none
  used : Used P ks₀ D r

/-- A reading of a field or of the result. -/
abbrev Reads (P : ID → Option Nat) (ks₀ : List Bool) (n : Nat) {β : Type} (x : β × St N) (y : β) (D : DecisionMap)
    (r : List Bool) : Prop := x.1 = y ∧ Holds P ks₀ n x.2 D r

theorem Holds.set {n : Nat} {S : St N} {D : DecisionMap} {k : Bool} {r : List Bool} (h : Holds P ks₀ n S D (k :: r))
    (hn : N ≤ n) {j : Fin N} (hj : P (coinId j) = some 1) : Holds P ks₀ n (S.set j k) ((coinId j, dec k) :: D) r where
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

theorem Holds.toss {n : Nat} {S : St N} {D : DecisionMap} {k : Bool} {r : List Bool} (h : Holds P ks₀ n S D (k :: r))
    (hn : N ≤ n) {i : ID} (e : i = .prog [n]) (hi : P i = some 1) {m : Nat} (hm : n < m) :
    Holds P ks₀ m S ((i, dec k) :: D) r where
  coins l := (lookup_ne (fun h => coin_small l hn (h.symm.trans e)) _).trans (h.coins l)
  free l hl := by
    refine (lookup_ne (fun h => ?_) _).trans (h.free l (Nat.le_trans (Nat.le_of_lt hm) hl))
    cases e.symm.trans h
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hm hl)
  used := h.used.cons hi

variable (hP : ∀ j : Fin N, P (coinId j) = some 1) {n : Nat} (hn : N ≤ n)
include hP hn

/-- **A field's run goes the way of its tree.** -/
theorem field_goes (s : Supply) : ∀ (f : Field N) (m : Nat) {S : St N} {D : DecisionMap} {ks : List Bool},
    Holds P ks₀ n S D ks → Goes P (Reads P ks₀ n) (f.read S) ks (demand .bit (tr kics 0 f.tm (coins N) s m) D ks)
  | .out b, _, _, _, _, h => by cases b <;> exact ⟨rfl, rfl, h⟩
  | .see j f₀ f₁, m, S, D, ks, h => by
    have hc := h.coins j
    show Goes P _ _ ks (demand .bit (iteL 0 _ _ (show L .bit from (coins N).get (coinVar j))) D ks)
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
theorem tuple_demand (s : Supply) : ∀ {c : Ty} (f : Leaf c → Tm (ctx N) .bit) (l : Leaf c) (m : Nat), ∃ m',
    ∀ D ks, demand l (tr kics 0 (tuple c f) (coins N) s m) D ks = demand .bit (tr kics 0 (f l) (coins N) s m') D ks
  | .bit, _, .bit, m => ⟨m, fun _ _ => rfl⟩
  | .pair _ _, f, .fst l, m => tuple_demand s (fun l => f (.fst l)) l m
  | .pair _ _, f, .snd l, _ => tuple_demand s (fun l => f (.snd l)) l _

variable {c : Ty} {F : Leaf c → Field N}

/-- **The environment's bits.** -/
theorem env_goes (l : Leaf c) {S : St N} {D : DecisionMap} {ks : List Bool} (h : Holds P ks₀ n S D ks) :
    Goes P (Reads P ks₀ n) ((F l).read S) ks (demand l (copy (env F) 0 []) D ks) := by
  obtain ⟨m, hm⟩ := tuple_demand [] (fun l => (F l).tm) l N
  have e : copy (env F) 0 [] = tr kics 0 (tuple c fun l => (F l).tm) (coins N) [] N := wrap_tr N _
  rw [e, hm]
  exact field_goes hP hn [] (F l) m h

omit hn in
/-- **The piece's run goes the way of its tree.** -/
theorem piece_goes : ∀ (e : Piece (Leaf c)) {n : Nat}, N ≤ n → Placed P e.tm (.cons (b := .shared c) () .nil) [] n →
    ∀ {S : St N} {D : DecisionMap} {ks : List Bool}, Holds P ks₀ n S D ks →
    Goes P (fun x y D r => ∃ n', N ≤ n' ∧ Reads P ks₀ n' x y D r) (pread F e S) ks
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
theorem reads_goes : ∀ (g : List (Leaf c)) {S : St N} {D : DecisionMap} {ks : List Bool}, Holds P ks₀ n S D ks →
    Goes P (fun x y D r => x.1 = y ∧ Holds P ks₀ n x.2 D r) (reads F g S) ks (demands g (copy (env F) 0 []) D ks)
  | [], _, _, _, h => ⟨rfl, rfl, h⟩
  | l :: g, _, _, _, h => (env_goes hP hn l h).bind fun _ _ _ _ hx => (reads_goes g hx.2).bind fun _ _ _ _ hy =>
      ⟨rfl, congr (congrArg _ hx.1) hy.1, hy.2⟩

end Link

/-! ## The runs of a client -/

section Runs

variable {c : Ty} (F : Leaf c → Field N) (e e' : Piece (Leaf c)) (g t : List (Leaf c))

/-- **The program's run goes the way of the tree**, for every list of alternatives. -/
theorem obs_goes (ks : List Bool) :
    Goes (placeOf (pack (env F) e.tm)) (fun x y D r => x = y ∧ Used (placeOf (pack (env F) e.tm)) ks D r) (obs F e g t) ks
      (demands (order g t) (FieldsEnv.both (env F) e.tm) [] ks) := by
  have all := placeOf_placed (pack (env F) e.tm)
  have hP : ∀ j : Fin N, placeOf (pack (env F) e.tm) (coinId j) = some 1 := fun j =>
    (wrap_placed N _ all.bound).1 _ (by have := j.isLt; omega)
  have none_ : (tuple c fun l => (F l).tm).sites = 0 := tuple_sites c _ fun l => field_sites (F l)
  have sites : 0 + (env F).sites = N := by
    unfold env
    rw [wrap_sites, none_, Nat.zero_add]
    rfl
  have ppiece : Placed (placeOf (pack (env F) e.tm)) e.tm (.cons (b := .shared c) () .nil) [] N := by
    have p := all.body.bound
    rw [sites] at p
    exact p
  have start : Holds (placeOf (pack (env F) e.tm)) ks N (St.none : St N) [] ks :=
    ⟨fun _ => rfl, fun _ _ => rfl, [], rfl, rfl⟩
  have hp : ∀ {S : St N} {D r}, Holds (placeOf (pack (env F) e.tm)) ks N S D r →
      Goes _ _ (pread F e S) r (demand .bit (piece (env F) e.tm) D r) := fun h => by
    unfold piece
    rw [sites]
    exact piece_goes hP (F := F) e (Nat.le_refl N) ppiece h
  have rest : ∀ {S : St N} {D r}, Holds (placeOf (pack (env F) e.tm)) ks N S D r →
      Goes (placeOf (pack (env F) e.tm)) (fun x y D r => x = y ∧ Used (placeOf (pack (env F) e.tm)) ks D r)
        (later F e t S) r (demands (res :: t.map field) (FieldsEnv.both (env F) e.tm) D r) := fun h =>
    (hp h).bind fun x y D r ⟨n, hn, hy⟩ => by
      refine Goes.bind (Goes.to (both_env (d := env F) (e := e.tm) t D r) (reads_goes hP hn t hy.2)) fun _ _ _ _ hz => ?_
      exact ⟨rfl, congr (congrArg _ hy.1) hz.1, hz.2.used⟩
  refine Goes.to (demands_append ..) (Goes.bind (Goes.to (both_env (d := env F) (e := e.tm) g [] ks)
    (reads_goes hP (Nat.le_refl N) g start)) ?_)
  exact fun x vs D r hx => (rest hx.2).bind fun y ws _ _ hy => ⟨rfl, congr (congrArg _ hx.1) hy.1, hy.2⟩
where
  field_sites : ∀ f : Field N, f.tm.sites = 0
    | .out _ => rfl
    | .see j f₀ f₁ => by
      show 0 + f₀.tm.sites + f₁.tm.sites = 0
      rw [field_sites f₀, field_sites f₁]
  tuple_sites : ∀ (c : Ty) (f : Leaf c → Tm (ctx N) .bit), (∀ l, (f l).sites = 0) → (tuple c f).sites = 0
    | .bit, _, h => h .bit
    | .pair a b, f, h => by
      show (tuple a _).sites + (tuple b _).sites = 0
      rw [tuple_sites a _ fun l => h (.fst l), tuple_sites b _ fun l => h (.snd l)]

/-- **Two pieces agree in an order exactly if their trees are the same.** -/
theorem same_iff : SameOn (env F) e.tm e'.tm (order g t) ↔ obs F e g t = obs F e' g t :=
  ⟨fun h => Tree.run_ext fun ks => (like_iff (obs_goes F e g t ks) (obs_goes F e' g t ks)).mp (h ks),
    fun h ks => (like_iff (obs_goes F e g t ks) (obs_goes F e' g t ks)).mpr (by rw [h])⟩

end Runs

end Cleap.Trace.Obs.Coins.Any

