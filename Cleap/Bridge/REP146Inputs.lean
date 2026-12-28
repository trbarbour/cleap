import Cleap.Bridge.REP135Shared

/-!
# Cleap.Bridge.REP146Inputs: a call with several arguments (step REP146)

doc/TASK-LEAN-AFTER-1258.md (#1314), "REP146"; doc/DESIGN.md D12, D23, D24, Q22; doc/reports/REPORT-REP146.md. Step
REP135 reads calls with one argument, at every fuel. The library's reader binds the arguments of `f a b` one after the
other, `let x := a; let y := b; body of f`, and reads each in the scope of those before it. This module says that the
generated call agrees with that.

* **`Written.pass`**: a call whose arguments are variables of the caller. A map says which variable each input is, so
  the rule is the same for any number of inputs, and `Written.call` and `Written.use` of step REP135 are two cases.
* **`two_trans`**, the substitution lemma for two inputs: the longer text is the body's translation with the two trees
  for its inputs. **`Written.apply₂`** is the rule for the generated call. The second argument may use the first one.
* **`Written.branches`**: branches need no fuel of their own beyond one unit. With `ownMatch₂` it is the lemma with two
  fuels that step REP135 left open: a definition that is its own match runs its branches with one unit less on an
  unknown. **From two units on that makes no difference** (`Written.ownFuel`).
* So each statement has a least fuel. `Takes₂ need`: a definition with two inputs. **`From q u need`**: a query without
  inputs stands for its text from this fuel on. **`From.judge`**, `From.fueled` and `From.enough` are step REP125's
  judgement with that condition.

**No command, rule or table reads this module, and the generator is unchanged.**
-/

namespace Cleap.REP135

open KicsLean Cleap.REP31 Cleap.REP35 Cleap.REP56 Cleap.REP76 Cleap.REP106 Cleap.REP116 Cleap.REP125
open Cleap.REP96 (Judged)

/-! ## The substitution lemma for two inputs -/

/-- The trees of two inputs. The reader counts the input that was bound last first. -/
abbrev two (x y : Ref) : Fin 2 → Ref := push y (push x nobody)

/-- The last `m` variables of a scope: the inputs of a call, once its arguments are bound. -/
abbrev last {m Δ : Nat} (h : m ≤ Δ) : Fin m → Fin Δ := Fin.castLE h

theorem last_push {m Δ : Nat} {h : m ≤ Δ} {e : Fin m → Ref} {env : Fin Δ → Ref} (x : Ref)
    (he : ∀ i, env (last h i) = e i) : ∀ i, push x env (last (Nat.succ_le_succ h) i) = push x e i
  | ⟨0, _⟩ => rfl
  | ⟨i + 1, hi⟩ => he ⟨i, Nat.lt_of_succ_lt_succ hi⟩

theorem last_none {Δ : Nat} (env : Fin Δ → Ref) (i : Fin 0) : env (last (Nat.zero_le Δ) i) = nobody i := i.elim0

/-- The last two variables. -/
abbrev last₂ {Γ : Nat} : Fin 2 → Fin (Γ + 2) := last (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le Γ)))

theorem last₂_env {Γ : Nat} (x y : Ref) (env : Fin Γ → Ref) : (fun i => push y (push x env) (last₂ i)) = two x y :=
  funext (last_push y (last_push x (last_none env)))

/-- **`f a b`, written out**: `a` is bound first. `b` is read in the scope of `a`, and then the body reads both. -/
def applied₂ {Γ : Nat} (r : Raw 2) (a : Raw Γ) (b : Raw (Γ + 1)) : Raw Γ := .bind a (.bind b (r.rename last₂))

/-- **The substitution lemma for two inputs.** `a` and `b` are translated once each, in this order, and the body's
numbers come after theirs. -/
theorem two_trans {ι ι' : Names} (n : Nat) {Γ : Nat} (r : Raw 2) (a : Raw Γ) (b : Raw (Γ + 1)) (env : Fin Γ → Ref)
    (j : Nat) (h : ∀ x < r.labels, ι.site (j + a.labels + b.labels + x) = ι'.site x) :
    let x := (a.trans ι n env j).1
    let y := (b.trans ι n (push x env) (j + a.labels)).1
    ((applied₂ r a b).trans ι n env j).1 = (r.trans ι' n (two x y) 0).1 := by
  intro x y
  show ((r.rename last₂).trans ι n (push (b.trans ι n (push x env) (a.trans ι n env j).2).1 (push x env))
    (b.trans ι n (push x env) (a.trans ι n env j).2).2).1 = _
  rw [Raw.rename_trans, Raw.trans_next ι n a, Raw.trans_next ι n b]
  refine (congrArg (fun e => (r.trans ι n e _).1) (last₂_env x y env)).trans ?_
  exact trans_names n r _ _ 0 fun z hz => by rw [Nat.zero_add]; exact h z hz

theorem applied₂_labels {Γ : Nat} (r : Raw 2) (a : Raw Γ) (b : Raw (Γ + 1)) :
    (applied₂ r a b).labels = a.labels + (b.labels + r.labels) := by
  show a.labels + (b.labels + (r.rename _).labels) = _
  rw [rename_labels]

/-! ## A definition that is its own match, with two fuels

On a value the definition runs a branch with its own fuel, and on an unknown with one unit less. -/

section OwnMatch

variable {K : Type} {L : Nat → K} (run : K → Own → Own) (f t : Nat → Own) (c : K) (G : K → Nat → Own → Own)

/-- The generator's body on a tree, if the calls below an unknown give what `k'` gives. -/
theorem ownBody (hf : ∀ k n, G k n .false = f n) (ht : ∀ k n, G k n .true = t n)
    (hc : ∀ k n i ars alts, G k n (.choice i ars alts) = .choice i ars fun q => G k n (alts q))
    (hx : ∀ k n, G k n .fail = .fail)
    (hh : ∀ k n i, G k n (.hole i) = choice2 i (fun _ => run k .false) (fun _ => run k .true))
    (hg : ∀ k n g c b, G k n (.guard g c b) = .guard g c (G k n b)) (hz : ∀ k n, G k n .cut = .cut)
    {k : K} {k' : Ref → Ref} (n : Nat) (vf : (run k .false).toRef = k' .false) (vt : (run k .true).toRef = k' .true)
    (b : Own) : (G k n b).toRef = test.G (t n).toRef (f n).toRef k' b.toRef := by
  induction b with
  | false => rw [hf]; rfl
  | true => rw [ht]; rfl
  | choice i ars alts ih => rw [hc]; exact congrArg (KicsLean.Bool.L.choice i ars) (funext ih)
  | fail => rw [hx]; rfl
  | hole i =>
    rw [hh]
    exact congrArg (KicsLean.Bool.L.choice i [0, 0]) (funext fun
      | 0 => vf
      | 1 => vt
      | _ + 2 => rfl)
  | guard g c b ih => rw [hg]; exact congrArg (KicsLean.Bool.L.guard g c) ih
  | cut => rw [hz]; rfl

/-- **The lemma with two fuels.** `f` and `t` are the branches at a fuel. If each gives the same tree at `n` and at
`n + 1`, then at `n + 1` the definition is the match of the translation. The other premises are the generator's
equations. `run` and `G` have the other inputs already, because the generator's body takes the matched one last. -/
theorem ownMatch₂ (h₀ : ∀ b, run (L 0) b = G c 0 b) (h₁ : ∀ n b, run (L (n + 1)) b = G (L n) (n + 1) b)
    (hf : ∀ k n, G k n .false = f n) (ht : ∀ k n, G k n .true = t n)
    (hc : ∀ k n i ars alts, G k n (.choice i ars alts) = .choice i ars fun q => G k n (alts q))
    (hx : ∀ k n, G k n .fail = .fail)
    (hh : ∀ k n i, G k n (.hole i) = choice2 i (fun _ => run k .false) (fun _ => run k .true))
    (hg : ∀ k n g c b, G k n (.guard g c b) = .guard g c (G k n b)) (hz : ∀ k n, G k n .cut = .cut)
    (n : Nat) (ef : (f n).toRef = (f (n + 1)).toRef) (et : (t n).toRef = (t (n + 1)).toRef) (b : Own) :
    (run (L (n + 1)) b).toRef = REP31.test (t (n + 1)).toRef (f (n + 1)).toRef (n + 1) b.toRef := by
  rw [h₁]
  refine ownBody run f t G hf ht hc hx hh hg hz _ ?_ ?_ b
  · cases n with
    | zero => rw [h₀, hf, ef]; rfl
    | succ n => rw [h₁, hf, ef]; rfl
  · cases n with
    | zero => rw [h₀, ht, et]; rfl
    | succ n => rw [h₁, ht, et]; rfl

/-- **If the branches don't use the fuel** it holds at every fuel, 0 included, as in step REP135's `ownMatch`. -/
theorem ownMatch₁ (f t : Own) (h₀ : ∀ b, run (L 0) b = G c 0 b)
    (h₁ : ∀ n b, run (L (n + 1)) b = G (L n) (n + 1) b) (hk : ∀ b, run c b = .cut)
    (hf : ∀ k n, G k n .false = f) (ht : ∀ k n, G k n .true = t)
    (hc : ∀ k n i ars alts, G k n (.choice i ars alts) = .choice i ars fun q => G k n (alts q))
    (hx : ∀ k n, G k n .fail = .fail)
    (hh : ∀ k n i, G k n (.hole i) = choice2 i (fun _ => run k .false) (fun _ => run k .true))
    (hg : ∀ k n g c b, G k n (.guard g c b) = .guard g c (G k n b)) (hz : ∀ k n, G k n .cut = .cut)
    (n : Nat) (b : Own) : (run (L n) b).toRef = REP31.test t.toRef f.toRef n b.toRef := by
  cases n with
  | zero =>
    rw [h₀]
    exact ownBody run (fun _ => f) (fun _ => t) G hf ht hc hx hh hg hz 0 (by rw [hk]; rfl) (by rw [hk]; rfl) b
  | succ n => exact ownMatch₂ run (fun _ => f) (fun _ => t) c G h₀ h₁ hf ht hc hx hh hg hz n rfl rfl b

end OwnMatch

/-- There are names that have these places for the numbers from 0 on. -/
theorem some_names (s : Supply) {l : List Supply} {k k' : Nat} (h : l.Nodup ∧ k ≤ k' ∧ Between k k' l) :
    ∃ ι : Names, Fits ι s 0 l := by
  refine ⟨⟨siteOf s k' l, siteOf_inj h.1 fun q hq => ?_⟩, ?_⟩
  · obtain ⟨a, x, e, _, hx⟩ := h.2.2 q hq
    exact ⟨a, x, e, Nat.zero_le x, hx⟩
  · have go : ∀ (ι : Names) (l : List Supply) (j : Nat), (∀ x, ι.site (j + x) = siteOf s k' l x) → Fits ι s j l := by
      intro ι l
      induction l with
      | nil => exact fun _ _ => trivial
      | cons q l ih =>
        exact fun j h => ⟨h 0, ih (j + 1) fun x => by rw [Nat.add_assoc, Nat.add_comm 1]; exact h (x + 1)⟩
    exact go _ _ 0 fun x => congrArg _ (Nat.zero_add x)

namespace Written

variable {n : Nat} {s : Supply} {Γ : Nat} {env : Fin Γ → Ref} {k k' k₁ k₂ k₃ : Nat} {l l₁ l₂ l₃ : List Supply}

/-- **Two positive fuels give the same tree** if a term follows one text at both. -/
theorem branches {n' : Nat} {t t' : Own} {r : Raw Γ} (h : Written (n + 1) s t r env l k k')
    (h' : Written (n' + 1) s t' r env l k k') : t.toRef = t'.toRef := by
  obtain ⟨ι, hι⟩ := some_names s h.apart
  rw [← h.same ι 0 hι, ← h'.same ι 0 hι, trans_fuel ι n, trans_fuel ι n']

/-- **The rule for a definition that is its own match and whose branches use fuel.** If the branches follow their texts
from the fuel `m` on, `1 ≤ m`, then the definition does from `m + 1` on. -/
theorem ownFuel {F : Nat → Own → Own} {t f : Nat → Own} {e : Own} {re rt rf : Raw Γ} {m : Nat}
    (hF : ∀ n, (f n).toRef = (f (n + 1)).toRef → (t n).toRef = (t (n + 1)).toRef → ∀ b,
      (F (n + 1) b).toRef = REP31.test (t (n + 1)).toRef (f (n + 1)).toRef (n + 1) b.toRef)
    (some : 1 ≤ m) (hn : m + 1 ≤ n) (he : Written n s e re env l₁ k k₁)
    (ht : ∀ n, m ≤ n → Written n s (t n) rt env l₂ k₁ k₂) (hf : ∀ n, m ≤ n → Written n s (f n) rf env l₃ k₂ k₃) :
    Written n s (F n e) (.test re rt rf) env (l₁ ++ (l₂ ++ l₃)) k k₃ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le some
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  have e₁ : 1 + m + 1 + d = (m + d) + 1 + 1 := by omega
  rw [e₁] at he ⊢
  have i : 1 + m ≤ m + d + 1 := by omega
  have j : 1 + m ≤ m + d + 1 + 1 := by omega
  have eq := hF (m + d + 1) (branches (hf _ i) (hf _ j)) (branches (ht _ i) (ht _ j))
  exact {
    same := fun ι j' h => by
      obtain ⟨h₁, h⟩ := fits_append.mp h
      obtain ⟨h₂, h₃⟩ := fits_append.mp h
      simp only [Raw.trans, Raw.trans_next]
      rw [eq e, he.same ι j' h₁, ← he.length, (ht _ j).same ι _ h₂, ← (ht _ j).length, (hf _ j).same ι _ h₃]
    length := by
      rw [List.length_append, List.length_append, he.length, (ht _ j).length, (hf _ j).length]; rfl
    apart := apart_append he.apart (apart_append (ht _ j).apart (hf _ j).apart) }

/-! ## Calls -/

/-- **A call whose arguments are variables of the caller.** The input `i` is the variable `σ i`. The definition gets the
trees as they are, and its own draws are at the place `k :: s`, whatever the names in those trees. -/
theorem pass {m : Nat} {t : Own} {r : Raw m} {top : Nat} (σ : Fin m → Fin Γ)
    (h : Written n (k :: s) t r (fun i => env (σ i)) l 0 top) :
    Written n s t (r.rename σ) env (l.map (· ++ [k])) k (k + min 1 l.length) where
  same ι j hj := by rw [Raw.rename_trans]; exact h.same ι j (fits_below hj)
  length := by rw [List.length_map, h.length, rename_labels]
  apart := below k h.apart

/-- The same for the variables that were bound last, which is what the reader of the text makes of every call. -/
theorem passLast {m : Nat} {t : Own} {r : Raw m} {e : Fin m → Ref} {top : Nat} {h : m ≤ Γ}
    (he : ∀ i, env (last h i) = e i) (w : Written n (k :: s) t r e l 0 top) :
    Written n s t (r.rename (last h)) env (l.map (· ++ [k])) k (k + min 1 l.length) :=
  pass (last h) (by rw [funext he]; exact w)

/-- **A call with any two arguments.** The first argument's numbers come first, then the second one's, then the call's.
`b x` is the second argument where the first one has the tree `x`. -/
theorem apply₂ {a : Own} {b : Own → Own} {q : Own → Own → Own} {ra : Raw Γ} {rb : Raw (Γ + 1)} {r : Raw 2} {top : Nat}
    (ha : Written n s a ra env l₁ k k₁) (hb : ∀ x : Own, Written n s (b x) rb (push x.toRef env) l₂ k₁ k₂)
    (hq : ∀ x y : Own, Written n (k₂ :: s) (q x y) r (two x.toRef y.toRef) l 0 top) :
    Written n s (q a (b a)) (applied₂ r ra rb) env (l₁ ++ (l₂ ++ l.map (· ++ [k₂]))) k (k₂ + min 1 l.length) :=
  bind (body := fun x => q x (b x)) ha fun x => bind (body := q x) (hb x) fun y =>
    pass last₂ (by rw [last₂_env]; exact hq x y)

end Written

/-! ## Whole definitions, from a fuel on -/

/-- **A definition with two inputs follows its text** for all trees that it is given, from the fuel `need` on. -/
def Takes₂ (need : Nat) (q : Nat → Supply → Own → Own → Own) (r : Raw 2) (l : List Supply) (top : Nat) : Prop :=
  ∀ (n : Nat) (s : Supply) (x y : Own), need ≤ n → Written n s (q n s x y) r (two x.toRef y.toRef) l 0 top

/-- The laid text of step REP125, for a query without inputs that follows its text from the fuel `need` on. -/
def laidFrom {need : Nat} {q : Program Own} {r : Raw 0} {l : List Supply} {top : Nat}
    (h : ∀ (n : Nat) (s : Supply), need ≤ n → Written n s (q n s) r nobody l 0 top) : Laid where
  text := r
  places := l
  top := top
  length := (h need .root (Nat.le_refl _)).length
  nodup := (h need .root (Nat.le_refl _)).apart.1
  low := (h need .root (Nat.le_refl _)).apart.2.2

/-- **The generated program is the translation of the laid text from the fuel `need` on**, at every place. For 0 it is
step REP125's `Stands`. -/
def From (q : Program Own) (u : Laid) (need : Nat) : Prop :=
  ∀ (n : Nat) (s : Supply), need ≤ n → (q n s).toRef = u.run n s

theorem from_written {need : Nat} {q : Program Own} {r : Raw 0} {l : List Supply} {top : Nat}
    (h : ∀ (n : Nat) (s : Supply), need ≤ n → Written n s (q n s) r nobody l 0 top) : From q (laidFrom h) need :=
  fun n s i => ((h n s i).same _ 0 (fits_places (laidFrom h) s)).symm

theorem from_zero {q : Program Own} {u : Laid} : From q u 0 ↔ Stands q u :=
  ⟨fun h n s => h n s (Nat.zero_le n), fun h n s _ => h n s⟩

theorem From.mono {q : Program Own} {u : Laid} {a b : Nat} (h : From q u a) (i : a ≤ b) : From q u b :=
  fun n s j => h n s (Nat.le_trans i j)

/-- The program with `m` units more at each positive fuel. At 0 it is the text, for which nothing is claimed. -/
def more (q : Program Own) (u : Laid) (m : Nat) : Program Own
  | 0, s => _root_.Bool.L.ofRef (u.run 0 s)
  | n + 1, s => q (n + 1 + m) s

/-- A text gives the same tree at each positive fuel, so this program stands for it at every fuel. -/
theorem From.stands {q : Program Own} {u : Laid} {m : Nat} (h : From q u (m + 1)) : Stands (more q u m) u
  | 0, _ => _root_.Bool.L.toRef_ofRef _
  | n + 1, s => by
    have i : n + 1 + m = n + m + 1 := by omega
    show (q (n + 1 + m) s).toRef = _
    rw [i, h _ s (by omega)]
    show (u.text.trans _ (n + m + 1) _ _).1 = (u.text.trans _ (n + 1) _ _).1
    rw [trans_fuel, trans_fuel _ n]

section Judge

variable {q : Program Own} {u : Laid} {m : Nat} {o : Option (Raw 0)} (h : From q u (m + 1))
  (ho : o.map Raw.given = some u.text) (hS : REP76.reads o = true) (s : Supply) (n budget : Nat)

/-- **The judgement of the generated query itself**, at the fuel `n + 1 + m`. -/
def From.judge : Judged (REP51.valued (u.world s) (startAt q s (n + 1 + m) Supply.root)) (REP76.ways o) :=
  h.stands.judge ho hS s (n + 1) budget

/-- **From the least fuel on, `justified` is `exact`.** -/
theorem From.fueled : (h.judge ho hS s n budget).known = .justified ↔
    (REP69.count (u.world s) bit (startAt q s) (n + 1 + m) budget).exact = true :=
  h.stands.fueled ho hS s n budget

/-- **From the least fuel and the node bound of the text on it comes.** -/
theorem From.enough (hb : REP76.nodes o ≤ budget) : (h.judge ho hS s n budget).known = .justified :=
  h.stands.enough ho hS s n budget hb

end Judge

end Cleap.REP135
