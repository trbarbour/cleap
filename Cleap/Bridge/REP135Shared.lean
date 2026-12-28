import Cleap.Bridge.REP125Layers
import Cleap.Bridge.REP76Agree

/-!
# Cleap.Bridge.REP135Shared: a call with one argument, shared by a `let` (step REP135)

doc/TASK-LEAN-AFTER-1201.md (#1258), "REP135"; doc/DESIGN.md D12, D23, D24, Q22; doc/reports/REPORT-REP135.md. Step
REP125 reads calls without arguments. The generator runs `f e` as `f.L n (k :: s) t`, where `t` is the term of `e` and
`k` the call's number. The library's reader writes the same call out as `let x := e; body of f`. This module says that
the two agree.

* **`shared_trans`**, the substitution lemma: the longer text `let x := e; body` is the translation of the body alone,
  with the tree of `e` for its input. The tree is made once, whatever the body does with it. The body's draws may have
  names of their own.
* **`Written n s t r env l k k'`**: the term `t` is the translation of the text `r`, under all names that put the
  numbers of `r` at the places `l`. The places are apart, and the caller's numbers go from `k` to `k'`. So one
  statement about the longer text holds what step REP125 needs a text with calls, a place map and three inductions for.
* The rules: those of step REP76, **`Written.call`** for a call without an argument, and **`Written.use`** for a call
  whose argument is a variable. **`Written.apply`** is the call with any argument, by the rule for `let`.
* `ownMatch` and `Written.own`: a definition whose whole body is a match on its input, if no branch uses the fuel.
* `Takes`: a definition with one input follows its text for every tree. `stands`: a query without inputs has step
  REP125's `Stands`, and with it the judgement at every place.

**No command, rule or table reads this module, and the generator is unchanged.**
-/

namespace Cleap.REP135

open KicsLean Cleap.REP24 Cleap.REP31 Cleap.REP35 Cleap.REP56 Cleap.REP76 Cleap.REP106 Cleap.REP125

/-! ## The substitution lemma -/

/-- A text with one input, whose input is the variable `x` of a larger scope. -/
abbrev place {Γ : Nat} (r : Raw 1) (x : Fin Γ) : Raw Γ := r.rename fun _ => x

/-- **`f e`, written out**: the argument is bound once, and the body reads the variable. -/
def applied {Γ : Nat} (r : Raw 1) (e : Raw Γ) : Raw Γ := .bind e (place r 0)

/-- A text with one input reads its scope only there. -/
theorem place_trans (ι : Names) (n : Nat) {Γ : Nat} (r : Raw 1) (x : Fin Γ) (env : Fin Γ → Ref) (j : Nat) :
    (place r x).trans ι n env j = r.trans ι n (push (env x) nobody) j := by
  rw [Raw.rename_trans]
  exact congrArg (r.trans ι n · j) (funext fun | ⟨0, _⟩ => rfl)

/-- **The substitution lemma**: a call with the argument `e` is the translation of the definition's body, with the tree
of `e` for its input. The names of the body may be any others that agree on its own numbers. -/
theorem shared_trans {ι ι' : Names} (n : Nat) {Γ : Nat} (r : Raw 1) (e : Raw Γ) (env : Fin Γ → Ref) (j : Nat)
    (h : ∀ x < r.labels, ι.site (j + e.labels + x) = ι'.site x) :
    ((applied r e).trans ι n env j).1 = (r.trans ι' n (push (e.trans ι n env j).1 nobody) 0).1 := by
  show ((place r 0).trans ι n (push _ env) _).1 = _
  rw [place_trans, Raw.trans_next]
  exact trans_names n r _ _ 0 fun x hx => by rw [Nat.zero_add]; exact h x hx

/-- **An argument that isn't used** changes no tree, but its numbers are still counted. -/
theorem applied_labels {Γ : Nat} (r : Raw 1) (e : Raw Γ) : (applied r e).labels = e.labels + r.labels := by
  show e.labels + (r.rename _).labels = _
  rw [rename_labels]

/-! ## A definition that is its own match

If the whole body of a definition is a match on its input, the generator makes no match beside it: the definition calls
itself on the values of an unknown, with one unit of fuel less. So the branches run at another fuel than the text's. The
two agree if the branches don't use the fuel. -/

/-- Such a definition is the match of the translation. `L` is its program and `G` the generator's body, where `K` is the
type of the program at one fuel and `run` gives it the place and the input. Each premise is one of the generator's
equations. The branches `f` and `t` are the same at every fuel. -/
theorem ownMatch {K : Type} {L : Nat → K} (run : K → Own → Own) (f t : Own) (c : K)
    (G : K → Nat → K)
    (h₀ : ∀ b, run (L 0) b = run (G c 0) b) (h₁ : ∀ n b, run (L (n + 1)) b = run (G (L n) (n + 1)) b)
    (hk : ∀ b, run c b = .cut) (hf : ∀ k n, run (G k n) .false = f) (ht : ∀ k n, run (G k n) .true = t)
    (hc : ∀ k n i ars alts, run (G k n) (.choice i ars alts) = .choice i ars fun q => run (G k n) (alts q))
    (hx : ∀ k n, run (G k n) .fail = .fail)
    (hh : ∀ k n i, run (G k n) (.hole i) = choice2 i (fun _ => run k .false) (fun _ => run k .true))
    (hg : ∀ k n g c b, run (G k n) (.guard g c b) = .guard g c (run (G k n) b)) (hz : ∀ k n, run (G k n) .cut = .cut)
    (n : Nat) (b : Own) : (run (L n) b).toRef = REP31.test t.toRef f.toRef n b.toRef := by
  have body : ∀ n (k : K) (k' : Ref → Ref), (∀ b, (run k b).toRef = k' b.toRef) →
      ∀ b, (run (G k n) b).toRef = test.G t.toRef f.toRef k' b.toRef := by
    intro n k k' h b
    induction b with
    | false => rw [hf]; rfl
    | true => rw [ht]; rfl
    | choice i ars alts ih => rw [hc]; exact congrArg (KicsLean.Bool.L.choice i ars) (funext ih)
    | fail => rw [hx]; rfl
    | hole i =>
      rw [hh]
      exact congrArg (KicsLean.Bool.L.choice i [0, 0]) (funext fun
        | 0 => h _
        | 1 => h _
        | _ + 2 => rfl)
    | guard g c b ih => rw [hg]; exact congrArg (KicsLean.Bool.L.guard g c) ih
    | cut => rw [hz]; rfl
  induction n generalizing b with
  | zero => rw [h₀]; exact body _ _ _ (fun b => by rw [hk]; rfl) b
  | succ n ih => rw [h₁]; exact body _ _ _ ih b

/-! ## A term and its text -/

/-- **The generated term `t` is the translation of the text `r`**, under all names that have the places `l` below `s`
for the numbers of `r`. No place occurs twice, and each ends in a number of the caller from `k` up to `k'`. -/
structure Written (n : Nat) (s : Supply) (t : Own) {Γ : Nat} (r : Raw Γ) (env : Fin Γ → Ref) (l : List Supply)
    (k k' : Nat) : Prop where
  same : ∀ (ι : Names) (j : Nat), Fits ι s j l → (r.trans ι n env j).1 = t.toRef
  length : l.length = r.labels
  apart : l.Nodup ∧ k ≤ k' ∧ Between k k' l

namespace Written

variable {n : Nat} {s : Supply} {Γ : Nat} {env : Fin Γ → Ref} {k k₁ k₂ k₃ : Nat} {l l₁ l₂ l₃ : List Supply}

theorem none (k : Nat) : ([] : List Supply).Nodup ∧ k ≤ k ∧ Between k k [] :=
  ⟨.nil, Nat.le_refl k, fun _ h => nomatch h⟩

theorem false : Written n s .false (.lit false) env [] k k := ⟨fun _ _ _ => rfl, rfl, none k⟩
theorem true : Written n s .true (.lit true) env [] k k := ⟨fun _ _ _ => rfl, rfl, none k⟩
theorem var (x : Fin Γ) (t : Own) (h : env x = t.toRef) : Written n s t (.var x) env [] k k :=
  ⟨fun _ _ _ => h, rfl, none k⟩
theorem free (k : Nat) : Written n s (NonDet.hole (Supply.idAt k s)) .free env [[k]] k (k + 1) :=
  ⟨fun _ _ h => congrArg (fun p => KicsLean.Bool.L.hole (Supply.id p)) h.1, rfl, apart_one k⟩

theorem or (k : Nat) {a b : Own} {ra rb : Raw Γ} (ha : Written n s a ra env [] (k + 1) (k + 1))
    (hb : Written n s b rb env [] (k + 1) (k + 1)) :
    Written n s (choice2 (Supply.idAt k s) (fun _ => a) fun _ => b) (.or ra rb) env [[k]] k (k + 1) where
  same ι j h := by
    show KicsLean.Bool.L.choice (Supply.id (ι.site j)) _ _ = _
    rw [show ι.site j = k :: s from h.1]
    refine congrArg (KicsLean.Bool.L.choice _ [0, 0]) (funext fun
      | 0 => ha.same ι _ trivial
      | 1 => hb.same ι _ trivial
      | _ + 2 => rfl)
  length := by show 1 = 1 + (ra.labels + rb.labels); rw [← ha.length, ← hb.length]; rfl
  apart := apart_one k

/-- **A shared expression** is proved once. The body is proved for any tree in its place. -/
theorem bind {e : Own} {body : Own → Own} {re : Raw Γ} {rb : Raw (Γ + 1)} (he : Written n s e re env l₁ k k₁)
    (hb : ∀ x : Own, Written n s (body x) rb (push x.toRef env) l₂ k₁ k₂) :
    Written n s (body e) (.bind re rb) env (l₁ ++ l₂) k k₂ where
  same ι j h := by
    obtain ⟨h₁, h₂⟩ := fits_append.mp h
    show (rb.trans ι n (push (re.trans ι n env j).1 env) (re.trans ι n env j).2).1 = _
    rw [he.same ι j h₁, Raw.trans_next, ← he.length]
    exact (hb e).same ι _ h₂
  length := by rw [List.length_append, he.length, (hb e).length]; rfl
  apart := apart_append he.apart (hb e).apart

theorem test {M : Match} (hM : IsTest M) {e : Own} {t f : Unit → Own} {re rt rf : Raw Γ}
    (he : Written n s e re env l₁ k k₁) (ht : Written n s (t ()) rt env l₂ k₁ k₂)
    (hf : Written n s (f ()) rf env l₃ k₂ k₃) :
    Written n s (M n f t e) (.test re rt rf) env (l₁ ++ (l₂ ++ l₃)) k k₃ where
  same ι j h := by
    obtain ⟨h₁, h⟩ := fits_append.mp h
    obtain ⟨h₂, h₃⟩ := fits_append.mp h
    simp only [Raw.trans, Raw.trans_next]
    rw [hM n f t e, he.same ι j h₁, ← he.length, ht.same ι _ h₂, ← ht.length, hf.same ι _ h₃]
  length := by rw [List.length_append, List.length_append, he.length, ht.length, hf.length]; rfl
  apart := apart_append he.apart (apart_append ht.apart hf.apart)

theorem eq (k : Nat) {a b : Own} {ra rb : Raw Γ} (ha : Written n s a ra env [] (k + 1) (k + 1))
    (hb : Written n s b rb env [] (k + 1) (k + 1)) :
    Written n s (_root_.Bool.L.ofRef (unify (Supply.site k s) a b)) (.eq ra rb) env [[k]] k (k + 1) where
  same ι j h := by
    simp only [Raw.trans, Raw.trans_next]
    rw [ha.same ι _ trivial, hb.same ι _ trivial, _root_.Bool.L.toRef_ofRef, show ι.site j = k :: s from h.1]; rfl
  length := by show 1 = 1 + (ra.labels + rb.labels); rw [← ha.length, ← hb.length]; rfl
  apart := apart_one k

theorem post {a b : Own} {ra rb : Raw Γ} (ha : Written n s a ra env l₁ k k₁) (hb : Written n s b rb env l₂ k₁ k₂) :
    Written n s (ensure.L n a.toRef b) (.post ra rb) env (l₁ ++ l₂) k k₂ where
  same ι j h := by
    obtain ⟨h₁, h₂⟩ := fits_append.mp h
    simp only [Raw.trans, Raw.trans_next]
    rw [ha.same ι j h₁, ← ha.length, hb.same ι _ h₂, ensure_ref]
  length := by rw [List.length_append, ha.length, hb.length]; rfl
  apart := apart_append ha.apart hb.apart

/-- The rule for a definition that is its own match, `ownMatch`. -/
theorem own {F : Nat → Own → Own} {e t f : Own} {re rt rf : Raw Γ}
    (hF : ∀ n b, (F n b).toRef = REP31.test t.toRef f.toRef n b.toRef) (he : Written n s e re env l₁ k k₁)
    (ht : Written n s t rt env l₂ k₁ k₂) (hf : Written n s f rf env l₃ k₂ k₃) :
    Written n s (F n e) (.test re rt rf) env (l₁ ++ (l₂ ++ l₃)) k k₃ where
  same ι j h := by
    obtain ⟨h₁, h⟩ := fits_append.mp h
    obtain ⟨h₂, h₃⟩ := fits_append.mp h
    simp only [Raw.trans, Raw.trans_next]
    rw [hF n e, he.same ι j h₁, ← he.length, ht.same ι _ h₂, ← ht.length, hf.same ι _ h₃]
  length := by rw [List.length_append, List.length_append, he.length, ht.length, hf.length]; rfl
  apart := apart_append he.apart (apart_append ht.apart hf.apart)

/-! ## Calls -/

/-- The places of a definition that is called at the number `k`, with the caller's next number. -/
theorem below {l : List Supply} {top : Nat} (k : Nat) (h : l.Nodup ∧ 0 ≤ top ∧ Between 0 top l) :
    (l.map (· ++ [k])).Nodup ∧ k ≤ k + min 1 l.length ∧ Between k (k + min 1 l.length) (l.map (· ++ [k])) := by
  refine ⟨List.pairwise_map.mpr (h.1.imp fun ne e => ne (List.append_cancel_right e)), Nat.le_add_right .., ?_⟩
  intro q hq
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
  exact ⟨a, k, rfl, Nat.le_refl k, Nat.lt_add_of_pos_right (Nat.lt_min.mpr ⟨Nat.one_pos, List.length_pos_of_mem ha⟩)⟩

/-- Names that have a definition's places below `s` also have them below the place of the call. -/
theorem fits_below {ι : Names} {s : Supply} {k : Nat} : ∀ {l : List Supply} {j : Nat},
    Fits ι s j (l.map (· ++ [k])) → Fits ι (k :: s) j l
  | [], _, _ => trivial
  | q :: _, _, h => ⟨h.1.trans (List.append_assoc q [k] s), fits_below h.2⟩

/-- **A call without an argument.** The definition runs at the place `k :: s`. -/
theorem call {t : Own} {r : Raw 0} {top : Nat} (h : Written n (k :: s) t r nobody l 0 top) :
    Written n s t (r.rename fun x => x.elim0) env (l.map (· ++ [k])) k (k + min 1 l.length) where
  same ι j hj := by
    rw [Raw.rename_trans, Raw.nobody_eq (fun x : Fin 0 => env x.elim0)]
    exact h.same ι j (fits_below hj)
  length := by rw [List.length_map, h.length, rename_labels]
  apart := below k h.apart

/-- **A call whose argument is the variable `x`.** The definition gets the tree of `x` as it is, and its own draws are
at the place `k :: s`, whatever the names in that tree. -/
theorem use {t : Own} {r : Raw 1} {top : Nat} (x : Fin Γ)
    (h : Written n (k :: s) t r (push (env x) nobody) l 0 top) :
    Written n s t (place r x) env (l.map (· ++ [k])) k (k + min 1 l.length) where
  same ι j hj := by rw [place_trans]; exact h.same ι j (fits_below hj)
  length := by rw [List.length_map, h.length, rename_labels]
  apart := below k h.apart

/-- **A call with any argument**: the argument's numbers first, then the call's. -/
theorem apply {e : Own} {q : Own → Own} {re : Raw Γ} {r : Raw 1} {top : Nat} (he : Written n s e re env l₁ k k₁)
    (hq : ∀ x : Own, Written n (k₁ :: s) (q x) r (push x.toRef nobody) l 0 top) :
    Written n s (q e) (applied r re) env (l₁ ++ l.map (· ++ [k₁])) k (k₁ + min 1 l.length) :=
  bind he fun x => use 0 (hq x)

end Written

/-! ## Whole definitions -/

/-- **A definition with one input follows its text** for every tree that it is given, at every fuel and place. -/
def Takes (q : Nat → Supply → Own → Own) (r : Raw 1) (l : List Supply) (top : Nat) : Prop :=
  ∀ (n : Nat) (s : Supply) (x : Own), Written n s (q n s x) r (push x.toRef nobody) l 0 top

/-- The laid text of step REP125, from the proof for a query without inputs. -/
def laid {q : Program Own} {r : Raw 0} {l : List Supply} {top : Nat}
    (h : ∀ (n : Nat) (s : Supply), Written n s (q n s) r nobody l 0 top) : Laid where
  text := r
  places := l
  top := top
  length := (h 0 .root).length
  nodup := (h 0 .root).apart.1
  low := (h 0 .root).apart.2.2

/-- **So its judgements hold for calls with an argument**: the generated program stands for the longer text. -/
theorem stands {q : Program Own} {r : Raw 0} {l : List Supply} {top : Nat}
    (h : ∀ (n : Nat) (s : Supply), Written n s (q n s) r nobody l 0 top) : Stands q (laid h) :=
  fun n s => ((h n s).same _ 0 (fits_places (laid h) s)).symm

end Cleap.REP135
