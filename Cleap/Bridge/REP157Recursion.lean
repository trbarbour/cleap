import Cleap.Bridge.REP76Agree
import Cleap.Std.Peano

/-!
# Cleap.Bridge.REP157Recursion: the text of a recursive definition, with fuel (step REP157, an experiment)

doc/TASK-LEAN-AFTER-1314.md, "REP157"; doc/DESIGN.md D3, D12, D23, D24, Q22; doc/reports/REPORT-REP157.md. Steps REP135 and
REP146 write a call out as the called body, once its arguments are bound. That needs a definition that ends. Here a definition
calls itself on the predecessor of a number, and the number may be unknown. So its text has fuel.

* `Text rec m Γ`: a body over `Γ` bits, with calls of itself if `rec`. `self f` calls it with the variables `f i` as arguments,
  as step REP146's `pass`; other arguments are bound first. `inside a` is the body of another definition, at the place of its
  call.
* **`Rec.run n`**: the text at the fuel `n`, for any number tree. A known number costs nothing. At fuel 0 an unknown number is
  cut, and at `n + 1` it is `zero` or a successor at fuel `n`.
* **`Rec.follows`**: a generated program that has the generator's equations is `Rec.run` at every fuel, 0 included.
  `Writes` has the rules for its two branches.
* `Rec.mean`: what the definition means for a number, with no fuel in it.
* **`Rec.run_says`**: from the fuel `need` on the program gives exactly that. With less it gives that or `cut`. So a failure is
  one at every fuel (**`fail_real`**), and only a cut is open.

**No command, rule or table reads this module, and the generator is unchanged.**
-/

namespace Cleap.REP157

open KicsLean Cleap.REP31 Cleap.REP76

/-- The reference's bits and numbers. -/
abbrev Bit := KicsLean.Bool.L
abbrev Num := KicsLean.N.L

/-! ## The text -/

/-- **A body over `Γ` bits.** With `rec` it may call the definition that it belongs to, on the predecessor and with
`m` more arguments. -/
inductive Text (rec : Bool) (m : Nat) : Nat → Type
  | lit {Γ : Nat} (b : Bool) : Text rec m Γ
  | var {Γ : Nat} (x : Fin Γ) : Text rec m Γ
  | free {Γ : Nat} : Text rec m Γ
  /-- `match e with | true => t | false => f`. -/
  | test {Γ : Nat} (e t f : Text rec m Γ) : Text rec m Γ
  /-- `let x := a; b`. -/
  | bind {Γ : Nat} (a : Text rec m Γ) (b : Text rec m (Γ + 1)) : Text rec m Γ
  /-- `a &> b`. -/
  | post {Γ : Nat} (a b : Text rec m Γ) : Text rec m Γ
  /-- The body of another definition, which has its arguments as variables. -/
  | inside {Γ : Nat} (a : Text rec m Γ) : Text rec m Γ
  /-- The definition itself, on the predecessor. -/
  | self {Γ : Nat} (h : rec = true) (f : Fin m → Fin Γ) : Text rec m Γ

namespace Text

variable {rec : Bool} {m : Nat}

/-- The next free label. In a match the branch for `false` comes before that for `true`. A definition without draws takes no
label. -/
def next : {Γ : Nat} → Text rec m Γ → Nat → Nat
  | _, .lit _, k => k
  | _, .var _, k => k
  | _, .free, k => k + 1
  | _, .test e t f, k => t.next (f.next (e.next k))
  | _, .bind a b, k => b.next (a.next k)
  | _, .post a b, k => b.next (a.next k)
  | _, .inside a, k => k + min 1 (a.next 0)
  | _, .self _ _, k => k + 1

/-- What a call of the definition itself gives, at a place and for its arguments. -/
abbrev Calls (m : Nat) (V : Type) := Supply → (Fin m → V) → V

/-- **The generator's term** at the place `s` and the fuel `n`, from the label `k` on. -/
def run (n : Nat) (self : Calls m Bit) : {Γ : Nat} → Text rec m Γ → Supply → (Fin Γ → Bit) → Nat → Bit
  | _, .lit b, _, _, _ => bif b then .true else .false
  | _, .var x, _, env, _ => env x
  | _, .free, s, _, k => .hole (Supply.idAt k s)
  | _, .test e t f, s, env, k => REP31.test (t.run n self s env (f.next (e.next k))) (f.run n self s env (e.next k)) n
      (e.run n self s env k)
  | _, .bind a b, s, env, k => b.run n self s (push (a.run n self s env k) env) (a.next k)
  | _, .post a b, s, env, k => ensure.L n (a.run n self s env k) (b.run n self s env (a.next k))
  | _, .inside a, s, env, k => a.run n self (Supply.site k s) env 0
  | _, .self _ f, s, env, k => self (Supply.site k s) fun i => env (f i)

/-- **What the body means**, for the bits that the draws have. There is no fuel in it, and `none` is a failure. -/
def mean (draw : ID → Option Bool) (self : Calls m (Option Bool)) : {Γ : Nat} → Text rec m Γ → Supply → (Fin Γ → Option Bool) → Nat →
    Option Bool
  | _, .lit b, _, _, _ => some b
  | _, .var x, _, env, _ => env x
  | _, .free, s, _, k => draw (Supply.idAt k s)
  | _, .test e t f, s, env, k => (e.mean draw self s env k).bind fun v =>
      bif v then t.mean draw self s env (f.next (e.next k)) else f.mean draw self s env (e.next k)
  | _, .bind a b, s, env, k => b.mean draw self s (push (a.mean draw self s env k) env) (a.next k)
  | _, .post a b, s, env, k => (a.mean draw self s env k).bind fun v => bif v then b.mean draw self s env (a.next k) else none
  | _, .inside a, s, env, k => a.mean draw self (Supply.site k s) env 0
  | _, .self _ f, s, env, k => self (Supply.site k s) fun i => env (f i)

/-- **A text of the public reader** as a body, with its variables renamed. So `source%` can give the body of a definition that is
called. There is no rule here for `<|>` and `=:=`. -/
def ofRaw : {Γ Δ : Nat} → (Fin Γ → Fin Δ) → REP35.Raw Γ → Option (Text rec m Δ)
  | _, _, _, .lit b => some (.lit b)
  | _, _, f, .var x => some (.var (f x))
  | _, _, _, .free => some .free
  | _, _, f, .test e t e' => (ofRaw f e).bind fun e => (ofRaw f t).bind fun t => (ofRaw f e').map (.test e t)
  | _, _, f, .bind a b => (ofRaw f a).bind fun a => (ofRaw (fun
      | ⟨0, _⟩ => 0
      | ⟨x + 1, h⟩ => (f ⟨x, Nat.lt_of_succ_lt_succ h⟩).succ) b).map (.bind a)
  | _, _, f, .post a b => (ofRaw f a).bind fun a => (ofRaw f b).map (.post a)
  | _, _, _, _ => none

end Text

/-! ## The recursion -/

/-- **A definition that calls itself on the predecessor of a number**, with `m` bits as further arguments. Lean's structural
recursion gives the shape: a body for `zero` without such a call, and one for a successor. The labels of the second go on after
those of the first. -/
structure Rec (m : Nat) where
  base : Text false m m
  step : Text true m m

namespace Rec

variable {m : Nat} (r : Rec m)

/-- No call. -/
def none : Text.Calls m Bit := fun _ _ => .fail

/-- One unit of fuel. `below` is the definition at the fuel below, and it is used for an unknown number only. -/
def level (n : Nat) (below : Num → Text.Calls m Bit) : Num → Text.Calls m Bit
  | .zero => fun s env => r.base.run n none s env 0
  | .succ x => fun s env => r.step.run n (level n below x) s env (r.base.next 0)
  | .choice i ars alts => fun s env => .choice i ars fun q => level n below (alts q) s env
  | .hole i => fun s env => .choice i [0, 1] fun
    | 0 => below .zero s env
    | 1 => below (.succ (.hole (.arg 0 i))) s env
    | _ + 2 => .fail
  | .guard g c x => fun s env => .guard g c (level n below x s env)
  | .fail => fun _ _ => .fail
  | .cut => fun _ _ => .cut

/-- **The text at the fuel `n`.** Without fuel an unknown number is cut. -/
def run : Nat → Num → Text.Calls m Bit
  | 0 => r.level 0 fun _ _ _ => .cut
  | n + 1 => r.level (n + 1) (run n)

/-- **What the definition means** for a number, with no fuel in it. -/
def mean (draw : ID → Option Bool) : Nat → Text.Calls m (Option Bool)
  | 0 => fun s env => r.base.mean draw (fun _ _ => Option.none) s env 0
  | d + 1 => fun s env => r.step.mean draw (mean draw d) s env (r.base.next 0)

end Rec

/-! ## Agreement -/

/-- The generated definition: fuel, place, number and the other arguments. -/
abbrev Gen (m : Nat) := Nat → Supply → Cleap.Std.N.L → (Fin m → Own) → Own

/-- The reference trees of the arguments. -/
abbrev refs {m : Nat} (e : Fin m → Own) : Fin m → Bit := fun i => (e i).toRef

/-- **A generated expression is the text `a`**, with its labels from `k` on. -/
def Writes (n : Nat) {rec : Bool} {m Γ : Nat} (self : Text.Calls m Bit) (s : Supply) (env : Fin Γ → Bit) (a : Text rec m Γ)
    (t : Own) (k : Nat) : Prop := t.toRef = a.run n self s env k

namespace Writes

variable {n : Nat} {rec : Bool} {m Γ : Nat} {c : Text.Calls m Bit} {s : Supply} {env : Fin Γ → Bit} {k : Nat}

theorem lit (b : Bool) : Writes n c s env (.lit b : Text rec m Γ) (bif b then .true else .false) k := by cases b <;> rfl
theorem var (x : Fin Γ) {t : Own} (h : t.toRef = env x) : Writes n c s env (.var x : Text rec m Γ) t k := h
theorem free : Writes n c s env (.free : Text rec m Γ) (.hole (Supply.idAt k s)) k := rfl

theorem test {M : Match} (hM : IsTest M) {a t f : Text rec m Γ} {e : Own} {t' f' : Unit → Own}
    (he : Writes n c s env a e k) (hf : Writes n c s env f (f' ()) (a.next k))
    (ht : Writes n c s env t (t' ()) (f.next (a.next k))) : Writes n c s env (.test a t f) (M n f' t' e) k := by
  unfold Writes at *; rw [hM, he, hf, ht]; rfl

/-- **A shared expression** is proved once. The body is proved for any tree in its place. -/
theorem bind {a : Text rec m Γ} {b : Text rec m (Γ + 1)} {e : Own} {body : Own → Own} (he : Writes n c s env a e k)
    (hb : ∀ x : Own, Writes n c s (push x.toRef env) b (body x) (a.next k)) :
    Writes n c s env (.bind a b) (body e) k := by
  unfold Writes at *; rw [hb e, he]; rfl

theorem post {a b : Text rec m Γ} {e t : Own} (he : Writes n c s env a e k) (hb : Writes n c s env b t (a.next k)) :
    Writes n c s env (.post a b) (ensure.L n e.toRef t) k := by
  unfold Writes at *; rw [ensure_ref, he, hb]; rfl

/-- **Another definition** runs at the place of its call, with its own labels. -/
theorem inside {a : Text rec m Γ} {t : Own} (h : Writes n c (Supply.site k s) env a t 0) :
    Writes n c s env (.inside a) t k := h

/-- **A call of the definition itself**, with variables as arguments. -/
theorem self {q : Supply → (Fin m → Own) → Own} (hq : ∀ s e, (q s e).toRef = c s (refs e)) (h : rec = true)
    (f : Fin m → Fin Γ) (e : Fin m → Own) (he : ∀ i, (e i).toRef = env (f i)) :
    Writes n c s env (.self h f) (q (Supply.site k s) e) k := by
  unfold Writes; rw [hq, show refs e = fun i => env (f i) from funext he]; rfl

end Writes

/-- **The generated program is the text**, at every fuel and place, for all trees as arguments. -/
def Follows {m : Nat} (q : Gen m) (r : Rec m) : Prop :=
  ∀ (n : Nat) (s : Supply) (x : Cleap.Std.N.L) (e : Fin m → Own), (q n s x e).toRef = r.run n x.toRef s (refs e)

/-- **Agreement at each fuel, 0 included.** `G` is the generator's body, where `below` is the program at the fuel below. Each
premise but the two on the branches is one of its equations. In the branch for a successor the call of the definition itself is
the same body on the predecessor, at the same fuel. -/
theorem Rec.follows {m : Nat} {q : Gen m} {r : Rec m}
    (G : (Supply → Cleap.Std.N.L → (Fin m → Own) → Own) → Gen m)
    (h₀ : ∀ s x e, q 0 s x e = G (fun _ _ _ => .cut) 0 s x e)
    (h₁ : ∀ n s x e, q (n + 1) s x e = G (q n) (n + 1) s x e)
    (hc : ∀ k n s i ars alts e, G k n s (.choice i ars alts) e = .choice i ars fun j => G k n s (alts j) e)
    (hx : ∀ k n s e, G k n s .fail e = .fail) (hz : ∀ k n s e, G k n s .cut e = .cut)
    (hg : ∀ k n s g c x e, G k n s (.guard g c x) e = .guard g c (G k n s x e))
    (hh : ∀ k n s i e, (G k n s (.hole i) e).toRef = .choice i [0, 1] fun
      | 0 => (k s .zero e).toRef
      | 1 => (k s (.succ (.hole (.arg 0 i))) e).toRef
      | _ + 2 => .fail)
    (base : ∀ k n s e, Writes n Rec.none s (refs e) r.base (G k n s .zero e) 0)
    (step : ∀ k n s x e self, (∀ s e, (G k n s x e).toRef = self s (refs e)) →
      Writes n self s (refs e) r.step (G k n s (.succ x) e) (r.base.next 0)) : Follows q r := by
  have body : ∀ (k : Supply → Cleap.Std.N.L → (Fin m → Own) → Own) (k' : Num → Text.Calls m Bit) (n : Nat),
      (∀ s x e, (k s x e).toRef = k' x.toRef s (refs e)) →
      ∀ x s e, (G k n s x e).toRef = r.level n k' x.toRef s (refs e) := by
    intro k k' n hk x
    induction x with
    | zero => exact fun s e => base k n s e
    | succ x ih => exact fun s e => step k n s x e _ ih
    | choice i ars alts ih =>
      intro s e; rw [hc]; exact congrArg (KicsLean.Bool.L.choice i ars) (funext fun j => ih j s e)
    | fail => intro s e; rw [hx]; rfl
    | hole i =>
      intro s e; rw [hh]
      exact congrArg (KicsLean.Bool.L.choice i [0, 1]) (funext fun
        | 0 => hk s .zero e
        | 1 => hk s (.succ (.hole (.arg 0 i))) e
        | _ + 2 => rfl)
    | guard g c x ih => intro s e; rw [hg]; exact congrArg (KicsLean.Bool.L.guard g c) (ih s e)
    | cut => intro s e; rw [hz]; rfl
  intro n
  induction n with
  | zero => intro s x e; rw [h₀]; exact body _ _ 0 (fun _ _ _ => rfl) x s e
  | succ n ih => intro s x e; rw [h₁]; exact body _ _ (n + 1) ih x s e

/-! ## Meaning -/

/-- What a term says with enough fuel (`live`), and without: the meaning, or `cut`. -/
def Says (live : Prop) (s : Sem Bool) (e : Option Bool) : Prop := s = .ofOption e ∨ ¬ live ∧ s = .cut

section Meaning

variable {σ : Valuation} {live : Prop}

/-- The bit of a draw. -/
def drawn (σ : Valuation) (i : ID) : Option Bool := KicsLean.Bool.L.decode (σ i)

/-- What a match says for its scrutinee. -/
def glue (t f : Sem Bool) : Sem Bool → Sem Bool
  | .value v => bif v then t else f
  | .fail => .fail
  | .cut => .cut

/-- **A match means what its text means**, except that without fuel an unknown bit may be cut. -/
theorem test_sem (t f : Bit) : ∀ (n : Nat) (b : Bit), Bool.L.sem σ (REP31.test t f n b) =
    glue (Bool.L.sem σ t) (Bool.L.sem σ f) (Bool.L.sem σ b) ∨ n = 0 ∧ Bool.L.sem σ (REP31.test t f n b) = .cut := by
  have body : ∀ (k : Bit → Bit) (P : Prop), (Bool.L.sem σ (k .false) = Bool.L.sem σ f ∨ P ∧ Bool.L.sem σ (k .false) = .cut) →
      (Bool.L.sem σ (k .true) = Bool.L.sem σ t ∨ P ∧ Bool.L.sem σ (k .true) = .cut) → ∀ b, Bool.L.sem σ (REP31.test.G t f k b) =
      glue (Bool.L.sem σ t) (Bool.L.sem σ f) (Bool.L.sem σ b) ∨ P ∧ Bool.L.sem σ (REP31.test.G t f k b) = .cut := by
    intro k P hf ht b
    induction b with
    | false | true | fail | cut => exact .inl rfl
    | choice i ars alts ih =>
      simp only [REP31.test.G, Bool.L.sem]
      cases choose σ i ars with
      | none => exact .inl rfl
      | some j => exact ih j
    | guard g c b ih =>
      simp only [REP31.test.G, Bool.L.sem]
      cases c with
      | atom a => exact .inl rfl
      | bind bs =>
        simp only [Constraint.gate_bind]
        split
        · exact ih
        · exact .inl rfl
    | hole i =>
      show Bool.L.sem σ (.choice i [0, 0] _) = glue _ _ (.ofOption (Bool.L.decode (σ i))) ∨ _ ∧ Bool.L.sem σ (.choice i [0, 0] _) = _
      simp only [Bool.L.sem, choose]
      match σ i with
      | .app 0 [] => exact hf
      | .app 1 [] => exact ht
      | .app 0 (_ :: _) => exact .inl rfl
      | .app 1 (_ :: _) => exact .inl rfl
      | .app (_ + 2) _ => exact .inl rfl
  intro n
  cases n with
  | zero => exact body _ (0 = 0) (.inr ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩)
  | succ n => exact fun b => (body _ False (.inl (by cases n <;> rfl)) (.inl (by cases n <;> rfl)) b).imp_right fun h => h.1.elim

theorem Says.test {n : Nat} {t f e : Bit} {t' f' e' : Option Bool} (hn : live → 0 < n) (he : Says live (Bool.L.sem σ e) e')
    (ht : Says live (Bool.L.sem σ t) t') (hf : Says live (Bool.L.sem σ f) f') :
    Says live (Bool.L.sem σ (REP31.test t f n e)) (e'.bind fun v => bif v then t' else f') := by
  rcases test_sem t f n e with h | ⟨h₀, h⟩
  · rw [h]
    rcases he with he | ⟨hl, he⟩
    · rw [he]
      match e' with
      | none => exact .inl rfl
      | some true => exact ht
      | some false => exact hf
    · rw [he]; exact .inr ⟨hl, rfl⟩
  · exact .inr ⟨fun hl => absurd (hn hl) (by omega), h⟩

/-- **A body means what its text means**, if the calls of the definition itself do. -/
theorem Text.says {rec : Bool} {m n : Nat} {self : Text.Calls m Bit} {self' : Text.Calls m (Option Bool)} (hn : live → 0 < n)
    (hs : ∀ s e v, (∀ i, Says live (Bool.L.sem σ (e i)) (v i)) → Says live (Bool.L.sem σ (self s e)) (self' s v)) :
    ∀ {Γ : Nat} (a : Text rec m Γ) (s : Supply) (env : Fin Γ → Bit) (v : Fin Γ → Option Bool) (k : Nat),
      (∀ x, Says live (Bool.L.sem σ (env x)) (v x)) → Says live (Bool.L.sem σ (a.run n self s env k)) (a.mean (drawn σ) self' s v k)
  | _, .lit b, _, _, _, _, _ => .inl (by cases b <;> rfl)
  | _, .var x, _, _, _, _, h => h x
  | _, .free, _, _, _, _, _ => .inl rfl
  | _, .test e t f, s, env, v, k, h => .test hn (e.says hn hs s env v k h) (t.says hn hs s env v _ h) (f.says hn hs s env v _ h)
  | _, .bind a b, s, env, v, k, h => b.says hn hs s _ _ _ (fun
      | ⟨0, _⟩ => a.says hn hs s env v k h
      | ⟨_ + 1, hx⟩ => h ⟨_, Nat.lt_of_succ_lt_succ hx⟩)
  | _, .post a b, s, env, v, k, h => by
    simp only [Text.run, Text.mean]
    rw [ensure_eq]
    exact .test hn (a.says hn hs s env v k h) (b.says hn hs s env v _ h) (.inl rfl)
  | _, .inside a, s, env, v, _, h => a.says hn hs _ env v 0 h
  | _, .self _ f, s, _, _, _, h => hs _ _ _ fun i => h (f i)

/-- **The fuel that a number tree needs.** A known number needs one unit, for the matches in the body. An unknown one needs one
more for each constructor that has to be found. -/
def need (σ : Valuation) : Num → Nat
  | .zero => 1
  | .succ x => need σ x
  | .choice i ars alts => match choose σ i ars with
    | some k => need σ (alts k)
    | none => 0
  | .hole i => match KicsLean.N.L.decode (σ i) with
    | some d => d + 2
    | none => 0
  | .guard _ _ x => need σ x
  | .fail => 0
  | .cut => 0

/-- A tree that stands for a number needs some fuel. -/
theorem need_pos : ∀ (y : Num) (d : Nat), KicsLean.N.L.sem σ y = .value d → 0 < need σ y := by
  intro y
  induction y with
  | zero => exact fun _ _ => Nat.one_pos
  | succ y ih =>
    intro d hd
    cases hy : KicsLean.N.L.sem σ y with
    | value d => exact ih d hy
    | fail => rw [KicsLean.N.L.sem, hy] at hd; cases hd
    | cut => rw [KicsLean.N.L.sem, hy] at hd; cases hd
  | choice i ars alts ih =>
    intro d hd
    simp only [KicsLean.N.L.sem, need] at hd ⊢
    cases hc : choose σ i ars with
    | none => rw [hc] at hd; cases hd
    | some k => rw [hc] at hd; exact ih k d hd
  | hole i =>
    intro d hd
    simp only [KicsLean.N.L.sem, need] at hd ⊢
    cases hc : KicsLean.N.L.decode (σ i) with
    | none => rw [hc] at hd; cases hd
    | some k => exact Nat.succ_pos _
  | guard g c y ih =>
    intro d hd
    simp only [KicsLean.N.L.sem] at hd
    exact ih d (Constraint.gate_value hd).2
  | fail => exact fun _ h => nomatch h
  | cut => exact fun _ h => nomatch h

theorem known_zero {i : ID} (h : KicsLean.N.L.decode (σ i) = some 0) : choose σ i [0, 1] = some 0 := by
  match e : σ i, h with
  | .app 0 [], _ => exact choose_eq_some_iff.mpr (by rw [e]; exact ⟨rfl, rfl⟩)
  | .app 1 [g], h =>
    simp only [KicsLean.N.L.decode] at h
    cases hg : KicsLean.N.L.decode g <;> rw [hg] at h <;> cases h

theorem known_succ (hσ : Coherent σ) {i : ID} {d : Nat} (h : KicsLean.N.L.decode (σ i) = some (d + 1)) :
    choose σ i [0, 1] = some 1 ∧ KicsLean.N.L.decode (σ (.arg 0 i)) = some d := by
  match e : σ i, h with
  | .app 0 [], h => cases h
  | .app 1 [g], h =>
    refine ⟨choose_eq_some_iff.mpr (by rw [e]; exact ⟨rfl, rfl⟩), ?_⟩
    have ha : σ (.arg 0 i) = g := by
      have := hσ i 0 (by rw [e]; exact Nat.one_pos)
      rw [← this]
      have go : ∀ {t : GTerm} (ht : t = .app 1 [g]) (hl : 0 < t.arity), t.args[0] = g := fun ht hl => by subst ht; rfl
      exact go e _
    rw [ha]
    simp only [KicsLean.N.L.decode] at h
    cases hg : KicsLean.N.L.decode g with
    | none => rw [hg] at h; cases h
    | some d' => rw [hg] at h; cases h; rfl

theorem known_choice {i : ID} {d : Nat} (h : KicsLean.N.L.decode (σ i) = some d) : ∃ j, choose σ i [0, 1] = some j ∧ j < 2 := by
  match e : σ i, h with
  | .app 0 [], _ => exact ⟨0, choose_eq_some_iff.mpr (by rw [e]; exact ⟨rfl, rfl⟩), by decide⟩
  | .app 1 [g], _ => exact ⟨1, choose_eq_some_iff.mpr (by rw [e]; exact ⟨rfl, rfl⟩), by decide⟩

/-- **The recursion with fuel means what the definition means**, for every number that the tree stands for. From `need` on it is
exactly that, and with less fuel it is that or `cut`. -/
theorem Rec.run_says {m : Nat} (r : Rec m) (hσ : Coherent σ) : ∀ (n : Nat) (x : Num) (d : Nat), KicsLean.N.L.sem σ x = .value d →
    (live → need σ x ≤ n) → ∀ (s : Supply) (e : Fin m → Bit) (v : Fin m → Option Bool), (∀ i, Says live (Bool.L.sem σ (e i)) (v i)) →
    Says live (Bool.L.sem σ (r.run n x s e)) (r.mean (drawn σ) d s v) := by
  have body : ∀ (k : Num → Text.Calls m Bit) (n : Nat), (∀ i d, KicsLean.N.L.decode (σ i) = some d → (live → d + 2 ≤ n) →
        ∀ (s : Supply) (e : Fin m → Bit) (v : Fin m → Option Bool), (∀ i, Says live (Bool.L.sem σ (e i)) (v i)) →
        Says live (Bool.L.sem σ (r.level n k (.hole i) s e)) (r.mean (drawn σ) d s v)) →
      ∀ (x : Num) (d : Nat), KicsLean.N.L.sem σ x = .value d → (live → need σ x ≤ n) →
        ∀ (s : Supply) (e : Fin m → Bit) (v : Fin m → Option Bool), (∀ i, Says live (Bool.L.sem σ (e i)) (v i)) →
        Says live (Bool.L.sem σ (r.level n k x s e)) (r.mean (drawn σ) d s v) := by
    intro k n hole x
    induction x with
    | zero =>
      intro d hd hl s e v h
      cases hd
      exact r.base.says (fun l => hl l) (fun _ _ _ _ => .inl rfl) s e v 0 h
    | succ x ih =>
      intro d hd hl s e v h
      cases hx : KicsLean.N.L.sem σ x with
      | value d' =>
        have : d = d' + 1 := by rw [KicsLean.N.L.sem, hx] at hd; cases hd; rfl
        subst this
        exact r.step.says (fun l => Nat.lt_of_lt_of_le (need_pos x d' hx) (hl l)) (fun s e v h => ih d' hx hl s e v h) s e v _ h
      | fail => rw [KicsLean.N.L.sem, hx] at hd; cases hd
      | cut => rw [KicsLean.N.L.sem, hx] at hd; cases hd
    | choice i ars alts ih =>
      intro d hd hl s e v h
      simp only [KicsLean.N.L.sem, need, Rec.level, Bool.L.sem] at hd hl ⊢
      cases hc : choose σ i ars with
      | none => rw [hc] at hd; cases hd
      | some j => rw [hc] at hd hl; exact ih j d hd hl s e v h
    | hole i =>
      intro d hd hl
      simp only [KicsLean.N.L.sem, need] at hd hl
      cases hc : KicsLean.N.L.decode (σ i) with
      | none => rw [hc] at hd; cases hd
      | some d' => rw [hc] at hd hl; cases hd; exact hole i d hc hl
    | guard g c x ih =>
      intro d hd hl s e v h
      have g := Constraint.gate_value hd
      show Says live (c.gate σ (Bool.L.sem σ (r.level n k x s e))) _
      rw [Constraint.gate_eq_of_holds g.1]
      exact ih d g.2 hl s e v h
    | fail => exact fun _ h => nomatch h
    | cut => exact fun _ h => nomatch h
  intro n
  induction n with
  | zero =>
    refine body _ 0 fun i d hd hl s e v _ => .inr ⟨fun l => absurd (hl l) (by omega), ?_⟩
    obtain ⟨j, hj, h2⟩ := known_choice hd
    show Bool.L.sem σ (.choice i [0, 1] _) = .cut
    rw [Bool.L.sem, hj]
    match j, h2 with
    | 0, _ => rfl
    | 1, _ => rfl
  | succ n ih =>
    refine body _ (n + 1) fun i d hd hl s e v h => ?_
    show Says live (Bool.L.sem σ (.choice i [0, 1] _)) _
    cases d with
    | zero =>
      rw [Bool.L.sem, (known_zero hd)]
      exact ih .zero 0 rfl (fun l => by have := hl l; show 1 ≤ n; omega) s e v h
    | succ d =>
      obtain ⟨hc, ha⟩ := known_succ hσ hd
      rw [Bool.L.sem, hc]
      refine ih (.succ (.hole (.arg 0 i))) (d + 1) ?_ (fun l => ?_) s e v h
      · simp only [KicsLean.N.L.sem, ha]; rfl
      · have := hl l
        simp only [need, ha]; omega

/-- **A failure is one at every fuel**: if the program fails, then the definition has no value. -/
theorem Rec.fail_real {m : Nat} (r : Rec m) (hσ : Coherent σ) {n : Nat} {x : Num} {d : Nat} (hx : KicsLean.N.L.sem σ x = .value d)
    {s : Supply} {e : Fin m → Bit} {v : Fin m → Option Bool} (he : ∀ i, Says False (Bool.L.sem σ (e i)) (v i))
    (h : Bool.L.sem σ (r.run n x s e) = .fail) : r.mean (drawn σ) d s v = Option.none := by
  rcases r.run_says (live := False) hσ n x d hx (fun l => l.elim) s e v he with h' | ⟨_, h'⟩
  · rw [h'] at h
    cases e : r.mean (drawn σ) d s v with
    | none => rfl
    | some b => rw [e] at h; cases h
  · rw [h'] at h; cases h

/-- **From `need` on nothing is cut.** -/
theorem Rec.run_exact {m : Nat} (r : Rec m) (hσ : Coherent σ) {n : Nat} {x : Num} {d : Nat} (hx : KicsLean.N.L.sem σ x = .value d)
    (hn : need σ x ≤ n) {s : Supply} {e : Fin m → Bit} {v : Fin m → Option Bool} (he : ∀ i, Bool.L.sem σ (e i) = .ofOption (v i)) :
    Bool.L.sem σ (r.run n x s e) = .ofOption (r.mean (drawn σ) d s v) :=
  (r.run_says (live := True) hσ n x d hx (fun _ => hn) s e v fun i => .inl (he i)).resolve_right fun h => h.1 trivial

/-- **What a call with an unknown number says.** For the number `d` the fuel `d + 2` is enough. With less it gives the meaning or
`cut`. -/
theorem Follows.unknown {m : Nat} {q : Gen m} {r : Rec m} (h : Follows q r) (hσ : Coherent σ) {i : ID} {d : Nat}
    (hd : KicsLean.N.L.decode (σ i) = some d) (n : Nat) (s : Supply) {e : Fin m → Own} {v : Fin m → Option Bool}
    (he : ∀ j, Bool.L.sem σ (e j).toRef = .ofOption (v j)) :
    Says (d + 2 ≤ n) (Bool.L.sem σ (q n s (.hole i) e).toRef) (r.mean (drawn σ) d s v) := by
  rw [h]
  refine r.run_says hσ n (.hole i) d ?_ (fun l => ?_) s _ v fun j => .inl (he j)
  · simp only [KicsLean.N.L.sem, hd]; rfl
  · simp only [need, hd]; exact l

/-- A known number, as the generator writes it. -/
def numeral : Nat → Cleap.Std.N.L
  | 0 => .zero
  | d + 1 => .succ (numeral d)

/-- **A call with a known number** never spends fuel on it: one unit is enough for the matches in the body. -/
theorem Follows.known {m : Nat} {q : Gen m} {r : Rec m} (h : Follows q r) (hσ : Coherent σ) (d n : Nat) (s : Supply)
    {e : Fin m → Own} {v : Fin m → Option Bool} (he : ∀ j, Bool.L.sem σ (e j).toRef = .ofOption (v j)) :
    Says (1 ≤ n) (Bool.L.sem σ (q n s (numeral d) e).toRef) (r.mean (drawn σ) d s v) := by
  have hv : ∀ d, KicsLean.N.L.sem σ (numeral d).toRef = .value d := fun d => by
    induction d with
    | zero => rfl
    | succ d ih => show (KicsLean.N.L.sem σ (numeral d).toRef).map _ = _; rw [ih]; rfl
  have hn : ∀ d, need σ (numeral d).toRef = 1 := fun d => by
    induction d with
    | zero => rfl
    | succ d ih => exact ih
  rw [h]
  exact r.run_says hσ n _ d (hv d) (fun l => by rw [hn]; exact l) s _ v fun j => .inl (he j)

end Meaning

end Cleap.REP157
