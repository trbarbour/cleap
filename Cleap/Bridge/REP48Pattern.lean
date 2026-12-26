import Cleap.Bridge.REP37Source

/-!
# Cleap.Bridge.REP48Pattern: equalities between bits as one pattern, or a contradiction (step REP48)

doc/TASK-LEAN-AFTER-726.md, "REP48"; doc/DESIGN.md D24, Q22. Step REP37 has unknowns of two types: a bit, and
`none | two (a b : Bool)`. This module takes a list of constraints on them and finds what they leave open. Nothing here
mentions a search.

* `Pos Δ`: the places of bits: an unknown bit, or one of the two bits below an unknown `Two`. `Con Δ`: a constraint. It says
  which constructor an unknown has, that two places have the same bit, or that a place has a given one. **A constraint that names
  a bit below `none` doesn't hold** (`read`, `sat`).
* `Pat Δ`: a pattern. Each unknown is open, or has a known constructor whose bits are literals or names. **A name is a place**,
  the
  representative of its class. `P.inst θ` gives each name a bit and each open unknown a value.
* **`normalise cs`** goes through the constraints once. It returns a pattern or a contradiction.
-/

namespace Cleap.REP48

open Cleap.REP37 (Two Kind Inputs Var)

/-! ## Rows, place by place -/

deriving instance DecidableEq for Kind
deriving instance DecidableEq for Var

/-- The inputs with a given value at each unknown. -/
def tabI : {Δ : List Kind} → (∀ {κ : Kind}, Var Δ κ → κ.Val) → Inputs Δ
  | [], _ => .nil
  | _ :: _, f => .cons (f .here) (tabI fun x => f (.there x))

theorem get_tabI : ∀ {Δ : List Kind} {κ : Kind} (f : ∀ {κ : Kind}, Var Δ κ → κ.Val) (x : Var Δ κ), (tabI f).get x = f x
  | _, _, _, .here => rfl
  | _, _, f, .there x => get_tabI (fun x => f (.there x)) x

theorem inputs_ext : ∀ {Δ : List Kind} {ρ ρ' : Inputs Δ}, (∀ {κ : Kind} (x : Var Δ κ), ρ.get x = ρ'.get x) → ρ = ρ'
  | [], .nil, .nil, _ => rfl
  | _ :: _, .cons v ρ, .cons v' ρ', h => by
    have h₀ : v = v' := h .here
    rw [h₀, inputs_ext (ρ := ρ) (ρ' := ρ') fun x => h (.there x)]

/-! ## Constraints -/

/-- **A place of a bit.** -/
inductive Pos (Δ : List Kind)
  /-- An unknown bit. -/
  | bit (x : Var Δ .bit)
  /-- The first bit of an unknown `Two`, if it has one. -/
  | fst (x : Var Δ .two)
  /-- The second one. -/
  | snd (x : Var Δ .two)
  deriving DecidableEq

variable {Δ : List Kind}

/-- The bit at a place. Below `none` there is none. -/
def read (ρ : Inputs Δ) : Pos Δ → Option Bool
  | .bit x => some (ρ.get x)
  | .fst x => match ρ.two x with
    | .none => none
    | .two a _ => some a
  | .snd x => match ρ.two x with
    | .none => none
    | .two _ b => some b

/-- **A constraint.** -/
inductive Con (Δ : List Kind)
  | isNone (x : Var Δ .two)
  | isTwo (x : Var Δ .two)
  | eq (p q : Pos Δ)
  | lit (p : Pos Δ) (b : Bool)

/-- Whether a constraint holds. If it names a bit, the bit has to be there. -/
def sat (ρ : Inputs Δ) : Con Δ → Bool
  | .isNone x => match ρ.two x with
    | .none => true
    | .two _ _ => false
  | .isTwo x => match ρ.two x with
    | .none => false
    | .two _ _ => true
  | .eq p q => match read ρ p, read ρ q with
    | some a, some b => a == b
    | _, _ => false
  | .lit p b => match read ρ p with
    | some a => a == b
    | none => false

/-! ## Patterns -/

/-- What is known of a bit: its value, or the name of its class. -/
inductive Term (Δ : List Kind)
  | lit (b : Bool)
  | name (p : Pos Δ)
  deriving DecidableEq

/-- What is known of an unknown. -/
inductive Entry (Δ : List Kind) : Kind → Type
  | bit (t : Term Δ) : Entry Δ .bit
  /-- Not even the constructor is known. -/
  | open : Entry Δ .two
  | none : Entry Δ .two
  | two (a b : Term Δ) : Entry Δ .two

/-- An entry for each unknown of the second list. The names are places of the first one. -/
inductive Row (Δ₀ : List Kind) : List Kind → Type
  | nil : Row Δ₀ []
  | cons {κ : Kind} {Δ : List Kind} (e : Entry Δ₀ κ) (P : Row Δ₀ Δ) : Row Δ₀ (κ :: Δ)

/-- **A pattern.** -/
abbrev Pat (Δ : List Kind) := Row Δ Δ

def Row.get {Δ₀ : List Kind} : {Δ : List Kind} → {κ : Kind} → Row Δ₀ Δ → Var Δ κ → Entry Δ₀ κ
  | _, _, .cons e _, .here => e
  | _, _, .cons _ P, .there x => P.get x

/-- The row with a given entry at each unknown. -/
def tab {Δ₀ : List Kind} : {Δ : List Kind} → (∀ {κ : Kind}, Var Δ κ → Entry Δ₀ κ) → Row Δ₀ Δ
  | [], _ => .nil
  | _ :: _, f => .cons (f .here) (tab fun x => f (.there x))

theorem get_tab {Δ₀ : List Kind} : ∀ {Δ : List Kind} {κ : Kind} (f : ∀ {κ : Kind}, Var Δ κ → Entry Δ₀ κ) (x : Var Δ κ),
    (tab f).get x = f x
  | _, _, _, .here => rfl
  | _, _, f, .there x => get_tab (fun x => f (.there x)) x

/-- **A free assignment**: a bit for each name, and a value for each open unknown. -/
structure Env (Δ : List Kind) where
  bit : Pos Δ → Bool
  whole : Var Δ .two → Two

def Term.val (θ : Env Δ) : Term Δ → Bool
  | .lit b => b
  | .name p => θ.bit p

def Entry.val (θ : Env Δ) : {κ : Kind} → Var Δ κ → Entry Δ κ → κ.Val
  | _, _, .bit t => t.val θ
  | _, x, .open => θ.whole x
  | _, _, .none => Two.none
  | _, _, .two a b => Two.two (a.val θ) (b.val θ)

/-- The inputs that a free assignment gives. -/
def Row.inst (P : Pat Δ) (θ : Env Δ) : Inputs Δ := tabI fun x => (P.get x).val θ x

/-- What a pattern has at a place, if its bit is known to be there. -/
def Row.at (P : Pat Δ) : Pos Δ → Option (Term Δ)
  | .bit x => match P.get x with
    | .bit t => some t
  | .fst x => match P.get x with
    | .two a _ => some a
    | _ => none
  | .snd x => match P.get x with
    | .two _ b => some b
    | _ => none

/-! ## The normaliser -/

/-- Nothing is known: each bit is its own class, and each `Two` is open. -/
def start (Δ : List Kind) : Pat Δ := tab fun {κ} => match κ with
  | .bit => fun x => .bit (.name (.bit x))
  | .two => fun _ => .open

/-- Put one entry. -/
def Row.put (P : Pat Δ) (x : Var Δ .two) (e : Entry Δ .two) : Pat Δ := tab fun {κ} => match κ with
  | .bit => fun y => P.get y
  | .two => fun y => if y = x then e else P.get y

/-- The unknown has no bits. -/
def Row.toNone (P : Pat Δ) (x : Var Δ .two) : Option (Pat Δ) := match P.get x with
  | .open => some (P.put x .none)
  | .none => some P
  | .two _ _ => none

/-- The unknown has two bits. If this is new, each is its own class. -/
def Row.toTwo (P : Pat Δ) (x : Var Δ .two) : Option (Pat Δ) := match P.get x with
  | .open => some (P.put x (.two (.name (.fst x)) (.name (.snd x))))
  | .none => none
  | .two _ _ => some P

/-- The bit of a place has to be there. -/
def Row.toPos (P : Pat Δ) : Pos Δ → Option (Pat Δ)
  | .bit _ => some P
  | .fst x => P.toTwo x
  | .snd x => P.toTwo x

def Term.subst (s : Term Δ) (p : Pos Δ) (t : Term Δ) : Term Δ := match s with
  | .lit b => .lit b
  | .name q => if q = p then t else .name q

def Entry.subst {κ : Kind} (e : Entry Δ κ) (p : Pos Δ) (t : Term Δ) : Entry Δ κ := match κ, e with
  | _, .bit s => .bit (s.subst p t)
  | _, .open => .open
  | _, .none => .none
  | _, .two a b => .two (a.subst p t) (b.subst p t)

/-- Replace a name everywhere. -/
def Row.subst (P : Pat Δ) (p : Pos Δ) (t : Term Δ) : Pat Δ := tab fun x => (P.get x).subst p t

/-- Make two terms equal. -/
def Row.join (P : Pat Δ) : Term Δ → Term Δ → Option (Pat Δ)
  | .lit a, .lit b => if a = b then some P else none
  | .name p, t => if t = .name p then some P else some (P.subst p t)
  | .lit a, .name q => some (P.subst q (.lit a))

/-- One constraint more. -/
def step (P : Pat Δ) : Con Δ → Option (Pat Δ)
  | .isNone x => P.toNone x
  | .isTwo x => P.toTwo x
  | .eq p q => (P.toPos p).bind fun P => (P.toPos q).bind fun P => match P.at p, P.at q with
    | some s, some t => P.join s t
    | _, _ => none
  | .lit p b => (P.toPos p).bind fun P => match P.at p with
    | some s => P.join s (.lit b)
    | none => none

def steps : Pat Δ → List (Con Δ) → Option (Pat Δ)
  | P, [] => some P
  | P, c :: cs => (step P c).bind (steps · cs)

/-- **The pattern of a list of constraints, or none if they contradict each other.** -/
def normalise (cs : List (Con Δ)) : Option (Pat Δ) := steps (start Δ) cs

/-! ## What a solved pattern says -/

/-- **Each name that occurs is at its own place.** So a class has one name, and the name can be read off the inputs. -/
def Solved (P : Pat Δ) : Prop := ∀ p q, P.at q = some (.name p) → P.at p = some (.name p)

/-- The free assignment that inputs make: each name has the bit at its place. -/
def envOf (ρ : Inputs Δ) : Env Δ := ⟨fun p => (read ρ p).getD false, fun x => ρ.two x⟩

/-- An entry holds of a value, if the names are read off the inputs. -/
def Entry.Holds (ρ : Inputs Δ) {κ : Kind} (x : Var Δ κ) (e : Entry Δ κ) : Prop := ρ.get x = e.val (envOf ρ) x

/-- The inputs have the form of the pattern. -/
def Fits (P : Pat Δ) (ρ : Inputs Δ) : Prop := ∀ {κ : Kind} (x : Var Δ κ), (P.get x).Holds ρ x

theorem fits_iff (P : Pat Δ) (ρ : Inputs Δ) : Fits P ρ ↔ P.inst (envOf ρ) = ρ :=
  ⟨fun h => inputs_ext fun x => (get_tabI _ x).trans (h x).symm,
    fun h _ x => (congrArg (fun ρ : Inputs Δ => ρ.get x) h).symm.trans (get_tabI _ x)⟩

theorem get_inst (P : Pat Δ) (θ : Env Δ) {κ : Kind} (x : Var Δ κ) : (P.inst θ).get x = (P.get x).val θ x := get_tabI _ x

/-- What the pattern has at a place is what the inputs have there. -/
theorem read_inst (P : Pat Δ) (θ : Env Δ) {p : Pos Δ} {t : Term Δ} (h : P.at p = some t) :
    read (P.inst θ) p = some (t.val θ) := by
  cases p with
  | bit x =>
    simp only [Row.at] at h
    simp only [read, get_inst]
    cases he : P.get x with
    | bit s => rw [he] at h; cases h; rfl
  | fst x | snd x =>
    simp only [Row.at] at h
    simp only [read, Inputs.two, get_inst]
    cases he : P.get x with
    | «open» | none => rw [he] at h; cases h
    | two a b => rw [he] at h; cases h; rfl

theorem read_fits {P : Pat Δ} {ρ : Inputs Δ} (hf : Fits P ρ) {p : Pos Δ} {t : Term Δ} (h : P.at p = some t) :
    read ρ p = some (t.val (envOf ρ)) := by
  have := read_inst P (envOf ρ) h
  rwa [(fits_iff P ρ).mp hf] at this

/-- **In a solved pattern the inputs of any free assignment have its form**, and the assignment can be read off them. -/
theorem inst_fits {P : Pat Δ} (hP : Solved P) (θ : Env Δ) : Fits P (P.inst θ) := by
  have ht {q : Pos Δ} {t : Term Δ} (h : P.at q = some t) : t.val (envOf (P.inst θ)) = t.val θ := by
    cases t with
    | lit b => rfl
    | name p =>
      show (read (P.inst θ) p).getD false = _
      rw [read_inst P θ (hP p q h)]; rfl
  intro κ x
  show (P.inst θ).get x = _
  rw [get_inst]
  cases κ with
  | bit =>
    have h := @ht (.bit x)
    simp only [Row.at] at h
    cases he : P.get x with
    | bit t => rw [he] at h; exact (h rfl).symm
  | two =>
    have h := @ht (.fst x)
    have h' := @ht (.snd x)
    simp only [Row.at] at h h'
    cases he : P.get x with
    | «open» => show θ.whole x = (P.inst θ).get x; rw [get_inst, he]; rfl
    | none => rfl
    | two a b =>
      rw [he] at h h'
      show Two.two _ _ = Two.two _ _
      rw [h rfl, h' rfl]

/-! ## Each step keeps this, and adds its constraint -/

/-- What a step must do: the result is solved, and its inputs are those of before that satisfy `c`. -/
def Adds (P : Pat Δ) (c : Inputs Δ → Prop) : Option (Pat Δ) → Prop
  | none => ∀ ρ, Fits P ρ → ¬ c ρ
  | some P' => Solved P' ∧ ∀ ρ, Fits P' ρ ↔ Fits P ρ ∧ c ρ

theorem Adds.congr {P : Pat Δ} {c c' : Inputs Δ → Prop} {r : Option (Pat Δ)} (h : Adds P c r)
    (hc : ∀ ρ, Fits P ρ → (c ρ ↔ c' ρ)) : Adds P c' r := by
  cases r with
  | none => exact fun ρ hf hc' => h ρ hf ((hc ρ hf).mpr hc')
  | some P' => exact ⟨h.1, fun ρ => (h.2 ρ).trans ⟨fun ⟨a, b⟩ => ⟨a, (hc ρ a).mp b⟩, fun ⟨a, b⟩ => ⟨a, (hc ρ a).mpr b⟩⟩⟩

theorem Adds.bind {P : Pat Δ} {c c' : Inputs Δ → Prop} {r : Option (Pat Δ)} {f : Pat Δ → Option (Pat Δ)} (h : Adds P c r)
    (hf : ∀ P', r = some P' → Solved P' → Adds P' c' (f P')) : Adds P (fun ρ => c ρ ∧ c' ρ) (r.bind f) := by
  cases r with
  | none => exact fun ρ hρ hc => h ρ hρ hc.1
  | some P' =>
    have h' := hf P' rfl h.1
    show Adds P _ (f P')
    cases hr : f P' with
    | none => rw [hr] at h'; exact fun ρ hρ hc => h' ρ ((h.2 ρ).mpr ⟨hρ, hc.1⟩) hc.2
    | some P'' =>
      rw [hr] at h'
      exact ⟨h'.1, fun ρ => (h'.2 ρ).trans ⟨fun ⟨a, b⟩ => have ⟨d, e⟩ := (h.2 ρ).mp a; ⟨d, e, b⟩,
        fun ⟨a, b, d⟩ => ⟨(h.2 ρ).mpr ⟨a, b⟩, d⟩⟩⟩

theorem get_put (P : Pat Δ) (x y : Var Δ .two) (e : Entry Δ .two) : (P.put x e).get y = if y = x then e else P.get y :=
    get_tab _ y

theorem get_put_bit (P : Pat Δ) (x : Var Δ .two) (e : Entry Δ .two) (y : Var Δ .bit) : (P.put x e).get y = P.get y := get_tab _ y

/-- Whether an unknown has the two bits. -/
def Has (x : Var Δ .two) (ρ : Inputs Δ) : Prop := ∃ a b, ρ.two x = .two a b

theorem fits_put {P : Pat Δ} {x : Var Δ .two} (hx : P.get x = .open) (e : Entry Δ .two) (ρ : Inputs Δ) :
    Fits (P.put x e) ρ ↔ Fits P ρ ∧ e.Holds ρ x := by
  constructor
  · intro h
    have hx' := h x
    rw [get_put, ite_eq_left rfl] at hx'
    refine ⟨fun {κ} y => ?_, hx'⟩
    cases κ with
    | bit => have := h y; rwa [get_put_bit] at this
    | two =>
      by_cases hy : y = x
      · subst hy; rw [hx]; rfl
      · have := h y; rwa [get_put, ite_eq_right hy] at this
  · intro ⟨h, he⟩ κ y
    cases κ with
    | bit => rw [get_put_bit]; exact h y
    | two =>
      by_cases hy : y = x
      · subst hy; rw [get_put, ite_eq_left rfl]; exact he
      · rw [get_put, ite_eq_right hy]; exact h y

/-- The unknown that a place is below. -/
def Below (x : Var Δ .two) (p : Pos Δ) : Prop := p = .fst x ∨ p = .snd x

theorem at_put {P : Pat Δ} {x : Var Δ .two} (e : Entry Δ .two) {p : Pos Δ} (hp : ¬ Below x p) : (P.put x e).at p = P.at p := by
  cases p with
  | bit y => simp only [Row.at, get_put_bit]
  | fst y => simp only [Row.at]; rw [get_put, ite_eq_right fun h : y = x => hp (.inl (congrArg _ h))]
  | snd y => simp only [Row.at]; rw [get_put, ite_eq_right fun h : y = x => hp (.inr (congrArg _ h))]

theorem at_open {P : Pat Δ} {x : Var Δ .two} (hx : P.get x = .open) {p : Pos Δ} (hp : Below x p) : P.at p = none := by
  rcases hp with rfl | rfl <;> simp only [Row.at, hx]

instance (x : Var Δ .two) (p : Pos Δ) : Decidable (Below x p) := inferInstanceAs (Decidable (_ ∨ _))

theorem toNone_adds {P : Pat Δ} (hP : Solved P) (x : Var Δ .two) : Adds P (fun ρ => ρ.two x = .none) (P.toNone x) := by
  unfold Row.toNone
  cases hx : P.get x with
  | «open» =>
    refine ⟨fun p q h => ?_, fun ρ => fits_put hx .none ρ⟩
    by_cases hq : Below x q
    · rcases hq with rfl | rfl <;> (simp only [Row.at] at h; rw [get_put, ite_eq_left rfl] at h; cases h)
    · rw [at_put _ hq] at h
      have hp := hP p q h
      rw [at_put _ fun hb => ?_]
      · exact hp
      · rw [at_open hx hb] at hp; cases hp
  | none => exact ⟨hP, fun ρ => ⟨fun h => ⟨h, by have := h x; rw [hx] at this; exact this⟩, fun h => h.1⟩⟩
  | two a b => exact fun ρ h hn => by have := h x; rw [hx] at this; exact nomatch hn.symm.trans this

theorem toTwo_adds {P : Pat Δ} (hP : Solved P) (x : Var Δ .two) : Adds P (Has x) (P.toTwo x) := by
  unfold Row.toTwo
  cases hx : P.get x with
  | «open» =>
    refine ⟨fun p q h => ?_, fun ρ => (fits_put hx _ ρ).trans (and_congr_right fun _ => ?_)⟩
    · have own {p : Pos Δ} (hp : Below x p) : (P.put x (.two (.name (.fst x)) (.name (.snd x)))).at p = some (.name p) := by
        rcases hp with rfl | rfl <;> (simp only [Row.at]; rw [get_put, ite_eq_left rfl])
      by_cases hq : Below x q
      · rw [own hq] at h; cases h; exact own hq
      · rw [at_put _ hq] at h
        have hp := hP p q h
        rw [at_put _ fun hb => ?_]
        · exact hp
        · rw [at_open hx hb] at hp; cases hp
    · show ρ.two x = .two ((read ρ (.fst x)).getD false) ((read ρ (.snd x)).getD false) ↔ _
      refine ⟨fun h => ⟨_, _, h⟩, fun ⟨a, b, h⟩ => ?_⟩
      simp only [read, h]; rfl
  | none => exact fun ρ h ⟨a, b, hn⟩ => by have := h x; rw [hx] at this; exact nomatch hn.symm.trans this
  | two a b => exact ⟨hP, fun ρ => ⟨fun h => ⟨h, _, _, by have := h x; rw [hx] at this; exact this⟩, fun h => h.1⟩⟩

theorem read_some_iff (ρ : Inputs Δ) (p : Pos Δ) : (∃ b, read ρ p = some b) ↔ match p with
    | .bit _ => True
    | .fst x | .snd x => Has x ρ := by
  cases p with
  | bit x => exact ⟨fun _ => trivial, fun _ => ⟨_, rfl⟩⟩
  | fst x | snd x =>
    simp only [read, Has]
    cases ρ.two x with
    | none => exact ⟨fun ⟨_, h⟩ => (nomatch h), fun ⟨_, _, h⟩ => (nomatch h)⟩
    | two a b => exact ⟨fun _ => ⟨a, b, rfl⟩, fun _ => ⟨_, rfl⟩⟩

theorem toPos_adds {P : Pat Δ} (hP : Solved P) (p : Pos Δ) : Adds P (fun ρ => ∃ b, read ρ p = some b) (P.toPos p) := by
  cases p with
  | bit x => exact ⟨hP, fun ρ => ⟨fun h => ⟨h, _, rfl⟩, fun h => h.1⟩⟩
  | fst x => exact (toTwo_adds hP x).congr fun ρ _ => (read_some_iff ρ (.fst x)).symm
  | snd x => exact (toTwo_adds hP x).congr fun ρ _ => (read_some_iff ρ (.snd x)).symm

/-! ## Joining two classes -/

theorem get_subst (P : Pat Δ) (p : Pos Δ) (t : Term Δ) {κ : Kind} (x : Var Δ κ) : (P.subst p t).get x = (P.get x).subst p t :=
  get_tab _ x

theorem at_subst (P : Pat Δ) (p : Pos Δ) (t : Term Δ) (q : Pos Δ) : (P.subst p t).at q = (P.at q).map (·.subst p t) := by
  cases q with
  | bit x => simp only [Row.at, get_subst]; cases P.get x; rfl
  | fst x | snd x => simp only [Row.at, get_subst]; cases P.get x <;> rfl

theorem val_subst {θ : Env Δ} {p : Pos Δ} {t : Term Δ} (h : θ.bit p = t.val θ) (s : Term Δ) : (s.subst p t).val θ = s.val θ := by
  cases s with
  | lit b => rfl
  | name q =>
    show Term.val θ (if q = p then t else .name q) = _
    by_cases hq : q = p
    · subst hq; rw [ite_eq_left rfl]; exact h.symm
    · rw [ite_eq_right hq]

theorem val_subst_entry {θ : Env Δ} {p : Pos Δ} {t : Term Δ} (h : θ.bit p = t.val θ) {κ : Kind} (x : Var Δ κ) (e : Entry Δ κ) :
    (e.subst p t).val θ x = e.val θ x := by
  cases e with
  | bit s => exact val_subst h s
  | «open» | none => rfl
  | two a b => show Two.two _ _ = Two.two _ _; rw [val_subst h a, val_subst h b]

/-- **Replacing a class name adds the equality.** The name is at its own place, so the new pattern still says what it was equal
to. -/
theorem subst_adds {P : Pat Δ} (hP : Solved P) {p : Pos Δ} {t : Term Δ} (hp : P.at p = some (.name p)) (ht : t ≠ .name p)
    (ht' : ∀ m, t = .name m → P.at m = some (.name m)) :
    Adds P (fun ρ => (Term.name p).val (envOf ρ) = t.val (envOf ρ)) (some (P.subst p t)) := by
  constructor
  · have keep {m : Pos Δ} (hm : m ≠ p) (h : P.at m = some (.name m)) : (P.subst p t).at m = some (.name m) := by
      rw [at_subst, h]; exact congrArg some (ite_eq_right hm)
    intro m q h
    rw [at_subst] at h
    cases hq : P.at q with
    | none => rw [hq] at h; cases h
    | some s =>
      rw [hq] at h
      have h : s.subst p t = .name m := Option.some.inj h
      cases s with
      | lit b => cases h
      | name k =>
        have h : (if k = p then t else .name k) = Term.name m := h
        by_cases hk : k = p
        · rw [ite_eq_left hk] at h
          exact keep (fun e => ht (e ▸ h)) (ht' m h)
        · rw [ite_eq_right hk] at h; cases h
          exact keep hk (hP _ _ hq)
  · intro ρ
    constructor
    · intro h
      have h₀ : (envOf ρ).bit p = t.val (envOf ρ) := by
        have hs : (P.subst p t).at p = some t := by rw [at_subst, hp]; exact congrArg some (ite_eq_left rfl)
        show (read ρ p).getD false = _
        rw [read_fits h hs]; rfl
      refine ⟨fun x => ?_, h₀⟩
      have := h x
      rw [get_subst] at this
      exact this.trans (val_subst_entry h₀ x _)
    · intro ⟨h, h₀⟩ κ x
      rw [get_subst]
      exact (h x).trans (val_subst_entry h₀ x _).symm

theorem join_adds {P : Pat Δ} (hP : Solved P) {s t : Term Δ} (hs : ∀ m, s = .name m → P.at m = some (.name m))
    (ht : ∀ m, t = .name m → P.at m = some (.name m)) :
    Adds P (fun ρ => s.val (envOf ρ) = t.val (envOf ρ)) (P.join s t) := by
  have same : Adds P (fun ρ => s.val (envOf ρ) = s.val (envOf ρ)) (some P) := ⟨hP, fun ρ => ⟨fun h => ⟨h, rfl⟩, fun h => h.1⟩⟩
  cases s with
  | lit a => cases t with
    | lit b =>
      show Adds P _ (if a = b then some P else none)
      by_cases h : a = b
      · subst h; rw [ite_eq_left rfl]; exact same
      · rw [ite_eq_right h]; exact fun ρ _ => h
    | name q => exact (subst_adds (t := .lit a) hP (ht q rfl) (fun h => nomatch h) fun m h => nomatch h).congr fun ρ _ =>
        ⟨Eq.symm, Eq.symm⟩
  | name p =>
    have hj : P.join (.name p) t = if t = .name p then some P else some (P.subst p t) := by cases t <;> rfl
    rw [hj]
    by_cases h : t = .name p
    · subst h; rw [ite_eq_left rfl]; exact same
    · rw [ite_eq_right h]; exact subst_adds hP (hs p rfl) h ht

end Cleap.REP48
