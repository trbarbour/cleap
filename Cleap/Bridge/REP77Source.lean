import Cleap.Bridge.REP69Stop

/-!
# Cleap.Bridge.REP77Source: the world of a count and its evidence from the source (step REP77, an experiment)

doc/TASK-LEAN-AFTER-867.md, "REP77"; doc/DESIGN.md D23, D24, Q22; doc/reports/REPORT-REP77.md. Step REP69 has a client that stops
counting when no waiting path stands for an assignment. It believes the list of unknowns that it is given. Here the list and the
evidence for it come from the source text, before the search starts.

* `Src Γ g`: a small typed language over nested finite types. `Γ` lists the unknowns with their types. A name can't be used at
  another type, and a match has one arm for each constructor. An unknown of `Γ` needs no use.
* `Src.lift`: the term that the runtime searches. `world`: the unknowns of `Γ`, whether the text uses them or not.
* **`Src.typed`**: every path of the search fits this world, at every depth. So the paths that the client never visits do too.
* **`Src.valued`**: the assignments of the world with the value `v` are the inputs for which the text gives `v` (`ways`).
* **`Src.exact`**: so if the client says `exact`, its numbers are those of the source. No premise is left.

**No command, rule or table reads this module.**
-/

namespace Cleap.REP77

open KicsLean Cleap.REP51 Cleap.REP59 Cleap.REP69
open Cleap.REP24 (Reads round occurrences searchAt_round)
open Cleap.REP31 (bit Settled reads_of_settled)
open Cleap.REP37 (val)
open Cleap.REP41 (Ty Val Var Env Kind)

/-! ## The language -/

/-- The unknowns in scope, with their types. -/
abbrev Ctx := List (Ty .type)

/-- The fields of a constructor in front of the names in scope. -/
def inside : {k : Kind} → Ty k → Ctx → Ctx
  | _, .field t fs, Γ => t :: inside fs Γ
  | _, .nil, Γ => Γ
  | _, .data _, Γ => Γ
  | _, .none, Γ => Γ
  | _, .alt _ _, Γ => Γ

/-- **A program that gives a bit** (`Src Γ none`), and the arms of a match (`Src Γ (some cs)`), one for each constructor. -/
inductive Src : Ctx → Option (Ty .alts) → Type
  | ret {Γ : Ctx} (b : Bool) : Src Γ none
  | fail {Γ : Ctx} : Src Γ none
  /-- `(x =:= y) &> p`, for two names of one type. -/
  | same {Γ : Ctx} {t : Ty .type} (x y : Var Γ t) (p : Src Γ none) : Src Γ none
  | case {Γ : Ctx} {cs : Ty .alts} (x : Var Γ (.data cs)) (arms : Src Γ (some cs)) : Src Γ none
  | done {Γ : Ctx} : Src Γ (some .none)
  | arm {Γ : Ctx} {fs : Ty .fields} {cs : Ty .alts} (p : Src (inside fs Γ) none) (arms : Src Γ (some cs)) :
      Src Γ (some (.alt fs cs))

/-! ### What the text means -/

/-- The names in scope, once the fields have values. -/
def enter : {k : Kind} → {fs : Ty k} → Val fs → {Γ : Ctx} → Env Γ → Env (inside fs Γ)
  | _, _, .pair v w, _, ρ => .cons v (enter w ρ)
  | _, _, .unit, _, ρ => ρ
  | _, _, .con _, _, ρ => ρ
  | _, _, .here _, _, ρ => ρ
  | _, _, .there _, _, ρ => ρ

/-- The constructor of a value, with its fields. -/
def _root_.Cleap.REP41.Val.body {cs : Ty .alts} : Val (.data cs) → Val cs
  | .con v => v

/-- A result, or a result for each value that a match may see. -/
abbrev Means : Option (Ty .alts) → Type
  | none => Option Bool
  | some cs => Val cs → Option Bool

/-- **The meaning of the text**, for values of the unknowns. It speaks of no search. -/
def Src.eval : {Γ : Ctx} → {g : Option (Ty .alts)} → Src Γ g → Env Γ → Means g
  | _, _, .ret b, _ => some b
  | _, _, .fail, _ => none
  | _, _, .same x y p, ρ => if REP41.same (ρ.get x) (ρ.get y) then p.eval ρ else none
  | _, _, .case x arms, ρ => arms.eval ρ (ρ.get x).body
  | _, _, .done, _ => fun v => nomatch v
  | _, _, .arm p arms, ρ => fun
    | .here w => p.eval (enter w ρ)
    | .there w => arms.eval ρ w

/-- All inputs. -/
def inputs : (Γ : Ctx) → List (Env Γ)
  | [] => [.nil]
  | t :: Γ => (REP41.all t).flatMap fun v => (inputs Γ).map (.cons v)

/-- **The source's count**: the inputs for which the text gives `v`. -/
def Src.ways {Γ : Ctx} (p : Src Γ none) (v : Bool) : Nat := (inputs Γ).countP fun ρ => decide (p.eval ρ = some v)

/-! ### What the runtime gets -/

/-- The place of each name. -/
abbrev Locs (Γ : Ctx) := {t : Ty .type} → Var Γ t → ID

/-- The places below the constructor of `i`, from field `q` on. -/
def below (i : ID) : {k : Kind} → (fs : Ty k) → Nat → {Γ : Ctx} → Locs Γ → {t : Ty .type} → Var (inside fs Γ) t → ID
  | _, .field t fs, q, Γ, L, _, x => match (x : Var (t :: inside fs Γ) _) with
    | .z => .arg q i
    | .s x => below i fs (q + 1) L x
  | _, .nil, _, _, L, _, x => L x
  | _, .data _, _, _, L, _, x => L x
  | _, .none, _, _, L, _, x => L x
  | _, .alt _ _, _, _, L, _, x => L x

/-- The arities of the constructors. -/
def arities : {k : Kind} → Ty k → List Nat
  | _, .alt fs cs => len fs :: arities cs
  | _, .none => []
  | _, .data _ => []
  | _, .nil => []
  | _, .field _ _ => []

abbrev Lifts : Option (Ty .alts) → Type
  | none => Bool.L
  | some _ => ID → Nat → Bool.L

/-- **The term that the runtime searches.** The arms get the place that is matched. -/
def Src.lift : {Γ : Ctx} → {g : Option (Ty .alts)} → Src Γ g → Locs Γ → Lifts g
  | _, _, .ret false, _ => .false
  | _, _, .ret true, _ => .true
  | _, _, .fail, _ => .fail
  | _, _, .same x y p, L => .guard (.prog []) (.bind [(L x, .alias (L y))]) (p.lift L)
  | _, _, .case (cs := cs) x arms, L => .choice (L x) (arities cs) (arms.lift L (L x))
  | _, _, .done, _ => fun _ _ => .fail
  | _, _, .arm (fs := fs) p arms, L => fun i k => match k with
    | 0 => p.lift (below i fs 0 L)
    | k + 1 => arms.lift L i k

/-- **The world of the source**: every unknown that it declares, by its number. -/
def world : Nat → Ctx → REP51.World
  | _, [] => []
  | k, t :: Γ => ([k], t) :: world (k + 1) Γ

/-- The places of the unknowns. -/
def top (k : Nat) {Γ : Ctx} : Locs Γ := fun x => .prog [k + x.idx]

def Src.term {Γ : Ctx} (p : Src Γ none) : Bool.L := p.lift (top 0)
def Src.program {Γ : Ctx} (p : Src Γ none) : Program Bool.L := fun _ _ => p.term

/-! ## The world -/

theorem world_names : ∀ (Γ : Ctx) (k : Nat), ∀ e ∈ world k Γ, ∃ j, k ≤ j ∧ e.1 = [j]
  | t :: Γ, k, e, he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨k, Nat.le_refl _, rfl⟩
    · obtain ⟨j, hj, h⟩ := world_names Γ (k + 1) e he
      exact ⟨j, Nat.le_of_succ_le hj, h⟩

/-- Each unknown has a name of its own. -/
theorem world_nodup : ∀ (Γ : Ctx) (k : Nat), ((world k Γ).map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | t :: Γ, k => by
    refine List.nodup_cons.mpr ⟨fun h => ?_, world_nodup Γ (k + 1)⟩
    obtain ⟨e, he, h⟩ := List.mem_map.mp h
    obtain ⟨j, hj, h'⟩ := world_names Γ (k + 1) e he
    have : j = k := (List.cons.inj (h'.symm.trans h)).1
    omega

theorem world_length : ∀ (Γ : Ctx) (k : Nat), (world k Γ).length = Γ.length
  | [], _ => rfl
  | _ :: Γ, k => congrArg (· + 1) (world_length Γ (k + 1))

theorem world_root : ∀ {Γ : Ctx} (k : Nat) {t : Ty .type} (x : Var Γ t), root (world k Γ) [k + x.idx] = some t
  | _, _, _, .z => ite_eq_left rfl
  | _ :: Γ, k, t, .s x => by
    have h : ¬ [k + (x.idx + 1)] = [k] := fun h => by have := (List.cons.inj h).1; omega
    show (if [k + (x.idx + 1)] = [k] then _ else root (world (k + 1) Γ) [k + (x.idx + 1)]) = _
    rw [ite_eq_right h, show k + (x.idx + 1) = k + 1 + x.idx by omega]
    exact world_root (k + 1) x

/-! ## Places -/

theorem nth_lt {γ : Type} : ∀ {l : List γ} {k : Nat} {a : γ}, nth l k = some a → k < l.length
  | _ :: _, 0, _, _ => Nat.succ_pos _
  | _ :: _, _ + 1, _, h => Nat.succ_lt_succ (nth_lt h)

/-- What holds of the names in scope and of the fields holds of the names in an arm. -/
theorem below_all {P : ID → Ty .type → Prop} {i : ID} : ∀ {k : Kind} (fs : Ty k) (q : Nat) {Γ : Ctx} {L : Locs Γ},
    (∀ {t} (x : Var Γ t), P (L x) t) → (∀ {r t}, fieldAt fs r = some t → P (.arg (q + r) i) t) →
    ∀ {t} (x : Var (inside fs Γ) t), P (below i fs q L x) t
  | _, .field t fs, q, Γ, _, h, h', _, x => match (x : Var (t :: inside fs Γ) _) with
    | .z => h' (r := 0) rfl
    | .s x => below_all fs (q + 1) h (fun {r _} hr => by
        have := h' (r := r + 1) hr
        rwa [show q + (r + 1) = q + 1 + r by omega] at this) x
  | _, .nil, _, _, _, h, _, _, x => h x
  | _, .data _, _, _, _, h, _, _, x => h x
  | _, .none, _, _, _, h, _, _, x => h x
  | _, .alt _ _, _, _, _, h, _, _, x => h x

/-- A list of arities gives the length of the fields of each constructor. -/
theorem arities_alt : ∀ {n : Kind} (cs : Ty n) {k a : Nat}, nth (arities cs) k = some a →
    ∃ fs, altAt cs k = some fs ∧ len fs = a
  | _, .alt fs _, 0, _, h => ⟨fs, rfl, Option.some.inj h⟩
  | _, .alt _ cs, _ + 1, _, h => arities_alt cs h
  | _, .none, _, _, h => nomatch h
  | _, .data _, _, _, h => nomatch h
  | _, .nil, _, _, h => nomatch h
  | _, .field _ _, _, _, h => nomatch h

theorem arities_ok (cs : Ty .alts) : Arities cs (arities cs) := fun _ _ h => by
  obtain ⟨fs, h, e⟩ := arities_alt cs h
  rw [h, ← e]; rfl

/-! ## The term is scoped, and its results are bits -/

theorem Src.settled : ∀ {Γ : Ctx} {g : Option (Ty .alts)} (p : Src Γ g) (L : Locs Γ), match g, p.lift L with
    | none, t => Settled t
    | some _, f => ∀ i k, Settled (f i k)
  | _, _, .ret false, _ => .false
  | _, _, .ret true, _ => .true
  | _, _, .fail, _ => .fail
  | _, _, .same _ _ p, L => .guard (p.settled L)
  | _, _, .case x arms, L => .choice (arms.settled L (L x))
  | _, _, .done, _ => fun _ _ => .fail
  | _, _, .arm (fs := fs) p arms, L => fun i k => match k with
    | 0 => p.settled (below i fs 0 L)
    | k + 1 => arms.settled L i k

theorem Src.good : ∀ {Γ : Ctx} {g : Option (Ty .alts)} (p : Src Γ g) {L : Locs Γ} {S : Scope},
    (∀ {t} (x : Var Γ t), InScope S (L x)) → match g, p.lift L with
    | none, t => Bool.L.Good S t
    | some cs, f => ∀ i, InScope S i → ∀ k a, nth (arities cs) k = some a → Bool.L.Good ((i, a) :: S) (f i k)
  | _, _, .ret false, _, _, _ => .false
  | _, _, .ret true, _, _, _ => .true
  | _, _, .fail, _, _, _ => .fail
  | _, _, .same x y p, _, _, h => .guard (guard_good ⟨h x, fun _ e => by cases e; exact h y, trivial⟩) (p.good h)
  | _, _, .case x arms, _, _, h => .choice (h x) (arms.good h _ (h x))
  | _, _, .done, _, _, _ => fun _ _ _ _ e => nomatch e
  | _, _, .arm (fs := fs) p arms, L, S, h => fun i hi k a e => by
    have up : ∀ {j b}, InScope S j → InScope ((i, b) :: S) j := fun {j b} hj => by
      induction j with
      | prog => trivial
      | arg q j ih => obtain ⟨h₁, a, h₂, h₃⟩ := hj; exact ⟨ih h₁, a, List.mem_cons_of_mem _ h₂, h₃⟩
    match k with
    | 0 =>
      cases e
      refine p.good (below_all (P := fun j _ => InScope _ j) fs 0 (fun x => up (h x)) fun {r t} hr => ?_)
      rw [Nat.zero_add]
      exact ⟨up hi, _, List.mem_cons_self, field_lt hr⟩
    | k + 1 => exact arms.good h i hi k a e

/-! ## Every path fits the types -/

/-- A path keeps its types when a constructor becomes known. -/
theorem ext_new {W : REP51.World} {K : DecisionMap} {i : ID} {d : Decision} (h : ∀ k a, K.lookup i ≠ some (.ctor k a)) :
    Ext W K ((i, d) :: K) := by
  intro j
  induction j with
  | prog p => exact fun h => h
  | arg q j ih =>
    intro t ht
    obtain ⟨cs, k, a, fs, h₁, h₂, h₃, h₄⟩ := typeAt_arg ht
    refine typeAt_field (a := a) (ih h₁) ?_ h₃ h₄
    have hne : j ≠ i := fun e => h k a (e ▸ h₂)
    simp only [DecisionMap.lookup, List.lookup]
    rw [beq_eq_false_iff_ne.mpr hne]; exact h₂

section Paths

variable {W : REP51.World} {D : DecisionMap} (hD : D.WellScoped) (hl : Linked W D)
include hD hl

/-- What a probe of the text's term hands to the search fits the types. `K` holds the constructors that the matches around the
text have taken on this path. **An arm that contradicts them is never reached**, so nothing is asked of it. -/
theorem Src.hands : ∀ {Γ : Ctx} {g : Option (Ty .alts)} (p : Src Γ g) {L : Locs Γ} {K : DecisionMap},
    (∀ {t} (x : Var Γ t), typeAt W K (L x) = some t) → Holds K D → match g, p.lift L with
    | none, t => Hands W D (Bool.L.probe D t)
    | some cs, f => ∀ i c, typeAt W K i = some (.data c) → ∀ n k a, altAt c (n + k) = altAt cs k → nth (arities cs) k = some a →
        D.decision i = some (.ctor (n + k) a) → Hands W D (Bool.L.probe D (f i k))
  | _, _, .ret false, _, _, _, _ => trivial
  | _, _, .ret true, _, _, _, _ => trivial
  | _, _, .fail, _, _, _, _ => trivial
  | _, _, .same x y p, L, K, h, hK => by
    have h₁ := p.hands h hK
    have hb : fitsB W K (L x, .alias (L y)) = true := by simp only [fitsB, h x]; exact decide_eq_true (h y)
    have h₂ := probe_hands hD hl (.guard (g := .prog []) (c := .bind [(L x, .alias (L y))])
      (fun _ e => by cases e; exact ⟨hb, trivial⟩) .true) hK
    show Hands W D (Bool.L.probe D (.guard _ _ (p.lift L)))
    simp only [Bool.L.probe] at h₂ ⊢
    split at h₂ <;> first | exact h₁ | exact h₂
  | _, _, .case (cs := cs) x arms, L, K, h, hK => by
    show Hands W D (Bool.L.probe D (.choice (L x) (arities cs) (arms.lift L (L x))))
    simp only [Bool.L.probe]
    split
    · next hc => exact ⟨hc, cs, known_type hl hK (h x), arities_ok cs⟩
    · next d hd =>
      cases hp : d.pick (arities cs) with
      | none => trivial
      | some k =>
        cases d with
        | alias => cases hp
        | ctor k' a =>
          simp only [Decision.pick] at hp
          split at hp
          · next hk =>
            cases hp
            exact arms.hands h hK (L x) cs (h x) 0 _ a (by rw [Nat.zero_add]) hk (by rw [Nat.zero_add]; exact hd)
          · cases hp
  | _, _, .done, _, _, _, _ => fun _ _ _ _ _ _ _ e => nomatch e
  | _, _, .arm (fs := fs) p arms, L, K, h, hK => fun i c hi n k a hc e hd => by
    match k with
    | 0 =>
      cases e
      -- The constructors that are known in this arm.
      have ⟨K', he, hi', hK'⟩ : ∃ K', Ext W K K' ∧ K'.lookup i = some (.ctor n (len fs)) ∧ Holds K' D := by
        cases hq : K.lookup i with
        | none => exact ⟨(i, .ctor n (len fs)) :: K, ext_cons hq, by simp [DecisionMap.lookup, List.lookup], holds_cons hK hd⟩
        | some e =>
          cases e with
          | ctor k' a' =>
            have := (hK i k' a' hq).symm.trans hd
            cases this; exact ⟨K, fun h => h, hq, hK⟩
          | alias j =>
            exact ⟨(i, .ctor n (len fs)) :: K, ext_new fun _ _ h => (nomatch hq.symm.trans h),
              by simp [DecisionMap.lookup, List.lookup], holds_cons hK hd⟩
      refine p.hands (below_all (P := fun j t => typeAt W K' j = some t) fs 0 (fun x => he (h x)) fun {r t} hr => ?_) hK'
      rw [Nat.zero_add]
      exact typeAt_field (he hi) hi' hc hr
    | k + 1 =>
      have e' : n + (k + 1) = n + 1 + k := by omega
      exact arms.hands h hK i c hi (n + 1) k a (by rw [← e']; exact hc) e (by rw [← e']; exact hd)

end Paths

/-- **The evidence for a whole search**: every path at every depth fits the world, visited or not. -/
def Whole (W : REP51.World) (t : Bool.L) : Prop := ∀ d, ∀ D ∈ levels t d, Linked W D

theorem Src.whole {Γ : Ctx} (p : Src Γ none) : Whole (world 0 Γ) p.term := by
  have hG : Bool.L.Good [] p.term := p.good fun _ => trivial
  intro d
  induction d with
  | zero => intro D hD; cases List.mem_singleton.mp hD; exact fun _ h => nomatch h
  | succ d ih =>
    intro E hE
    obtain ⟨D, hD, hE⟩ := List.mem_flatMap.mp hE
    have hl := ih D hD
    have hp : Hands (world 0 Γ) D (Bool.L.probe D p.term) :=
      p.hands (REP28.levels_wellScoped (α := Bool.L) hG ⟨d, hD⟩) hl (K := []) (world_root 0) fun _ _ _ h => nomatch h
    change E ∈ children D (Bool.L.probe D p.term) at hE
    cases h : Bool.L.probe D p.term with
    | need i ars =>
      rw [h] at hE hp
      obtain ⟨hc, cs, hi, ha⟩ := hp
      exact branchMaps_type hl hc hi ars 0 (fun q a h => by rw [Nat.zero_add]; exact ha q a h) E hE
    | assume i D' =>
      rw [h] at hE hp
      cases List.mem_singleton.mp hE; exact hp
    | _ => rw [h] at hE; cases hE

/-- **All premises of step REP59, for every text.** -/
theorem Src.typed {Γ : Ctx} (p : Src Γ none) : Typed (world 0 Γ) p.term :=
  ⟨world_nodup Γ 0, p.good fun _ => trivial, p.whole⟩

/-! ## The count is that of the source -/

/-- An assignment as values of the names. -/
def decode : (Γ : Ctx) → (k : Nat) → Val (record (world k Γ)) → Env Γ
  | [], _, _ => .nil
  | _ :: Γ, k, .pair v w => .cons v (decode Γ (k + 1) w)

theorem inputs_all : ∀ (Γ : Ctx) (k : Nat), (REP41.all (record (world k Γ))).map (decode Γ k) = inputs Γ
  | [], _ => rfl
  | t :: Γ, k => by
    show (((REP41.all t).flatMap fun v => (REP41.all (record (world (k + 1) Γ))).map (Val.pair v)).map _) = _
    refine List.map_flatMap.trans (congrArg (fun f => (REP41.all t).flatMap f) (funext fun v => ?_))
    rw [← inputs_all Γ (k + 1), List.map_map]
    exact List.map_map

/-- The valuation gives each name its value. -/
def Gives (σ : Valuation) {Γ : Ctx} (L : Locs Γ) (ρ : Env Γ) : Prop := ∀ {t} (x : Var Γ t), σ (L x) = (code (ρ.get x) : GTerm)

theorem top_gives : ∀ {Γ : Ctx} (k : Nat) (w : Val (record (world k Γ))), Gives (val (assign w)) (top k) (decode Γ k w)
  | _ :: _, k, .pair v w, _, .z => by
    show REP37.set [k] (code v) (assign w) [k] = _
    unfold REP37.set; exact ite_eq_left rfl
  | _ :: Γ, k, .pair v w, _, .s x => by
    have h : ¬ [k + (x.idx + 1)] = [k] := fun h => by have := (List.cons.inj h).1; omega
    show REP37.set [k] (code v) (assign w) [k + (x.idx + 1)] = _
    unfold REP37.set
    rw [ite_eq_right h, show k + (x.idx + 1) = k + 1 + x.idx by omega]
    exact top_gives (k + 1) w x

section Meaning

variable {σ : Valuation}

theorem below_gives {i : ID} {Γ : Ctx} {L : Locs Γ} {ρ : Env Γ} (h : Gives σ L ρ) : ∀ {fs : Ty .fields} (w : Val fs) (q : Nat),
    (∀ r g, nth (code w : List GTerm) r = some g → σ (.arg (q + r) i) = g) → Gives σ (below i fs q L) (enter w ρ)
  | .nil, .unit, _, _ => h
  | .field t fs, .pair _ w, q, h' => fun x => match (x : Var (t :: inside fs Γ) _) with
    | .z => h' 0 _ rfl
    | .s x => below_gives h w (q + 1) (fun r g hr => by
        have := h' (r + 1) g hr
        rwa [show q + (r + 1) = q + 1 + r by omega] at this) x

theorem arities_code : ∀ {cs : Ty .alts} (w : Val cs), nth (arities cs) (code w).1 = some (code w).2.length
  | .alt _ _, .here w => congrArg some (code_length w).symm
  | .alt _ _, .there w => arities_code w

/-- **The term means what the text says.** -/
theorem Src.lift_sem (hσ : Coherent σ) : ∀ {Γ : Ctx} {g : Option (Ty .alts)} (p : Src Γ g) {L : Locs Γ} {ρ : Env Γ}, Gives σ L ρ →
    match g, p.lift L, p.eval ρ with
    | none, t, e => Bool.L.sem σ t = Sem.ofOption e
    | some cs, f, e => ∀ i (w : Val cs), (∀ r a, nth (code w).2 r = some a → σ (.arg r i) = a) →
        Bool.L.sem σ (f i (code w).1) = Sem.ofOption (e w)
  | _, _, .ret false, _, _, _ => rfl
  | _, _, .ret true, _, _, _ => rfl
  | _, _, .fail, _, _, _ => rfl
  | _, _, .same x y p, L, ρ, h => by
    have ih := p.lift_sem hσ h
    show (Constraint.bind [(L x, .alias (L y))]).gate σ (Bool.L.sem σ (p.lift L)) =
      Sem.ofOption (if REP41.same (ρ.get x) (ρ.get y) then p.eval ρ else none)
    rw [Constraint.gate_bind]
    have e : (Constraint.bind [(L x, .alias (L y))]).holds σ = (Decision.alias (L y)).holds σ (L x) := Bool.and_true _
    rw [e]
    by_cases hs : REP41.same (ρ.get x) (ρ.get y) = true
    · have : σ (L x) = σ (L y) := by rw [h x, h y, REP41.eq_of_same _ _ hs]
      rw [ite_eq_left (Decision.holds_alias_iff.mpr this), ite_eq_left hs]; exact ih
    · rw [ite_eq_right fun h' => hs ?_, ite_eq_right hs]
      · rfl
      · have := Decision.holds_alias_iff.mp h'
        rw [h x, h y] at this
        exact (REP41.same_iff _ _).mpr (code_inj _ _ this)
  | _, _, .case (cs := cs) x arms, L, ρ, h => by
    show Bool.L.sem σ (.choice (L x) (arities cs) (arms.lift L (L x))) = Sem.ofOption (arms.eval ρ (ρ.get x).body)
    have hx := h x
    cases hv : ρ.get x with
    | con w =>
      rw [hv] at hx
      have hx : σ (L x) = .app (code w).1 (code w).2 := hx
      unfold Bool.L.sem
      rw [show choose σ (L x) (arities cs) = some (code w).1 from
        choose_eq_some_iff.mpr (by rw [hx]; exact ⟨rfl, arities_code w⟩)]
      refine arms.lift_sem hσ h (L x) w fun r a hr => ?_
      have hl : r < (code w).2.length := nth_lt hr
      have := hσ (L x) r (by rw [hx]; exact hl)
      rw [← this]
      have e : ∀ {g : GTerm} (hg : g = .app (code w).1 (code w).2) (h : r < g.arity), g.args[r] = a := fun hg h => by
        subst hg
        exact Option.some.inj ((REP37.nth_get hl).symm.trans hr)
      exact e hx _
  | _, _, .done, _, _, _ => fun _ w => nomatch w
  | _, _, .arm (fs := fs) p arms, L, ρ, h => fun i w hw => by
    cases w with
    | here w => exact p.lift_sem hσ (below_gives h w 0 fun r g hr => by rw [Nat.zero_add]; exact hw r g hr)
    | there w => exact arms.lift_sem hσ h i w hw

end Meaning

/-- **The assignments of the world with the value `v` are the inputs for which the text gives `v`.** -/
theorem Src.valued {Γ : Ctx} (p : Src Γ none) (v : Bool) : REP51.valued (world 0 Γ) p.term v = p.ways v := by
  refine (valued_source (decode Γ 0) (.of_eq (inputs_all Γ 0)) (f := p.eval) fun x _ => ?_)
  rw [show Semantics.sem (val (assign x)) p.term = Sem.ofOption (p.eval (decode Γ 0 x)) from
    p.lift_sem (REP37.val_coherent _) (top_gives 0 x)]
  exact decide_eq_decide.mpr Sem.ofOption_eq_value_iff

theorem Src.reads {Γ : Ctx} (p : Src Γ none) (n budget : Nat) : Reads bit (searchAt p.program n budget).answers := by
  rw [(searchAt_round _ n budget).1]
  exact fun a ha => reads_of_settled (p.settled (top 0)) budget a (List.mem_reverse.mp ha)

/-! ## The client -/

/-- The first fault of a list of unknowns. -/
inductive Fault
  | missing (p : Supply) (t : Ty .type)
  | extra (p : Supply) (t : Ty .type)
  | order
  deriving DecidableEq

/-- **The check of a list of unknowns against the source**, before the search. Nothing here looks at a path or a weight. -/
def audit {Γ : Ctx} (_ : Src Γ none) (W : REP51.World) : Option Fault :=
  match (world 0 Γ).find? fun e => !W.contains e with
  | some (p, t) => some (.missing p t)
  | none => match W.find? fun e => !(world 0 Γ).contains e with
    | some (p, t) => some (.extra p t)
    | none => if W = world 0 Γ then none else some .order

/-- **The client**: it counts in a world that passes the check, and otherwise it says what is wrong. -/
def counted {Γ : Ctx} (p : Src Γ none) (W : REP51.World) (budget : Nat) : Except Fault Count :=
  match audit p W with
  | some f => .error f
  | none => .ok (count W bit p.program 0 budget)

section Client

variable {Γ : Ctx} (p : Src Γ none)

theorem audit_iff (W : REP51.World) : audit p W = none ↔ W = world 0 Γ := by
  constructor
  · intro h
    unfold audit at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · next e => exact e
        · cases h
  · rintro rfl
    have : (world 0 Γ).find? (fun e => !(world 0 Γ).contains e) = none :=
      List.find?_eq_none.mpr fun e he h => by rw [List.contains_iff_mem.mpr he] at h; cases h
    unfold audit; rw [this, ite_eq_left rfl]

/-- **An unknown that is left out is found, whatever the weights are**: for every budget, and also if nothing waits. -/
theorem missing_refused {W : REP51.World} {e : Supply × Ty .type} (he : e ∈ world 0 Γ) (hW : e ∉ W) (budget : Nat) :
    ∃ e' ∈ world 0 Γ, e' ∉ W ∧ counted p W budget = .error (.missing e'.1 e'.2) := by
  have hs : ((world 0 Γ).find? fun e => !W.contains e).isSome = true :=
    List.find?_isSome.mpr ⟨e, he, by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr fun h => hW (List.contains_iff_mem.mp h)⟩
  obtain ⟨e', h⟩ := Option.isSome_iff_exists.mp hs
  refine ⟨e', List.mem_of_find?_eq_some h, fun hm => ?_, ?_⟩
  · have := List.find?_some h
    rw [List.contains_iff_mem.mpr hm] at this; cases this
  · unfold counted audit; rw [h]

/-- **So is a name that the source doesn't have.** -/
theorem extra_refused {W : REP51.World} {e : Supply × Ty .type} (he : e ∈ W) (hW : e ∉ world 0 Γ) (budget : Nat) :
    ∃ f, counted p W budget = .error f := by
  unfold counted
  cases h : audit p W with
  | some f => exact ⟨f, rfl⟩
  | none => exact absurd ((audit_iff p W).mp h ▸ he) hW

/-- What an accepted count is. -/
theorem counted_ok {W : REP51.World} {budget : Nat} {c : Count} (h : counted p W budget = .ok c) :
    W = world 0 Γ ∧ c = count (world 0 Γ) bit p.program 0 budget := by
  unfold counted at h
  cases ha : audit p W with
  | some f => rw [ha] at h; cases h
  | none =>
    rw [ha] at h
    cases (audit_iff p W).mp ha
    cases h; exact ⟨rfl, rfl⟩

/-- **1. The raw reply** is the runtime's for the nodes that were visited, with its cut flag. -/
theorem counted_raw {W : REP51.World} {budget : Nat} {c : Count} (h : counted p W budget = .ok c) :
    c.reply = searchAt p.program 0 c.reply.nodes ∧ c.reply.nodes ≤ budget := by
  obtain ⟨-, rfl⟩ := counted_ok p h
  exact count_reply _ bit p.program 0 budget

/-- **2. The exact count**: if the client says `exact`, the numbers are those of the source, and so are the runtime's at every
larger budget. No premise is left. -/
theorem counted_exact {W : REP51.World} {budget : Nat} {c : Count} (h : counted p W budget = .ok c) (he : c.exact = true)
    (v : Bool) : c.low v = p.ways v ∧ ∀ b, c.reply.nodes ≤ b →
      REP51.shares W (occurrences bit v (searchAt p.program 0 b).answers) = p.ways v := by
  obtain ⟨rfl, rfl⟩ := counted_ok p h
  have := count_exact (P := p.program) (n := 0) p.typed he (p.reads 0 _) v
  have e : REP51.valued (world 0 Γ) (p.program 0 Supply.root) v = p.ways v := p.valued v
  exact ⟨this.1.trans e, fun b hb => (this.2 b hb).trans (this.1.trans e)⟩

/-- **3. The whole traversal**: every path at every depth fits the world, also those that this search never visits. It holds
whether the reply is cut or not, and whether the count is exact or not. -/
theorem counted_whole {W : REP51.World} {budget : Nat} {c : Count} (h : counted p W budget = .ok c) : Whole W p.term := by
  obtain ⟨rfl, -⟩ := counted_ok p h
  exact p.whole

/-- **No gain if every type inside has a value**: the search is the runtime's, node for node. The weights are extra. -/
theorem counted_full {W : REP51.World} {budget : Nat} {c : Count} (h : counted p W budget = .ok c)
    (hF : ∀ e ∈ W, full e.2 = true) : c.reply = searchAt p.program 0 budget := by
  obtain ⟨rfl, rfl⟩ := counted_ok p h
  exact count_full hF bit p.program 0 budget

end Client

/-! ## A term without a source -/

/-- Whether a list has the arities of a type. -/
def aritiesB (cs : Ty .alts) (ars : List Nat) : Bool :=
  (List.range ars.length).all fun k => match nth ars k with
    | some a => decide ((altAt cs k).map (len (k := .fields)) = some a)
    | none => true

/-- **A check of a term against a list of unknowns**, in every arm, before the search. It can't see an unknown that the term
doesn't use. -/
def fitsAll (W : REP51.World) : Bool.L → DecisionMap → Bool
  | .false, _ => true
  | .true, _ => true
  | .fail, _ => true
  | .cut, _ => true
  | .hole i, K => decide (typeAt W K i = some bitTy)
  | .choice i ars alts, K => match typeAt W K i with
    | some (.data cs) => aritiesB cs ars && (List.range ars.length).all fun k => match nth ars k with
      | some a => fitsAll W (alts k) ((i, .ctor k a) :: K)
      | none => true
    | none => false
  | .guard _ c x, K => (match c with
    | .bind [b] => fitsB W K b
    | _ => false) && fitsAll W x K

theorem fitsAll_within {W : REP51.World} : ∀ (t : Bool.L) (K : DecisionMap), fitsAll W t K = true → Within W K t
  | .false, _, _ => .false
  | .true, _, _ => .true
  | .fail, _, _ => .fail
  | .cut, _, _ => .cut
  | .hole _, _, h => .hole (of_decide_eq_true h)
  | .choice i ars alts, K, h => by
    simp only [fitsAll] at h
    split at h
    · next cs hi =>
      obtain ⟨ha, h⟩ := (Bool.and_eq_true _ _).mp h
      refine .choice hi (fun k a hk => ?_) fun k a hk => ?_
      · have := List.all_eq_true.mp ha k (List.mem_range.mpr (nth_lt hk))
        rw [hk] at this; exact of_decide_eq_true this
      · have := List.all_eq_true.mp h k (List.mem_range.mpr (nth_lt hk))
        rw [hk] at this; exact fitsAll_within (alts k) _ this
    · cases h
  | .guard g c x, K, h => by
    simp only [fitsAll] at h
    obtain ⟨hc, h⟩ := (Bool.and_eq_true _ _).mp h
    refine .guard (fun bs e => ?_) (fitsAll_within x K h)
    subst e
    match bs, hc with
    | [b], hc => exact ⟨hc, trivial⟩

/-- **What the check gives**, for a term that uses a field only below its constructor (`Good`). -/
theorem fitsAll_whole {W : REP51.World} {t : Bool.L} (h : fitsAll W t [] = true) (hG : Bool.L.Good [] t) : Whole W t :=
  linkedTree (fitsAll_within t [] h) hG

end Cleap.REP77
