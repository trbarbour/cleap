import Cleap.Bridge.REP67Agrees
import Cleap.Source.Syntax
import Cleap.Std.Bool

/-!
# Cleap.Bridge.REP76Text: from the reader's term of a query to a text that can be counted (step REP76, an experiment)

doc/TASK-LEAN-AFTER-867.md, "REP76"; doc/DESIGN.md D12, D23, D24, Q22; doc/reports/REPORT-REP76.md. Step REP67 counts for a
generated query, given a source text and a proof that the program agrees with it. Text and proof were written by hand. The text
also had to follow a habit of the generator: where a bit was read, its name is replaced by its value. Here the text comes from
the library's reader `source%`, as the user wrote it.

* `ofTm`: the reader's term in step REP35's language, if it is in the fragment: bits, `let`, `free`, `<|>`, matches, `=:=`, `&>`.
  The generator numbers the operands of `<|>` and `=:=` before the operator, and the branch for `false` first. REP35's language
  does neither. So operands must have nothing to number, and at most one branch of a match may. Otherwise `ofTm` says `none`.
* **`Raw.known`**: the generator's substitution, as a pass over texts. **`known_ways`**: it changes no result. `known_world` and
  `known_nodes`: nor the draws, their names and the bound.
* `Follows q o`: the program agrees with the text `o` after that pass. **`Follows.count`**: then its count is that of the text as
  it was written.

`Cleap/Bridge/REP76Agree.lean` makes the proof of `Follows`. **No command, rule or table reads this module.**
-/

namespace Cleap.REP35.Raw

open KicsLean Cleap.REP24 Cleap.REP31

/-! ## The generator's substitution -/

/-- What is known of the variables. -/
abbrev Facts (Γ : Nat) := Fin Γ → Option Bool

/-- What a branch knows: if a variable was read, its value there. -/
def learn {Γ : Nat} (K : Facts Γ) (b : Bool) : Raw Γ → Facts Γ
  | var x => fun y => if y = x then some b else K y
  | _ => K

/-- Where the value of a variable was read, the value takes its place. -/
def known : {Γ : Nat} → Raw Γ → Facts Γ → Raw Γ
  | _, lit b, _ => .lit b
  | _, var x, K => match K x with
    | some b => .lit b
    | none => .var x
  | _, free, _ => .free
  | _, pick b bs, _ => .pick b bs
  | _, or a b, K => .or (known a K) (known b K)
  | _, bind e body, K => .bind (known e K) (known body (push none K))
  | _, test e t f, K => .test (known e K) (known t (learn K true e)) (known f (learn K false e))
  | _, eq a b, K => .eq (known a K) (known b K)
  | _, post a b, K => .post (known a K) (known b K)

theorem known_alternatives {Γ : Nat} (r : Raw Γ) : ∀ K, (r.known K).alternatives = r.alternatives := by
  induction r with
  | lit | free | pick => exact fun _ => rfl
  | var x => intro K; simp only [known]; split <;> rfl
  | or a b iha ihb | bind a b iha ihb | eq a b iha ihb | post a b iha ihb =>
    intro K; simp only [known, alternatives, iha, ihb]
  | test e t f ihe iht ihf => intro K; simp only [known, alternatives, ihe, iht, ihf]

theorem known_length {Γ : Nat} (r : Raw Γ) (K : Facts Γ) (env : Fin Γ → Option Bool) :
    ((r.known K).outcomes env).length = (r.outcomes env).length := by
  rw [outcomes_length, outcomes_length, known_alternatives]

/-- The facts are right about the values. -/
def Right {Γ : Nat} (K : Facts Γ) (env : Fin Γ → Option Bool) : Prop := ∀ x b, K x = some b → env x = some b

theorem right_learn {Γ : Nat} {K : Facts Γ} {env : Fin Γ → Option Bool} (h : Right K env) (e : Raw Γ) {b : Bool}
    (hb : some b ∈ e.outcomes env) : Right (learn K b e) env := by
  cases e with
  | var x =>
    intro y c hy
    simp only [learn] at hy
    split at hy
    · next e => cases hy; rw [e]; exact (List.mem_singleton.mp hb).symm
    · exact h y c hy
  | _ => exact h

theorem right_push {Γ : Nat} {K : Facts Γ} {env : Fin Γ → Option Bool} (h : Right K env) (v : Option Bool) :
    Right (push none K) (push v env) := fun x b hx => by
  revert hx
  refine Fin.cases (fun hx => nomatch (show (none : Option Bool) = some b from hx)) (fun y hy => h y b hy) x

/-- **The substitution changes no result**, neither which nor how often nor in which order. -/
theorem known_outcomes {Γ : Nat} (r : Raw Γ) : ∀ (K : Facts Γ) (env : Fin Γ → Option Bool), Right K env →
    (r.known K).outcomes env = r.outcomes env := by
  induction r with
  | lit | free | pick => exact fun _ _ _ => rfl
  | var x =>
    intro K env h
    simp only [known]
    split
    · next b hb => exact congrArg (fun v => [v]) (h x b hb).symm
    · rfl
  | or a b iha ihb | eq a b iha ihb | post a b iha ihb =>
    intro K env h; simp only [known, outcomes, iha K env h, ihb K env h]
  | bind e body ihe ihb =>
    intro K env h
    simp only [known, outcomes, ihe K env h]
    exact congrArg (fun f => (e.outcomes env).flatMap f) (funext fun v => ihb _ _ (right_push h v))
  | test e t f ihe iht ihf =>
    intro K env h
    simp only [known, outcomes, ihe K env h]
    have flat : ∀ {l : List (Option Bool)} {f g : Option Bool → List (Option Bool)}, (∀ v ∈ l, f v = g v) →
        l.flatMap f = l.flatMap g := fun {l f g} h => by
      rw [List.flatMap_def, List.flatMap_def, List.map_congr_left h]
    refine flat fun v hv => ?_
    -- Of a branch that isn't chosen only the number of results matters.
    have many : ∀ {l l' : List (Option Bool)} (g : List (Option Bool)), l.length = l'.length →
        (l.flatMap fun _ => g) = l'.flatMap fun _ => g := fun {l l'} g hl => by
      rw [List.flatMap_def, List.flatMap_def, List.map_const', List.map_const', hl]
    have ht := known_length t (learn K true e) env
    have hf := known_length f (learn K false e) env
    match v, hv with
    | some true, hv =>
      rw [iht _ env (right_learn h e hv)]
      refine congrArg (fun k => (t.outcomes env).flatMap k) (funext fun y => ?_)
      show ((f.known _).outcomes env).map (fun _ => y) = _
      rw [List.map_const', List.map_const', hf]
    | some false, hv =>
      rw [ihf _ env (right_learn h e hv)]
      exact many ((f.outcomes env).map fun z => z) ht
    | none, _ =>
      refine Eq.trans (many (((f.known (learn K false e)).outcomes env).map fun _ => none) ht)
        (congrArg (fun k => (t.outcomes env).flatMap k) (funext fun y => ?_))
      show ((f.known _).outcomes env).map (fun _ => none) = _
      rw [List.map_const', List.map_const', hf]

/-- The names, the draws and the next free name are the same. -/
theorem known_alloc {Γ : Nat} (r : Raw Γ) : ∀ (K : Facts Γ) (k : Nat),
    ((r.known K).alloc k).1.draws = (r.alloc k).1.draws ∧ ((r.known K).alloc k).2 = (r.alloc k).2 := by
  induction r with
  | lit | free | pick => exact fun _ _ => ⟨rfl, rfl⟩
  | var x => intro K k; simp only [known]; split <;> exact ⟨rfl, rfl⟩
  | or a b iha ihb | bind a b iha ihb | eq a b iha ihb | post a b iha ihb =>
    intro K k; simp only [known, alloc, Src.draws, iha, ihb, and_self]
  | test e t f ihe iht ihf => intro K k; simp only [known, alloc, Src.draws, ihe, iht, ihf, and_self]

theorem known_need {Γ : Nat} (r : Raw Γ) : ∀ (K : Facts Γ) (O : List Nat), (r.known K).need O = r.need O := by
  induction r with
  | lit | free | pick => exact fun _ _ => rfl
  | var x => intro K O; simp only [known]; split <;> rfl
  | or a b iha ihb => intro K O; simp only [known, need, iha, ihb]
  | bind e body _ ihb => intro K O; simp only [known, need, ihb, known_alternatives]
  | test e t f => exact fun K O => congrArg (fun l => REP36.most (O ++ l)) ((test e t f).known_alternatives K)
  | eq a b => exact fun K O => congrArg (fun l => REP36.most (O ++ l)) ((eq a b).known_alternatives K)
  | post a b => exact fun K O => congrArg (fun l => REP36.most (O ++ l)) ((post a b).known_alternatives K)

/-- The pass over a whole text, where nothing is known yet. -/
def given (r : Raw 0) : Raw 0 := r.known nobody

theorem given_ways (r : Raw 0) (v : Bool) : r.given.ways v = r.ways v := by
  unfold ways given; rw [known_outcomes r _ _ fun x => x.elim0]

theorem given_world (r : Raw 0) (ι : Names) : r.given.world ι = r.world ι :=
  congrArg (Src.worldOf ι) (r.known_alloc _ 0).1

theorem given_nodes (r : Raw 0) : r.given.nodes = r.nodes := r.known_need _ []

end Cleap.REP35.Raw

namespace Cleap.REP76

open KicsLean Cleap.REP24 Cleap.REP31 Cleap.REP35 Cleap.REP67
open Cleap.Source (Ty Tm Var Ctx)

/-! ## The reader's term -/

def ofVar : {Γ : Ctx} → {a : Ty} → Var Γ a → Fin Γ.length
  | _, _, .here => 0
  | _, _, .there x => (ofVar x).succ

/-- A match, unless both branches have something to number: a draw or an equality. -/
def branch {Γ : Nat} (e t f : Raw Γ) : Option (Raw Γ) := if t.size = 0 ∨ f.size = 0 then some (.test e t f) else none

/-- An operator with a number, if its operands have nothing to number. -/
def plain {Γ : Nat} (op : Raw Γ → Raw Γ → Raw Γ) (a b : Raw Γ) : Option (Raw Γ) :=
  if a.size = 0 ∧ b.size = 0 then some (op a b) else none

/-- **The reader's term as a text**, if it is in the fragment. -/
def ofTm : {Γ : Ctx} → {a : Ty} → Tm Γ a → Option (Raw Γ.length)
  | _, .bit, .var x => some (.var (ofVar x))
  | _, .bit, .let_ (a := .bit) e body => (ofTm e).bind fun e => (ofTm body).map (.bind e)
  | _, .bit, .choice e e' => (ofTm e).bind fun e => (ofTm e').bind (plain .or e)
  | _, _, .zero => some (.lit false)
  | _, _, .one => some (.lit true)
  | _, .bit, .caseBit e f t => (ofTm e).bind fun e => (ofTm t).bind fun t => (ofTm f).bind (branch e t)
  | _, .bit, .free => some .free
  | _, _, .eq (a := .bit) e e' => (ofTm e).bind fun e => (ofTm e').bind (plain .eq e)
  | _, .bit, .guard e e' => (ofTm e).bind fun e => (ofTm e').map (.post e)
  | _, _, _ => none

/-- A text with one bit from outside, for the value `b` of that bit. -/
def at1 (b : Bool) (o : Option (Raw 1)) : Option (Raw 0) := o.map (.bind (.lit b))

/-! ## The count -/

/-- **The program is the translation of the text**, after the generator's substitution. -/
def Follows (q : Program _root_.Bool.L) (o : Option (Raw 0)) : Prop := ∃ r, o = some r ∧ Agrees _root_.Bool.L.refIso q r.given

/-- The check that the last step reads the result, after the substitution. -/
def reads (o : Option (Raw 0)) : Bool := o.any fun r => r.given.settled

/-- The number of ways in which the text gives `v`; the draws at the place `s`; the node bound. -/
def ways (o : Option (Raw 0)) (v : Bool) : Nat := o.elim 0 (·.ways v)
def world (o : Option (Raw 0)) (s : Supply) : World := o.elim [] (·.world (.at s))
def nodes (o : Option (Raw 0)) : Nat := o.elim 0 (·.nodes)

/-- **The count of a generated query is that of its text as it was written**, at every place, positive fuel and budget from the
bound on. -/
theorem Follows.count {q : Program _root_.Bool.L} {o : Option (Raw 0)} (h : Follows q o) (hS : reads o = true)
    (s : Supply) (n : Nat) {budget : Nat} (hb : nodes o ≤ budget) (v : Bool) :
    total _root_.Bool.L.refIso (world o s) (started q s) (n + 1) budget v = ways o v := by
  obtain ⟨r, rfl, h⟩ := h
  have := h.count_settled hS s n (by rw [r.given_nodes]; exact hb) v
  rw [r.given_world, r.given_ways] at this
  exact this

end Cleap.REP76
