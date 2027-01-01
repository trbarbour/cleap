import Cleap.Bridge.M211Each

/-!
# Cleap.Bridge.M217Quick: the second reading at a lower price, and when it can't help (step M217)

doc/TASK-LEAN-AFTER-1635.md M217; doc/reports/REPORT-M217.md. The second reading of `#logic_neg_find` writes each alternative out and moves what its names have in front (`M211Each.each`). The kernel works that out again in every proof.

* `quick` is `M202Front.front` with the questions in another order. `front` asks of every name whether the query needs it, which goes through the whole query. That matters only if the value of the name has something to move. So `quick` looks at the value first. **`quick_eq`: it is the same query.**
* `each`: the second reading with `quick`. `each_eq`: the same query again, so every theorem of step M211 holds of it.
* `could` asks whether an alternative can be read at all after the move, whatever the inputs are. **`read_could`: where it says no, the second reading doesn't read it either**, so the attempt may be left out and nothing is lost.
-/

namespace Cleap.Bridge.M217Quick

open Cleap.Source (Ctx Ty Tm Var Env Ren)
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M163Plan (Lin Ops find sum lins row plan)
open Cleap.Bridge.M178Ways (ways)
open Cleap.Bridge.M202Front (needs over front Same)
open Cleap.Bridge.M211Each (gather)

/-! ## The same query, sooner -/

/-- Whether nothing stands before the value of `e` that could be moved. -/
def still {Γ : Ctx} {a : Ty} : Tm Γ a → Bool
  | .let_ .. | .guard .. | .choice .. => false
  | _ => true

/-- **`front`, which asks whether a name is needed only if its value has something to move.** -/
def quick : {Γ : Ctx} → {a : Ty} → Tm Γ a → Tm Γ a
  | _, _, .let_ e body => bif still e then .let_ e (quick body) else bif needs .here body then over (quick e) (quick body) else .let_ e (quick body)
  | _, _, .guard c e => .guard c (quick e)
  | _, _, .choice l r => .choice (quick l) (quick r)
  | _, _, e => e

theorem quick_eq {Γ : Ctx} {a : Ty} (e : Tm Γ a) : quick e = front e := by
  fun_induction front e with
  | case1 _ _ _ e body h h1 h2 =>
    simp only [quick, h1, h2, h, Bool.cond_true]
    cases e <;> first | rfl | simp only [still, Bool.cond_true, front, over]
  | case2 _ _ _ e body h h2 =>
    simp only [quick, h2, show needs .here body = false by simpa using h, Bool.cond_false]
    cases still e <;> rfl
  | case3 _ _ c e h => simp only [quick, h]
  | case4 _ _ l r h1 h2 => simp only [quick, h1, h2]
  | case5 _ _ e h1 h2 h3 => cases e <;> first | rfl | exact (h1 _ _ _ rfl).elim | exact (h2 _ _ rfl).elim | exact (h3 _ _ rfl).elim

/-- **The second reading**: `M211Each.each`, with `quick`. -/
def each {Γ : Ctx} {a : Ty} (e : Tm Γ a) : Tm Γ a := match (ways e).map quick with
  | [] => e
  | b :: bs => gather b bs

theorem each_eq {Γ : Ctx} {a : Ty} (e : Tm Γ a) : each e = M211Each.each e := by
  unfold each M211Each.each
  rw [show @quick Γ a = front from funext quick_eq]
  rfl

theorem same_each {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) : Same ρ e (each e) := each_eq e ▸ M211Each.same_each ρ e

/-- `M211Each.each_reading`, for this form. -/
theorem each_reading {Γ : Ctx} {ns : M50Numbers.Nums Γ} {e : Tm Γ .nat} {i : Nat} {side : M98Source.Side} {input : NegTable.Inp Γ} {ask : M33First.Ask .nat} {v : Option Nat}
    (h : NegFind.Reading input ask ns v) {fs : List (Option M167Repair.Found)} {p : Option M180Nearest.Plan} {s : M198Gaps.Parts} (hs : M198Gaps.parts? ns (each e) i side fs p = .ok s) :
    s.Means (NegTable.Inp.env input) e i side := M211Each.each_reading h (each_eq e ▸ hs)

/-! ## Whether it can help -/

/-- Sums of which only the form matters. -/
def marks : Ops Unit := ⟨(), fun _ => (), fun _ _ => ()⟩

/-- A mark for a name that can be read. -/
def mark : Bool → Option Unit
  | true => some ()
  | false => none

/-- **Whether an alternative can be read after the move**: its guards speak of names that can be read, and its result is a sum of them. A name can be read if its value can, with what stands before it. -/
def could : {Δ : Ctx} → {c : Ty} → List (Option Unit) → Tm Δ c → Bool
  | _, _, _, .free => true
  | _, _, σ, .let_ e body => could (mark (could σ e) :: σ) body
  | _, _, σ, .guard (.atom _ ts _) e => (ts.all fun t => (find σ t.2).isSome) && could σ e
  | _, _, σ, e => (sum marks σ e).isSome

/-- What is known of the names, as marks. -/
def seen {α : Type} (σ : List (Option α)) : List (Option Unit) := σ.map (Option.map fun _ => ())

theorem find_seen {α : Type} {Γ : Ctx} {a : Ty} (σ : List (Option α)) (x : Var Γ a) : (find (seen σ) x).isSome = (find σ x).isSome := by
  rw [seen, M163Plan.find_map]; cases find σ x <;> rfl

theorem sum_seen {Δ : Ctx} {c : Ty} (e : Tm Δ c) (σ : List (Option Lin)) : sum marks (seen σ) e = (sum lins σ e).map fun _ => () := by
  fun_induction sum lins σ e with
  | case1 _ _ σ x => exact M163Plan.find_map _ σ x
  | case2 => rfl
  | case3 _ σ e ih => rw [sum, ih]; cases sum lins σ e <;> rfl
  | case4 _ σ e z d d' hd' hd ih ih' => rw [sum, ih, ih', hd, hd']; rfl
  | case5 _ σ e z hn ih ih' =>
    rw [sum, ih, ih']
    cases h : sum lins σ e with
    | none => rfl
    | some d => cases h' : sum lins σ z with
      | none => rfl
      | some d' => exact (hn d d' h h').elim
  | case6 _ _ _ σ e body ih ih' => rw [sum, ih]; exact ih'
  | case7 _ _ σ e h1 h2 h3 h4 h5 =>
    rw [sum]
    · rfl
    all_goals assumption

theorem row_seen {n : Nat} {σ : List (Option Lin)} {Δ : Ctx} : ∀ {ts : List (Int × Var Δ .nat)} {r : List Int × Int}, row n σ ts = some r → (ts.all fun t => (find (seen σ) t.2).isSome) = true
  | [], _, _ => rfl
  | (c, x) :: ts, r, h => by
    unfold row at h
    split at h
    · rename_i h1 h2
      have ih := row_seen h2
      simp only [List.all_cons, find_seen, h1, Option.isSome_some, Bool.true_and] at ih ⊢
      exact ih
    · cases h

theorem mark_eq {α : Type} (o : Option α) : mark o.isSome = o.map fun _ => () := by cases o <;> rfl

theorem seen_cons {α : Type} (o : Option α) (σ : List (Option α)) : seen (o :: σ) = mark o.isSome :: seen σ := by rw [mark_eq]; rfl

/-- `τ` has a mark wherever `σ` has one. -/
def Less (σ τ : List (Option Unit)) : Prop := ∀ {Γ : Ctx} {a : Ty} (x : Var Γ a), (find σ x).isSome = true → (find τ x).isSome = true

theorem isSome_mark {b : Bool} : (mark b).isSome = b := by cases b <;> rfl

theorem Less.cons {σ τ : List (Option Unit)} (h : Less σ τ) {d d' : Option Unit} (hd : d.isSome = true → d'.isSome = true) : Less (d :: σ) (d' :: τ)
  | _, _, .here, hx => hd hx
  | _, _, .there x, hx => h x hx

theorem Less.refl {σ : List (Option Unit)} : Less σ σ := fun _ h => h

theorem sum_mono {Δ : Ctx} {c : Ty} (e : Tm Δ c) (σ : List (Option Unit)) : ∀ {τ : List (Option Unit)}, Less σ τ → (sum marks σ e).isSome = true → (sum marks τ e).isSome = true := by
  fun_induction sum marks σ e with
  | case1 _ _ σ x => exact fun h => h x
  | case2 => exact fun _ h => h
  | case3 _ σ e ih => intro τ h; simp only [sum, Option.isSome_map]; exact ih h
  | case4 _ σ e z d d' hd' hd ih ih' =>
    intro τ h _
    obtain ⟨_, h1⟩ := Option.isSome_iff_exists.mp (ih h (by rw [hd]; rfl))
    obtain ⟨_, h2⟩ := Option.isSome_iff_exists.mp (ih' h (by rw [hd']; rfl))
    simp only [sum, h1, h2, Option.isSome_some]
  | case5 => intro _ _ h; cases h
  | case6 _ _ _ σ e body ih ih' => intro τ h; exact ih' (h.cons (ih h))
  | case7 => intro _ _ h; cases h

theorem could_mono {Δ : Ctx} {c : Ty} (e : Tm Δ c) (σ : List (Option Unit)) : ∀ {τ : List (Option Unit)}, Less σ τ → could σ e = true → could τ e = true := by
  fun_induction could σ e with
  | case1 => exact fun _ _ => by simp only [could]
  | case2 _ _ σ _ e body ih1 ih2 => intro τ h; exact ih2 (h.cons (by rw [isSome_mark, isSome_mark]; exact ih1 h))
  | case3 _ _ σ r ts k e ih =>
    intro τ h hc
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
    exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun t ht => h t.2 (List.all_eq_true.mp h1 t ht), ih h h2⟩
  | case4 _ _ σ e h1 h2 h3 =>
    intro τ h hc
    rw [could]
    · exact sum_mono e σ h hc
    all_goals assumption

/-- A sum that is read is one that `could` accepts. -/
theorem sum_could {Δ : Ctx} {c : Ty} (e : Tm Δ c) (σ : List (Option Unit)) : (sum marks σ e).isSome = true → could σ e = true := by
  fun_induction could σ e with
  | case1 => exact fun _ => rfl
  | case2 _ _ σ _ e body ih1 ih2 => exact fun h => ih2 (sum_mono body _ (Less.refl.cons (by rw [isSome_mark]; exact ih1)) h)
  | case3 => intro h; cases h
  | case4 => exact id

/-- **Where the reader reads a query, `could` says yes.** -/
theorem plan_could {Δ : Ctx} {c : Ty} {n g : Nat} {σ : List (Option Lin)} {acc : List Con} {e : Tm Δ c} {p : M163Plan.Plan} : plan n g σ acc e = some p → could (seen σ) e = true := by
  fun_induction plan n g σ acc e with
  | case1 _ _ n g σ acc body ih =>
    intro h
    have h := ih h
    rw [seen_cons, seen, List.map_map] at h
    simpa only [could, seen, Option.isSome_some, Function.comp_def, Option.map_map] using h
  | case2 _ _ n g σ acc b e body hn ih =>
    intro h
    have h := ih h
    rw [seen_cons] at h
    refine could_mono body _ (Less.refl.cons ?_) h
    rw [isSome_mark, isSome_mark]
    exact fun h => sum_could e _ (by rw [sum_seen, Option.isSome_map]; exact h)
  | case3 _ _ n g σ acc r ts k e cs k' hr ih => exact fun h => Bool.and_eq_true_iff.mpr ⟨row_seen hr, ih h⟩
  | case4 => intro h; cases h
  | case5 _ _ n g σ acc e h1 h2 h3 =>
    intro h
    obtain ⟨d, hd, _⟩ := Option.map_eq_some_iff.mp h
    exact sum_could e _ (by rw [sum_seen, hd]; rfl)

/-! ### The move keeps the answer -/

/-- The marks go with the variables. -/
def Goes {Γ Δ : Ctx} (r : Ren Γ Δ) (σ τ : List (Option Unit)) : Prop := ∀ {a : Ty} (x : Var Γ a), find τ (r a x) = find σ x

theorem Goes.lift {Γ Δ : Ctx} {b : Ty} {r : Ren Γ Δ} {σ τ : List (Option Unit)} (h : Goes r σ τ) (d : Option Unit) : Goes (r.lift (b := b)) (d :: σ) (d :: τ)
  | _, .here => rfl
  | _, .there x => h x

theorem Goes.skip {Γ : Ctx} {b : Ty} {σ : List (Option Unit)} {d : Option Unit} : Goes (Ren.skip (Γ := Γ) (b := b)) σ (d :: σ) := fun _ => rfl

theorem sum_rename {Γ : Ctx} {c : Ty} (e : Tm Γ c) (σ : List (Option Unit)) : ∀ {Δ : Ctx} {r : Ren Γ Δ} {τ : List (Option Unit)}, Goes r σ τ → sum marks τ (e.rename r) = sum marks σ e := by
  fun_induction sum marks σ e with
  | case1 _ _ σ x => exact fun h => h x
  | case2 => exact fun _ => rfl
  | case3 _ σ e ih => intro _ _ _ h; simp only [Tm.rename, sum, ih h]
  | case4 _ σ e z d d' hd' hd ih ih' => intro _ _ _ h; simp only [Tm.rename, Ren.lift, sum, ih h, ih' h, hd, hd']
  | case5 _ σ e z hn ih ih' =>
    intro _ _ _ h
    simp only [Tm.rename, Ren.lift, sum, ih h, ih' h]
  | case6 _ _ _ σ e body ih ih' => intro _ _ _ h; simp only [Tm.rename, sum, ih h]; exact ih' (h.lift _)
  | case7 _ _ σ e h1 h2 h3 h4 h5 =>
    intro _ r τ h
    cases e with
    | var x => exact (h1 _ rfl).elim
    | nzero => exact (h2 rfl HEq.rfl).elim
    | succ e => exact (h3 _ rfl HEq.rfl).elim
    | let_ e body => exact (h5 _ _ _ rfl).elim
    | recNat e z f =>
      cases f with
      | succ f => cases f with
        | var x => cases x with
          | here => exact (h4 _ _ rfl HEq.rfl).elim
          | there x => rfl
        | _ => simp only [Tm.rename, sum]
      | _ => simp only [Tm.rename, sum]
    | _ => simp only [Tm.rename, sum]

theorem could_rename {Γ : Ctx} {c : Ty} (e : Tm Γ c) (σ : List (Option Unit)) : ∀ {Δ : Ctx} {r : Ren Γ Δ} {τ : List (Option Unit)}, Goes r σ τ → could τ (e.rename r) = could σ e := by
  fun_induction could σ e with
  | case1 => exact fun _ => by simp only [Tm.rename, could]
  | case2 _ _ σ _ e body ih1 ih2 => intro _ _ _ h; simp only [Tm.rename, could, ih1 h]; exact ih2 (h.lift _)
  | case3 _ _ σ r ts k e ih =>
    intro _ _ _ h
    simp only [Tm.rename, could, ih h, List.all_map, Function.comp_def, h _]
  | case4 _ _ σ e h1 h2 h3 =>
    intro _ r τ h
    have hs := congrArg Option.isSome (sum_rename e σ h)
    cases e with
    | free => exact (h1 rfl).elim
    | let_ e body => exact (h2 _ _ _ rfl).elim
    | guard c e => cases c with
      | atom r ts k => exact (h3 _ _ _ _ rfl).elim
      | _ => simpa only [Tm.rename, could] using hs
    | _ => simpa only [Tm.rename, could] using hs

/-- `could` says no more of the query after the move than before it. -/
theorem over_could {Γ : Ctx} {a b : Ty} (e : Tm Γ b) (body : Tm (b :: Γ) a) : ∀ {σ : List (Option Unit)}, could σ (over e body) = true → could σ (.let_ e body) = true := by
  fun_induction over e body with
  | case1 _ _ c e e' body ih =>
    intro σ h
    have h := ih (σ := mark (could σ e) :: σ) h
    unfold could at h
    rw [could_rename body _ (Goes.lift (Goes.skip (d := mark (could σ e))) _)] at h
    unfold could
    exact h
  | case2 _ _ c e body ih =>
    intro σ h
    cases c with
    | atom r ts k =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      have h2 := ih h2
      unfold could at h2 ⊢
      rwa [show could σ (.guard (.atom r ts k) e) = could σ e by rw [could, h1, Bool.true_and]]
    | _ => cases h
  | case3 => intro σ h; cases h
  | case4 => exact id

theorem front_could {Γ : Ctx} {a : Ty} (e : Tm Γ a) : ∀ {σ : List (Option Unit)}, could σ (front e) = true → could σ e = true := by
  fun_induction front e with
  | case1 _ _ _ e body _ h1 h2 =>
    intro σ h
    have h := over_could _ _ h
    unfold could at h ⊢
    exact could_mono body _ (Less.refl.cons (by rw [isSome_mark, isSome_mark]; exact h1)) (h2 h)
  | case2 _ _ _ e body _ ih => intro σ h; unfold could at h ⊢; exact ih h
  | case3 _ _ c e ih =>
    intro σ h
    cases c with
    | atom r ts k =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨h1, ih h2⟩
    | _ => cases h
  | case4 => intro σ h; cases h
  | case5 => exact id

/-- **If the reader reads an alternative after the move, `could` has said yes.** So where it says no, a second reading leaves the alternative unread, and may be left out. -/
theorem read_could {Γ : Ctx} {a : Ty} {n g : Nat} {σ : List (Option Lin)} {acc : List Con} {e : Tm Γ a} {p : M163Plan.Plan} (h : plan n g σ acc (front e) = some p) : could (seen σ) e = true :=
  front_could e (plan_could h)

end Cleap.Bridge.M217Quick
