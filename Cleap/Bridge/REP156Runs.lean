import Cleap.Bridge.REP156Pairs
import Cleap.Bridge.REP76Agree
import Cleap.Std.ProdProj

/-!
# Cleap.Bridge.REP156Runs: agreement of a generated query with its text, and what a run then says (step REP156, an experiment)

doc/TASK-LEAN-AFTER-1314.md, "REP156"; doc/DESIGN.md D12, D23, D24, Q22; doc/reports/REPORT-REP156.md.

* **`Follows q b`**: the generated program `q` is the term `Query.run b` of a query with a text, at every fuel and under every
  supply. So it has the same unknowns, projections, equalities and labels. The rules in `Follow` prove it, one for each
  constructor.
* **Two fuels.** The generator's fuel cuts nothing from 1 on (`meaning_paid`). The fuel of the text (`REP144.fueled`) cuts nothing
  from its depth on. **`fuels_agree`**: then both say the same for every assignment. `fuels_any`: at other fuels one of them may
  say `cut`, and no more than that.
* `setting`: the premises of steps REP96 and REP114 for the generated program itself, with the counts of its text.
* **`never_query`**, `dead`, `dead_mass`, `dead_full`: the failures of the generated program are the paths of its text. A cut isn't
  one.
* **`queryInterval`**, `left_open`: the client. What stays open are values that the run hasn't counted.

**No command, rule or table reads this module.**
-/

namespace Cleap.REP156

open KicsLean Cleap.REP51 Cleap.REP59 Cleap.REP69 Cleap.REP107 Cleap.REP123
open Cleap.REP31 (bit Settled reads_of_settled)
open Cleap.REP37 (val val_coherent)
open Cleap.REP41 (Ty Val Var Env Kind)
open Cleap.REP76 (IsTest Match Own ensure_ref)
open Cleap.REP77 (Ctx Src Locs world top decode)
open Cleap.REP96 (Setting refer)
open Cleap.REP114 (Interval)
open Cleap.REP144 (gives depth fueled failures)

/-! ## Agreement -/

/-- The generator's term for a place: an unknown, or a projection of an unknown pair. -/
def Place.term {Γ : Ctx} (L : Locs Γ) : Place Γ → Own
  | .bit x => .hole (L x)
  | .fst x => .choice (L x) [2] fun _ => .hole (.arg 0 (L x))
  | .snd x => .choice (L x) [2] fun _ => .hole (.arg 1 (L x))

/-- **A generated expression is the term of a query**, with the labels from `k` on. -/
def Follow (n : Nat) (s : Supply) {Γ : Ctx} (L : Locs Γ) (q : Query Γ) (t : Own) (k : Nat) : Prop :=
  t.toRef = q.run (Supply.idAt · s) (decide (0 < n)) L k

/-- What a derived match on a pair does with an unknown pair: it asks for the constructor, or cuts without fuel. -/
def IsSplit (M : Nat → (Own → Own → Own) → Prod.L Own Own → Own) : Prop :=
  ∀ n f i, M n f (.hole i) = .choice i [2] fun
    | 0 => bif decide (0 < n) then f (.hole (.arg 0 i)) (.hole (.arg 1 i)) else .cut
    | _ + 1 => .fail

namespace Follow

variable {n : Nat} {s : Supply} {Γ : Ctx} {L : Locs Γ} {k : Nat}

theorem ret (b : Bool) : Follow n s L (.ret b) (bif b then .true else .false) k := by cases b <;> rfl
theorem fail : Follow n s L .fail .fail k := rfl

theorem test_place (n : Nat) (t f : Ref) (a : Place Γ) : REP31.test t f n (a.term L).toRef =
    under L a (.choice (a.loc L) [0, 0] fun
      | 0 => paid (decide (0 < n)) f
      | 1 => paid (decide (0 < n)) t
      | _ + 2 => .fail) := by
  have e : ∀ i : ID, REP31.test t f n (.hole i) = .choice i [0, 0] fun
      | 0 => paid (decide (0 < n)) f
      | 1 => paid (decide (0 < n)) t
      | _ + 2 => .fail := fun i => by
    cases n with
    | zero => exact congrArg (KicsLean.Bool.L.choice i [0, 0]) (funext fun | 0 => rfl | 1 => rfl | _ + 2 => rfl)
    | succ n => exact congrArg (KicsLean.Bool.L.choice i [0, 0]) (funext fun
      | 0 => by cases n <;> rfl
      | 1 => by cases n <;> rfl
      | _ + 2 => rfl)
  cases a with
  | bit x => exact e _
  | fst x | snd x => refine Eq.trans ?_ (congrArg (fun t => KicsLean.Bool.L.choice (L x) [2] fun _ => t) (e _)); cases n <;> rfl

/-- **A match on a bit**: the branch for `false` has the first labels. -/
theorem test {M : Match} (hM : IsTest M) {a : Place Γ} {f t : Unit → Own} {qf qt : Query Γ}
    (hf : Follow n s L qf (f ()) k) (ht : Follow n s L qt (t ()) (qf.next k)) :
    Follow n s L (.test a qt qf) (M n f t (a.term L)) k := by
  unfold Follow at *; rw [hM, test_place, hf, ht]; rfl

/-- `match a with | true => t | false => f` as `a &> t`. -/
theorem ensure {a : Place Γ} {t : Own} {q : Query Γ} (h : Follow n s L q t k) :
    Follow n s L (.test a q .fail) (ensure.L n (a.term L).toRef t) k := by
  unfold Follow at *; rw [ensure_ref, h, REP31.ensure_eq, test_place]; rfl

theorem split {M : Nat → (Own → Own → Own) → Prod.L Own Own → Own} (hM : IsSplit M) {x : Var Γ pairTy} {f : Own → Own → Own}
    {q : Query (bitTy :: bitTy :: Γ)} (h : Follow n s (inner L x) q (f (.hole (.arg 0 (L x))) (.hole (.arg 1 (L x)))) k) :
    Follow n s L (.split x q) (M n f (.hole (L x))) k := by
  unfold Follow at *
  rw [hM]
  refine congrArg (KicsLean.Bool.L.choice (L x) [2]) (funext fun
    | 0 => ?_
    | _ + 1 => rfl)
  show _root_.Bool.L.toRef (bif _ then _ else _) = paid _ _
  rw [← h]
  cases decide (0 < n) <;> rfl

theorem is {a : Place Γ} {b : Bool} {t : Own} {q : Query Γ} (h : Follow n s L q t (k + 1)) :
    Follow n s L (.is a b q)
      (ensure.L n (_root_.Bool.L.ofRef (unify (Supply.site k s) (a.term L) (bif b then .true else .false))).toRef t) k := by
  unfold Follow at *
  rw [ensure_ref, h, _root_.Bool.L.toRef_ofRef]
  cases a <;> cases b <;> cases n <;> rfl

theorem same {a b : Place Γ} {t : Own} {q : Query Γ} (h : Follow n s L q t (k + 1)) :
    Follow n s L (.same a b q)
      (ensure.L n (_root_.Bool.L.ofRef (unify (Supply.site k s) (a.term L) (b.term L))).toRef t) k := by
  unfold Follow at *
  rw [ensure_ref, h, _root_.Bool.L.toRef_ofRef]
  simp only [Query.run]
  generalize Query.run (Supply.idAt · s) (decide (0 < n)) q L (k + 1) = r
  have e : ∀ i j : ID, KicsLean.ensure.L n (unify (Supply.site k s) (KicsLean.Bool.L.hole i) (KicsLean.Bool.L.hole j)) r =
      if i = j then r else .guard (Supply.idAt k s) (.bind [(i, .alias j)]) r := fun i j => by
    rw [show unify (Supply.site k s) (KicsLean.Bool.L.hole i) (KicsLean.Bool.L.hole j) = if i = j then
      unify.done (Supply.idAt k s) [] else unify.done (Supply.idAt k s) [(i, .alias j)] from rfl]
    split <;> cases n <;> rfl
  have one : ∀ (i : ID) (u : Ref), KicsLean.ensure.L n (.choice i [2] fun _ => u) r = .choice i [2] fun _ => KicsLean.ensure.L n u r :=
    fun i u => by cases n <;> rfl
  cases a with
  | bit x => cases b with
    | bit y => exact e _ _
    | fst y | snd y => exact (one _ _).trans (congrArg (fun u => KicsLean.Bool.L.choice (L y) [2] fun _ => u) (e _ _))
  | fst x | snd x =>
    refine (one _ _).trans (congrArg (fun u => KicsLean.Bool.L.choice (L x) [2] fun _ => u) ?_)
    cases b with
    | bit y => exact e _ _
    | fst y | snd y =>
      refine (one _ _).trans (congrArg (fun u => KicsLean.Bool.L.choice (L y) [2] fun _ => u) ?_)
      first
        | exact e (.arg 0 (L x)) (.arg 0 (L y))
        | exact e (.arg 0 (L x)) (.arg 1 (L y))
        | exact e (.arg 1 (L x)) (.arg 0 (L y))
        | exact e (.arg 1 (L x)) (.arg 1 (L y))

end Follow
/-- The unknowns of a generated query, in their order. -/
def tops {Γ : Ctx} (s : Supply) : Locs Γ := fun x => Supply.idAt x.idx s

/-- **The generated program has the text `b.src`**: at each fuel and under each supply it is the term of the query `b`, so the
same unknowns, projections, equalities and labels in the same places. -/
def Follows {Γ : Ctx} (q : Program Own) (b : Query Γ) : Prop :=
  ∀ n s, Follow n s (tops s) b (q n s) Γ.length

/-! ## The premises about runs -/

section Runs

variable {Γ : Ctx} {q : Program Own} {b : Query Γ} (h : Follows q b)

/-- **The generated program**, whose fuel refines it. -/
def generated : Refining Ref := ⟨refer q, fun {n m} s hnm => by
  show KicsLean.Bool.L.Approx (q n s).toRef (q m s).toRef
  rw [h n s, h m s]
  match n, m with
  | 0, 0 => exact approx_refl _
  | 0, _ + 1 => exact run_approx b _ _
  | _ + 1, _ + 1 => exact approx_refl _⟩

theorem tops_type {t : Ty .type} (x : Var Γ t) : typeAt (world 0 Γ) [] (tops Supply.root x) = some t := by
  have := REP77.world_root 0 x
  rw [Nat.zero_add] at this; exact this

theorem tops_gives (x : Point (world 0 Γ)) : REP77.Gives (val (assign x)) (tops Supply.root) (decode Γ 0 x) := fun y => by
  have : val (assign x) (.prog [0 + y.idx]) = _ := REP77.top_gives 0 x y
  rw [Nat.zero_add] at this; exact this

theorem generated_typed (n : Nat) : Typed (world 0 Γ) ((generated h).run n Supply.root) := by
  show Typed _ (q n Supply.root).toRef
  rw [h n]
  exact .of_within (REP77.world_nodup Γ 0) (run_within _ b _ tops_type) (run_good _ b _ fun _ => trivial)

/-- **What the generated program gives for an assignment**: what the text says, or `cut` at fuel 0. -/
theorem meaning_query (n : Nat) (x : Point (world 0 Γ)) :
    meaning (generated h) n x = Sem.ofOption (gives b.src x) ∨ n = 0 ∧ meaning (generated h) n x = .cut := by
  show Semantics.sem _ (q n Supply.root).toRef = _ ∨ _ ∧ Semantics.sem _ (q n Supply.root).toRef = _
  rw [h n, show gives b.src x = b.eval (decode Γ 0 x) from src_eval b _]
  refine (run_sem (val_coherent _) _ b _ (tops_gives x)).imp_right fun ⟨h₁, h₂⟩ => ⟨?_, h₂⟩
  exact Nat.eq_zero_of_not_pos (of_decide_eq_false h₁)

/-- **From fuel 1 on nothing is cut.** -/
theorem meaning_paid {n : Nat} (hn : 0 < n) (x : Point (world 0 Γ)) :
    meaning (generated h) n x = Sem.ofOption (gives b.src x) :=
  (meaning_query h n x).resolve_right fun e => absurd e.1 (Nat.ne_of_gt hn)

/-- **The two fuels.** The generator's is enough from 1 on, and that of the text from its depth on. Then they agree. -/
theorem fuels_agree {n m : Nat} (hn : 0 < n) (hm : depth b.src ≤ m) (x : Point (world 0 Γ)) :
    meaning (generated h) n x = meaning (fueled b.src) m x :=
  (meaning_paid h hn x).trans (REP144.cut_left b.src hm x).symm

/-- At any other fuels one of the two may say `cut`, and nothing else can happen. -/
theorem fuels_any (n m : Nat) (x : Point (world 0 Γ)) : meaning (generated h) n x = meaning (fueled b.src) m x ∨
    meaning (generated h) n x = .cut ∨ meaning (fueled b.src) m x = .cut := by
  rcases meaning_query h n x with h₁ | h₁
  · rcases REP144.meaning_text b.src m x with h₂ | h₂
    · exact .inr (.inr h₂)
    · exact .inl (h₁.trans h₂.symm)
  · exact .inr (.inl h₁.2)

/-- **The counts of the generated program are those of the text.** -/
theorem valued_paid {n : Nat} (hn : 0 < n) (v : Bool) :
    REP51.valued (world 0 Γ) ((generated h).run n Supply.root) v = b.src.ways v := by
  rw [← b.src.valued v]
  refine congrArg (List.countP · _) (funext fun x => ?_)
  rw [REP144.term_text]
  exact congrArg (fun s => decide (s = Sem.value v)) (meaning_paid h hn x)

/-- **The premises of steps REP96 and REP114 for the generated program**, with the counts of its text. -/
theorem setting : Setting (world 0 Γ) bit (generated h) b.src.ways where
  typed := generated_typed h
  reads n budget := by
    refine reads_of_settled (t := (generated h).run n Supply.root) ?_ budget
    show Settled (q n Supply.root).toRef
    rw [h n]; exact run_settled _ b _ _
  reached n := ⟨n + 1, Nat.le_succ n, valued_paid h (Nat.succ_pos n)⟩

/-! ## The failures -/

/-- **An assignment never gives a value exactly if the text fails there.** So a cut isn't a failure. -/
theorem never_query (x : Point (world 0 Γ)) : Never (world 0 Γ) (generated h) x ↔ gives b.src x = none := by
  constructor
  · intro hx
    cases e : gives b.src x with
    | none => rfl
    | some v => exact absurd ((meaning_paid h Nat.one_pos x).trans (by rw [e]; rfl)) (hx 1 v)
  · intro e
    refine never_later 1 fun m hm v hv => ?_
    rw [meaning_paid h hm, e] at hv; cases hv

/-- **The failures of the generated program**, by the paths of its text. -/
def dead : Dead (world 0 Γ) (generated h) := failing (failures b.src) fun D hD x hx =>
  (never_query h x).mpr ((REP144.failures_iff b.src x).mp (List.any_eq_true.mpr ⟨D, hD, hx⟩))

/-- Their number is a sum of products, the same for the program and for the text. -/
theorem dead_mass : (dead h).mass = REP59.mass (world 0 Γ) (failures b.src) := REP144.dead_mass b.src

theorem dead_full (F : Dead (world 0 Γ) (generated h)) (x : Point (world 0 Γ)) (hx : F.has x = true) : (dead h).has x = true :=
  (REP144.failures_iff b.src x).mpr ((never_query h x).mp (F.never x hx))

/-- **The client**: what a run of the generated program has counted, with the failures of the text. -/
def queryInterval (n budget : Nat) : Interval b.src.ways :=
  narrow (setting h) (dead h) (REP114.lower_count (setting h) n budget) _ (dead_mass h)

/-- What a run has counted. -/
abbrev counted (n budget : Nat) : Bool → Nat := (count (world 0 Γ) bit (generated h).run n budget).low

/-- **What stays open are values that the run hasn't counted.** -/
theorem left_open (n budget : Nat) : REP114.unknown (dead h) (counted h n budget) =
    (b.src.ways true - counted h n budget true) + (b.src.ways false - counted h n budget false) := by
  have := REP144.dead_books b.src
  have : (dead h).mass = (REP144.dead b.src).mass := rfl
  have := REP114.lower_count (setting h) n budget true
  have := REP114.lower_count (setting h) n budget false
  unfold REP114.unknown counted; omega

end Runs

end Cleap.REP156
