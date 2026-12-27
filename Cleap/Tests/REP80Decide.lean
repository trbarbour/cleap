import Cleap.Bridge.REP80Programs
import Cleap.Tests.REP70Reruns

/-!
# Cleap.Tests.REP80Decide: do nine tests decide two fields? (step REP80)

doc/TASK-LEAN-AFTER-867.md; results in doc/reports/REPORT-REP80.md. Step REP70 left a question open: a client may run
the piece twice, and of the 34 tests with at most two runs at least nine are needed. Do the nine of its list decide?

* **`nine_decide`**: yes, for every client of either kind, if `x₂` needs no choice at the start, or some run of `x₁`
  leaves a choice in it (`Leaves₂`). The two programs may have different environments.
* `all_decide`: agreement in all 34 is agreement for every client, without a condition.
* **`Remaining`**: what is open, and `remaining_iff`: nine tests decide exactly if it holds. In it one environment is
  left, and `x₂` waits at the start, but never after a run of `x₁`.
* `needed`: none of the nine tests can be left out, also where the theorem applies.
-/

namespace Cleap.Tests.REP80Decide

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.Uses
open Cleap.Trace.Obs.FieldsEnv (order)
open Cleap.Trace.Obs.FieldsEnv.Nine (Leaves₂ Dem word twice one_env on_same rerun_agree twice_agree up)
open Cleap.Tests.TraceCount (Bit Bits)
open Cleap.Tests.REP27Env (Piece x₁ x₂ toss thenDo waits oneCoin c)
open Cleap.Tests.REP70Two (f₁ f₂ six_decide both_in orders_alone showsSecond showsThird coins c₀)
open Cleap.Tests.REP70Reruns

/-! ## The tests are those of step REP70 -/

theorem same_twice {d d' : Tm [] Bits} {e e' : Piece} {w : Word} : Same d d' e e' w ↔ FieldsEnv.Nine.Same d d' e e' w :=
  Iff.rfl

theorem nine_words : FieldsEnv.Nine.nine.map (word [false, true]) = nine := by decide

/-- With one run, they are the orders of step REP70. -/
theorem same_on {d d' : Tm [] Bits} {e e' : Piece} (g : REP70Two.Asks) : Same d d' e e' (g.map up) ↔ On d d' e e' g :=
  (on_same g).symm

/-! ## Nine tests decide -/

section Nine

variable {d d' : Tm [] Bits} {e e' : Piece}

/-- The environments agree, for every client. -/
theorem same_env (h : ∀ w ∈ nine, Same d d' e e' w) : SameEnv d d' := by
  have on := fun (g : REP70Two.Asks) (hg : g.map up ∈ nine) => (same_on g).mp (h _ hg)
  have key : ∀ g : List (Leaf Bits), g.Nodup → g ≠ [] → On d d' e e' (g.map FieldsEnv.field) := fun g hn hne => ?_
  · exact fun {b} => sameEnv_on.mpr key
  have hg := orders_alone g hn hne
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact on [REP70Two.a] (by decide)
  · exact on [REP70Two.b] (by decide)
  · exact on [REP70Two.a, REP70Two.b] (by decide)
  · intro ks
    rw [FieldsEnv.both_env, FieldsEnv.both_env]
    refine order_from_result both_in.1 both_in.2 (fun ks => ?_) (on [REP70Two.b, REP70Two.a, REP70Two.y] (by decide)) ks
    have := on [REP70Two.a, REP70Two.b] (by decide) ks
    change LikeLog _ _ (demands ([f₁, f₂].map FieldsEnv.field) _ [] ks) (demands ([f₁, f₂].map FieldsEnv.field) _ [] ks)
      at this
    rwa [FieldsEnv.both_env, FieldsEnv.both_env] at this

/-- **The second piece moves to the first environment**, for the six tests with a run. -/
theorem in_one (h : ∀ w ∈ nine, Same d d' e e' w) : ∀ ds ∈ FieldsEnv.Nine.nine, .res ∈ ds →
    Same d d e e' (word [false, true] ds) := by
  have env : SameEnv d d' := same_env h
  have on := fun (g : REP70Two.Asks) (hg : g.map up ∈ nine) => (same_on g).mp (h _ hg)
  have one := fun (o : List (Leaf Bits) × List (Leaf Bits)) (ho : (order o.1 o.2).map up ∈ nine) =>
    (same_on (order o.1 o.2)).mpr ((on_asks o).mp ((common_shared env _).mp ((on_asks o).mpr (on _ ho))))
  unfold FieldsEnv.Nine.nine
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) hr
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact one ([f₂, f₁], []) (by decide)
  · exact one ([f₁], []) (by decide)
  · exact one ([f₁], [f₂]) (by decide)
  · exact one ([f₂], [f₁]) (by decide)
  · exact one ([], [f₁, f₂]) (by decide)
  · exact rerun_agree.mp ((common_code env _).mp (rerun_agree.mpr (h [r, s] (by decide))))

/-- **With `y` and `2y` in one environment, the nine tests decide**: they are then the ten of step REP70 and more. -/
theorem decide_of (h : ∀ w ∈ nine, Same d d' e e' w) (hy : Same d d e e' [r]) (hby : Same d d e e' [b, r]) :
    Same₂ d d' e e' := by
  have env : SameEnv d d' := same_env h
  have back := fun (o : List (Leaf Bits) × List (Leaf Bits)) (ho : Same d d e e' ((order o.1 o.2).map up)) =>
    (on_asks o).mp ((common_shared env _).mpr ((on_asks o).mpr ((same_on (order o.1 o.2)).mp ho)))
  have h₁ : On d d' e e' [REP70Two.y] := back ([], []) hy
  have h₂ : On d d' e e' [REP70Two.b, REP70Two.y] := back ([f₂], []) hby
  have on := fun (g : REP70Two.Asks) (hg : g.map up ∈ nine) => (same_on g).mp (h _ hg)
  refine six_decide false (t := [[f₁, f₂]]) (by decide) d d' e e' fun w hw => ?_
  have cases : ∀ w ∈ REP70Two.six false [[f₁, f₂]], w.map up ∈ nine ∨ w = [REP70Two.y] ∨
      w = [REP70Two.b, REP70Two.y] := by decide
  rcases cases w hw with hw | rfl | rfl
  · exact on w hw
  · exact h₁
  · exact h₂

/-- **Nine tests decide every client of either kind**, if `x₂` needs no choice at the start, or some run of `x₁` leaves
a choice in it. Among them are the nine that step REP70 names, and no fewer than nine of the 34 decide. -/
theorem nine_decide (hl : Leaves₂ d) (h : ∀ w ∈ nine, Same d d' e e' w) : Same₂ d d' e e' :=
  have ⟨hy, hby⟩ := one_env hl (in_one h)
  decide_of h hy hby

/-- **Programs that no client tells apart agree in every test with two runs**, so in all 34. -/
theorem catalogue (h : Same₂ d d' e e') {w : Word} (hw : w ≠ []) : Same d d' e e' w := by
  match w, hw with
  | l :: ls, _ =>
    exact same_client.mp ((twice_agree d e (tup l ls)).trans ((h.2 _).trans (twice_agree d' e' (tup l ls)).symm))

/-- **Agreement in all 34 is agreement for every client**, without a condition. The ten tests of step REP70 are among
the 34: one run of the piece is a shared result that is used once. -/
theorem all_decide : (∀ w ∈ candidates, Same d d' e e' w) ↔ Same₂ d d' e e' := by
  have ten : ∀ g ∈ REP70Two.six false [[f₁, f₂]], g.map up ∈ candidates := by decide +kernel
  have some : ∀ w ∈ candidates, w ≠ [] := by decide +kernel
  exact ⟨fun h => six_decide false (by decide) d d' e e' fun g hg => (same_on g).mp (h _ (ten g hg)),
    fun h w hw => catalogue h (some w hw)⟩

/-- With the condition, the nine say the same as all 34. -/
theorem nine_all (hl : Leaves₂ d) : (∀ w ∈ nine, Same d d' e e' w) ↔ ∀ w ∈ candidates, Same d d' e e' w :=
  ⟨fun h => all_decide.mpr (nine_decide hl h),
    fun h w hw => h w ((by decide +kernel : ∀ w ∈ nine, w ∈ candidates) w hw)⟩

end Nine

/-! ## What is left -/

/-- **The remaining lemma.** One environment, in which `x₂` waits at the start and never after a run of `x₁`. If two
pieces agree in the six tests with a run, they agree in `y` and in `2y`. -/
def Remaining : Prop := ∀ (d : Tm [] Bits) (e e' : Piece), ¬ Leaves₂ d →
  (∀ ds ∈ FieldsEnv.Nine.nine, .res ∈ ds → Same d d e e' (word [false, true] ds)) →
  Same d d e e' [r] ∧ Same d d e e' [b, r]

/-- **Nine tests decide, without a condition, exactly if the remaining lemma holds.** -/
theorem remaining_iff : Remaining ↔
    ∀ (d d' : Tm [] Bits) (e e' : Piece), (∀ w ∈ nine, Same d d' e e' w) → Same₂ d d' e e' := by
  constructor
  · intro rem d d' e e' h
    have i := in_one h
    have both : Same d d e e' [r] ∧ Same d d e e' [b, r] := by
      refine Decidable.byContradiction (dec := ?_) fun hn => ?_
      · exact @instDecidableAnd _ _ (decidable_of_iff _ same_iff) (decidable_of_iff _ same_iff)
      · exact hn (rem d e e' (fun hl => hn (one_env hl i)) i)
    exact decide_of h both.1 both.2
  · intro all d e e' _ h
    have h' : ∀ w ∈ nine, Same d d e e' w := by
      rw [← nine_words]
      intro w hw
      obtain ⟨ds, hds, rfl⟩ := List.mem_map.mp hw
      by_cases hr : Dem.res ∈ ds
      · exact h ds hds hr
      · have : ds = [.fld false] ∨ ds = [.fld true] ∨ ds = [.fld false, .fld true] := by revert ds; decide
        have fields : ∀ g : List (Leaf Bits), g.Nodup → g ≠ [] → On d d e e' (g.map FieldsEnv.field) :=
          sameEnv_on.mp fun _ _ => rfl
        rcases this with rfl | rfl | rfl
        · exact (same_on [REP70Two.a]).mpr (fields [f₁] (by decide) nofun)
        · exact (same_on [REP70Two.b]).mpr (fields [f₂] (by decide) nofun)
        · exact (same_on [REP70Two.a, REP70Two.b]).mpr (fields [f₁, f₂] (by decide) nofun)
    exact ⟨catalogue (all d d e e' h') nofun, catalogue (all d d e e' h') nofun⟩

/-! ## Examples -/

/-- Two coins; and two coins that show nothing. After `x₁`, `x₂` still waits. -/
abbrev apart : Tm [] Bits := .pair toss toss
abbrev blind : Tm [] Bits := .pair (waits toss) (waits toss)

theorem leaves_apart : Leaves₂ apart := .inr ⟨[true], _, _, _, rfl, rfl⟩
theorem leaves_blind : Leaves₂ blind := .inr ⟨[true], _, _, _, rfl, rfl⟩

/-- `x₂` needs no choice at all. -/
example : Leaves₂ (.pair toss (.lit false)) := .inl nofun

/-- **The first run touches both fields**, in either piece, and the second one tosses a coin of its own in between. The
nine tests agree, so no client tells the pieces apart. -/
def both₁ : Piece := thenDo x₁ (.ite toss x₂ x₂)
def both₂ : Piece := thenDo x₁ (.ite toss (thenDo x₁ x₂) (.ite x₂ (.lit false) (.lit true)))

theorem touching : Same₂ apart apart both₁ both₂ :=
  nine_decide leaves_apart fun w hw =>
    same_iff.mp ((by decide +kernel : ∀ w ∈ nine, same apart apart both₁ both₂ w = true) w hw)

/-- Only the test `w` of the nine tells the programs apart. -/
def onlyOne (w : Word) (d d' : Tm [] Bits) (e e' : Piece) : Bool :=
  nine.all fun v => same d d' e e' v == !decide (v = w)

theorem only {w : Word} {d d' : Tm [] Bits} {e e' : Piece} (hw : w ∈ nine) (hl : Leaves₂ d)
    (h : onlyOne w d d' e e' = true) :
    ∃ (d d' : Tm [] Bits) (e e' : Piece), Leaves₂ d ∧ (∀ v ∈ nine, v ≠ w → Same d d' e e' v) ∧ ¬ Same₂ d d' e e' := by
  have h : ∀ v ∈ nine, (Same d d' e e' v ↔ v ≠ w) := fun v hv => by
    rw [← same_iff, eq_of_beq (List.all_eq_true.mp h v hv), Bool.not_eq_true', decide_eq_false_iff_not]
  have hn : w ≠ [] := (by decide : ∀ w ∈ nine, w ≠ []) w hw
  exact ⟨d, d', e, e', hl, fun v hv hne => (h v hv).mpr hne, fun g => (h w hw).mp (catalogue g hn) rfl⟩

/-- **None of the nine can be left out**, also where the theorem applies. Each time two programs agree in the other
eight tests, and a client tells them apart. For `21y`, `x₂` has a coin of its own beside the one of step REP70. -/
theorem needed : ∀ w ∈ nine, ∃ (d d' : Tm [] Bits) (e e' : Piece), Leaves₂ d ∧
    (∀ v ∈ nine, v ≠ w → Same d d' e e' v) ∧ ¬ Same₂ d d' e e' := by
  have cases : ∀ w ∈ nine, w = [a] ∨ w = [b] ∨ w = [a, b] ∨ w = [b, a, r] ∨ w = [a, r] ∨ w = [a, r, b] ∨
      w = [b, r, a] ∨ w = [r, a, b] ∨ w = [r, s] := by decide
  intro w hm
  rcases cases w hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact only (d := .letS toss (.pair (.lit true) (waits c))) (d' := .letS toss (.pair (waits c) (waits c)))
      (e := waits x₂) (e' := waits x₂) (by decide) (.inr ⟨[], _, _, _, rfl, rfl⟩) (by decide +kernel)
  · exact only (d := .letS toss (.pair (waits c) (.lit true))) (d' := .letS toss (.pair (waits c) (waits c)))
      (e := waits x₁) (e' := waits x₁) (by decide) (.inl nofun) (by decide +kernel)
  · exact only (d := coins (waits c₀) showsSecond) (d' := coins (waits c₀) showsThird)
      (e := thenDo x₁ (thenDo toss x₂)) (e' := thenDo x₁ (thenDo x₂ (thenDo toss x₂))) (by decide)
      (.inr ⟨[true], _, _, _, rfl, rfl⟩) (by decide +kernel)
  · exact only (d := coins showsSecond (thenDo c₀ (waits toss))) (d' := coins showsThird (thenDo c₀ (waits toss)))
      (e := thenDo x₂ (thenDo toss x₁)) (e' := thenDo x₂ (thenDo x₁ (thenDo toss x₁))) (by decide)
      (.inr ⟨[true, true, true], _, _, _, rfl, rfl⟩) (by decide +kernel)
  · exact only (d := blind) (d' := blind) (e := x₁) (e' := x₂) (by decide) leaves_blind (by decide +kernel)
  · exact only (d := .pair (waits toss) toss) (d' := .pair (waits toss) toss)
      (e := thenDo x₁ (thenDo x₂ (thenDo toss (.lit false)))) (e' := thenDo toss (thenDo x₂ (thenDo x₁ (.lit false))))
      (by decide) (.inr ⟨[true], _, _, _, rfl, rfl⟩) (by decide +kernel)
  · exact only (d := .pair toss (waits toss)) (d' := .pair toss (waits toss))
      (e := thenDo x₂ (thenDo x₁ (thenDo toss (.lit false)))) (e' := thenDo toss (thenDo x₁ (thenDo x₂ (.lit false))))
      (by decide) (.inr ⟨[true], _, _, _, rfl, rfl⟩) (by decide +kernel)
  · exact only (d := apart) (d' := apart) (e := thenDo x₁ (thenDo x₂ (.lit false)))
      (e' := thenDo x₂ (thenDo x₁ (.lit false))) (by decide) leaves_apart (by decide +kernel)
  · exact only (d := apart) (d' := apart) (e := .lit false) (e' := thenDo x₁ (.lit false)) (by decide) leaves_apart
      (by decide +kernel)

/-- **An environment outside of the theorem**: both fields show one coin. `x₁` settles `x₂`, which waits at first. -/
theorem not_leaves : ¬ Leaves₂ (oneCoin c c) := by
  rintro (h | ⟨ks, v, D, i, h, hi⟩)
  · exact h _ rfl
  · match ks, h with
    | false :: ks, h => cases h; cases hi
    | true :: ks, h => cases h; cases hi

/-- info: 'Cleap.Tests.REP80Decide.nine_decide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nine_decide
/-- info: 'Cleap.Tests.REP80Decide.all_decide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms all_decide
/-- info: 'Cleap.Tests.REP80Decide.remaining_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms remaining_iff
/-- info: 'Cleap.Tests.REP80Decide.needed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms needed

end Cleap.Tests.REP80Decide
