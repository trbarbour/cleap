import Audit.Registration
import Cleap.Bridge.AddRefRec
import Cleap.Bridge.E8Rollback
import Cleap.Bridge.GraphGenPair
import Cleap.Tests.Basic

/-!
# Cleap.Bridge.A7Tests: the tests of step A7

doc/TASK-A7.md: a branch that ignores its predecessor, and a match of three alternatives. The rules
are in `Cleap.Bridge.A7Rules`, the matchers' evidence in `Cleap.Bridge.A7Case`.

* **H1, H3.** Both halves through the public commands, and a graph for each row.
* **H2.** `A7Rules.three_iff`, used on a term the reader gives.
* **T1** (Z4). `succ failed` under a branch that ignores the predecessor and one that needs it, for
  each row: by theorem and by a run.
* **T2.** A source term that inspects the predecessor agrees on total numbers and differs on
  `succ failed`.
* **T3.** Matchers that pass the wrong field, or select the wrong alternative: refused.
* **T4** (Z5). Shadowing, a repeated match on the outer variable, the scrutinee returned from each
  branch, a user's match on the predecessor.
* **Z6.** A mismatch names the alternative. **Z7.** The refusals that remain name their shape.
-/

open Cleap.Std (N)
open Cleap.Source (Tm Val Total Env Derives Le)
open Cleap.Bridge.Graph (numGraph CandRep LateRep Dom iface)

namespace Cleap.Bridge.A7Tests

/-! ## The two rows, through the public commands (H1, H3) -/

/-- The successor branch ignores its predecessor. -/
@[logic] def skip : N := let x : N := free; let y : N := free;
  match y with | .zero => x | .succ _ => N.succ x
/-- Three alternatives, the third returning the number under its two successors. -/
@[logic] def three : N := let x : N := free; let y : N := free;
  match y with | .zero => x | .succ .zero => N.succ x | .succ (.succ w) => atom!(w ≤ x) &> w
/-- Three alternatives, the third ignoring that number. -/
@[logic] def threeSkip : N := let x : N := free; let y : N := free;
  match y with | .zero => N.zero | .succ .zero => x | .succ (.succ _) => N.succ x

example : source% skip =
    .let_ .free (.let_ .free (.caseNat (.var .here) (.var (.there .here))
      (.succ (.var (.there (.there .here)))))) := rfl
example : source% three =
    .let_ .free (.let_ .free (.caseNat (.var .here) (.var (.there .here))
      (.caseNat (.var .here) (.succ (.var (.there (.there .here))))
        (.guard (.atom .le [(1, .here), (-1, .there (.there (.there .here)))] 0) (.var .here))))) := rfl

/--
info: #logic_graph Cleap.Bridge.A7Tests.skip: public input x : N; private bindings: free y
observation: the result, of type N
skip.graph: the graph, relating each public input to the results it admits
Cleap.Bridge.A7Tests.skip.graph_iff: not generated: the body is not a guard of atoms over the public input with a result built from it (a result that is not built from the inputs (`caseNat`)); the claims stay over the source term
-/
#guard_msgs in
#logic_graph skip public x
#guard_msgs (drop info) in
#logic_graph_sound skip
#guard_msgs (drop info) in
#logic_graph_covers skip
#guard_msgs (drop info) in
#logic_graph three public x
#guard_msgs (drop info) in
#logic_graph_sound three
#guard_msgs (drop info) in
#logic_graph_covers three
#guard_msgs (drop info) in
#logic_graph threeSkip public x
#guard_msgs (drop info) in
#logic_graph_sound threeSkip
#guard_msgs (drop info) in
#logic_graph_covers threeSkip

/-- **H1, both halves**, of `source%`'s term. -/
example : ∀ n σ, KicsLean.Coherent σ →
    PairSound.Snd σ .nil (source% skip) (skip.L n KicsLean.Supply.root).toRef := skip.snd
example : PairCompleteF.CmpF skip.ctx [] .nil (source% skip)
    fun n => (skip.L n KicsLean.Supply.root).toRef := skip.cmpF
/-- **H3, both halves.** -/
example : ∀ n σ, KicsLean.Coherent σ →
    PairSound.Snd σ .nil (source% three) (three.L n KicsLean.Supply.root).toRef := three.snd
example : PairCompleteF.CmpF three.ctx [] .nil (source% three)
    fun n => (three.L n KicsLean.Supply.root).toRef := three.cmpF

/-- The graph of `skip` at the input `n`: `n` and `n + 1`. -/
theorem skip_graph (n : Nat) (v : Val .nat) :
    numGraph skip.body n v ↔ v = Val.ofNat n ∨ v = Val.ofNat (n + 1) := by
  constructor
  · rintro ⟨hv, h⟩
    obtain ⟨u, _, h⟩ := Derives.let_iff.mp h
    rcases Derives.caseNat_iff.mp h with h | ⟨_, h⟩ | ⟨w, _, h⟩
    · exact absurd h hv.ne_bot
    · exact .inl (Total.le_eq hv (Derives.var_iff.mp h))
    · rcases Derives.succ_iff.mp h with h | ⟨_, h, h'⟩
      · exact absurd h hv.ne_bot
      · exact .inr (Total.le_eq hv (h ▸ .succ (Derives.var_iff.mp h')))
  · rintro (rfl | rfl)
    · exact ⟨Total.ofNat _, Derives.let_iff.mpr ⟨.nzero, Derives.free_iff.mpr trivial,
        Derives.caseNat_iff.mpr (.inr (.inl ⟨.var (Le.refl _), .var (Le.refl _)⟩))⟩⟩
    · exact ⟨Total.ofNat _, Derives.let_iff.mpr ⟨.succ .bot, Derives.free_iff.mpr trivial,
        Derives.caseNat_iff.mpr (.inr (.inr ⟨.bot, .var (Le.refl _), .succ (.var (Le.refl _))⟩))⟩⟩

/-- **H1**: the search of the lifted program finds those two and no others. -/
theorem h1_sound (n : Nat) (σ : KicsLean.Valuation) (v : Val .nat)
    (hn : PVal.gval (σ (.prog skip.pub)) = Val.ofNat n)
    (h : CandRep skip.ctx skip.L scalarView σ v) : v = Val.ofNat n ∨ v = Val.ofNat (n + 1) :=
  (skip_graph n v).mp (skip.soundAt n σ v hn h)
theorem h1_covers (n : Nat) (v : Val .nat) (hv : v = Val.ofNat n ∨ v = Val.ofNat (n + 1)) :
    ∃ σ, Dom skip.ctx (iface skip.pub) σ ∧ σ (.prog skip.pub) = KicsLean.num n ∧
      LateRep skip.ctx defaultSchedule skip.L scalarView σ v :=
  skip.coversAt n v ((skip_graph n v).mpr hv)

/-- The graph of `threeSkip` at the input `n`: one result for each alternative. The third is reached
with the number under the two successors undefined. -/
theorem threeSkip_graph (n : Nat) (v : Val .nat) :
    numGraph threeSkip.body n v ↔ v = .nzero ∨ v = Val.ofNat n ∨ v = Val.ofNat (n + 1) := by
  constructor
  · rintro ⟨hv, h⟩
    obtain ⟨u, _, h⟩ := Derives.let_iff.mp h
    rcases Derives.caseNat_iff.mp h with h | ⟨_, h⟩ | ⟨p, _, h⟩
    · exact absurd h hv.ne_bot
    · exact .inl (Total.le_eq hv (Derives.nzero_iff.mp h))
    · rcases Derives.caseNat_iff.mp h with h | ⟨_, h⟩ | ⟨w, _, h⟩
      · exact absurd h hv.ne_bot
      · exact .inr (.inl (Total.le_eq hv (Derives.var_iff.mp h)))
      · rcases Derives.succ_iff.mp h with h | ⟨_, h, h'⟩
        · exact absurd h hv.ne_bot
        · exact .inr (.inr (Total.le_eq hv (h ▸ .succ (Derives.var_iff.mp h'))))
  · have mk (u : Val .nat) {v : Val .nat} (hv : Total v)
        (h : Derives (.cons u (.cons (Val.ofNat n) .nil)) (.caseNat (.var .here) .nzero
          (.caseNat (.var .here) (.var (.there (.there .here))) (.succ (.var (.there (.there (.there .here))))))) v) :
        numGraph threeSkip.body n v :=
      ⟨hv, Derives.let_iff.mpr ⟨u, Derives.free_iff.mpr trivial, h⟩⟩
    rintro (rfl | rfl | rfl)
    · exact mk .nzero .nzero (.caseNZero (.var (Le.refl _)) .nzero)
    · exact mk (.succ .nzero) (Total.ofNat _)
        (.caseSucc (.var (Le.refl _)) (.caseNZero (.var (Le.refl _)) (.var (Le.refl _))))
    · exact mk (.succ (.succ .bot)) (Total.ofNat _)
        (.caseSucc (.var (Le.refl _)) (.caseSucc (.var (Le.refl _)) (.succ (.var (Le.refl _)))))

/-- **H3**: the same two statements for the matcher of three. -/
theorem h3_sound (n : Nat) (σ : KicsLean.Valuation) (v : Val .nat)
    (hn : PVal.gval (σ (.prog threeSkip.pub)) = Val.ofNat n)
    (h : CandRep threeSkip.ctx threeSkip.L scalarView σ v) :
    v = .nzero ∨ v = Val.ofNat n ∨ v = Val.ofNat (n + 1) :=
  (threeSkip_graph n v).mp (threeSkip.soundAt n σ v hn h)
theorem h3_covers (n : Nat) (v : Val .nat)
    (hv : v = .nzero ∨ v = Val.ofNat n ∨ v = Val.ofNat (n + 1)) :
    ∃ σ, Dom threeSkip.ctx (iface threeSkip.pub) σ ∧ σ (.prog threeSkip.pub) = KicsLean.num n ∧
      LateRep threeSkip.ctx defaultSchedule threeSkip.L scalarView σ v :=
  threeSkip.coversAt n v ((threeSkip_graph n v).mpr hv)

/-- Three alternatives on a shared choice: step G12's reader gives a readable graph. -/
@[logic] def choice3 : N := let x : N := free; let c : N := N.zero <|> N.succ N.zero <|> N.succ (N.succ N.zero);
  match c with | .zero => N.zero | .succ .zero => x | .succ (.succ _) => N.succ x
/--
info: #logic_graph Cleap.Bridge.A7Tests.choice3: public input x : N; private bindings: choice c (2 roots)
observation: the result, of type N
choice3.graph: the graph, relating each public input to the results it admits
choice3.graph_iff: at the input x, the result v is in the graph exactly when ∃ c,
  (c = 0 ∨ c = 1 ∨ c = 2) ∧
    (c = 0 ∧ v = Val.ofNat 0 ∨ 1 ≤ c ∧ (c - 1 = 0 ∧ v = Val.ofNat x ∨ 1 ≤ c - 1 ∧ v = Val.ofNat (x + 1))) (nested existentials in binding order, one per private binder: c; step G9.1)
-/
#guard_msgs in
#logic_graph choice3 public x
#guard_msgs (drop info) in
#logic_graph_sound choice3
#guard_msgs (drop info) in
#logic_graph_covers choice3

/-! The closed route (`#logic_pairing`, both halves at once, then the claims), with the rules each
row uses and the matcher's reference form. -/

namespace Closed
@[logic] def skip : N := let x : N := free; let y : N := free;
  match y with | .zero => x | .succ _ => N.succ x
@[logic] def three : N := let x : N := free; let y : N := free;
  match y with | .zero => x | .succ .zero => N.succ x | .succ (.succ w) => atom!(w ≤ x) &> w
/-- A recursion inside each kind of branch, so the fuel is not constant. -/
@[logic] def skipRec : N := let x : N := free; let y : N := free;
  match y with | .zero => x | .succ _ => Cleap.Std.add x x
@[logic] def threeRec : N := let x : N := free; let y : N := free;
  match y with | .zero => x | .succ .zero => Cleap.Std.add x x | .succ (.succ w) => Cleap.Std.add w x

/--
info: Cleap.Bridge.A7Tests.Closed.skip.cmpF: 15 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×2, Cleap.Bridge.PairCompleteF.Cmp.toF ×3, Cleap.Bridge.PairComplete.Cmp.free ×2, Cleap.Bridge.PairComplete.Supp.hole ×2, Cleap.Bridge.A7Rules.Cmp.caseSkip ×1, Cleap.Bridge.PairComplete.Cmp.var ×3, Cleap.Bridge.A7Rules.Demandless.of_unread ×1, Cleap.Bridge.PairComplete.Cmp.succ ×1
Cleap.Bridge.A7Tests.Closed.skip.snd: 9 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×2, Cleap.Bridge.PairSound.Snd.free ×2, Cleap.Bridge.A7Rules.Snd.caseSkip ×1, Cleap.Bridge.PairSound.Snd.var ×3, Cleap.Bridge.PairSound.Snd.succ ×1
reference forms: [Cleap.Bridge.A7Tests.Closed.skip.M1.toRef_case]
-/
#guard_msgs in
#logic_pairing skip
/--
info: Cleap.Bridge.A7Tests.Closed.three.cmpF: 19 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×2, Cleap.Bridge.PairCompleteF.Cmp.toF ×3, Cleap.Bridge.PairComplete.Cmp.free ×2, Cleap.Bridge.PairComplete.Supp.hole ×2, Cleap.Bridge.A7Rules.Cmp.caseThree ×1, Cleap.Bridge.PairComplete.Cmp.var ×4, Cleap.Bridge.A7Rules.Needs.case ×1, Cleap.Bridge.A7Rules.Cmp.knownZero ×1, Cleap.Bridge.PairComplete.Cmp.succ ×1, Cleap.Bridge.A7Rules.Cmp.knownSucc ×1, Cleap.Bridge.PairComplete.Cmp.atom ×1
Cleap.Bridge.A7Tests.Closed.three.snd: 16 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×2, Cleap.Bridge.PairSound.Snd.free ×2, Cleap.Bridge.A7Rules.Snd.caseThree ×1, Cleap.Bridge.PairSound.Snd.var ×4, Cleap.Bridge.A7Rules.Snd.knownZero ×1, Cleap.Bridge.PairSound.Snd.succ ×1, Cleap.Bridge.A7Rules.Snd.knownSucc ×1, Cleap.Bridge.PairSound.Snd.atom ×1, Cleap.Bridge.PairSound.OpsRel.cons ×2, Cleap.Bridge.PairSound.OpsRel.nil ×1
reference forms: [Cleap.Bridge.A7Tests.Closed.three.M1.toRef_case]
-/
#guard_msgs in
#logic_pairing three
/--
info: Cleap.Bridge.A7Tests.Closed.skipRec.cmpF: 25 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×2, Cleap.Bridge.PairCompleteF.Cmp.toF ×6, Cleap.Bridge.PairComplete.Cmp.free ×2, Cleap.Bridge.PairComplete.Supp.hole ×2, Cleap.Bridge.A7Rules.CmpF.caseSkip ×1, Cleap.Bridge.PairComplete.Cmp.var ×5, Cleap.Bridge.A7Rules.Demandless.of_unread ×1, Cleap.Bridge.PairRec.CmpF.recNat ×1, Cleap.Bridge.PairRecGen.CmpF.succ ×1, Cleap.Bridge.PairComplete.Supp.succ ×1, KicsLean.N.L.Approx.succ ×2, Cleap.Bridge.PairGenRules.recL_mono_all ×1
Cleap.Bridge.A7Tests.Closed.skipRec.snd: 12 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×2, Cleap.Bridge.PairSound.Snd.free ×2, Cleap.Bridge.A7Rules.Snd.caseSkip ×1, Cleap.Bridge.PairSound.Snd.var ×5, Cleap.Bridge.PairRec.Snd.recNat ×1, Cleap.Bridge.PairSound.Snd.succ ×1
reference forms: [Cleap.Bridge.A7Tests.Closed.skipRec.M1.toRef_case, Cleap.Std.add.toRef_rec]
-/
#guard_msgs in
#logic_pairing skipRec
/--
info: Cleap.Bridge.A7Tests.Closed.threeRec.cmpF: 38 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×2, Cleap.Bridge.PairCompleteF.Cmp.toF ×8, Cleap.Bridge.PairComplete.Cmp.free ×2, Cleap.Bridge.PairComplete.Supp.hole ×2, Cleap.Bridge.A7Rules.CmpF.caseThree ×1, Cleap.Bridge.PairComplete.Cmp.var ×8, Cleap.Bridge.A7Rules.Needs.case ×1, Cleap.Bridge.A7Rules.CmpF.knownZero ×1, Cleap.Bridge.PairRec.CmpF.recNat ×2, Cleap.Bridge.PairRecGen.CmpF.succ ×2, Cleap.Bridge.PairComplete.Supp.succ ×2, KicsLean.N.L.Approx.succ ×4, Cleap.Bridge.A7Rules.CmpF.knownSucc ×1, Cleap.Bridge.PairGenRules.recL_mono_all ×2
Cleap.Bridge.A7Tests.Closed.threeRec.snd: 19 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×2, Cleap.Bridge.PairSound.Snd.free ×2, Cleap.Bridge.A7Rules.Snd.caseThree ×1, Cleap.Bridge.PairSound.Snd.var ×8, Cleap.Bridge.A7Rules.Snd.knownZero ×1, Cleap.Bridge.PairRec.Snd.recNat ×2, Cleap.Bridge.PairSound.Snd.succ ×2, Cleap.Bridge.A7Rules.Snd.knownSucc ×1
reference forms: [Cleap.Bridge.A7Tests.Closed.threeRec.M1.toRef_case, Cleap.Std.add.toRef_rec]
-/
#guard_msgs in
#logic_pairing threeRec
#guard_msgs (drop info) in
#logic_derive_claims skip
#guard_msgs (drop info) in
#logic_derive_claims three
#guard_msgs (drop info) in
#logic_derive_claims skipRec
#guard_msgs (drop info) in
#logic_derive_claims threeRec
end Closed

/-! ## T1: undefined predecessors (Z4)

For each row, `succ failed` (or `succ (succ failed)`) under a branch that ignores what is undefined,
which has a result, and one that needs it, which has none. The run and the theorem agree. -/

namespace Partial
@[logic] def twoIgn : N := let y : N := .succ failed; match y with | .zero => N.zero | .succ _ => N.succ N.zero
@[logic] def twoNeed : N := let y : N := .succ failed; match y with | .zero => N.zero | .succ p => N.succ p
/-- The match inspects the predecessor, though the last two alternatives give the same value. -/
@[logic] def threeNeed : N := let y : N := .succ failed;
  match y with | .zero => N.zero | .succ .zero => N.succ N.zero | .succ (.succ _) => N.succ N.zero
@[logic] def threeIgn : N := let y : N := .succ (.succ failed);
  match y with | .zero => N.zero | .succ .zero => N.zero | .succ (.succ _) => N.succ N.zero
@[logic] def threeUse : N := let y : N := .succ (.succ failed);
  match y with | .zero => N.zero | .succ .zero => N.zero | .succ (.succ w) => w

#guard_msgs (drop info) in
#logic_pairing twoIgn
#guard_msgs (drop info) in
#logic_pairing twoNeed
#guard_msgs (drop info) in
#logic_pairing threeNeed
#guard_msgs (drop info) in
#logic_pairing threeIgn
#guard_msgs (drop info) in
#logic_pairing threeUse
end Partial

/-! ### By a run -/

#guard Cleap.Tests.answersAre (Partial.twoIgn.L 4) ([N.succ N.zero] : List N)
#guard Cleap.Tests.answersAre (Partial.twoNeed.L 4) ([] : List N)
#guard Cleap.Tests.answersAre (Partial.threeNeed.L 4) ([] : List N)
#guard Cleap.Tests.answersAre (Partial.threeIgn.L 4) ([N.succ N.zero] : List N)
#guard Cleap.Tests.answersAre (Partial.threeUse.L 4) ([] : List N)

/-! ### By theorem -/

/-- What `succ failed` derives below a successor. -/
theorem failed_bot {ρ : Env []} {w : Val .nat} (h : Derives ρ (.failed : Tm [] .nat) w) : w = .bot := by
  cases h; rfl
theorem succ_failed {ρ : Env []} {w : Val .nat} (hw : Derives ρ (.succ .failed : Tm [] .nat) (.succ w)) :
    w = .bot := by
  rcases Derives.succ_iff.mp hw with h | ⟨x, h, hx⟩ <;> cases h
  exact failed_bot hx
/-- With the variable bound to `succ failed`, a variable read below is at most `succ ⊥`. -/
theorem le_succ_bot {u : Val .nat} (h : Derives .nil (.succ .failed : Tm [] .nat) u) : Le u (.succ .bot) := by
  rcases Derives.succ_iff.mp h with rfl | ⟨x, rfl, hx⟩
  · exact .bot
  · cases failed_bot hx; exact Le.refl _

theorem twoIgn_has : Derives .nil (source% Partial.twoIgn) (.succ .nzero) :=
  Derives.let_iff.mpr ⟨.succ .bot, .succ .bot, .caseSucc (.var (Le.refl _)) (.succ .nzero)⟩

theorem twoNeed_none {v : Val .nat} (hv : Total v) : ¬ Derives .nil (source% Partial.twoNeed) v := by
  intro h
  obtain ⟨u, hu, h⟩ := Derives.let_iff.mp h
  have hu := le_succ_bot hu
  rcases Derives.caseNat_iff.mp h with h | ⟨h, _⟩ | ⟨p, hp, h⟩
  · exact hv.ne_bot h
  · cases (Derives.var_iff.mp h).trans hu
  · cases (Derives.var_iff.mp hp).trans hu with
    | succ hp => cases hp; rcases Derives.succ_iff.mp h with h | ⟨x, h, hx⟩
                 · exact hv.ne_bot h
                 · subst h; exact (Total.succ_iff.mp hv).ne_bot (Le.bot_iff.mp (Derives.var_iff.mp hx))

/-- A case on the predecessor of `succ failed` has no result, whatever its branches. -/
theorem threeNeed_none {v : Val .nat} (hv : Total v) : ¬ Derives .nil (source% Partial.threeNeed) v := by
  intro h
  obtain ⟨u, hu, h⟩ := Derives.let_iff.mp h
  have hu := le_succ_bot hu
  rcases Derives.caseNat_iff.mp h with h | ⟨h, _⟩ | ⟨p, hp, h⟩
  · exact hv.ne_bot h
  · cases (Derives.var_iff.mp h).trans hu
  · cases (Derives.var_iff.mp hp).trans hu with
    | succ hp => cases hp; exact hv.ne_bot (A7Rules.Needs.case .here _ _ _ v rfl h)

theorem threeIgn_has : Derives .nil (source% Partial.threeIgn) (.succ .nzero) :=
  Derives.let_iff.mpr ⟨.succ (.succ .bot), .succ (.succ .bot),
    .caseSucc (.var (Le.refl _)) (.caseSucc (.var (Le.refl _)) (.succ .nzero))⟩

/-- **From the source to the program**: the programs that have no result represent none. -/
theorem threeNeed_run (n : Nat) (σ : KicsLean.Valuation) (hσ : KicsLean.Coherent σ) :
    ¬ Total (PVal.pval σ (Partial.threeNeed.L n).toRef) :=
  fun h => threeNeed_none h (Partial.threeNeed.snd n σ hσ)

/-! ## T2: a source term that inspects the predecessor -/

/-- The successor branch ignores the predecessor. -/
def tIgn (Γ : Cleap.Source.Ctx) (s : Tm Γ .nat) : Tm Γ .nat := .caseNat s .nzero (.succ .nzero)
/-- The same value from a branch that inspects it. -/
def tInsp (Γ : Cleap.Source.Ctx) (s : Tm Γ .nat) : Tm Γ .nat :=
  .caseNat s .nzero (.caseNat (.var .here) (.succ .nzero) (.succ .nzero))

/-- On every total number they agree. -/
theorem t2_total {u : Val .nat} (hu : Total u) (v : Val .nat) :
    Derives (.cons u .nil) (tInsp _ (.var .here)) v ↔ Derives (.cons u .nil) (tIgn _ (.var .here)) v := by
  constructor
  · intro h
    rcases Derives.caseNat_iff.mp h with h | h | ⟨p, hp, h⟩
    · exact Derives.caseNat_iff.mpr (.inl h)
    · exact Derives.caseNat_iff.mpr (.inr (.inl h))
    · refine Derives.caseNat_iff.mpr (.inr (.inr ⟨p, hp, ?_⟩))
      rcases Derives.caseNat_iff.mp h with rfl | ⟨_, h⟩ | ⟨_, _, h⟩
      · exact .bot
      · exact h
      · exact Derives.succ_iff.mpr ((Derives.succ_iff.mp h).imp_right fun ⟨x, h, hx⟩ =>
          ⟨x, h, Derives.nzero_iff.mpr (Derives.nzero_iff.mp hx)⟩)
  · intro h
    rcases Derives.caseNat_iff.mp h with h | h | ⟨p, hp, h⟩
    · exact Derives.caseNat_iff.mpr (.inl h)
    · exact Derives.caseNat_iff.mpr (.inr (.inl h))
    · cases hu with
      | nzero => cases Derives.var_iff.mp hp
      | succ hu =>
        refine Derives.caseNat_iff.mpr (.inr (.inr ⟨_, .var (Le.refl _), ?_⟩))
        have h' : ∀ ρ, Derives ρ (.succ .nzero : Tm [.nat, .nat, .nat] .nat) v := fun _ => Derives.succ_iff.mpr ((Derives.succ_iff.mp h).imp_right fun ⟨x, h, hx⟩ =>
            ⟨x, h, Derives.nzero_iff.mpr (Derives.nzero_iff.mp hx)⟩)
        have h₀ : ∀ ρ, Derives ρ (.succ .nzero : Tm [.nat, .nat] .nat) v := fun _ =>
          Derives.succ_iff.mpr ((Derives.succ_iff.mp h).imp_right fun ⟨x, h, hx⟩ =>
            ⟨x, h, Derives.nzero_iff.mpr (Derives.nzero_iff.mp hx)⟩)
        cases hu with
        | nzero => exact .caseNZero (.var (Le.refl _)) (h₀ _)
        | succ _ => exact .caseSucc (.var (Le.refl _)) (h' _)

/-- On `succ failed` they do not: the one has the value, the other none. -/
theorem t2_partial : Derives .nil (tIgn [] (.succ .failed)) (.succ .nzero) ∧
    ∀ v, Derives .nil (tInsp [] (.succ .failed)) v → v = .bot := by
  refine ⟨.caseSucc (.succ .bot) (.succ .nzero), fun v h => ?_⟩
  rcases Derives.caseNat_iff.mp h with h | ⟨h, _⟩ | ⟨u, hu, h⟩
  · exact h
  · rcases Derives.succ_iff.mp h with h | ⟨x, h, _⟩ <;> cases h
  · cases succ_failed hu; exact A7Rules.Needs.case .here _ _ _ v rfl h

/-! ### H2, on a term the reader gives -/

/-- `threeUse`'s match, at any scrutinee: what `three_iff` says it derives. -/
example {ρ : Env []} {s : Tm [] .nat} {v : Val .nat} :
    Derives ρ (.caseNat s .nzero (.caseNat (.var .here) .nzero (.var .here))) v ↔
      v = .bot ∨ ∃ u, Derives ρ s u ∧ match A7Case.select u with
        | none => False
        | some .zero => Derives ρ .nzero v
        | some .one => Derives ρ .nzero v
        | some (.more w) => Derives (.cons w ρ) (.var .here) v :=
  A7Rules.three_iff (z := .nzero) (a := .nzero) (b := .var .here)

/-! ## T3: mutant matchers

The matcher of `three` written by hand. The first copy is the lifter's and is accepted, so what is
refused in the others is the change. -/

section T3
open KicsLean (NonDet)

/-- One level of a matcher: `z`, `f`, and the narrowed hole's continuation `k`. -/
def level (k : N.L → N.L) (z : N.L) (f : N.L → N.L) : N.L → N.L
  | .zero => z
  | .succ n => f n
  | .choice i ars alts => NonDet.choice i ars fun j => level k z f (alts j)
  | .fail => NonDet.fail
  | .hole i => N.L.narrow i k
  | .guard g c x => NonDet.guard g c (level k z f x)
  | .cut => NonDet.cut

/-- One level of a matcher of three alternatives. -/
abbrev Level := (N.L → N.L) → (N.L → N.L) → Nat → A7Case.Three (N.L → N.L)

/-- The two functions of a matcher by fuel, from their levels. -/
def levels (G G₂ : Level) : Nat → A7Case.Three (N.L → N.L) × A7Case.Three (N.L → N.L)
  | 0 => (fun c c₁ c₂ x => G (fun _ => NonDet.cut) (fun _ => NonDet.cut) 0 c c₁ c₂ x,
      fun c c₁ c₂ x => G₂ (fun _ => NonDet.cut) (fun _ => NonDet.cut) 0 c c₁ c₂ x)
  | n + 1 =>
    (fun c c₁ c₂ x => G ((levels G G₂ n).1 c c₁ c₂) ((levels G G₂ n).2 c c₁ c₂) (n + 1) c c₁ c₂ x,
      fun c c₁ c₂ x => G₂ ((levels G G₂ n).1 c c₁ c₂) ((levels G G₂ n).2 c c₁ c₂) (n + 1) c c₁ c₂ x)

/-- What the table says of the matcher `M`: its reference form is derived, or the refusal. Nothing
is kept. -/
def tableOn (M : Lean.Name) : Lean.MetaM Unit := do
  let env ← Lean.getEnv
  try
    let some shape ← Cleap.Meta.PairGen.caseShape? (M ++ `L) | throwError "no shape"
    let thm ← Cleap.Meta.PairGen.caseToRef (M ++ `L) shape
    Lean.logInfo m!"{M}: {(← Lean.getConstInfo thm).type}"
  finally Lean.setEnv env

namespace Hand
def A2.G : Level := fun _ k₁ _ _ c₁ c₂ => level k₁ (c₁ ()) c₂
def G : Level := fun k k₁ lvl c c₁ c₂ => level k (c ()) fun n => A2.G k k₁ lvl c c₁ c₂ n
def L (n : Nat) : A7Case.Three (N.L → N.L) := (levels Hand.G Hand.A2.G n).1
def A2.L (n : Nat) : A7Case.Three (N.L → N.L) := (levels Hand.G Hand.A2.G n).2
end Hand
/--
info: Cleap.Bridge.A7Tests.Hand: ∀ (c c₁ : Unit → N.L) (c₂ : N.L → N.L) (n : Nat) (x : N.L),
  (Hand.L n c c₁ c₂ x).toRef =
    A7Case.caseV n (c ()).toRef (fun m => PVal.caseL m (c₁ ()).toRef fun p => (c₂ (N.L.ofRef p)).toRef) x.toRef
-/
#guard_msgs in
#eval tableOn `Cleap.Bridge.A7Tests.Hand

/-! The third continuation is given the outer predecessor, `succ w` for `w`. -/

namespace MutOuter
def A2.G : Level := fun _ k₁ _ _ c₁ c₂ => level k₁ (c₁ ()) fun n => c₂ (N.L.succ n)
def G : Level := fun k k₁ lvl c c₁ c₂ => level k (c ()) fun n => A2.G k k₁ lvl c c₁ c₂ n
def L (n : Nat) : A7Case.Three (N.L → N.L) := (levels MutOuter.G MutOuter.A2.G n).1
def A2.L (n : Nat) : A7Case.Three (N.L → N.L) := (levels MutOuter.G MutOuter.A2.G n).2
end MutOuter
/--
error: #logic_pairing: `Cleap.Bridge.A7Tests.MutOuter.L`: the equation
  MutOuter.A2.G k k₂ n c c₁ c₂ x.succ = c₂ x
of the matcher the table reads does not hold
-/
#guard_msgs in
#eval tableOn `Cleap.Bridge.A7Tests.MutOuter
/-- Refused because there is no such evidence, not because the search for it is weak. -/
theorem mutOuter_none : ¬ A7Case.IsThree MutOuter.L MutOuter.A2.L MutOuter.G MutOuter.A2.G := by
  intro h
  have := ((h (fun _ => .zero) (fun _ => .zero) id).inner id id 0).succ .zero
  exact N.L.noConfusion this

/-! `succ 0` selects the first continuation. -/

namespace MutSelect
def A2.G : Level := fun _ k₁ _ c _ c₂ => level k₁ (c ()) c₂
def G : Level := fun k k₁ lvl c c₁ c₂ => level k (c ()) fun n => A2.G k k₁ lvl c c₁ c₂ n
def L (n : Nat) : A7Case.Three (N.L → N.L) := (levels MutSelect.G MutSelect.A2.G n).1
def A2.L (n : Nat) : A7Case.Three (N.L → N.L) := (levels MutSelect.G MutSelect.A2.G n).2
end MutSelect
/--
error: #logic_pairing: `Cleap.Bridge.A7Tests.MutSelect.L`: the equation
  MutSelect.A2.G k k₂ n c c₁ c₂ N.L.zero = c₁ ()
of the matcher the table reads does not hold
-/
#guard_msgs in
#eval tableOn `Cleap.Bridge.A7Tests.MutSelect

/-! ## Z6: a mismatch names its alternative

The lifter's matcher with one continuation changed: the first, the second, the third; and one of a
match of two. -/

namespace Mut0
def L (lvl : Nat) (s : KicsLean.Supply) : N.L :=
  let x : N.L := NonDet.hole (Cleap.Supply.idAt 0 s)
  threeSkip.M1.L lvl (fun _ => x) (fun _ => x) (fun _ => N.L.succ x) (NonDet.hole (Cleap.Supply.idAt 1 s))
end Mut0
/--
error: #logic_pairing: the generated program does not match its source term: predicted
  KicsLean.N.L.zero
but the program has
  (NonDet.hole (Supply.idAt 0 KicsLean.Supply.root)).toRef
the prediction of the source subterm at [1, 1, 1]:
  Tm.nzero
in the branch `zero` of the match on `y` in `Cleap.Bridge.A7Tests.threeSkip` (number 1 of 3 of the match at [1, 1])
-/
#guard_msgs in
#logic_pairing Mut0 from threeSkip
namespace Mut1
def L (lvl : Nat) (s : KicsLean.Supply) : N.L :=
  let x : N.L := NonDet.hole (Cleap.Supply.idAt 0 s)
  threeSkip.M1.L lvl (fun _ => N.L.zero) (fun _ => N.L.succ x) (fun _ => N.L.succ x) (NonDet.hole (Cleap.Supply.idAt 1 s))
end Mut1
/--
error: #logic_pairing: the generated program does not match its source term: predicted
  KicsLean.N.L.hole (KicsLean.ID.prog ?m.1)
but the program has
  (NonDet.hole (Supply.idAt 0 KicsLean.Supply.root)).toRef.succ
the prediction of the source subterm at [0]:
  Tm.free
read through the variable at [1, 2, 1, 1]
in the branch `succ zero` of the match on `y` in `Cleap.Bridge.A7Tests.threeSkip` (number 2 of 3 of the match at [1, 1])
?m.1 is the root allocated at [0] (one unknown or choice of the source, shared by every use of its variable)
-/
#guard_msgs in
#logic_pairing Mut1 from threeSkip
namespace Mut2
def L (lvl : Nat) (s : KicsLean.Supply) : N.L :=
  let x : N.L := NonDet.hole (Cleap.Supply.idAt 0 s)
  threeSkip.M1.L lvl (fun _ => N.L.zero) (fun _ => x) (fun _ => x) (NonDet.hole (Cleap.Supply.idAt 1 s))
end Mut2
/--
error: #logic_pairing: the generated program does not match its source term: predicted
  (KicsLean.N.L.hole (KicsLean.ID.prog (Supply.site 0 KicsLean.Supply.root))).succ
but the program has
  (NonDet.hole (Supply.idAt 0 KicsLean.Supply.root)).toRef
the prediction of the source subterm at [2, 2, 1, 1]:
  (Tm.var Source.Var.here.there.there.there).succ
in the branch `succ (succ _)` of the match on `y` in `Cleap.Bridge.A7Tests.threeSkip` (number 3 of 3 of the match at [1, 1])
Supply.site 0
  KicsLean.Supply.root is the root allocated at [0] (one unknown or choice of the source, shared by every use of its variable)
-/
#guard_msgs in
#logic_pairing Mut2 from threeSkip
namespace Mut3
def L (lvl : Nat) (s : KicsLean.Supply) : N.L :=
  let x : N.L := NonDet.hole (Cleap.Supply.idAt 0 s)
  skip.M1.L lvl (fun _ => x) (fun _ => x) (NonDet.hole (Cleap.Supply.idAt 1 s))
end Mut3
/--
error: #logic_pairing: the generated program does not match its source term: predicted
  (KicsLean.N.L.hole (KicsLean.ID.prog (Supply.site 0 KicsLean.Supply.root))).succ
but the program has
  (NonDet.hole (Supply.idAt 0 KicsLean.Supply.root)).toRef
the prediction of the source subterm at [2, 1, 1]:
  (Tm.var Source.Var.here.there.there).succ
in the branch `succ _` of the match on `y` in `Cleap.Bridge.A7Tests.skip` (number 2 of 2 of the match at [1, 1])
Supply.site 0
  KicsLean.Supply.root is the root allocated at [0] (one unknown or choice of the source, shared by every use of its variable)
-/
#guard_msgs in
#logic_pairing Mut3 from skip
end T3

/-! ## T4: refinement over three alternatives (Z5) -/

namespace Refined
/-- The scrutinee returned from each of the three branches. -/
@[logic] def each : N := let x : N := free; let y : N := free;
  match y with | .zero => y | .succ .zero => y | .succ (.succ w) => atom!(w ≤ x) &> y
/-- Shadowing: the third branch's `y` is the number under the two successors, `z` the scrutinee. -/
@[logic] def shadow : N := let x : N := free; let y : N := free; let z : N := free;
  match z with | .zero => y | .succ .zero => z | .succ (.succ y) => atom!(y ≤ x) &> z
/-- A repeated match on the outer variable inside the third alternative: a second matcher, applied to
`succ (succ w)`. -/
@[logic] def rep : N := let x : N := free; let y : N := free;
  match y with
  | .zero => x
  | .succ .zero => x
  | .succ (.succ _) => match y with | .zero => x | .succ .zero => x | .succ (.succ v) => atom!(v ≤ x) &> y
/-- A user's match on the predecessor: the lifter merges it into the same matcher. -/
@[logic] def nest : N := let x : N := free; let y : N := free;
  match y with
  | .zero => x
  | .succ p => match p with | .zero => p | .succ w => atom!(w ≤ x) &> y
/-- The same with something between: two matchers. -/
@[logic] def between : N := let x : N := free; let y : N := free;
  match y with
  | .zero => x
  | .succ p => atom!(p ≤ x) &> (match p with | .zero => p | .succ w => N.succ w)
/-- Alternatives in another order, and with catch-all patterns. -/
@[logic] def order : N := let x : N := free; let y : N := free;
  match y with | .succ (.succ w) => w | .zero => N.succ x | .succ .zero => x
@[logic] def catch₃ : N := let x : N := free; let y : N := free;
  match y with | .zero => x | .succ .zero => N.succ x | p => p
@[logic] def catch₂ : N := let x : N := free; let y : N := free;
  match y with | .succ (.succ w) => w | _ => x
@[logic] def pred : N := let x : N := free; let y : N := free;
  match y with | .zero => x | .succ (.succ w) => w | .succ p => p
/-- Alternatives that Lean compiles with no inspection of the predecessor: one case. -/
@[logic] def merged : N := let x : N := free; let y : N := free;
  match y with | .zero => x | _ => N.succ x

#guard_msgs (drop info) in
#logic_pairing each
#guard_msgs (drop info) in
#logic_pairing shadow
#guard_msgs (drop info) in
#logic_pairing rep
#guard_msgs (drop info) in
#logic_pairing nest
#guard_msgs (drop info) in
#logic_pairing between
#guard_msgs (drop info) in
#logic_pairing order
#guard_msgs (drop info) in
#logic_pairing catch₃
#guard_msgs (drop info) in
#logic_pairing catch₂
#guard_msgs (drop info) in
#logic_pairing pred
#guard_msgs (drop info) in
#logic_pairing merged
#guard_msgs (drop info) in
#logic_derive_claims each
#guard_msgs (drop info) in
#logic_derive_claims rep
#guard_msgs (drop info) in
#logic_derive_claims nest
end Refined

/-- `merged` does not inspect the predecessor (Z2). -/
example : source% Refined.merged =
    .let_ .free (.let_ .free (.caseNat (.var .here) (.var (.there .here))
      (.succ (.var (.there (.there .here)))))) := rfl

/-- **A pattern `p` that catches `succ _`** is the whole number. Before this step the reader gave the
predecessor, `caseNat y 0 p`, and the pairing refused the program as a mismatch. -/
@[logic] def catchAll : N := let y : N := free; match y with | .zero => N.zero | p => p
example : source% catchAll =
    .let_ .free (.caseNat (.var .here) .nzero (.let_ (.succ (.var .here)) (.var .here))) := rfl
#guard_msgs (drop info) in
#logic_pairing catchAll

/-! ## Registration and rollback -/

@[logic] def regT : N := let x : N := free; let y : N := free;
  match y with | .zero => x | .succ .zero => y | .succ (.succ _) => x

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 12 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regT public x
#guard_msgs (drop info) in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regT public x

/-! ## The refusals that remain (acceptance 1) -/

/-- Four alternatives. -/
@[logic] def four : N := let y : N := free;
  match y with | .zero => N.zero | .succ .zero => y | .succ (.succ .zero) => N.zero | .succ (.succ (.succ w)) => w
/--
error: source%: a `match` on a number that inspects the predecessor of its predecessor (more than the three alternatives `Cleap.Std.N.zero`, `Cleap.Std.N.succ Cleap.Std.N.zero`, `Cleap.Std.N.succ (Cleap.Std.N.succ w)`) is not in the fragment
  match y with
  | N.zero => N.zero
  | N.zero.succ => y
  | N.zero.succ.succ => N.zero
  | w.succ.succ.succ => w
-/
#guard_msgs in
#logic_pairing four
/-- A recursion that inspects the predecessor of its argument. -/
@[logic] def half : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ w) => .succ (half w)
@[logic] def halfQ : N := let y : N := free; half y
/--
error: source%: the recursion's `match` inspects the predecessor of its recursive parameter (three alternatives or more), which is not in the fragment: a recursion has the alternatives `N.zero` and `p.succ`
  match x✝ with
  | N.zero => N.zero
  | N.zero.succ => N.zero
  | w.succ.succ => (LogicSkel.Cleap.Bridge.A7Tests.half w).succ
-/
#guard_msgs in
#logic_pairing halfQ

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.A7Rules.Snd.caseSkip' depends on axioms: [propext]
-/
#guard_msgs in #print axioms A7Rules.Snd.caseSkip
/--
info: 'Cleap.Bridge.A7Rules.CmpF.caseSkip' depends on axioms: [propext]
-/
#guard_msgs in #print axioms A7Rules.CmpF.caseSkip
/--
info: 'Cleap.Bridge.A7Rules.three_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms A7Rules.three_iff
/--
info: 'Cleap.Bridge.A7Rules.Snd.caseThree' depends on axioms: [propext]
-/
#guard_msgs in #print axioms A7Rules.Snd.caseThree
/--
info: 'Cleap.Bridge.A7Rules.CmpF.caseThree' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms A7Rules.CmpF.caseThree
/--
info: 'Cleap.Bridge.A7Case.IsSkip.toRef' depends on axioms: [Quot.sound]
-/
#guard_msgs in #print axioms A7Case.IsSkip.toRef
/--
info: 'Cleap.Bridge.A7Case.IsThree.toRef' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms A7Case.IsThree.toRef
/--
info: 'Cleap.Bridge.A7Case.IsThreeSkip.toRef' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms A7Case.IsThreeSkip.toRef
/--
info: 'Cleap.Bridge.A7Tests.h1_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms h1_sound
/--
info: 'Cleap.Bridge.A7Tests.h1_covers' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms h1_covers
/--
info: 'Cleap.Bridge.A7Tests.h3_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms h3_sound
/--
info: 'Cleap.Bridge.A7Tests.h3_covers' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms h3_covers
/--
info: 'Cleap.Bridge.A7Tests.t2_total' depends on axioms: [propext]
-/
#guard_msgs in #print axioms t2_total
/--
info: 'Cleap.Bridge.A7Tests.t2_partial' does not depend on any axioms
-/
#guard_msgs in #print axioms t2_partial

end Cleap.Bridge.A7Tests
