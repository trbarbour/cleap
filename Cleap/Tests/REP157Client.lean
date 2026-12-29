import Cleap.Bridge.REP157Recursion
import Cleap.Bridge.REP96Exact
import Cleap.Tests.REP157Queries

/-!
# Cleap.Tests.REP157Client: recursive definitions and their texts with fuel (step REP157)

doc/TASK-LEAN-AFTER-1314.md, "REP157"; `Cleap/Bridge/REP157Recursion.lean`; doc/reports/REPORT-REP157.md.

1. **Agreement** of four generated recursions with their texts, at every fuel and for every number tree: one with a nested match
   in a called definition and a draw with three uses, one with two independent self-calls, one with a shared self-call, and one
   whose step can fail before the self-call.
2. Known numbers: the search's counts against the meaning of the text, assignment by assignment.
3. **An unknown number**: which fuel cuts, and which failures are real.
4. **No fuel serves every number** (`no_uniform`), so the text must have fuel.
5. The controls: a cut taken for a failure, a shared self-call for two independent ones.
-/

namespace Cleap.Tests.REP157Client

open Cleap.REP31 (push)
open Cleap.REP76 (Own isTest)
open Cleap.REP157
open Cleap.Tests.REP157Queries
open KicsLean (ID Supply Path Valuation GTerm Sem)

/-! ## The texts -/

/-- One argument. -/
abbrev one {V : Type} (b : V) : Fin 1 → V := fun _ => b

theorem one_eta {V : Type} (e : Fin 1 → V) : e = one (e 0) := funext fun | ⟨0, _⟩ => rfl

/-- The body of `veiled`, with `b` and `a` as its variables and then `y`. -/
def veiledT {rec : Bool} {m Γ : Nat} (a b : Fin Γ) : Text rec m Γ :=
  .bind .free (.test (.test (.var a.succ) (.var 0) (.var b.succ)) (.var b.succ) (.var 0))

/-- **The text of `veiled` is what the public reader gives**, although one match is inside the other (step REP145). -/
theorem veiled_read : (REP76.ofTm (source% veiled)).bind (Text.ofRaw (rec := true) (m := 1) id) = some (veiledT 1 0) := rfl

/-- The generated `veiled` is this text, for any two trees. -/
theorem veiled_writes {n : Nat} {rec : Bool} {m Γ : Nat} {c : Text.Calls m Bit} {s : Supply} {env : Fin Γ → Bit} {a b : Own}
    {x y : Fin Γ} (ha : a.toRef = env x) (hb : b.toRef = env y) :
    Writes n c s env (veiledT x y : Text rec m Γ) (veiled.L n s a b) 0 :=
  .bind (body := fun d => veiled.M2.L n (fun _ => d) (fun _ => b) (veiled.M1.L n (fun _ => b) (fun _ => d) a)) .free fun d =>
    .test (M := veiled.M2.L) (isTest veiled.M2.G)
      (.test (M := veiled.M1.L) (isTest veiled.M1.G) (.var x.succ ha) (.var y.succ hb) (.var 0 rfl))
      (.var 0 rfl) (.var y.succ hb)

/-- The self-call gets the step's draw, by its variable. -/
def walkT : Rec 1 where
  base := .var 0
  step := .bind .free (.bind (.self rfl fun _ => 0) (.test (.inside (veiledT 1 2)) (.var 0) (.var 1)))

/-- **Agreement at every fuel.** All premises about the generator's equations hold by `rfl`. -/
theorem walk_follows : Follows (fun n s x e => walk.L n s x (e 0)) walkT := by
  refine Rec.follows (fun k n s x e => walk.G (fun s b x => k s x (one b)) n s (e 0) x)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ => rfl) ?_ (fun _ _ _ _ => rfl) ?_
  · intro k n s i e
    rw [one_eta e]
    exact congrArg (KicsLean.Bool.L.choice i [0, 1]) (funext fun | 0 => rfl | 1 => rfl | _ + 2 => rfl)
  · intro k n s x e c h
    exact .bind (body := fun y => let r := walk.G (fun s b x => k s x (one b)) n (Supply.site 1 s) y x
        walk.M1.L n (fun _ => y) (fun _ => r) (veiled.L n (Supply.site 2 s) y (e 0))) .free fun y =>
      .bind (body := fun r => walk.M1.L n (fun _ => y) (fun _ => r) (veiled.L n (Supply.site 2 s) y (e 0)))
        (.self h rfl _ (one y) fun _ => rfl) fun r =>
          .test (M := walk.M1.L) (isTest walk.M1.G) (.inside (veiled_writes rfl rfl)) (.var 1 rfl) (.var 0 rfl)

/-- Two self-calls, at two labels. -/
def bothT : Rec 1 where
  base := .bind .free (.var 0)
  step := .post (.self rfl fun _ => 0) (.self rfl fun _ => 0)

/-- One self-call, whose answer is bound and read twice. -/
def onceT : Rec 1 where
  base := .bind .free (.var 0)
  step := .bind (.self rfl fun _ => 0) (.post (.var 0) (.var 0))

theorem both_follows : Follows (fun n s x e => both.L n s x (e 0)) bothT := by
  refine Rec.follows (fun k n s x e => both.G (fun s b x => k s x (one b)) n s (e 0) x)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ => rfl) ?_ (fun _ _ _ _ => rfl) ?_
  · intro k n s i e
    rw [one_eta e]
    exact congrArg (KicsLean.Bool.L.choice i [0, 1]) (funext fun | 0 => rfl | 1 => rfl | _ + 2 => rfl)
  · intro k n s x e c h
    exact .post (.self h rfl _ (one (e 0)) fun _ => rfl) (.self h rfl _ (one (e 0)) fun _ => rfl)

theorem once_follows : Follows (fun n s x e => once.L n s x (e 0)) onceT := by
  refine Rec.follows (fun k n s x e => once.G (fun s b x => k s x (one b)) n s (e 0) x)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ => rfl) ?_ (fun _ _ _ _ => rfl) ?_
  · intro k n s i e
    rw [one_eta e]
    exact congrArg (KicsLean.Bool.L.choice i [0, 1]) (funext fun | 0 => rfl | 1 => rfl | _ + 2 => rfl)
  · intro k n s x e c h
    exact .bind (body := fun r => KicsLean.ensure.L n r.toRef r) (.self h rfl _ (one (e 0)) fun _ => rfl) fun r =>
      .post (.var 0 rfl) (.var 0 rfl)

def gatedT : Rec 1 where
  base := .var 0
  step := .bind .free (.post (.var 0) (.self rfl fun _ => 1))

theorem gated_follows : Follows (fun n s x e => gated.L n s x (e 0)) gatedT := by
  refine Rec.follows (fun k n s x e => gated.G (fun s b x => k s x (one b)) n s (e 0) x)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ => rfl) ?_ (fun _ _ _ _ => rfl) ?_
  · intro k n s i e
    rw [one_eta e]
    exact congrArg (KicsLean.Bool.L.choice i [0, 1]) (funext fun | 0 => rfl | 1 => rfl | _ + 2 => rfl)
  · intro k n s x e c h
    exact .bind (body := fun y => KicsLean.ensure.L n y.toRef (gated.G (fun s b x => k s x (one b)) n (Supply.site 1 s) (e 0) x))
      .free fun y => .post (.var 0 rfl) (.self h rfl _ (one (e 0)) fun _ => rfl)

/-! ## Counts for known numbers -/

/-- All ways to give bits to some places. -/
def worlds : List Path → List (ID → Option Bool)
  | [] => [fun _ => none]
  | p :: ps => (worlds ps).flatMap fun f => [false, true].map fun b i => if i = .prog p then some b else f i

/-- The assignments for which a meaning is `true`, `false` and a failure, counted one by one. -/
def tally (ps : List Path) (f : (ID → Option Bool) → Option Bool) : Nat × Nat × Nat :=
  let l := (worlds ps).map f
  (l.count (some true), l.count (some false), l.count none)

/-- What the search of a generated query counts at a fuel, and whether a match was cut. -/
def counts (ps : List Path) (q : KicsLean.Program Own) (n : Nat) : Nat × Nat × Bool :=
  let c := REP69.count (ps.map (·, REP51.bitTy)) REP31.bit (fun n s => (q n s).toRef) n 200
  (c.low true, c.low false, c.reply.flags.narrowingCut)

abbrev walkPlaces : List Path := [[0], [0, 1], [0, 2, 1], [0, 1, 1], [0, 2, 1, 1]]
abbrev bothPlaces : List Path := [[0, 1, 0], [0, 2, 0]]
abbrev oncePlaces : List Path := [[0, 1, 0]]
/-- The place of a call at the label `k` of the query. -/
abbrev at' (k : Nat) : Supply := Supply.site k KicsLean.Supply.root

/-- **The meaning of the texts.** Two self-calls have two draws, and the shared one has one. -/
theorem means : (tally walkPlaces fun d => walkT.mean d 2 (at' 1) (one (d (.prog [0])))) = (20, 12, 0) ∧
    (tally bothPlaces fun d => bothT.mean d 1 (at' 0) (one (some true))) = (1, 1, 2) ∧
    (tally oncePlaces fun d => onceT.mean d 1 (at' 0) (one (some true))) = (1, 0, 1) := by decide +kernel

/-- **The search counts the same**, from fuel 1 on. A known number needs no fuel of its own. At fuel 0 the bits are cut. -/
theorem searches : [0, 1, 2].map (counts walkPlaces walkTwo.L) = [(0, 0, true), (20, 12, false), (20, 12, false)] ∧
    [0, 1, 2].map (counts bothPlaces bothOne.L) = [(0, 0, true), (1, 1, false), (1, 1, false)] ∧
    [0, 1, 2].map (counts oncePlaces onceOne.L) = [(0, 0, true), (1, 0, false), (1, 0, false)] := by decide +kernel

/-! ## An unknown number -/

/-- The assignment with the number `d` at the first unknown, and the bits `b`. -/
def given (d : Nat) (b : Path → Bool) : Valuation := REP37.val fun p => if p = [0] then num d else .app (b p).toNat []
where
  num : Nat → GTerm
    | 0 => .app 0 []
    | d + 1 => .app 1 [num d]

/-- What a query says for the numbers 0 to 3, each at the fuels 0 to 5. -/
def rows (q : KicsLean.Program Own) (b : Path → Bool) : List (List (Sem Bool)) := [0, 1, 2, 3].map fun d =>
  [0, 1, 2, 3, 4, 5].map fun n => KicsLean.Bool.L.sem (given d b) (q n KicsLean.Supply.root).toRef

/-- Short names for the tables. -/
abbrev c : Sem Bool := .cut
abbrev x : Sem Bool := .fail
abbrev t : Sem Bool := .value true
abbrev f : Sem Bool := .value false

/-- **All gates open**: the number `d` is found at the fuel `d + 1`. **All gates closed**: each number from 1 on fails at fuel 2,
however large it is. Before that both say `cut`. In the last table only the second gate is closed. -/
theorem gated_rows :
    rows anyGated.L (fun _ => true) = [[c, t, t, t, t, t], [c, c, t, t, t, t], [c, c, c, t, t, t], [c, c, c, c, t, t]] ∧
    rows anyGated.L (fun _ => false) = [[c, t, t, t, t, t], [c, c, x, x, x, x], [c, c, x, x, x, x], [c, c, x, x, x, x]] ∧
    rows anyGated.L (· != [0, 1, 1]) = [[c, t, t, t, t, t], [c, c, t, t, t, t], [c, c, c, x, x, x], [c, c, c, x, x, x]] := by
  decide +kernel

/-- `walk` never fails, so in it a `cut` is always a value that wasn't found yet. -/
theorem walk_rows :
    rows anyWalk.L (fun _ => true) = [[c, t, t, t, t, t], [c, c, t, t, t, t], [c, c, c, t, t, t], [c, c, c, c, t, t]] ∧
    rows anyWalk.L (fun _ => false) = [[c, f, f, f, f, f], [c, c, f, f, f, f], [c, c, f, f, f, f], [c, c, f, f, f, f]] := by
  decide +kernel

/-- **What `anyGated` says for every number, fuel and assignment.** From the fuel `d + 2` on it is the meaning of the text. Before
it is that or `cut`. -/
theorem anyGated_says {σ : Valuation} (hσ : KicsLean.Coherent σ) {d : Nat} (hd : KicsLean.N.L.decode (σ (.prog [0])) = some d)
    (n : Nat) : Says (d + 2 ≤ n) (KicsLean.Bool.L.sem σ (anyGated.L n KicsLean.Supply.root).toRef)
      (gatedT.mean (drawn σ) d (at' 1) (one (some true))) :=
  gated_follows.unknown hσ hd n (at' 1) (e := one .true) fun _ => rfl

/-! ## No fuel serves every number -/

/-- With open gates a number that is as large as the fuel is cut. -/
theorem gated_cut {σ : Valuation} (hσ : KicsLean.Coherent σ) (open' : ∀ s, drawn σ (Supply.idAt 0 (Supply.site 1 s)) = some true) :
    ∀ (n d : Nat) (i : ID) (s : KicsLean.Supply) (e : Fin 1 → Bit), KicsLean.N.L.decode (σ i) = some d → n ≤ d →
      KicsLean.Bool.L.sem σ (gatedT.run n (.hole i) (Supply.site 1 s) e) = .cut := by
  intro n
  induction n with
  | zero =>
    intro d i s e hd _
    obtain ⟨j, hj, h2⟩ := known_choice hd
    show KicsLean.Bool.L.sem σ (.choice i [0, 1] _) = .cut
    rw [KicsLean.Bool.L.sem, hj]
    match j, h2 with
    | 0, _ => rfl
    | 1, _ => rfl
  | succ n ih =>
    intro d i s e hd hn
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨hc, ha⟩ := known_succ hσ hd
      show KicsLean.Bool.L.sem σ (.choice i [0, 1] _) = .cut
      rw [KicsLean.Bool.L.sem, hc]
      have self := fun e => ih d (.arg 0 i) (Supply.site 1 s) e ha (Nat.le_of_succ_le_succ hn)
      have body : ∀ y, KicsLean.Bool.L.sem σ y = .cut →
          KicsLean.Bool.L.sem σ (KicsLean.ensure.L n (.hole (Supply.idAt 0 (Supply.site 1 s))) y) = .cut := by
        intro y hy
        rw [REP31.ensure_eq]
        rcases test_sem (σ := σ) y .fail n (.hole (Supply.idAt 0 (Supply.site 1 s))) with h | h
        · rw [h, show KicsLean.Bool.L.sem σ (.hole (Supply.idAt 0 (Supply.site 1 s))) = .value true from
            congrArg Sem.ofOption (open' s)]
          exact hy
        · exact h.2
      cases n <;> exact body _ (self (push (.hole (Supply.idAt 0 (Supply.site 1 s))) e ∘ fun _ => 1))

/-- **No fuel serves every number**: at each fuel `anyGated` is cut for some assignment that has the value `true`. So no one text
without fuel can agree with it, as the texts of steps REP135 and REP146 do. -/
theorem no_uniform (n : Nat) : ∃ σ, KicsLean.Coherent σ ∧ KicsLean.Bool.L.sem σ (anyGated.L n KicsLean.Supply.root).toRef = .cut ∧
    KicsLean.Bool.L.sem σ (anyGated.L (n + 2) KicsLean.Supply.root).toRef = .value true := by
  have hd : ∀ d, KicsLean.N.L.decode (given.num d) = some d := fun d => by
    induction d with
    | zero => rfl
    | succ d ih => simp only [given.num, KicsLean.N.L.decode, ih]; rfl
  have hσ : KicsLean.Coherent (given n fun _ => true) := REP37.val_coherent _
  have draws : ∀ s, drawn (given n fun _ => true) (Supply.idAt 0 (Supply.site 1 s)) = some true := fun _ => rfl
  refine ⟨given n fun _ => true, hσ, ?_, ?_⟩
  · show KicsLean.Bool.L.sem _ (gated.L n (at' 1) (.hole (.prog [0])) .true).toRef = _
    exact (congrArg _ (gated_follows n (at' 1) (.hole (.prog [0])) (one .true))).trans
      (gated_cut hσ draws n n (.prog [0]) KicsLean.Supply.root _ (hd n) (Nat.le_refl n))
  · have h := (anyGated_says hσ (hd n) (n + 2)).resolve_right fun h => h.1 (Nat.le_refl _)
    have go : ∀ d s, gatedT.mean (drawn (given n fun _ => true)) d (Supply.site 1 s) (one (some true)) = some true := fun d => by
      induction d with
      | zero => exact fun _ => rfl
      | succ d ih => exact fun s => ih _
    rw [go n] at h; exact h

/-! ## The controls -/

/-- **A cut isn't a failure.** For the number 1 with an open gate `anyGated` is cut at fuel 1 and `true` at fuel 2. -/
theorem cut_isnt_failure : KicsLean.Bool.L.sem (given 1 fun _ => true) (anyGated.L 1 KicsLean.Supply.root).toRef = .cut ∧
    KicsLean.Bool.L.sem (given 1 fun _ => true) (anyGated.L 2 KicsLean.Supply.root).toRef = .value true := by decide +kernel

/-- **Two self-calls aren't one that is shared.** The program of `both` doesn't follow the text of `once`. -/
theorem shared_refused : ¬ Follows (fun n s x e => both.L n s x (e 0)) onceT := fun h => by
  have := congrArg (KicsLean.Bool.L.sem (REP37.val fun p => .app (if p = [0, 1] then 1 else 0) []))
    (h 1 KicsLean.Supply.root (.succ .zero) (one .true))
  exact absurd this (by decide +kernel)

-- **What is missing**: the public reader has no text for a recursion that changes an argument, as `walk` does.
/--
error: source%: the recursive call must be on the predecessor, with the other parameters unchanged
  LogicSkel.Cleap.Tests.REP157Queries.walk p #0
-/
#guard_msgs in #check source% anyWalk

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP157.Rec.follows' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP157.Rec.follows
/-- info: 'Cleap.REP157.Rec.run_says' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP157.Rec.run_says
/-- info: 'Cleap.REP157.Rec.fail_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP157.Rec.fail_real
/-- info: 'Cleap.REP157.Follows.unknown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP157.Follows.unknown
/-- info: 'Cleap.REP157.Follows.known' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP157.Follows.known
/-- info: 'Cleap.Tests.REP157Client.walk_follows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms walk_follows
/-- info: 'Cleap.Tests.REP157Client.both_follows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms both_follows
/-- info: 'Cleap.Tests.REP157Client.once_follows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms once_follows
/-- info: 'Cleap.Tests.REP157Client.gated_follows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms gated_follows
/-- info: 'Cleap.Tests.REP157Client.searches' does not depend on any axioms -/
#guard_msgs in #print axioms searches
/-- info: 'Cleap.Tests.REP157Client.no_uniform' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_uniform

end Cleap.Tests.REP157Client
