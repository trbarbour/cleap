import Cleap.Bridge.REP17Constructor
import Cleap.Bridge.REP20Table
library_module bridge

/-!
# Cleap.Bridge.REP26Marked: the constructor test of a pair as an ordinary term (step REP26)

doc/TASK-LEAN-AFTER-562.md, REP26; doc/DESIGN.md D24, D33, Q22. Steps REP11 and REP20 speak of queries that `Follow` a
term of step C6. Step REP17's constructor observation has a relation of its own, `SeenFollows`, since no **client** of
C6 is the constructor test. But for each closed pair `e` there is a **term** that does what the test of `e` does: the
first projection of the marked pair of step REP9 (`seenTerm e`).

* **`target_seenTerm`**: the translation of `seenTerm e` *is* the reference's constructor test on the translation of
  `e`: one value, with the same identities. The marks add no choice, so no number moves.
* **`seenFollows_iff`**: so `SeenFollows t e n` is `Follows` for `seenTerm e`, and all that holds of `Follows` holds of
  the fifth observation: what is seen of it, plain steps, ends, rounds, and which other sources it fits.
* **`covers_iff_see`**: the table premise `Covers` of step REP17 is exactly that the program is seen, in the
  words of step REP11, as REP9's test.
-/

namespace Cleap.Trace.Five

open KicsLean
open Cleap.Trace.Demand (seenRef)
open Cleap.Trace.Constructor (SeenFollows Covers refPair seenTarget reported report trail named)
open Cleap.Trace.Seen (STm up mark markCtx markVar srun soutcome run_mark)
open Cleap.Trace.See (see logBy)

/-! ## A marked value and the value -/

/-- **A pair with marks, and the pair**: the same choices outside, a mark at the constructor, and the fields each by its
own relation. -/
inductive MarkedPair {α β α' β' : Type} (R : α' → α → Prop) (S : β' → β → Prop) :
    Pair.L KicsLean.Bool.L (Pair.L α' β') → Pair.L α β → Prop
  | mk {x' : α'} {y' : β'} {x : α} {y : β} (hx : R x' x) (hy : S y' y) :
      MarkedPair R S (.mk .false (.mk x' y')) (.mk x y)
  | fail : MarkedPair R S .fail .fail
  | cut : MarkedPair R S .cut .cut
  | choice (i : ID) (ars : List Nat) {f : Nat → Pair.L KicsLean.Bool.L (Pair.L α' β')} {g : Nat → Pair.L α β}
      (h : ∀ k, MarkedPair R S (f k) (g k)) : MarkedPair R S (.choice i ars f) (.choice i ars g)

/-- A bit without an unknown and without an assumption. No closed term gives another one. -/
inductive PlainBit : KicsLean.Bool.L → Prop
  | false : PlainBit .false
  | true : PlainBit .true
  | fail : PlainBit .fail
  | cut : PlainBit .cut
  | choice (i : ID) (ars : List Nat) {f : Nat → KicsLean.Bool.L} (h : ∀ k, PlainBit (f k)) :
      PlainBit (.choice i ars f)

/-- A marked value and the value, at every type. A bit has no mark. -/
def Marked : (a : Ty) → L a.mark → L a → Prop
  | .bit => fun x y => x = y ∧ PlainBit y
  | .pair a b => MarkedPair (Marked a) (Marked b)

namespace Marked

theorem fail : (a : Ty) → Marked a NonDet.fail NonDet.fail
  | .bit => ⟨rfl, .fail⟩
  | .pair _ _ => MarkedPair.fail

theorem cut : (a : Ty) → Marked a NonDet.cut NonDet.cut
  | .bit => ⟨rfl, .cut⟩
  | .pair _ _ => MarkedPair.cut

theorem choice : (a : Ty) → (i : ID) → (ars : List Nat) → {f : Nat → L a.mark} → {g : Nat → L a} →
    (∀ k, Marked a (f k) (g k)) → Marked a (NonDet.choice i ars f) (NonDet.choice i ars g)
  | .bit, i, ars, _, _, h => ⟨congrArg (NonDet.choice i ars) (funext fun k => (h k).1), .choice i ars fun k => (h k).2⟩
  | .pair _ _, i, ars, _, _, h => MarkedPair.choice i ars h

theorem choice2 {a : Ty} (i : ID) {x y : Unit → L a.mark} {x' y' : Unit → L a} (hx : Marked a (x ()) (x' ()))
    (hy : Marked a (y ()) (y' ())) : Marked a (kics.choice2 i x y) (kics.choice2 i x' y') :=
  .choice a i [0, 0] fun
    | 0 => hx
    | 1 => hy
    | _ + 2 => .fail a

theorem lit : (b : Bool) → Marked .bit (kics.lit b) (kics.lit b)
  | false => ⟨rfl, .false⟩
  | true => ⟨rfl, .true⟩

/-- `if`. The condition is a bit, and has no mark. -/
theorem ite {a : Ty} (n : Nat) {x y : Unit → L a.mark} {x' y' : Unit → L a} (hx : Marked a (x ()) (x' ()))
    (hy : Marked a (y ()) (y' ())) {c c' : KicsLean.Bool.L} (h : Marked .bit c c') :
    Marked a (kics.ite n x y c) (kics.ite n x' y' c') := by
  obtain ⟨rfl, hc⟩ := h
  have key : ∀ (k : KicsLean.Bool.L → L a.mark) (k' : KicsLean.Bool.L → L a),
      Marked a (iteG k x y c) (iteG k' x' y' c) := fun k k' => by
    induction hc with
    | false => exact hx
    | true => exact hy
    | fail => exact .fail a
    | cut => exact .cut a
    | choice i ars _ ih => exact .choice a i ars ih
  cases n <;> exact key _ _

/-- The first field of the inner pair is the first field. -/
theorem fst {a b : Ty} (n : Nat) {p : L (Ty.pair a b).mark} {p' : L (.pair a b)} (h : Marked (.pair a b) p p') :
    Marked a (kics.fst n (kics.snd n p)) (kics.fst n p') := by
  have key : ∀ (k : Pair.L (L a.mark) (L b.mark) → L a.mark)
      (j : Pair.L KicsLean.Bool.L (Pair.L (L a.mark) (L b.mark)) → Pair.L (L a.mark) (L b.mark))
      (k' : Pair.L (L a) (L b) → L a), Marked a (KicsLean.fst.G k (sndG j p)) (KicsLean.fst.G k' p') := fun k j k' => by
    induction h with
    | mk hx _ => exact hx
    | fail => exact .fail a
    | cut => exact .cut a
    | choice i ars _ ih => exact .choice a i ars ih
  cases n <;> exact key _ _ _

theorem snd {a b : Ty} (n : Nat) {p : L (Ty.pair a b).mark} {p' : L (.pair a b)} (h : Marked (.pair a b) p p') :
    Marked b (kics.snd n (kics.snd n p)) (kics.snd n p') := by
  have key : ∀ (k : Pair.L (L a.mark) (L b.mark) → L b.mark)
      (j : Pair.L KicsLean.Bool.L (Pair.L (L a.mark) (L b.mark)) → Pair.L (L a.mark) (L b.mark))
      (k' : Pair.L (L a) (L b) → L b), Marked b (sndG k (sndG j p)) (sndG k' p') := fun k j k' => by
    induction h with
    | mk _ hy => exact hy
    | fail => exact .fail b
    | cut => exact .cut b
    | choice i ars _ ih => exact .choice b i ars ih
  cases n <;> exact key _ _ _

/-- **The mark is the constructor test**: one value, at every level. -/
theorem seen {a b : Ty} (n : Nat) {p : L (Ty.pair a b).mark} {p' : L (.pair a b)} (h : Marked (.pair a b) p p') :
    kics.fst (a := .bit) (b := .pair a.mark b.mark) n p = seenRef (show Pair.L (L a) (L b) from p') := by
  have key : ∀ k : Pair.L KicsLean.Bool.L (Pair.L (L a.mark) (L b.mark)) → KicsLean.Bool.L,
      KicsLean.fst.G k p = seenRef (show Pair.L (L a) (L b) from p') := fun k => by
    induction h with
    | mk _ _ => rfl
    | fail => rfl
    | cut => rfl
    | choice i ars _ ih => exact congrArg (KicsLean.Bool.L.choice i ars) (funext ih)
  cases n <;> exact key _

end Marked

/-! ## The translation of a marked term -/

/-- One row of names, marked and not. -/
inductive RowMarked : {Γ : Ctx} → Row kics.Name (markCtx Γ) → Row kics.Name Γ → Prop
  | nil : RowMarked (Γ := []) .nil .nil
  | shared {Γ : Ctx} {a : Ty} {τ : Row kics.Name (markCtx Γ)} {τ' : Row kics.Name Γ} {x : L a.mark} {x' : L a}
      (hx : Marked a x x') (h : RowMarked τ τ') :
      RowMarked (Γ := .shared a :: Γ) (.cons (b := .shared a.mark) x τ) (.cons (b := .shared a) x' τ')
  | code {Γ : Ctx} {a : Ty} {τ : Row kics.Name (markCtx Γ)} {τ' : Row kics.Name Γ} {f : Supply → L a.mark}
      {f' : Supply → L a} (hf : ∀ s, Marked a (f s) (f' s)) (h : RowMarked τ τ') :
      RowMarked (Γ := .code a :: Γ) (.cons (b := .code a.mark) f τ) (.cons (b := .code a) f' τ')

theorem RowMarked.get_shared {Γ : Ctx} {τ : Row kics.Name (markCtx Γ)} {τ' : Row kics.Name Γ} (h : RowMarked τ τ')
    {a : Ty} (x : Var Γ (.shared a)) : Marked a (τ.get (markVar x)) (τ'.get x) := by
  induction h with
  | nil => cases x
  | shared hx _ ih => cases x with
    | here => exact hx
    | there x => exact ih x
  | code _ _ ih => cases x with
    | there x => exact ih x

theorem RowMarked.get_code {Γ : Ctx} {τ : Row kics.Name (markCtx Γ)} {τ' : Row kics.Name Γ} (h : RowMarked τ τ')
    {a : Ty} (x : Var Γ (.code a)) (s : Supply) : Marked a (τ.get (markVar x) s) (τ'.get x s) := by
  induction h with
  | nil => cases x
  | code hf _ ih => cases x with
    | here => exact hf s
    | there x => exact ih x
  | shared _ _ ih => cases x with
    | there x => exact ih x

/-- **The marks add no choice**, so the numbers stay. -/
theorem sites_mark : ∀ {Γ : Ctx} {a : Ty} (e : Tm Γ a), (mark (up e)).sites = e.sites
  | _, _, .lit _ => rfl
  | _, _, .choice _ e₀ e₁ => by simp only [up, mark, Tm.sites, sites_mark e₀, sites_mark e₁]
  | _, _, .ite c e₀ e₁ =>
    congr (congrArg HAdd.hAdd (congr (congrArg HAdd.hAdd (sites_mark c)) (sites_mark e₀))) (sites_mark e₁)
  | _, _, .pair e₁ e₂ => by simp only [up, mark, Tm.sites, sites_mark e₁, sites_mark e₂, Nat.zero_add]
  | _, _, .fst e => sites_mark e
  | _, _, .snd e => sites_mark e
  | _, _, .var _ => rfl
  | _, _, .call _ => rfl
  | _, _, .letS e e' => congr (congrArg HAdd.hAdd (sites_mark e)) (sites_mark e')
  | _, _, .letN _ e' => sites_mark e'

/-- **The translation of the marked term is the translation of the term, with marks**, in any environment. -/
theorem tr_marked (n : Nat) : ∀ {Γ : Ctx} {a : Ty} (e : Tm Γ a) {τ : Row kics.Name (markCtx Γ)} {τ' : Row kics.Name Γ},
    RowMarked τ τ' → ∀ (s : Supply) (i : Nat), Marked a (tr kics n (mark (up e)) τ s i) (tr kics n e τ' s i)
  | _, _, .lit b, _, _, _, _, _ => .lit b
  | _, a, .choice _ e₀ e₁, τ, τ', h, s, i => by
    simp only [up, mark, tr, sites_mark]
    exact Marked.choice2 (a := a) _ (tr_marked n e₀ h s _) (tr_marked n e₁ h s _)
  | _, _, .ite c e₀ e₁, _, _, h, s, i => by
    have hc : Tm.sites (a := .bit) (mark (up c)) = c.sites := sites_mark c
    simp only [up, mark, tr, sites_mark, hc]
    exact .ite n (tr_marked n e₀ h s _) (tr_marked n e₁ h s _) (tr_marked n c h s i)
  | _, _, .pair e₁ e₂, _, _, h, s, i => by
    simp only [up, mark, tr, sites_mark, Tm.sites, Nat.add_zero]
    exact MarkedPair.mk (tr_marked n e₁ h s i) (tr_marked n e₂ h s _)
  | _, _, .fst e, _, _, h, s, i => .fst n (tr_marked n e h s i)
  | _, _, .snd e, _, _, h, s, i => .snd n (tr_marked n e h s i)
  | _, _, .var x, _, _, h, _, _ => h.get_shared x
  | _, _, .call x, _, _, h, s, i => h.get_code x (i :: s)
  | _, _, .letS e e', _, _, h, s, i => by
    simp only [up, mark, tr, sites_mark]
    exact tr_marked n e' (.shared (tr_marked n e h s i) h) s _
  | _, _, .letN e e', _, _, h, s, i => tr_marked n e' (.code (fun s' => tr_marked n e h s' 0) h) s i

/-! ## The constructor test as a term -/

section Test

variable {a b : Ty}

/-- **The constructor test of `e`, as a term of step C6**: the mark of the marked pair. It is a term for each `e`, and
not a client: no client of C6 does this for every pair (`seen_not_definable`, step REP5). -/
def seenTerm (e : Tm [] (.pair a b)) : Tm [] .bit := mark (.seen (up e))

/-- **Its translation is the reference's constructor test**: one value, at every level. -/
theorem target_seenTerm (e : Tm [] (.pair a b)) (n : Nat) : target (seenTerm e) n = seenTarget e n :=
  (tr_marked n e .nil Supply.root 0).seen n

/-- Its outcomes are those of REP9's test. -/
theorem outcome_seenTerm (e : Tm [] (.pair a b)) (ks : List Bool) :
    Obs.outcome (run (seenTerm e) ks) = soutcome (srun (.seen (up e)) ks) := by
  refine (run_mark (.seen (up e)) ks).trans ?_
  cases soutcome (srun (.seen (up e)) ks) <;> rfl

variable {t : _root_.Bool.L} {e e' : Tm [] (.pair a b)} {n n' : Nat}

/-- **The fifth observation is an observation like the other four**: to follow the constructor test of `e` is to follow
the term `seenTerm e`. This was the missing lemma. -/
theorem seenFollows_iff : SeenFollows t e n ↔ Follows (Own.outputs .bit) t (seenTerm e) n := by
  unfold Follows
  rw [target_seenTerm]
  exact Iff.rfl

/-! ### One observation, seen in two ways -/

/-- What step REP11 sees of a reading. -/
def viewWalk (P : ID → Option Nat) : Walk _root_.Bool.L → See.Seen (Option Nat) .bit
  | .ok v D ks => .ok (Outputs.bit.read v) (logBy P D) ks
  | .need i => .need (P i)
  | .bad => .stuck

/-- The trail of step REP17 is what is seen, wherever it has no error. -/
theorem see_trail {t : _root_.Bool.L} {P : ID → Option Nat} : ∀ (ks : List Bool) {D : DecisionMap},
    trail (Normalize.probe · t) ks D ≠ .bad →
      see (Own.outputs .bit) P t ks D = viewWalk P (trail (Normalize.probe · t) ks D)
  | [], D, h => by
    unfold trail at h ⊢
    cases hp : Normalize.probe D t with
    | value v => exact See.see_value hp []
    | need i ars =>
      refine (See.see_nil hp).trans ?_
      simp only [hp] at h ⊢
      cases ha : isTwo ars with
      | false => rw [ha] at h; exact (h rfl).elim
      | true => rfl
    | _ => simp only [hp] at h; exact (h rfl).elim
  | k :: ks, D, h => by
    have ih := fun i => see_trail (t := t) (P := P) ks (D := (i, dec k) :: D)
    unfold trail at h ⊢
    cases hp : Normalize.probe D t with
    | value v => exact See.see_value hp (k :: ks)
    | need i ars =>
      refine (See.see_cons hp k ks).trans ?_
      simp only [hp] at h ⊢
      cases ha : isTwo ars with
      | false => rw [ha] at h; exact (h rfl).elim
      | true => rw [ha] at h; exact ih i h
    | _ => simp only [hp] at h; exact (h rfl).elim

/-- A table that has a place for every decision reads the events of the source, and the two readings are one. -/
theorem log_iff_named {P : ID → Option Nat} : ∀ {D : DecisionMap} {l : List Event},
    logBy P D = l.map eventView ↔ named P D = some l := by
  intro D l
  constructor
  · intro h
    have := Constructor.named_of_log (P := P) (l := l.reverse) (D := D) (by
      rw [List.map_reverse, ← h]
      exact List.reverse_reverse _)
    rwa [List.reverse_reverse] at this
  · induction D generalizing l with
    | nil => intro h; cases h; rfl
    | cons d D ih =>
      intro h
      unfold named at h
      cases hp : P d.1 with
      | none => rw [hp] at h; cases h
      | some i => cases hn : named P D with
        | none => rw [hp, hn] at h; cases h
        | some m =>
          rw [hp, hn] at h
          cases h
          have hm := ih hn
          unfold logBy at hm ⊢
          rw [List.map_cons, List.reverse_cons, hm, List.map_append]
          show _ ++ [(P d.1, altOf d.2)] = _ ++ [(some i, altOf d.2)]
          rw [hp]

theorem view_iff_report {P : ID → Option Nat} {w : Walk _root_.Bool.L} {o : Obs.Out (Val .bit)} (hw : w ≠ .bad) :
    viewWalk P w = See.seen o ↔ report P w = some o := by
  cases w with
  | bad => exact (hw rfl).elim
  | need i =>
    show See.Seen.need (P i) = _ ↔ (P i).map _ = _
    cases o <;> cases P i <;> constructor <;> intro h <;> cases h <;> rfl
  | ok v D ks =>
    show See.Seen.ok (Outputs.bit.read v) (logBy P D) ks = _ ↔ (match Outputs.bit.read v, named P D with
      | some v, some l => some (Obs.Out.ok v l ks)
      | _, _ => none) = some o
    have hl := fun l => log_iff_named (P := P) (D := D) (l := l)
    generalize Outputs.bit.read v = u
    revert hl
    generalize logBy P D = l'
    generalize named P D = m
    intro hl
    cases o with
    | need i => cases u <;> cases m <;> exact ⟨nofun, nofun⟩
    | stuck => cases u <;> cases m <;> exact ⟨nofun, nofun⟩
    | ok w l r =>
      constructor
      · intro h
        obtain ⟨rfl, _, rfl⟩ := See.Seen.ok.inj h
        rw [(hl l).mp (See.Seen.ok.inj h).2.1]
      · intro h
        cases u with
        | none => cases h
        | some u => cases m with
          | none => cases h
          | some m =>
            cases h
            exact congrArg (See.Seen.ok _ · _) ((hl _).mpr rfl)

/-- **The table premise of step REP17 is exact for this observation too**: the program is seen as REP9's constructor
test of `e`, at every list, if and only if the table covers the constructor of `e`. -/
theorem covers_iff_see {P : ID → Option Nat} (h : SeenFollows t e n) :
    (∀ ks, see (Own.outputs .bit) P t ks [] = See.seen (Obs.outcome (run (seenTerm e) ks))) ↔ Covers P e n := by
  refine Iff.trans (forall_congr' fun ks => ?_) h.report_iff
  have hb : trail (Normalize.probe · t) ks [] ≠ .bad := fun hb => by
    have hl := h.trail_like ks
    have hw := Constructor.walk_not_bad e n ks
    rw [hb] at hl
    revert hl hw
    cases walkPair (refPair e n) [] ks <;> intro hl hw <;> first | exact hw rfl | exact hl.elim
  rw [see_trail ks hb, outcome_seenTerm]
  exact view_iff_report hb

/-- **Which other sources a constructor observation fits**, by step REP20: those whose test asks the same questions. -/
theorem seenFollows_iff_ids (h : SeenFollows t e n) :
    SeenFollows t e' n' ↔ See.SameIds (seenTerm e) n (seenTerm e') n' :=
  seenFollows_iff.trans (See.Follows.iff_ids (seenFollows_iff.mp h))

end Test

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.Five.target_seenTerm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms target_seenTerm
/-- info: 'Cleap.Trace.Five.seenFollows_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms seenFollows_iff
/-- info: 'Cleap.Trace.Five.covers_iff_see' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms covers_iff_see

end Cleap.Trace.Five
