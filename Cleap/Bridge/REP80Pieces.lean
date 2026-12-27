import Cleap.Bridge.REP80World

/-!
# Cleap.Bridge.REP80Pieces: every piece of a program is a tree (step REP80)

doc/TASK-LEAN-AFTER-867.md; doc/DESIGN.md D24, D33, Q22. A piece `e` uses an environment `d` of two bits. It is run at
one or more supplies, `s j`.

* `Reads Q o Φ`: from the maps in `Φ`, the readings `o`, one for each supply, do what the tree `Q` says: end, toss at a
  place that is the same for all of them, or ask for a field first.
* **`tr_reads`**, by induction on the program: every program has such a tree, one for all its runs.
* **`run_sees`**: so the runs of the tree in the world `fields` are the runs of the piece.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

open KicsLean Uses
open PairEnv (Two beside_refl)

section Pieces

variable {κ : Type} (d : Tm [] Duo) (P : ID → Option Nat) (s : κ → Supply)

/-- The maps after one more decision. -/
def Took (Φ : κ → DecisionMap → Prop) (w : List Nat) (k : Bool) (j : κ) (G : DecisionMap) : Prop :=
  ∃ F, Φ j F ∧ G = (.prog (w ++ s j), dec k) :: F
/-- The maps after a field has been read, with the value `v`. -/
def Knew (Φ : κ → DecisionMap → Prop) (l v : Bool) (j : κ) (G : DecisionMap) : Prop :=
  ∃ F ks r, Φ j F ∧ readF d l F ks = .ok v G r

/-- **The readings do what the tree says**, from each map in `Φ`. -/
def Reads : Pc → (κ → DecisionMap → List Bool → Walk Bool) → (κ → DecisionMap → Prop) → Prop
  | .done b, o, Φ => ∀ j F, Φ j F → ∀ E, Ext F E → ∀ ks, o j E ks = .ok b E ks
  | .toss p A B, o, Φ => ∃ w, w ≠ [] ∧ (∀ j, P (.prog (w ++ s j)) = p) ∧ (∀ j F, Φ j F →
      F.lookup (.prog (w ++ s j)) = none ∧ o j F [] = .need (.prog (w ++ s j)) ∧
        ∀ k ks, o j F (k :: ks) = o j ((.prog (w ++ s j), dec k) :: F) ks) ∧
      Reads A o (Took s Φ w false) ∧ Reads B o (Took s Φ w true)
  | .ask l A B, o, Φ => (∀ j F, Φ j F → ∀ ks, o j F ks = (readF d l F ks).bind fun _ F ks => o j F ks) ∧
      Reads A o (Knew d Φ l false) ∧ Reads B o (Knew d Φ l true)

/-- What has been decided for the runs so far is the same for each supply. -/
def Known (Φ : κ → DecisionMap → Prop) : Prop := ∃ A : List Nat → Option Bool, ∀ j F, Φ j F → TwoMap F ∧
  ∀ w, w ≠ [] → F.lookup (.prog (w ++ s j)) = (A w).map dec

/-- The runs have their choices apart from the environment. -/
def Apart : Prop := ∀ j i, Under (s j) i → ¬ OfEnv d i

variable {d P s} {Φ : κ → DecisionMap → Prop} {o o' : κ → DecisionMap → List Bool → Walk Bool}

theorem under_of {s : Supply} : ∀ {w : List Nat}, w ≠ [] → Under s (.prog (w ++ s))
  | [], h => (h rfl).elim
  | [k], _ => ⟨[], k, rfl⟩
  | a :: b :: w, _ => by
    obtain ⟨q, k, h⟩ := under_of (s := s) (w := b :: w) (List.cons_ne_nil _ _)
    injection h with h
    exact ⟨a :: q, k, congrArg (fun x => ID.prog (a :: x)) h⟩

theorem lookup_env {D : DecisionMap} (hD : TwoMap D) {l : Bool} {ks r : List Bool} {v : Bool} {D' : DecisionMap}
    (h : readF d l D ks = .ok v D' r) : TwoMap D' ∧ Ext D D' ∧ ∀ i, ¬ OfEnv d i → D'.lookup i = D.lookup i := by
  obtain ⟨n, rfl, hn, hR⟩ := adds_of_sim (copy_local d 0 [] hD fun _ _ => rfl) h
  exact ⟨two_append hn hD, (demand_ends _ _ h).ext,
    fun i hi => LookOn.outside (R := fun j => ¬ OfEnv d j) (fun x hx hu => hu (hR x hx)) i hi⟩

theorem Known.took (h : Known s Φ) (w : List Nat) (k : Bool) : Known s (Took s Φ w k) := by
  obtain ⟨A, h⟩ := h
  refine ⟨fun w' => if w' = w then some k else A w', ?_⟩
  rintro j _ ⟨F, hF, rfl⟩
  obtain ⟨T, h⟩ := h j F hF
  refine ⟨T.cons _ k, fun w' hw => ?_⟩
  by_cases e : w' = w
  · subst e
    rw [Grows.lookup_cons_self]
    show _ = Option.map dec (if w' = w' then some k else A w')
    rw [ite_eq_left rfl]
    rfl
  · rw [Grows.lookup_cons_ne fun h => e (List.append_cancel_right (by injection h))]
    show _ = Option.map dec (if w' = w then some k else A w')
    rw [ite_eq_right e]
    exact h w' hw

theorem Known.knew (hs : Apart d s) (h : Known s Φ) (l v : Bool) : Known s (Knew d Φ l v) := by
  obtain ⟨A, h⟩ := h
  refine ⟨A, ?_⟩
  rintro j G ⟨F, ks, r, hF, e⟩
  obtain ⟨T, h⟩ := h j F hF
  obtain ⟨T', _, l'⟩ := lookup_env T e
  exact ⟨T', fun w hw => (l' _ (hs j _ (under_of hw))).trans (h w hw)⟩

theorem Known.two (h : Known s Φ) {j : κ} {F : DecisionMap} (hF : Φ j F) : TwoMap F :=
  let ⟨_, h⟩ := h
  (h j F hF).1

theorem Reads.not_bad (hs : Apart d s) : ∀ {Q : Pc} {Φ : κ → DecisionMap → Prop}, Reads d P s Q o Φ → Known s Φ →
    ∀ {j F}, Φ j F → ∀ ks, o j F ks ≠ .bad
  | .done _, _, h, _, _, _, hF, ks => by rw [h _ _ hF _ (Ext.refl _)]; exact nofun
  | .toss _ _ _, _, ⟨w, _, _, h, h₁, h₂⟩, k, j, F, hF, ks => by
    match ks with
    | [] => rw [(h j F hF).2.1]; exact nofun
    | false :: ks => rw [(h j F hF).2.2]; exact h₁.not_bad hs (k.took w _) ⟨F, hF, rfl⟩ ks
    | true :: ks => rw [(h j F hF).2.2]; exact h₂.not_bad hs (k.took w _) ⟨F, hF, rfl⟩ ks
  | .ask l _ _, _, ⟨h, h₁, h₂⟩, k, j, F, hF, ks => by
    rw [h j F hF]
    cases e : readF d l F ks with
    | need i => exact nofun
    | bad => exact ((readF_like (k.two hF) (fun _ _ => rfl) ks).left e).elim
    | ok v G r =>
      cases v
      · exact h₁.not_bad hs (k.knew hs l _) ⟨F, ks, r, hF, e⟩ r
      · exact h₂.not_bad hs (k.knew hs l _) ⟨F, ks, r, hF, e⟩ r

/-- **Readings that say the same where the first has no error.** -/
theorem Reads.congr (hs : Apart d s) : ∀ {Q : Pc} {Φ : κ → DecisionMap → Prop}, Reads d P s Q o Φ → Known s Φ →
    (∀ j F, Φ j F → ∀ E, Ext F E → ∀ ks, o j E ks ≠ .bad → o' j E ks = o j E ks) → Reads d P s Q o' Φ
  | .done _, _, h, _, c => fun j F hF E hE ks => by
    have e := h j F hF E hE ks
    exact (c j F hF E hE ks (by rw [e]; exact nofun)).trans e
  | .toss _ _ _, _, hr@⟨w, hw, p, h, h₁, h₂⟩, k, c => by
    have b := fun {j F} (hF : _) => hr.not_bad hs k (j := j) (F := F) hF
    have ext := fun {j F} (hF : _) (b : Bool) => Ext.cons (h j F hF).1 (dec b)
    refine ⟨w, hw, p, fun j F hF => ⟨(h j F hF).1, ?_, fun k ks => ?_⟩, h₁.congr hs (k.took w _) ?_,
      h₂.congr hs (k.took w _) ?_⟩
    · exact (c j F hF F (Ext.refl F) [] (b hF [])).trans (h j F hF).2.1
    · have e := (h j F hF).2.2 k ks
      rw [c j F hF F (Ext.refl F) _ (b hF _), e]
      exact (c j F hF _ (ext hF k) ks (by rw [← e]; exact b hF _)).symm
    · rintro j _ ⟨F, hF, rfl⟩ E hE
      exact c j F hF E ((ext hF _).trans hE)
    · rintro j _ ⟨F, hF, rfl⟩ E hE
      exact c j F hF E ((ext hF _).trans hE)
  | .ask l _ _, Φ, hr@⟨h, h₁, h₂⟩, k, c => by
    have ext : ∀ {v j G}, Knew d Φ l v j G → ∃ F, Φ j F ∧ Ext F G := fun ⟨F, _, _, hF, e⟩ =>
      ⟨F, hF, (demand_ends _ _ e).ext⟩
    have next : ∀ {v j G}, Knew d Φ l v j G → ∀ E, Ext G E → ∀ ks, o j E ks ≠ .bad → o' j E ks = o j E ks :=
      fun hG E hE => let ⟨F, hF, e⟩ := ext hG; c _ F hF E (e.trans hE)
    refine ⟨fun j F hF ks => ?_, h₁.congr hs (k.knew hs l _) fun j G hG => next hG,
      h₂.congr hs (k.knew hs l _) fun j G hG => next hG⟩
    rw [c j F hF F (Ext.refl F) ks (hr.not_bad hs k hF ks), h j F hF]
    cases e : readF d l F ks with
    | need i => rfl
    | bad => rfl
    | ok v G r =>
      have hG : Knew d Φ l v j G := ⟨F, ks, r, hF, e⟩
      refine (next hG G (Ext.refl G) r ?_).symm
      cases v
      · exact h₁.not_bad hs (k.knew hs l _) hG r
      · exact h₂.not_bad hs (k.knew hs l _) hG r

/-- One reading after another. -/
theorem Reads.bind (hs : Apart d s) {f : κ → Bool → DecisionMap → List Bool → Walk Bool}
    (hf : ∀ b (Φ : κ → DecisionMap → Prop), Known s Φ → ∃ Q, Reads d P s Q (fun j => f j b) Φ) :
    ∀ {Q : Pc} {Φ : κ → DecisionMap → Prop}, Reads d P s Q o Φ → Known s Φ →
      ∃ Q', Reads d P s Q' (fun j D ks => (o j D ks).bind (f j)) Φ
  | .done b, Φ, h, k => by
    obtain ⟨Q, hQ⟩ := hf b Φ k
    exact ⟨Q, hQ.congr hs k fun j F hF E hE ks _ => by rw [h j F hF E hE]; rfl⟩
  | .toss p _ _, _, ⟨w, hw, hp, h, h₁, h₂⟩, k => by
    obtain ⟨A, hA⟩ := h₁.bind hs hf (k.took w _)
    obtain ⟨B, hB⟩ := h₂.bind hs hf (k.took w _)
    refine ⟨.toss p A B, w, hw, hp, fun j F hF => ⟨(h j F hF).1, ?_, fun k ks => ?_⟩, hA, hB⟩
    · exact congrArg (Walk.bind · _) (h j F hF).2.1
    · exact congrArg (Walk.bind · _) ((h j F hF).2.2 k ks)
  | .ask l _ _, _, ⟨h, h₁, h₂⟩, k => by
    obtain ⟨A, hA⟩ := h₁.bind hs hf (k.knew hs l _)
    obtain ⟨B, hB⟩ := h₂.bind hs hf (k.knew hs l _)
    exact ⟨.ask l A B, fun j F hF ks => (congrArg (Walk.bind · _) (h j F hF ks)).trans (Walk.bind_assoc ..), hA, hB⟩

/-! ## Programs -/

/-- **Each bit of the value has a tree**, one for all supplies. -/
def Good (d : Tm [] Duo) (P : ID → Option Nat) (s : κ → Supply) (a : Ty) (x : κ → L a) : Prop :=
  ∀ (l : Leaf a) (Φ : κ → DecisionMap → Prop), Known s Φ → ∃ Q, Reads d P s Q (fun j => demand l (x j)) Φ

/-- Rows of names with trees. -/
inductive Goods (d : Tm [] Duo) (P : ID → Option Nat) (s : κ → Supply) : {Γ : Ctx} → (κ → Row kics.Name Γ) → Prop
  | nil : Goods d P s fun _ => .nil
  | shared {Γ : Ctx} {a : Ty} {τ : κ → Row kics.Name Γ} {x : κ → L a} (hx : Good d P s a x) (h : Goods d P s τ) :
      Goods d P s fun j => .cons (b := .shared a) (x j) (τ j)
  | code {Γ : Ctx} {a : Ty} {τ : κ → Row kics.Name Γ} {f : κ → Supply → L a}
      (hf : ∀ w, w ≠ [] → Good d P s a fun j => f j (w ++ s j)) (h : Goods d P s τ) :
      Goods d P s fun j => .cons (b := .code a) (f j) (τ j)

theorem Goods.get_shared {Γ : Ctx} {a : Ty} {τ : κ → Row kics.Name Γ} (h : Goods d P s τ) (x : Var Γ (.shared a)) :
    Good d P s a fun j => (τ j).get x := by
  induction h with
  | nil => cases x
  | shared hx _ ih => cases x with
    | here => exact hx
    | there x => exact ih x
  | code _ _ ih => cases x with
    | there x => exact ih x

theorem Goods.get_code {Γ : Ctx} {a : Ty} {τ : κ → Row kics.Name Γ} (h : Goods d P s τ) (x : Var Γ (.code a))
    {w : List Nat} (hw : w ≠ []) : Good d P s a fun j => (τ j).get x (w ++ s j) := by
  induction h with
  | nil => cases x
  | shared _ _ ih => cases x with
    | there x => exact ih x
  | code hf _ ih => cases x with
    | here => exact hf w hw
    | there x => exact ih x

variable {a : Ty}

theorem Good.choice (hs : Apart d s) {lab : List Nat → Option Nat} (hP : ∀ w j, w ≠ [] → P (.prog (w ++ s j)) = lab w)
    {w : List Nat} (hw : w ≠ []) {x₀ x₁ : κ → Unit → L a} (h₀ : Good d P s a fun j => x₀ j ())
    (h₁ : Good d P s a fun j => x₁ j ()) : Good d P s a fun j => choice2 (.prog (w ++ s j)) (x₀ j) (x₁ j) := by
  intro l Φ k
  have read : ∀ j {b : Bool} {E : DecisionMap}, E.lookup (.prog (w ++ s j)) = some (dec b) → ∀ ks,
      demand l (choice2 (.prog (w ++ s j)) (x₀ j) (x₁ j)) E ks = cond b (demand l (x₁ j ()) E ks)
        (demand l (x₀ j ()) E ks) := fun j b E e ks => by
    unfold choice2
    rw [demand_choice]
    unfold atChoice
    rw [e]
    dsimp only
    rw [pick_dec]
    cases b <;> rfl
  have at_ : ∀ {b : Bool} {Φ : κ → DecisionMap → Prop}, Known s Φ →
      (∀ j F, Φ j F → F.lookup (.prog (w ++ s j)) = some (dec b)) →
      ∃ Q, Reads d P s Q (fun j => demand l (choice2 (.prog (w ++ s j)) (x₀ j) (x₁ j))) Φ := fun {b Φ} k e => by
    cases b
    · obtain ⟨Q, hQ⟩ := h₀ l Φ k
      exact ⟨Q, hQ.congr hs k fun j F hF E hE ks _ => read j (hE _ _ (e j F hF)) ks⟩
    · obtain ⟨Q, hQ⟩ := h₁ l Φ k
      exact ⟨Q, hQ.congr hs k fun j F hF E hE ks _ => read j (hE _ _ (e j F hF)) ks⟩
  obtain ⟨A, hA⟩ := id k
  cases e : A w with
  | some b => exact at_ k fun j F hF => ((hA j F hF).2 w hw).trans (by rw [e]; rfl)
  | none =>
    have open_ : ∀ j F, Φ j F → F.lookup (.prog (w ++ s j)) = none := fun j F hF =>
      ((hA j F hF).2 w hw).trans (by rw [e]; rfl)
    have next : ∀ b, ∃ Q, Reads d P s Q (fun j => demand l (choice2 (.prog (w ++ s j)) (x₀ j) (x₁ j)))
        (Took s Φ w b) := fun b => at_ (k.took w b) (by
      rintro j _ ⟨F, _, rfl⟩
      exact Grows.lookup_cons_self ..)
    obtain ⟨Q₀, h₀⟩ := next false
    obtain ⟨Q₁, h₁⟩ := next true
    refine ⟨.toss (lab w) Q₀ Q₁, w, hw, fun j => hP w j hw, fun j F hF => ⟨open_ j F hF, ?_, fun b ks => ?_⟩, h₀, h₁⟩
    · show demand l (choice2 (.prog (w ++ s j)) (x₀ j) (x₁ j)) F [] = _
      unfold choice2
      rw [demand_choice]
      unfold atChoice
      rw [open_ j F hF]
      rfl
    · refine Eq.trans ?_ (read j (b := b) (Grows.lookup_cons_self ..) ks).symm
      show demand l (choice2 (.prog (w ++ s j)) (x₀ j) (x₁ j)) F (b :: ks) = _
      unfold choice2
      rw [demand_choice]
      unfold atChoice
      rw [open_ j F hF]
      cases b <;> rfl

theorem Good.ite (hs : Apart d s) (n : Nat) {c : κ → L .bit} {x₀ x₁ : κ → Unit → L a} (hc : Good d P s .bit c)
    (h₀ : Good d P s a fun j => x₀ j ()) (h₁ : Good d P s a fun j => x₁ j ()) :
    Good d P s a fun j => iteL n (x₀ j) (x₁ j) (c j) := by
  intro l Φ k
  obtain ⟨Q, hQ⟩ := hc .bit Φ k
  obtain ⟨Q', hQ'⟩ := hQ.bind hs (f := fun j => fun
    | false => demand l (x₀ j ())
    | true => demand l (x₁ j ())) (fun b Φ k => match b with
      | false => h₀ l Φ k
      | true => h₁ l Φ k) k
  exact ⟨Q', hQ'.congr hs k fun j F hF E hE ks hb => demand_ite l n (x₀ j) (x₁ j) (c j) E ks (bind_not_bad hb)⟩

theorem Good.fst (hs : Apart d s) {b : Ty} (n : Nat) {p : κ → L (.pair a b)} (h : Good d P s (.pair a b) p) :
    Good d P s a fun j => KicsLean.fst.L n (show Pair.L (L a) (L b) from p j) := fun l Φ k =>
  let ⟨Q, hQ⟩ := h (.fst l) Φ k
  ⟨Q, hQ.congr hs k fun j _ _ E _ ks hb => demand_fst l n (p j) E ks hb⟩

theorem Good.snd (hs : Apart d s) {b : Ty} (n : Nat) {p : κ → L (.pair a b)} (h : Good d P s (.pair a b) p) :
    Good d P s b fun j => sndL n (show Pair.L (L a) (L b) from p j) := fun l Φ k =>
  let ⟨Q, hQ⟩ := h (.snd l) Φ k
  ⟨Q, hQ.congr hs k fun j _ _ E _ ks hb => demand_snd l n (p j) E ks hb⟩

/-- **Every program has a tree.** -/
theorem tr_reads (hs : Apart d s) {lab : List Nat → Option Nat} (hP : ∀ w j, w ≠ [] → P (.prog (w ++ s j)) = lab w)
    (n₀ : Nat) : ∀ {Γ : Ctx} {a : Ty} (t : Tm Γ a) {τ : κ → Row kics.Name Γ} {w : List Nat} {n : Nat}, Goods d P s τ →
    Good d P s a fun j => tr kics n₀ t (τ j) (w ++ s j) n
  | _, _, .lit false, _, _, _, _ => fun | .bit, _, _ => ⟨.done false, fun _ _ _ _ _ _ => rfl⟩
  | _, _, .lit true, _, _, _, _ => fun | .bit, _, _ => ⟨.done true, fun _ _ _ _ _ _ => rfl⟩
  | _, _, .choice _ e₀ e₁, τ, w, n, h => Good.choice hs hP (w := (n + e₀.sites + e₁.sites) :: w) (List.cons_ne_nil _ _)
      (x₀ := fun j _ => tr kics n₀ e₀ (τ j) (w ++ s j) n)
      (x₁ := fun j _ => tr kics n₀ e₁ (τ j) (w ++ s j) (n + e₀.sites))
      (tr_reads hs hP n₀ e₀ h) (tr_reads hs hP n₀ e₁ h)
  | _, _, .ite c e₀ e₁, _, _, _, h =>
    .ite hs n₀ (tr_reads hs hP n₀ c h) (tr_reads hs hP n₀ e₀ h) (tr_reads hs hP n₀ e₁ h)
  | _, _, .pair e₁ e₂, _, _, _, h => fun
    | .fst l => tr_reads hs hP n₀ e₁ h l
    | .snd l => tr_reads hs hP n₀ e₂ h l
  | _, _, .fst e, _, _, _, h => (tr_reads hs hP n₀ e h).fst hs n₀
  | _, _, .snd e, _, _, _, h => (tr_reads hs hP n₀ e h).snd hs n₀
  | _, _, .var x, _, _, _, h => h.get_shared x
  | _, _, .call x, _, w, n, h => h.get_code x (w := n :: w) (List.cons_ne_nil _ _)
  | _, _, .letS e e', _, _, _, h => tr_reads hs hP n₀ e' (.shared (tr_reads hs hP n₀ e h) h)
  | _, _, .letN e e', _, _, _, h => tr_reads hs hP n₀ e' (.code (fun w _ => tr_reads hs hP n₀ e (w := w) h) h)

/-- The environment asks for a field, and ends. -/
theorem env_good : Good d P s Duo fun _ => envOf d := by
  have go : ∀ (l : Bool) (Φ : κ → DecisionMap → Prop), ∃ Q, Reads d P s Q (fun _ => demand (fld l) (envOf d)) Φ :=
      fun l Φ => by
    have known : ∀ {v F ks r G}, readF d l F ks = .ok v G r → ∀ E, Ext G E → ∀ ks, readF d l E ks = .ok v E ks :=
      fun h => (demand_ends _ _ h).settled
    refine ⟨.ask l (.done false) (.done true), fun j F _ ks => ?_, ?_, ?_⟩
    · show readF d l F ks = (readF d l F ks).bind fun _ F ks => readF d l F ks
      cases e : readF d l F ks with
      | need i => rfl
      | bad => rfl
      | ok v G r => exact (known e G (Ext.refl G) r).symm
    · rintro j G ⟨_, _, _, _, e⟩ E hE ks
      exact known e E hE ks
    · rintro j G ⟨_, _, _, _, e⟩ E hE ks
      exact known e E hE ks
  intro l Φ _
  match l with
  | .fst .bit => exact go false Φ
  | .snd .bit => exact go true Φ

/-! ## The runs of a tree -/

/-- A field, from a map that says of the environment what the state says. -/
theorem ask_sees {P₀ : ID → Option Nat} (h₀ : ∀ i, OfEnv d i → P₀ i = P i) {F : DecisionMap} {t : State} {l : Bool}
    (hF : TwoMap F) (hl : LookOn (OfEnv d) t.1 F) : Sees P (fun v D (y : Bool × State) => v = y.1 ∧
      LookOn (OfEnv d) y.2.1 D ∧ TwoMap D ∧ ∀ i, ¬ OfEnv d i → D.lookup i = F.lookup i)
      ((fields d P₀).ask l t) (readF d l F) := by
  refine ((askF_sees (d := d) (P := P₀) l t).like (P' := P) (fun i j h => h.1 ▸ h₀ i h.2) (readF_like t.2 hl)
    (goes_of_ends (demand_ends _ _))).imp ?_
  rintro v D y u - - ⟨_, _, ⟨rfl, rfl⟩, rfl, n, e, rfl, hn, hR⟩
  rw [e]
  exact ⟨rfl, hl.append n, two_append hn hF,
    fun i hi => LookOn.outside (R := fun j => ¬ OfEnv d j) (fun x hx hu => hu (hR x hx)) i hi⟩

/-- **What a run of the piece does, its tree does in the world of the two fields.** The world has places of its own,
`P₀`, that agree with `P` in the environment. A run changes nothing but its own choices and the environment. -/
theorem run_sees (hs : Apart d s) {P₀ : ID → Option Nat} (h₀ : ∀ i, OfEnv d i → P₀ i = P i) {j : κ} : ∀ {Q : Pc}
    {Φ : κ → DecisionMap → Prop} {F : DecisionMap} {t : State}, Reads d P s Q o Φ → Known s Φ → Φ j F →
    LookOn (OfEnv d) t.1 F → Sees P (fun v D (y : Bool × State) => v = y.1 ∧ LookOn (OfEnv d) y.2.1 D ∧ TwoMap D ∧
      ∀ i, ¬ OfEnv d i → ¬ Under (s j) i → D.lookup i = F.lookup i) (run (fields d P₀) Q t) (o j F)
  | .done b, Φ, F, t, h, k, hF, hl =>
    ⟨b, F, h j F hF F (Ext.refl F), rfl, hl, k.two hF, fun _ _ _ => rfl⟩
  | .toss _ _ _, Φ, F, t, ⟨w, hw, hp, h, h₁, h₂⟩, k, hF, hl => by
    have out : ∀ b, LookOn (OfEnv d) t.1 ((.prog (w ++ s j), dec b) :: F) := fun b i hi =>
      (hl i hi).trans (Grows.lookup_cons_ne (fun e => hs j i (by rw [e]; exact under_of hw) hi) _ _).symm
    have keep : ∀ b i, ¬ Under (s j) i → DecisionMap.lookup ((.prog (w ++ s j), dec b) :: F) i = F.lookup i :=
      fun b i hi => Grows.lookup_cons_ne (fun e => hi (by rw [e]; exact under_of hw)) _ _
    have st := (h j F hF).2.2
    refine ⟨_, (h j F hF).2.1, hp j, ?_, ?_⟩
    · rw [show (fun ks => o j F (false :: ks)) = _ from funext (st false)]
      exact (run_sees hs h₀ h₁ (k.took w _) ⟨F, hF, rfl⟩ (out _)).imp fun v D y _ _ _ q =>
        ⟨q.1, q.2.1, q.2.2.1, fun i hi hu => (q.2.2.2 i hi hu).trans (keep _ i hu)⟩
    · rw [show (fun ks => o j F (true :: ks)) = _ from funext (st true)]
      exact (run_sees hs h₀ h₂ (k.took w _) ⟨F, hF, rfl⟩ (out _)).imp fun v D y _ _ _ q =>
        ⟨q.1, q.2.1, q.2.2.1, fun i hi hu => (q.2.2.2 i hi hu).trans (keep _ i hu)⟩
  | .ask l A B, Φ, F, t, ⟨h, h₁, h₂⟩, k, hF, hl => by
    have a := (ask_sees h₀ (k.two hF) hl (l := l)).imp (Q' := fun v D (y : Bool × State) => v = y.1 ∧
      LookOn (OfEnv d) y.2.1 D ∧ (∀ i, ¬ OfEnv d i → D.lookup i = F.lookup i) ∧ Knew d Φ l v j D)
      fun v D y u _ e q => ⟨q.1, q.2.1, q.2.2.2, F, u ++ [], [], hF, e []⟩
    rw [show o j F = _ from funext (h j F hF)]
    refine a.bind (h := fun _ F ks => o j F ks) fun v D y q => ?_
    obtain ⟨rfl, q₁, q₂, q₃⟩ := q
    revert q₃
    cases y.1
    · exact fun q₃ => (run_sees hs h₀ h₁ (k.knew hs l _) q₃ q₁).imp fun v D y _ _ _ q =>
        ⟨q.1, q.2.1, q.2.2.1, fun i hi hu => (q.2.2.2 i hi hu).trans (q₂ i hi)⟩
    · exact fun q₃ => (run_sees hs h₀ h₂ (k.knew hs l _) q₃ q₁).imp fun v D y _ _ _ q =>
        ⟨q.1, q.2.1, q.2.2.1, fun i hi hu => (q.2.2.2 i hi hu).trans (q₂ i hi)⟩

end Pieces

end Cleap.Trace.Obs.FieldsEnv.Nine
