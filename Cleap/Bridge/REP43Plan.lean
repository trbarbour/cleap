import Cleap.Bridge.REP43Full
import Cleap.Bridge.REP43Says

/-!
# Cleap.Bridge.REP43Plan: a client that chooses its next question by the answers (step REP43)

doc/TASK-LEAN-AFTER-692.md; doc/DESIGN.md D24, D33, Q22.

**The class.** A `Plan a n asked` is a tree. At a node the client asks for one bit of the shared value, and goes on in one
of two ways by the answer. Its type says that no bit is asked for twice, and that at most `n` are.

**What is observed** is fixed before any comparison: the answers in the order of the questions, filled up with `false` to
`n` bits (`Out n`), and what a run shows of its choices. The client makes no choice of its own and doesn't run the piece
again. So no client returns more than one run of one tree of questions.

* **`plan_client`**: a plan is a program of the language (`Plan.tm`), and it agrees on two pieces exactly if its questions
  are answered alike (`SameBy`).
* **`by_paths`**: if every path that the answers can take agrees as a fixed order, so does the plan. A plan sees no more
  than its paths do. What the text of the programs says of their answers (`Says`) limits the paths.
-/

namespace Cleap.Trace.Obs.FieldsEnv

open KicsLean

namespace Adaptive

/-! ## Plans -/

/-- **A client that chooses**: a tree of questions about a value of the type `a`, at most `n` one after another, and none
of those that have been `asked`. -/
inductive Plan (a : Ty) : Nat → List (Leaf a) → Type where
  | stop {n : Nat} {asked : List (Leaf a)} : Plan a n asked
  | ask {n : Nat} {asked : List (Leaf a)} (l : Leaf a) (new : l ∉ asked) (p₀ p₁ : Plan a n (l :: asked)) :
    Plan a (n + 1) asked

/-- The answers to `n` questions. -/
def Out : Nat → Ty
  | 0 => .bit
  | n + 1 => .pair .bit (Out n)

/-- No more answers. -/
def pad : (n : Nat) → Val (Out n)
  | 0 => false
  | n + 1 => (false, pad n)

def padTm {Γ : Ctx} : (n : Nat) → Tm Γ (Out n)
  | 0 => .lit false
  | n + 1 => .pair (.lit false) (padTm n)

namespace Plan

variable {a : Ty}

/-- **The plan as a program**: a client of a shared value. -/
def tm : {n : Nat} → {asked : List (Leaf a)} → Plan a n asked → Tm [.shared a] (Out n)
  | n, _, .stop => padTm n
  | _, _, .ask l _ p₀ p₁ => .ite (l.tm (.var .here)) (.pair (.lit false) p₀.tm) (.pair (.lit true) p₁.tm)

/-- The path of the plan if the bits of the value are `μ`. -/
def path (μ : Leaf a → Bool) : {n : Nat} → {asked : List (Leaf a)} → Plan a n asked → List (Leaf a)
  | _, _, .stop => []
  | _, _, .ask l _ p₀ p₁ => l :: match μ l with
    | false => p₀.path μ
    | true => p₁.path μ

/-- What the client returns then. -/
def out (μ : Leaf a → Bool) : {n : Nat} → {asked : List (Leaf a)} → Plan a n asked → Val (Out n)
  | n, _, .stop => pad n
  | _, _, .ask l _ p₀ p₁ => (μ l, match μ l with
    | false => p₀.out μ
    | true => p₁.out μ)

/-- **The largest number of questions** that one run can ask. -/
def worst : {n : Nat} → {asked : List (Leaf a)} → Plan a n asked → Nat
  | _, _, .stop => 0
  | _, _, .ask _ _ p₀ p₁ => max p₀.worst p₁.worst + 1

/-- A run of the plan on a lifted value. -/
def follow (x : L a) : {n : Nat} → {asked : List (Leaf a)} → Plan a n asked → DecisionMap → List Bool →
    Walk (Val (Out n))
  | n, _, .stop, D, ks => .ok (pad n) D ks
  | _, _, .ask l _ p₀ p₁, D, ks => (demand l x D ks).bind fun
    | false => fun D ks => (p₀.follow x D ks).bind fun v D ks => .ok (false, v) D ks
    | true => fun D ks => (p₁.follow x D ks).bind fun v D ks => .ok (true, v) D ks

/-- All runs at once. -/
def runs (x : L a) : {n : Nat} → {asked : List (Leaf a)} → Plan a n asked → DecisionMap → Shape (Val (Out n))
  | n, _, .stop, D => .ok (pad n) D
  | _, _, .ask l _ p₀ p₁, D => (bitOf l x D).bind fun
    | false => fun D => (p₀.runs x D).bind fun v D => .ok (false, v) D
    | true => fun D => (p₁.runs x D).bind fun v D => .ok (true, v) D

/-- A fixed order of questions is a plan that doesn't look at the answers. -/
def fixed : (ls : List (Leaf a)) → (asked : List (Leaf a)) → (∀ l ∈ ls, l ∉ asked) → ls.Nodup → Plan a ls.length asked
  | [], _, _, _ => .stop
  | l :: ls, asked, hn, hd =>
    have h : ∀ m ∈ ls, m ∉ l :: asked := fun m hm h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact (List.nodup_cons.mp hd).1 hm
      · exact hn m (List.mem_cons_of_mem _ hm) h
    let p := fixed ls (l :: asked) h (List.nodup_cons.mp hd).2
    .ask l (hn l List.mem_cons_self) p p

theorem fixed_path (μ : Leaf a → Bool) : ∀ (ls asked : List (Leaf a)) (hn : ∀ l ∈ ls, l ∉ asked) (hd : ls.Nodup),
    (fixed ls asked hn hd).path μ = ls
  | [], _, _, _ => rfl
  | l :: ls, asked, hn, hd => by
    unfold fixed path
    refine congrArg (l :: ·) ?_
    cases μ l <;> exact fixed_path μ ls _ _ _

/-! ### Runs and paths -/

/-- No path asks for a bit twice, or for one that has been asked for. -/
theorem path_nodup (μ : Leaf a → Bool) : ∀ {n : Nat} {asked : List (Leaf a)} (p : Plan a n asked),
    (p.path μ).Nodup ∧ ∀ l ∈ p.path μ, l ∉ asked
  | _, _, .stop => ⟨.nil, fun _ h => (List.not_mem_nil h).elim⟩
  | _, asked, .ask l new p₀ p₁ => by
    have key : ∀ q : List (Leaf a), (q.Nodup ∧ ∀ m ∈ q, m ∉ l :: asked) →
        (l :: q).Nodup ∧ ∀ m ∈ l :: q, m ∉ asked := fun q h =>
      ⟨List.nodup_cons.mpr ⟨fun hl => h.2 l hl List.mem_cons_self, h.1⟩, fun m hm => by
        rcases List.mem_cons.mp hm with rfl | hm
        · exact new
        · exact fun ha => h.2 m hm (List.mem_cons_of_mem _ ha)⟩
    unfold path
    cases μ l
    · exact key _ (path_nodup μ p₀)
    · exact key _ (path_nodup μ p₁)

/-- **A path depends on the answers to its questions only.** -/
theorem path_congr {μ ν : Leaf a → Bool} : ∀ {n : Nat} {asked : List (Leaf a)} (p : Plan a n asked) {q : List (Leaf a)}
    {m : Leaf a}, p.path μ = q ++ [m] → (∀ l ∈ q, μ l = ν l) → ∃ t, p.path ν = q ++ m :: t
  | _, _, .stop, q, m, h, _ => by cases q <;> cases h
  | _, _, .ask l _ p₀ p₁, [], m, h, _ => by
    cases show l = m from (List.cons.inj h).1
    exact ⟨_, rfl⟩
  | _, _, .ask l _ p₀ p₁, l' :: q, m, h, hq => by
    unfold path at h ⊢
    obtain ⟨hl', h'⟩ := List.cons.inj h
    clear h
    subst hl'
    rw [← hq l List.mem_cons_self]
    have hq : ∀ l ∈ q, μ l = ν l := fun l hl => hq l (List.mem_cons_of_mem _ hl)
    cases hl : μ l <;> rw [hl] at h' <;> dsimp only at h' ⊢
    · obtain ⟨t, ht⟩ := path_congr p₀ h' hq
      exact ⟨t, congrArg (l :: ·) ht⟩
    · obtain ⟨t, ht⟩ := path_congr p₁ h' hq
      exact ⟨t, congrArg (l :: ·) ht⟩

/-- With the same answers on the whole path, the path is the same. -/
theorem path_same {μ ν : Leaf a → Bool} : ∀ {n : Nat} {asked : List (Leaf a)} (p : Plan a n asked),
    (∀ l ∈ p.path μ, μ l = ν l) → p.path ν = p.path μ
  | _, _, .stop, _ => rfl
  | _, _, .ask l _ p₀ p₁, h => by
    unfold path at h ⊢
    rw [← h l List.mem_cons_self]
    have h := fun m hm => h m (List.mem_cons_of_mem _ hm)
    cases hl : μ l <;> rw [hl] at h
    · exact congrArg (l :: ·) (path_same p₀ h)
    · exact congrArg (l :: ·) (path_same p₁ h)

variable {x : L a}

theorem follow_runs : ∀ {n : Nat} {asked : List (Leaf a)} (p : Plan a n asked) (D : DecisionMap) (ks : List Bool),
    p.follow x D ks = (p.runs x D).run ks
  | _, _, .stop, _, _ => rfl
  | _, _, .ask l _ p₀ p₁, D, ks => by
    unfold follow runs
    rw [Shape.run_bind, ← demand_run]
    refine congrArg _ (funext fun b => ?_)
    cases b <;> refine funext fun D => funext fun ks => ?_
    · show _ = ((p₀.runs x D).bind _).run ks
      rw [Shape.run_bind, ← follow_runs p₀]
      rfl
    · show _ = ((p₁.runs x D).bind _).run ks
      rw [Shape.run_bind, ← follow_runs p₁]
      rfl

theorem runs_honest : ∀ {n : Nat} {asked : List (Leaf a)} (p : Plan a n asked) (D : DecisionMap), (p.runs x D).Honest D
  | _, _, .stop, _ => rfl
  | _, _, .ask l _ p₀ p₁, D => by
    refine Shape.Honest.bind (fun b E => ?_) (Shape.Honest.bind (under_honest l) (head_honest a x D))
    cases b
    · exact Shape.Honest.bind (f := fun v D => .ok (false, v) D) (fun _ _ => rfl) (runs_honest p₀ E)
    · exact Shape.Honest.bind (f := fun v D => .ok (true, v) D) (fun _ _ => rfl) (runs_honest p₁ E)

/-- One question, and the rest by the part of the plan that follows. -/
theorem one_more {l : Leaf a} {n : Nat} {asked : List (Leaf a)} {p : Plan a n asked} {b : Bool} {w : Val (Out n)}
    {D D₁ D' : DecisionMap} {ks ks₁ r : List Bool} (h₁ : demand l x D ks = .ok b D₁ ks₁)
    (h : ∃ q vs, demands q x D₁ ks₁ = .ok vs D' r ∧ ∀ μ : Leaf a → Bool, vs = q.map μ → q = p.path μ ∧ w = p.out μ) :
    ∃ q vs, demands (l :: q) x D ks = .ok (b :: vs) D' r ∧
      ∀ μ : Leaf a → Bool, b :: vs = (l :: q).map μ → b = μ l ∧ q = p.path μ ∧ w = p.out μ := by
  obtain ⟨q, vs, hq, hμ⟩ := h
  refine ⟨q, vs, ?_, fun μ h => ⟨(List.cons.inj h).1, hμ μ (List.cons.inj h).2⟩⟩
  show (demand l x D ks).bind _ = _
  rw [h₁]
  show (demands q x D₁ ks₁).bind _ = _
  rw [hq]
  rfl

/-- A run with a result is a run of one path. -/
theorem follow_path : ∀ {n : Nat} {asked : List (Leaf a)} (p : Plan a n asked) {D D' : DecisionMap} {ks r : List Bool}
    {v : Val (Out n)}, p.follow x D ks = .ok v D' r →
    ∃ q vs, demands q x D ks = .ok vs D' r ∧ ∀ μ : Leaf a → Bool, vs = q.map μ → q = p.path μ ∧ v = p.out μ
  | _, _, .stop, _, _, _, _, _, h => by cases h; exact ⟨[], [], rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  | _, _, .ask l _ p₀ p₁, D, D', ks, r, v, h => by
    obtain ⟨b, D₁, ks₁, h₁, h⟩ := Walk.bind_eq_ok h
    cases b
    · obtain ⟨w, D₂, ks₂, h₂, h⟩ := Walk.bind_eq_ok (r := p₀.follow x D₁ ks₁) h
      cases h
      obtain ⟨q, vs, hq, hμ⟩ := one_more h₁ (follow_path p₀ h₂)
      refine ⟨_, _, hq, fun μ hvs => ?_⟩
      obtain ⟨hl, h₁, h₂⟩ := hμ μ hvs
      unfold path out
      rw [← hl, h₁, h₂]
      exact ⟨rfl, rfl⟩
    · obtain ⟨w, D₂, ks₂, h₂, h⟩ := Walk.bind_eq_ok (r := p₁.follow x D₁ ks₁) h
      cases h
      obtain ⟨q, vs, hq, hμ⟩ := one_more h₁ (follow_path p₁ h₂)
      refine ⟨_, _, hq, fun μ hvs => ?_⟩
      obtain ⟨hl, h₁, h₂⟩ := hμ μ hvs
      unfold path out
      rw [← hl, h₁, h₂]
      exact ⟨rfl, rfl⟩

/-- A run of the path with those answers is a run of the plan. -/
theorem path_follow (μ : Leaf a → Bool) : ∀ {n : Nat} {asked : List (Leaf a)} (p : Plan a n asked) {D D' : DecisionMap}
    {ks r : List Bool}, demands (p.path μ) x D ks = .ok ((p.path μ).map μ) D' r → p.follow x D ks = .ok (p.out μ) D' r
  | _, _, .stop, _, _, _, _, h => by cases h; rfl
  | _, _, .ask l _ p₀ p₁, D, D', ks, r, h => by
    obtain ⟨b, D₁, ks₁, h₁, h⟩ := Walk.bind_eq_ok h
    obtain ⟨vs, D₂, ks₂, h₂, h⟩ := Walk.bind_eq_ok h
    injection h with h hD hk
    obtain ⟨hl, hvs⟩ := List.cons.inj h
    subst hD hk hl
    unfold follow out
    rw [h₁]
    show Walk.bind _ _ = _
    cases hb : μ l <;> rw [hb] at h₂ hvs
    · have ih := path_follow μ p₀ (hvs ▸ h₂)
      show (p₀.follow x D₁ ks₁).bind _ = _
      rw [ih]
      rfl
    · have ih := path_follow μ p₁ (hvs ▸ h₂)
      show (p₁.follow x D₁ ks₁).bind _ = _
      rw [ih]
      rfl

theorem follow_sim {N : ID → ID → Prop} {I : DecisionMap → DecisionMap → Prop} {y : L a} (h : SimVal N I a x y) :
    ∀ {n : Nat} {asked : List (Leaf a)} (p : Plan a n asked) {D E : DecisionMap}, I D E → ∀ ks,
    Like N (fun v D v' E => v = v' ∧ I D E) (p.follow x D ks) (p.follow y E ks)
  | _, _, .stop, _, _, hI, _ => ⟨rfl, rfl, hI⟩
  | _, _, .ask l _ p₀ p₁, D, E, hI, ks => (h l D E hI ks).bind fun b D b' E ks ⟨hb, hI⟩ => by
    cases hb
    cases b
    · exact (follow_sim h p₀ hI ks).bind fun _ _ _ _ _ ⟨hv, hI⟩ => ⟨rfl, congrArg _ hv, hI⟩
    · exact (follow_sim h p₁ hI ks).bind fun _ _ _ _ _ ⟨hv, hI⟩ => ⟨rfl, congrArg _ hv, hI⟩

/-! ### Fixed orders as plans -/

/-- The answers as the client returns them. -/
def fill : (n : Nat) → List Bool → Val (Out n)
  | 0, _ => false
  | n + 1, [] => pad (n + 1)
  | n + 1, b :: vs => (b, fill n vs)

theorem fill_inj : ∀ {n : Nat} {vs ws : List Bool}, vs.length = n → ws.length = n → fill n vs = fill n ws → vs = ws
  | 0, [], [], _, _, _ => rfl
  | _ + 1, b :: vs, b' :: ws, h, h', e => by
    injection e with e₁ e₂
    rw [e₁, fill_inj (Nat.succ.inj h) (Nat.succ.inj h') e₂]

theorem fixed_follow : ∀ (ls asked : List (Leaf a)) (hn : ∀ l ∈ ls, l ∉ asked) (hd : ls.Nodup) (D : DecisionMap)
    (ks : List Bool), (fixed ls asked hn hd).follow x D ks =
      (demands ls x D ks).bind fun vs D ks => .ok (fill ls.length vs) D ks
  | [], _, _, _, _, _ => rfl
  | l :: ls, asked, hn, hd, D, ks => by
    unfold fixed follow
    show _ = ((demand l x D ks).bind _).bind _
    rw [Walk.bind_assoc]
    refine congrArg _ (funext fun b => funext fun D => funext fun ks => ?_)
    show _ = ((demands ls x D ks).bind _).bind _
    rw [Walk.bind_assoc]
    cases b
    · show ((fixed ls _ _ _).follow x D ks).bind _ = _
      rw [fixed_follow ls, Walk.bind_assoc]
      rfl
    · show ((fixed ls _ _ _).follow x D ks).bind _ = _
      rw [fixed_follow ls, Walk.bind_assoc]
      rfl

/-- **A fixed order and its plan say the same** of two values. -/
theorem fixed_same {y : L a} {P P' : ID → Option Nat} {ls : List (Leaf a)} (hd : ls.Nodup) {D E : DecisionMap}
    {ks : List Bool} :
    LikeLog P P' ((fixed ls [] (fun _ _ => List.not_mem_nil) hd).follow x D ks)
        ((fixed ls [] (fun _ _ => List.not_mem_nil) hd).follow y E ks) ↔
      LikeLog P P' (demands ls x D ks) (demands ls y E ks) := by
  rw [fixed_follow, fixed_follow]
  cases hr : demands ls x D ks <;> cases hr' : demands ls y E ks <;> first | exact Iff.rfl | skip
  exact and_congr Iff.rfl (and_congr
    ⟨fill_inj (demands_length hr) (demands_length hr'), fun h => congrArg _ h⟩ Iff.rfl)

/-! ### The program and its runs -/

theorem pad_sites {Γ : Ctx} : ∀ n, (padTm (Γ := Γ) n).sites = 0
  | 0 => rfl
  | n + 1 => by
    show 0 + (padTm n).sites = 0
    rw [pad_sites n]

/-- **The client makes no choice of its own.** -/
theorem tm_sites : ∀ {n : Nat} {asked : List (Leaf a)} (p : Plan a n asked), p.tm.sites = 0
  | n, _, .stop => pad_sites n
  | _, _, .ask l _ p₀ p₁ => by
    show (l.tm (.var .here)).sites + (0 + p₀.tm.sites) + (0 + p₁.tm.sites) = 0
    rw [l.tm_sites, tm_sites p₀, tm_sites p₁]
    rfl

theorem whole_pad {Γ : Ctx} (τ : Row kics.Name Γ) (s : Supply) (D : DecisionMap) (ks : List Bool) : ∀ (n k : Nat),
    whole (Out n) (tr kics 0 (padTm n) τ s k) D ks = .ok (pad n) D ks
  | 0, _ => rfl
  | n + 1, k => by
    show (whole (Out n) (tr kics 0 (padTm n) τ s (k + 0)) D ks).bind _ = _
    rw [whole_pad τ s D ks n]
    rfl

/-- **The program of a plan, read, is a run of the plan.** -/
theorem whole_tm {N : ID → ID → Prop} {I : DecisionMap → DecisionMap → Prop} {y : L a} (h : SimVal N I a x y)
    (s : Supply) : ∀ {n : Nat} {asked : List (Leaf a)} (p : Plan a n asked) (k : Nat) {D E : DecisionMap}, I D E → ∀ ks,
    whole (Out n) (tr kics 0 p.tm (.cons (b := .shared a) x .nil) s k) D ks = p.follow x D ks
  | n, _, .stop, k, D, _, _, ks => whole_pad _ s D ks n k
  | n + 1, _, .ask l _ p₀ p₁, k, D, E, hI, ks => by
    have hl := h l D E hI ks
    have e := l.tm_demand 0 (.cons (b := .shared a) x .nil) s k D ks (.var .here) hl.left
    have e : walkBit (tr kics 0 (l.tm (.var .here)) (.cons (b := .shared a) x .nil) s k) D ks = demand l x D ks :=
      (demand_bit ..).symm.trans e
    refine (congrArg (Walk.bind · _) ((walk_ite (a := .pair .bit (Out n)) 0 _ _ _ D ks
      (by rw [e]; exact hl.left)).trans (congrArg (Walk.bind · _) e))).trans ?_
    unfold follow
    cases hr : demand l x D ks with
    | need i => rfl
    | bad => rfl
    | ok b D₁ ks₁ =>
      rw [hr] at hl
      cases hr' : demand l y E ks with
      | need i => rw [hr'] at hl; exact hl.elim
      | bad => rw [hr'] at hl; exact hl.elim
      | ok b' E₁ ks₁' =>
        rw [hr'] at hl
        cases b
        · show (whole (Out n) (tr kics 0 p₀.tm _ s _) D₁ ks₁).bind _ = (p₀.follow x D₁ ks₁).bind _
          rw [whole_tm h s p₀ _ hl.2.2 ks₁]
          rfl
        · show (whole (Out n) (tr kics 0 p₁.tm _ s _) D₁ ks₁).bind _ = (p₁.follow x D₁ ks₁).bind _
          rw [whole_tm h s p₁ _ hl.2.2 ks₁]
          rfl

end Plan

end Adaptive

/-! ## Trees of runs that end alike are alike -/

namespace Shape

variable {β : Type}

theorem not_bad {i : ID} {s₀ s₁ : Shape β} (h : ∀ ks, (Shape.need i s₀ s₁).run ks ≠ .bad) :
    (∀ ks, s₀.run ks ≠ .bad) ∧ ∀ ks, s₁.run ks ≠ .bad := ⟨fun ks => h (false :: ks), fun ks => h (true :: ks)⟩

/-- Some list of alternatives leads to a result and is used up. -/
theorem complete : ∀ {s : Shape β}, (∀ ks, s.run ks ≠ .bad) → ∃ ks v D, s.run ks = .ok v D []
  | .ok v D, _ => ⟨[], v, D, rfl⟩
  | .need _ _ _, h =>
    let ⟨ks, v, D, h⟩ := complete (not_bad h).1
    ⟨false :: ks, v, D, h⟩
  | .bad, h => (h [] rfl).elim

/-- The map at the end has the one at the start as its last part. -/
theorem Honest.grows : ∀ {s : Shape β} {D : DecisionMap}, Honest D s → ∀ {ks r v D'}, s.run ks = .ok v D' r →
    ∃ n, D' = n ++ D
  | .ok _ _, _, h, _, _, _, _, hr => by cases h; cases hr; exact ⟨[], rfl⟩
  | .need _ _ _, _, _, [], _, _, _, hr => nomatch hr
  | .need i s₀ _, D, h, false :: ks, _, _, _, hr => by
    obtain ⟨n, rfl⟩ := h.1.grows (s := s₀) (ks := ks) hr
    exact ⟨n ++ [(i, dec false)], by rw [List.append_assoc]; rfl⟩
  | .need i _ s₁, D, h, true :: ks, _, _, _, hr => by
    obtain ⟨n, rfl⟩ := h.2.grows (s := s₁) (ks := ks) hr
    exact ⟨n ++ [(i, dec true)], by rw [List.append_assoc]; rfl⟩
  | .bad, _, _, _, _, _, _, hr => nomatch hr

/-- Every full run of `s` is one of `t`, with the same result and log. -/
def Ends (P P' : ID → Option Nat) (s t : Shape β) : Prop := ∀ ks v D, s.run ks = .ok v D [] →
  ∃ E, t.run ks = .ok v E [] ∧ D.map (decisionView P) = E.map (decisionView P')

/-- **Two trees with the same full runs agree on every list of alternatives**, also where they wait. The place where a
run waits is in the log of every full run that goes on from there. -/
theorem like_of_ends {P P' : ID → Option Nat} : ∀ {s t : Shape β} {D E : DecisionMap}, Honest D s → Honest E t →
    (∀ ks, s.run ks ≠ .bad) → (∀ ks, t.run ks ≠ .bad) → D.map (decisionView P) = E.map (decisionView P') →
    Ends P P' s t → Ends P' P t s → ∀ ks, LikeLog P P' (s.run ks) (t.run ks)
  | .bad, _, _, _, _, _, h, _, _, _, _, _ => (h [] rfl).elim
  | _, .bad, _, _, _, _, _, h, _, _, _, _ => (h [] rfl).elim
  | .ok v D, .ok w E, _, _, hs, ht, _, _, hD, h, _, ks => by
    cases hs
    cases ht
    obtain ⟨E', h, _⟩ := h [] _ _ rfl
    cases h
    exact ⟨rfl, rfl, hD⟩
  | .ok v D, .need _ _ _, _, _, _, _, _, _, _, h, _, _ => by
    obtain ⟨E', h, _⟩ := h [] _ _ rfl
    cases h
  | .need _ _ _, .ok v D, _, _, _, _, _, _, _, _, h, _ => by
    obtain ⟨E', h, _⟩ := h [] _ _ rfl
    cases h
  | .need i s₀ s₁, .need j t₀ t₁, D, E, hs, ht, bs, bt, hD, h, h', ks => by
    have hP : P i = P' j := by
      obtain ⟨u, v, D', hu⟩ := complete (not_bad bs).1
      obtain ⟨E', hu', hl⟩ := h (false :: u) _ _ hu
      obtain ⟨n, rfl⟩ := hs.1.grows hu
      obtain ⟨n', rfl⟩ := ht.1.grows (ks := u) hu'
      rw [List.map_append, List.map_append] at hl
      have hlen := congrArg List.length hD
      rw [List.length_map, List.length_map] at hlen
      have := (List.append_inj' hl (by
        rw [List.length_map, List.length_map, List.length_cons, List.length_cons, hlen])).2
      exact congrArg Prod.fst (List.cons.inj this).1
    have next : ∀ k, ((i, dec k) :: D).map (decisionView P) = ((j, dec k) :: E).map (decisionView P') := fun k => by
      show (P i, _) :: D.map (decisionView P) = (P' j, _) :: E.map (decisionView P')
      rw [hP, hD]
    match ks with
    | [] => exact hP
    | false :: ks =>
      exact like_of_ends hs.1 ht.1 (not_bad bs).1 (not_bad bt).1 (next _)
        (fun ks => h (false :: ks)) (fun ks => h' (false :: ks)) ks
    | true :: ks =>
      exact like_of_ends hs.2 ht.2 (not_bad bs).2 (not_bad bt).2 (next _)
        (fun ks => h (true :: ks)) (fun ks => h' (true :: ks)) ks

end Shape

namespace Adaptive

/-! ## A plan sees no more than its paths -/

section Paths

variable {a : Ty} {e e' : Tm [] a}

theorem copy_sim (e : Tm [] a) : SimVal (fun i j => i = j ∧ Reg [] 0 (0 + e.sites) i)
    (Beside (Reg [] 0 (0 + e.sites)) [] []) a (copy e 0 []) (copy e 0 []) :=
  copy_local e 0 [] (D₀ := []) (E₀ := []) (fun _ h => (List.not_mem_nil h).elim) (fun _ _ => rfl)

/-- A full run of the plan is one of a path that the text allows, and that path says what the plan returns. -/
theorem run_path {ρ : Hint a} (hρ : Says ρ e) {n : Nat} {asked : List (Leaf a)} (p : Plan a n asked)
    {D : DecisionMap} {ks r : List Bool} {v : Val (Out n)} (h : p.follow (copy e 0 []) [] ks = .ok v D r) :
    ∃ μ : Leaf a → Bool, (∀ l b, ρ l = some b → μ l = b) ∧
      demands (p.path μ) (copy e 0 []) [] ks = .ok ((p.path μ).map μ) D r ∧ v = p.out μ := by
  obtain ⟨q, vs, hq, hμ⟩ := p.follow_path h
  obtain ⟨w, hvs, hw⟩ := demands_says hq
  obtain ⟨rfl, hv⟩ := hμ _ hvs
  exact ⟨_, hw hρ, hvs ▸ hq, hv⟩

theorem ends_path {ρ : Hint a} (hρ : Says ρ e) {n : Nat} {asked : List (Leaf a)} (p : Plan a n asked)
    {P P' : ID → Option Nat} (h : ∀ μ : Leaf a → Bool, (∀ l b, ρ l = some b → μ l = b) → ∀ ks,
      LikeLog P P' (demands (p.path μ) (copy e 0 []) [] ks) (demands (p.path μ) (copy e' 0 []) [] ks)) :
    Shape.Ends P P' (p.runs (copy e 0 []) []) (p.runs (copy e' 0 []) []) := fun ks v D hr => by
  rw [← Plan.follow_runs] at hr
  obtain ⟨μ, hμ, hd, rfl⟩ := run_path hρ p hr
  have T := h μ hμ ks
  rw [hd] at T
  cases hd' : demands (p.path μ) (copy e' 0 []) [] ks with
  | need i => rw [hd'] at T; exact T.elim
  | bad => rw [hd'] at T; exact T.elim
  | ok vs E r' =>
    rw [hd'] at T
    obtain ⟨rfl, rfl, hlog⟩ := T
    exact ⟨E, (Plan.follow_runs ..).symm.trans (p.path_follow μ hd'), hlog⟩

/-- **If every path agrees as a fixed order, the plan agrees.** Only the paths count that go with the answers that the
text of the programs gives. -/
theorem follow_of_paths {ρ : Hint a} (hρ : Says ρ e) (hρ' : Says ρ e') {n : Nat} {asked : List (Leaf a)}
    (p : Plan a n asked) {P P' : ID → Option Nat} (h : ∀ μ : Leaf a → Bool, (∀ l b, ρ l = some b → μ l = b) → ∀ ks,
      LikeLog P P' (demands (p.path μ) (copy e 0 []) [] ks) (demands (p.path μ) (copy e' 0 []) [] ks)) (ks : List Bool) :
    LikeLog P P' (p.follow (copy e 0 []) [] ks) (p.follow (copy e' 0 []) [] ks) := by
  have good : ∀ (e : Tm [] a) (ks : List Bool), (p.runs (copy e 0 []) []).run ks ≠ .bad := fun e ks => by
    rw [← Plan.follow_runs]
    exact (Plan.follow_sim (copy_sim e) p (PairEnv.beside_refl ..) ks).left
  rw [Plan.follow_runs, Plan.follow_runs]
  exact Shape.like_of_ends (P := P) (P' := P') (p.runs_honest []) (p.runs_honest []) (good e) (good e') rfl (ends_path hρ p h)
    (ends_path (P := P') (P' := P) hρ' p fun μ hμ ks => PairEnv.swap_log (h μ hμ ks)) ks

/-- **A plan as a program, and its runs**, say the same of two programs. -/
theorem plan_iff {n : Nat} {asked : List (Leaf a)} (p : Plan a n asked) :
    Agree (.letS e p.tm) (.letS e' p.tm) ↔
      ∀ ks, LikeLog (placeOf e) (placeOf e') (p.follow (copy e 0 []) [] ks) (p.follow (copy e' 0 []) [] ks) := by
  refine forall_congr' fun ks => ?_
  have h₀ : ∀ {k}, ¬ k < 0 + p.tm.sites := fun {k} => by rw [p.tm_sites]; exact Nat.not_lt_zero k
  have key := outcome_iff
    (run_shared e p.tm 0 (placeOf_placed e) (s₁ := []) (fun _ _ hk => (h₀ hk).elim)
      (fun _ ⟨_, _, _, _, hk⟩ => (h₀ hk).elim) ks)
    (run_shared e' p.tm 0 (placeOf_placed e') (s₁ := []) (fun _ _ hk => (h₀ hk).elim)
      (fun _ ⟨_, _, _, _, hk⟩ => (h₀ hk).elim) ks)
  rw [← Plan.whole_tm (copy_sim e) [] p 0 (PairEnv.beside_refl ..) ks,
    ← Plan.whole_tm (copy_sim e') [] p 0 (PairEnv.beside_refl ..) ks]
  exact key

end Paths

/-! ## Plans about a piece and its environment -/

section Pieces

variable {c : Ty} {d : Tm [] c} {e e' : Tm [.shared c] .bit}

/-- A client that chooses among the fields and the result, and asks for each at most once. -/
abbrev Chooser (c : Ty) (n : Nat) : Type := Plan (.pair c .bit) n []

/-- The two pieces answer the questions of the plan alike. -/
def SameBy (d : Tm [] c) (e e' : Tm [.shared c] .bit) {n : Nat} (p : Chooser c n) : Prop :=
  ∀ ks, LikeLog (placeOf (pack d e)) (placeOf (pack d e')) (p.follow (both d e) [] ks) (p.follow (both d e') [] ks)

/-- **The real client**, a program that shares the environment and the result, agrees on the two pieces exactly if they
answer its questions alike. -/
theorem plan_client {n : Nat} (p : Chooser c n) :
    Agree (.letS d (.letS e (packed p.tm))) (.letS d (.letS e' (packed p.tm))) ↔ SameBy d e e' p :=
  Iff.trans ⟨fun h => (packed_agree d e _).trans (h.trans (packed_agree d e' _).symm),
    fun h => (packed_agree d e _).symm.trans (h.trans (packed_agree d e' _))⟩ (plan_iff p)

/-- **A client that chooses sees no more than its paths**, each taken as a fixed order. -/
theorem by_paths {ρ : Hint (.pair c .bit)} (hρ : Says ρ (pack d e)) (hρ' : Says ρ (pack d e')) {n : Nat}
    (p : Chooser c n) (h : ∀ μ : Leaf (.pair c .bit) → Bool, (∀ l b, ρ l = some b → μ l = b) →
      SameOn d e e' (p.path μ)) : SameBy d e e' p := follow_of_paths hρ hρ' p h

end Pieces

end Adaptive

end Cleap.Trace.Obs.FieldsEnv
