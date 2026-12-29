import Cleap.Bridge.M168Split

/-!
# Cleap.Bridge.M177Tree: what a tree of splits excludes, and the guards behind it (step M177, an experiment)

doc/TASK-LEAN-AFTER-1314.md M177; doc/reports/REPORT-M177.md. Step M168 reads evidence with one split at the top. Here splits stand inside each other, as deep as they need. **Each leaf has the list of what its branch assumes**, in the order from the
top, and one sum of the request's rows and these assumptions.

* `Assume`, `Tree`, `treeOk`: the evidence and its check. A split always has both branches, and the check writes the assumptions itself.
* `reached`: numbers belong to one leaf, and keep to all that its branch assumes.
* `both`, `Tree.joint`: what all leaves exclude together. `joint_iff`: **exactly the values that every leaf excludes**, at any depth.
* `shorter_tree`: that much is excluded on the term with the shown guards alone, so also with any others beside them (`others_tree`). Guards are told by their places in the original query, equal ones too.
* `nothing_tree`: the same without a value. A tree of the guards alone leaves no result at all.
* `rest_accepts`: the multipliers that are left are accepted on the shorter term, by the same check.

No rule, table, command or message reads this module. `M177Adapt` makes such trees from what the tables answer.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M177Tree

open Cleap.Bridge.LeastPoint hiding Row places
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.M13Sum (combine sumOk)
open Cleap.Bridge.M15Sum (valueCons_rows)
open Cleap.Bridge.M34Split (atMost atLeast atMost_iff atLeast_iff)
open Cleap.Bridge.M98Source (Origin guardOrigins)
open Cleap.Bridge.M108Support (Support Other others gather gather_has gather_from)
open Cleap.Bridge.M122Source
open Cleap.Bridge.M140Shown (requestOrigins tagged_origins guard_origin equation_none)
open Cleap.Bridge.M149Multipliers (taken guards mem_guards)
open Cleap.Bridge.M158Value
open Cleap.Bridge.M168Split (Joint Out valueRow join_iff out_rows kept_row)

/-! ## The evidence -/

/-- What one branch assumes: the unknown at this position is at most `k`, or at least `k + 1`. -/
structure Assume where
  unknown : Nat
  above : Bool
  k : Nat
  deriving DecidableEq, Repr

def Assume.con (n : Nat) (a : Assume) : Con := if a.above then atLeast n a.unknown a.k else atMost n a.unknown a.k

/-- One multiplier for each row of the request, and one for each assumption, from the top. -/
structure Leaf where
  rows : List Int
  assumed : List Int
  deriving DecidableEq, Repr

/-- **The splits and the leaves.** There is no form for a branch that is left open. -/
inductive Tree where
  | leaf (x : Leaf)
  | split (unknown k : Nat) (below above : Tree)
  deriving DecidableEq, Repr

/-- Whether a leaf's sum contradicts itself, for the rows `gs` and what its branch assumes. Each list has its own length, so that no multiplier is read for a row of the other kind. -/
def leafOk (n : Nat) (gs : List Con) (as : List Assume) (x : Leaf) : Bool :=
  decide (x.rows.length = gs.length) && sumOk (gs ++ as.map (Assume.con n)) (List.replicate n 0) (x.rows ++ x.assumed)

/-- **The check.** `as` is what is assumed so far. -/
def treeOk (n : Nat) (gs : List Con) : List Assume → Tree → Bool
  | as, .leaf x => leafOk n gs as x
  | as, .split j k b a => decide (j < n) && treeOk n gs (as ++ [⟨j, false, k⟩]) b && treeOk n gs (as ++ [⟨j, true, k⟩]) a

/-- The leaves from below to above, each with what its branch assumes. -/
def Tree.leaves : List Assume → Tree → List (List Assume × Leaf)
  | as, .leaf x => [(as, x)]
  | as, .split j k b a => b.leaves (as ++ [⟨j, false, k⟩]) ++ a.leaves (as ++ [⟨j, true, k⟩])

/-- The multipliers of the request's rows, leaf by leaf. -/
def Tree.rows : Tree → List (List Int)
  | .leaf x => [x.rows]
  | .split _ _ b a => b.rows ++ a.rows

variable {n : Nat} {gs : List Con} {as : List Assume} {y : List Nat}

theorem rows_leaves : ∀ (t : Tree) (as : List Assume), t.rows = (t.leaves as).map fun p => p.2.rows
  | .leaf _, _ => rfl
  | .split _ _ b a, as => by
    show b.rows ++ a.rows = _
    rw [rows_leaves b (as ++ [_]), rows_leaves a (as ++ [_]), ← List.map_append]; rfl

/-- **Each leaf passes the check of a leaf**, with what its branch assumes. -/
theorem leaves_ok : ∀ {t : Tree} {as : List Assume}, treeOk n gs as t = true → ∀ p ∈ t.leaves as, leafOk n gs p.1 p.2 = true
  | .leaf _, _, h, _, hp => by cases List.mem_singleton.mp hp; exact h
  | .split _ _ _ _, _, h, _, hp => by
    obtain ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp h
    rcases List.mem_append.mp hp with hp | hp
    · exact leaves_ok (Bool.and_eq_true_iff.mp h1).2 _ hp
    · exact leaves_ok h3 _ hp

/-- What is assumed holds. -/
def Kept (n : Nat) (as : List Assume) (y : List Nat) : Prop := ∀ a ∈ as, (a.con n).holds y = true

/-- **Numbers belong to a leaf**, and keep to all that its branch assumes. -/
theorem reached : ∀ {t : Tree} {as : List Assume}, treeOk n gs as t = true → Kept n as y → ∃ p ∈ t.leaves as, Kept n p.1 y
  | .leaf x, as, _, hy => ⟨(as, x), .head _, hy⟩
  | .split j k b a, as, h, hy => by
    obtain ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h1
    have hj : j < n := of_decide_eq_true h1
    have more {c : Assume} (hc : (c.con n).holds y = true) : Kept n (as ++ [c]) y := fun d hd => by
      rcases List.mem_append.mp hd with hd | hd
      · exact hy d hd
      · cases List.mem_singleton.mp hd; exact hc
    rcases Nat.lt_or_ge k (y.getD j 0) with hk | hk
    · obtain ⟨p, hp, hq⟩ := reached h3 (more ((atLeast_iff hj).mpr hk))
      exact ⟨p, List.mem_append_right _ hp, hq⟩
    · obtain ⟨p, hp, hq⟩ := reached h2 (more ((atMost_iff hj).mpr hk))
      exact ⟨p, List.mem_append_left _ hp, hq⟩

/-- **What a leaf shows**: numbers that keep to what its branch assumes, and satisfy all the rows that it takes, can't be. -/
theorem leaf_refutes {x : Leaf} (h : leafOk n gs as x = true) (hl : y.length = n) (hc : Kept n as y) (hy : ∀ i g, gs[i]? = some g → taken x.rows i = true → g.holds y = true) : False := by
  obtain ⟨hr, h⟩ := Bool.and_eq_true_iff.mp h
  have hr := of_decide_eq_true hr
  refine taken_refutes h hl fun i g hg ht => ?_
  by_cases hi : i < gs.length
  · rw [List.getElem?_append_left hi] at hg
    refine hy i g hg ?_
    unfold taken at ht ⊢
    rwa [List.getElem?_append_left (by rw [hr]; exact hi)] at ht
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at hg
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hg)
    exact hc a ha

/-! ## What is excluded together -/

/-- What one leaf excludes, in the words for several. -/
def ofScope : Scope → Joint
  | .every => .every
  | .upTo => .upTo
  | .from => .from

theorem ofScope_out {m m' : Nat} : ∀ {s : Scope}, (ofScope s).Out m m' ↔ Out m m' s
  | .every | .upTo | .from => Iff.rfl

/-- **What two parts exclude together**: a side only if both exclude it. -/
def both : Joint → Joint → Joint
  | .every, t => t
  | s, .every => s
  | .upTo, .upTo => .upTo
  | .from, .from => .from
  | _, _ => .only

theorem out_self {m : Nat} : ∀ {s : Joint}, s.Out m m
  | .every => trivial
  | .upTo | .from => Nat.le_refl m
  | .only => rfl

theorem both_iff {m m' : Nat} {s t : Joint} : (both s t).Out m m' ↔ s.Out m m' ∧ t.Out m m' := by
  cases s <;> cases t <;> simp only [both, Joint.Out, true_and, and_true, and_self]
  all_goals constructor
  all_goals first
    | (intro h; subst h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩)
    | (intro h; subst h; exact ⟨Nat.le_refl _, rfl⟩)
    | (intro h; subst h; exact ⟨rfl, Nat.le_refl _⟩)
    | (intro h; have h1 := h.1; have h2 := h.2; omega)

/-- It doesn't matter how the leaves are put together. -/
theorem both_comm (s t : Joint) : both s t = both t s := by cases s <;> cases t <;> rfl
theorem both_assoc (s t u : Joint) : both (both s t) u = both s (both t u) := by cases s <;> cases t <;> cases u <;> rfl

section Request

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {t : Tree}

/-- **What the tree says**, from the value's two rows in each leaf. -/
def Tree.joint (ρ : Env Γ) (e : Tm Γ a) : Tree → Joint
  | .leaf x => ofScope (scope ρ e x.rows)
  | .split _ _ b a => both (b.joint ρ e) (a.joint ρ e)

/-- **Exactly the values that every leaf excludes**, no more and no fewer, at any depth. -/
theorem joint_iff {m m' : Nat} : ∀ {t : Tree}, (t.joint ρ e).Out m m' ↔ ∀ ls ∈ t.rows, Out m m' (scope ρ e ls)
  | .leaf x => ofScope_out.trans ⟨fun h _ hl => by cases List.mem_singleton.mp hl; exact h, fun h => h _ (.head _)⟩
  | .split _ _ b a => by
    show (both _ _).Out m m' ↔ ∀ ls ∈ b.rows ++ a.rows, _
    rw [both_iff, joint_iff, joint_iff]
    simp only [List.mem_append, or_imp, forall_and]

/-- No leaf takes both rows of the value. -/
def Tree.Apart (ρ : Env Γ) (e : Tm Γ a) (t : Tree) : Prop := ∀ ls ∈ t.rows, M158Value.Apart ρ e ls

/-- **The check for one requested value.** -/
def valueOk (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (t : Tree) : Bool :=
  !(valueCons ρ e v).isEmpty && treeOk (valueSystem ρ e v).1 (valueSystem ρ e v).2 [] t

theorem valueOk_iff : valueOk ρ e v t = true ↔ (valueCons ρ e v).isEmpty = false ∧ treeOk (valueSystem ρ e v).1 (valueSystem ρ e v).2 [] t = true := by
  unfold valueOk; rw [Bool.and_eq_true, Bool.not_eq_true']

/-- The guards with a multiplier in some leaf, by their places in the query, and whether the requested value has one. What a branch assumes isn't among them. -/
def shownBy (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (t : Tree) : Support := gather ((t.rows.flatMap guards).filterMap ((requestOrigins ρ e (some v))[·]?))

theorem taken_shown {ls : List Int} (hx : ls ∈ t.rows) {i : Nat} (hi : taken ls i = true) {o : Origin} (ho : (requestOrigins ρ e (some v))[i]? = some o) : (shownBy ρ e v t).has o = true :=
  gather_has (List.mem_filterMap.mpr ⟨i, List.mem_flatMap.mpr ⟨ls, hx, mem_guards.mpr hi⟩, ho⟩)

theorem shownBy_guard {g : Nat} (hg : g ∈ (shownBy ρ e v t).guards) : g < guardCount e := by
  obtain ⟨d, hs⟩ := gather_from.1 g hg
  obtain ⟨i, -, ho⟩ := List.mem_filterMap.mp hs
  rcases List.mem_append.mp (List.mem_of_getElem? ho) with ho | ho
  · obtain ⟨_, _, h, hb⟩ := guard_origin _ ho; cases h; exact hb
  · rcases List.mem_cons.mp (List.mem_of_mem_take ho) with h | h
    · cases h
    · cases List.mem_singleton.mp h

theorem clear_shownBy (h : (valueCons ρ e v).isEmpty = false) : Clear (shownBy ρ e v t).holds e := by
  cases hg : (shownBy ρ e v t).guards with
  | cons g gs =>
    have hm : g ∈ (shownBy ρ e v t).guards := by rw [hg]; exact .head _
    exact clear_of_kept (shownBy_guard hm) (decide_eq_true hm)
  | nil =>
    refine clear_of_after fun body hb => ?_
    obtain ⟨cs, k, m, he, -⟩ := valueCons_rows h
    rw [equation_none hb] at he; cases he

/-- **What one leaf says**: a result `m'` with numbers that keep to what its branch assumes is on the other side of a row of the value that the leaf takes. -/
theorem leaf_beyond {keep : Nat → Bool} (hc : Clear keep e) {x : Leaf} (h : leafOk n (valueSystem ρ e v).2 as x = true)
    (hk : ∀ i g d, taken x.rows i = true → (guardOrigins e)[i]? = some (.guard g d) → keep g = true) {cs : List Int} {k : Int} {m m' : Nat}
    (hr : valueCons ρ e v = [⟨0, cs, k - m⟩, ⟨0, cs.map (-·), m - k⟩]) (hl : y.length = n) (hy : Sol (system (numIx ρ) 0 (drop keep e)).2 y) (he : dot cs y + k = m') (hs : Kept n as y) :
    ¬ ((taken x.rows (valueRow ρ e) = true → m' ≤ m) ∧ (taken x.rows (valueRow ρ e + 1) = true → m ≤ m')) := fun ⟨hlo, hhi⟩ => by
  refine leaf_refutes h hl hs fun i g hi ht => ?_
  have hi : ((system (numIx ρ) 0 e).2 ++ valueCons ρ e v)[i]? = some g := hi
  unfold valueRow at hlo hhi
  by_cases hlt : i < (system (numIx ρ) 0 e).2.length
  · rw [List.getElem?_append_left hlt] at hi
    obtain ⟨c', hm', hb⟩ := kept_row hc hi fun g d => hk i g d ht
    obtain ⟨hb1, hb2⟩ := Prod.mk.inj hb
    have := hy c' hm'
    unfold Con.holds at this ⊢
    rwa [show c'.cs = g.cs from hb1, show c'.k = g.k from hb2] at this
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt), hr] at hi
    match hj : i - (system (numIx ρ) 0 e).2.length with
    | 0 =>
      rw [hj] at hi; cases hi
      have := hlo (by rw [show (system (numIx ρ) 0 e).2.length = i by omega]; exact ht)
      exact decide_eq_true (by show dot cs y + (k - m) ≤ 0; omega)
    | 1 =>
      rw [hj] at hi; cases hi
      have := hhi (by rw [show (system (numIx ρ) 0 e).2.length + 1 = i by omega]; exact ht)
      exact decide_eq_true (by show dot (cs.map (-·)) y + (m - k) ≤ 0; rw [dot_neg]; omega)
    | j + 2 => rw [hj] at hi; cases hi

/-- **What the tree says holds on the term with the shown guards alone.** -/
theorem shorter_tree (h : valueOk ρ e v t = true) (hn : t.Apart ρ e) : (t.joint ρ e).Means ρ (drop (shownBy ρ e v t).holds e) v := by
  intro v' m m' hv hm hm' ho hd
  obtain ⟨hr0, ht⟩ := valueOk_iff.mp h
  obtain ⟨cs, k, m₀, he, hm₀, hr, -⟩ := valueCons_rows hr0
  cases hm.symm.trans hm₀
  have hc : Clear (shownBy ρ e v t).holds e := clear_shownBy hr0
  obtain ⟨y, m₁, h1, h2, -, h4, h5⟩ := equation_sol (Under.zero ρ) hv hd ((drop_equation hc).trans he)
  cases hm'.symm.trans h4
  obtain ⟨p, hp, hq⟩ := reached (y := y) ht nofun
  have hx : p.2.rows ∈ t.rows := by rw [rows_leaves t []]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
  refine leaf_beyond hc (leaves_ok ht p hp) (fun i g d ht hg => ?_) hr (h1.trans (drop_system hc)) h2 h5 hq (out_rows (hn _ hx) (joint_iff.mp ho _ hx))
  refine taken_shown (o := .guard g d) hx ht ?_
  show (guardOrigins e ++ _)[i]? = _
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hg).1, hg]

theorem original_tree (h : valueOk ρ e v t = true) (hn : t.Apart ρ e) : (t.joint ρ e).Means ρ e v := M168Split.Joint.Means.of_drop (shorter_tree h hn)

/-- **And with any other guards beside the shown ones.** -/
theorem others_tree (h : valueOk ρ e v t = true) (hn : t.Apart ρ e) (w : Other) : (t.joint ρ e).Means ρ (others (shownBy ρ e v t) w e) v := by
  refine M168Split.Joint.Means.of_drop (keep := (shownBy ρ e v t).holds) ?_
  unfold others
  rw [drop_replace]
  exact shorter_tree h hn

/-- **The requested value is excluded**, whatever the leaves say of others. -/
theorem tree_excl (h : valueOk ρ e v t = true) (hn : t.Apart ρ e) (hv : Total v) : ¬ Derives ρ e v := by
  obtain ⟨-, -, m, -, hm, -⟩ := valueCons_rows (valueOk_iff.mp h).1
  exact original_tree h hn hv hm hm out_self

/-- **Between two results only the value itself is excluded**, at any depth. -/
theorem between_only (h : valueOk ρ e v t = true) (hn : t.Apart ρ e) {v₁ v₂ : Val a} {m m₁ m₂ : Nat} (hm : v.num? = some m) (h₁ : v₁.num? = some m₁) (h₂ : v₂.num? = some m₂) (hl : m₁ ≤ m) (hr : m ≤ m₂)
    (t₁ : Total v₁) (t₂ : Total v₂) (d₁ : Derives ρ e v₁) (d₂ : Derives ρ e v₂) : t.joint ρ e = .only := by
  have this : (t.joint ρ e).Means ρ e v := original_tree h hn
  cases hj : t.joint ρ e <;> rw [hj] at this
  · exact absurd d₁ (this t₁ hm h₁ trivial)
  · exact absurd d₁ (this t₁ hm h₁ hl)
  · exact absurd d₂ (this t₂ hm h₂ hr)

theorem sides : ∀ {t : Tree}, (t.joint ρ e = .upTo → ∃ ls ∈ t.rows, scope ρ e ls = .upTo) ∧ (t.joint ρ e = .from → ∃ ls ∈ t.rows, scope ρ e ls = .from) ∧
    (t.joint ρ e = .only → (∃ ls ∈ t.rows, scope ρ e ls = .upTo) ∧ ∃ ls ∈ t.rows, scope ρ e ls = .from)
  | .leaf x => by
    unfold Tree.joint
    cases h : scope ρ e x.rows with
    | every => exact ⟨nofun, nofun, nofun⟩
    | upTo => exact ⟨fun _ => ⟨_, .head _, h⟩, nofun, nofun⟩
    | «from» => exact ⟨nofun, fun _ => ⟨_, .head _, h⟩, nofun⟩
  | .split _ _ b a => by
    have ⟨b1, b2, b3⟩ := sides (t := b)
    have ⟨a1, a2, a3⟩ := sides (t := a)
    have left {s : Scope} : (∃ ls ∈ b.rows, scope ρ e ls = s) → ∃ ls ∈ b.rows ++ a.rows, scope ρ e ls = s := fun ⟨l, h, h'⟩ => ⟨l, List.mem_append_left _ h, h'⟩
    have right {s : Scope} : (∃ ls ∈ a.rows, scope ρ e ls = s) → ∃ ls ∈ b.rows ++ a.rows, scope ρ e ls = s := fun ⟨l, h, h'⟩ => ⟨l, List.mem_append_right _ h, h'⟩
    show (both _ _ = _ → ∃ ls ∈ b.rows ++ a.rows, _) ∧ (both _ _ = _ → ∃ ls ∈ b.rows ++ a.rows, _) ∧ (both _ _ = _ → (∃ ls ∈ b.rows ++ a.rows, _) ∧ ∃ ls ∈ b.rows ++ a.rows, _)
    cases hb : b.joint ρ e <;> cases ha : a.joint ρ e <;> refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> first
      | cases h; done
      | exact left (b1 hb)
      | exact right (a1 ha)
      | exact left (b2 hb)
      | exact right (a2 ha)
      | exact ⟨left (b1 hb), right (a2 ha)⟩
      | exact ⟨right (a1 ha), left (b2 hb)⟩
      | exact ⟨left (b3 hb).1, left (b3 hb).2⟩
      | exact ⟨right (a3 ha).1, right (a3 ha).2⟩

/-- **Then two leaves exclude different sides.** One leaf alone can't exclude such a value. -/
theorem only_sides (h : t.joint ρ e = .only) : (∃ ls ∈ t.rows, scope ρ e ls = .upTo) ∧ ∃ ls ∈ t.rows, scope ρ e ls = .from := sides.2.2 h

/-! ## The same check on the shorter term -/

/-- Whether a row of the request stays. What a branch assumes always does. -/
def staysBy (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (s : Support) (i : Nat) : Bool := (tagged ρ e (some v))[i]?.any fun t => kept s.holds s.value t.1

/-- The multipliers of the rows that stay. -/
def Tree.keep (stays : Nat → Bool) : Tree → Tree
  | .leaf x => .leaf ⟨keepFrom stays 0 x.rows, x.assumed⟩
  | .split j k b a => .split j k (b.keep stays) (a.keep stays)

def Tree.rest (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (t : Tree) : Tree := t.keep (staysBy ρ e v (shownBy ρ e v t))

/-- The check for what is left: about the value, or about the guards alone. -/
def accepts (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (value : Bool) (t : Tree) : Bool :=
  let r := request ρ e (if value then some v else none); treeOk r.1 r.2 [] t

theorem keepFrom_append {α : Type} {keep keep' : Nat → Bool} : ∀ {as bs : List α} {g : Nat}, (∀ i, i < as.length → keep' (g + i) = keep (g + i)) → (∀ i, keep' (g + as.length + i) = true) →
    keepFrom keep' g (as ++ bs) = keepFrom keep g as ++ bs
  | [], [], _, _, _ => rfl
  | [], b :: bs, g, _, h => by
    have h0 : keep' g = true := h 0
    have ih := keepFrom_append (keep := keep) (keep' := keep') (as := []) (bs := bs) (g := g + 1) nofun (fun i => by have := h (i + 1); rwa [show g + ([] : List α).length + (i + 1) = g + 1 + ([] : List α).length + i by simp only [List.length_nil]; omega] at this)
    show (if keep' g then b :: keepFrom keep' (g + 1) bs else _) = b :: bs
    rw [ite_eq_left h0]
    exact congrArg (b :: ·) ih
  | a :: as, bs, g, hk, h => by
    have ih := keepFrom_append (keep := keep) (keep' := keep') (as := as) (bs := bs) (g := g + 1) (fun i hi => by have := hk (i + 1) (Nat.succ_lt_succ hi); rwa [← Nat.add_assoc, Nat.add_right_comm] at this)
      (fun i => by have := h i; rwa [show g + (a :: as).length + i = g + 1 + as.length + i by simp only [List.length_cons]; omega] at this)
    show (if keep' g then a :: keepFrom keep' (g + 1) (as ++ bs) else keepFrom keep' (g + 1) (as ++ bs)) = _
    rw [ih, show keep' g = keep g from hk 0 (Nat.succ_pos _)]
    show _ = (if keep g then a :: keepFrom keep (g + 1) as else keepFrom keep (g + 1) as) ++ bs
    split <;> rfl

theorem leaf_keep {gs' : List Con} {x : Leaf} {stays : Nat → Bool} (hs : ∀ i, taken x.rows i = true → stays i = true) (hg : gs'.map bare = (keepFrom stays 0 gs).map bare) (h : leafOk n gs as x = true) :
    leafOk n gs' as ⟨keepFrom stays 0 x.rows, x.assumed⟩ = true := by
  obtain ⟨hr, h⟩ := Bool.and_eq_true_iff.mp h
  have hr := of_decide_eq_true hr
  have lengths : ∀ {α β : Type} (as : List α) (bs : List β) (g : Nat), as.length = bs.length → (keepFrom stays g as).length = (keepFrom stays g bs).length := by
    intro α β as
    induction as with
    | nil => intro bs g h; cases bs with
      | nil => rfl
      | cons => cases h
    | cons a as ih => intro bs g h; cases bs with
      | nil => cases h
      | cons b bs =>
        have := ih bs (g + 1) (Nat.succ.inj h)
        unfold keepFrom
        split
        · exact congrArg (· + 1) this
        · exact this
  let keep (i : Nat) : Bool := stays i || decide (x.rows.length ≤ i)
  have last {α : Type} {cs ds : List α} (hc : cs.length = x.rows.length) : keepFrom keep 0 (cs ++ ds) = keepFrom stays 0 cs ++ ds :=
    keepFrom_append (fun i hi => by
      show (_ || decide _) = _
      rw [decide_eq_false (by omega), Bool.or_false]) fun i => Bool.or_eq_true_iff.mpr (.inr (decide_eq_true (by omega)))
  have h := sumOk_keep (keep := keep) (fun i ht => by
    by_cases hi : i < x.rows.length
    · refine Bool.or_eq_true_iff.mpr (.inl (hs i ?_))
      unfold taken at ht ⊢; rwa [List.getElem?_append_left hi] at ht
    · exact Bool.or_eq_true_iff.mpr (.inr (decide_eq_true (Nat.le_of_not_lt hi)))) h
  rw [last hr.symm, last rfl] at h
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_, ?_⟩
  · show (keepFrom stays 0 x.rows).length = gs'.length
    have := congrArg List.length hg
    rw [List.length_map, List.length_map] at this
    rw [this]
    exact lengths _ _ 0 hr
  · rw [sumOk_same (combine_bare (cs' := keepFrom stays 0 gs ++ as.map (Assume.con n)) (by rw [List.map_append, List.map_append, hg]))]
    exact h

theorem tree_keep {gs' : List Con} {stays : Nat → Bool} (hg : gs'.map bare = (keepFrom stays 0 gs).map bare) : ∀ {t : Tree} {as : List Assume}, (∀ ls ∈ t.rows, ∀ i, taken ls i = true → stays i = true) →
    treeOk n gs as t = true → treeOk n gs' as (t.keep stays) = true
  | .leaf _, _, hs, h => leaf_keep (hs _ (.head _)) hg h
  | .split _ _ _ _, _, hs, h => by
    obtain ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h1
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h1, tree_keep hg (fun ls hl => hs ls (List.mem_append_left _ hl)) h2⟩, tree_keep hg (fun ls hl => hs ls (List.mem_append_right _ hl)) h3⟩

/-- **What is left is accepted for the shorter term**, with the same splits. -/
theorem rest_accepts (h : valueOk ρ e v t = true) : accepts ρ (drop (shownBy ρ e v t).holds e) v (shownBy ρ e v t).value (t.rest ρ e v) = true := by
  obtain ⟨hr, ht⟩ := valueOk_iff.mp h
  have hc : Clear (shownBy ρ e v t).holds e := clear_shownBy hr
  have hrows : (request ρ (drop (shownBy ρ e v t).holds e) (if (shownBy ρ e v t).value then some v else none)).2.map bare = (keepFrom (staysBy ρ e v (shownBy ρ e v t)) 0 (valueSystem ρ e v).2).map bare := by
    have ht := congrArg (List.map Prod.snd) (M140Shown.tagged_shown (v? := some v) (value := (shownBy ρ e v t).value) hc (ρ := ρ))
    rw [List.map_map, List.map_map] at ht
    have ht : (tagged ρ (drop (shownBy ρ e v t).holds e) _).map Prod.snd = ((tagged ρ e (some v)).filter _).map Prod.snd := ht
    rw [← tagged_rows, ht, filter_keepFrom (keep := staysBy ρ e v (shownBy ρ e v t)) (g := 0) fun i _ => by rw [Nat.zero_add]; rfl, ← keepFrom_map, tagged_rows, keepFrom_map]
    rfl
  have hn : (request ρ (drop (shownBy ρ e v t).holds e) (if (shownBy ρ e v t).value then some v else none)).1 = (valueSystem ρ e v).1 := by
    have : (system (numIx ρ) 0 (drop (shownBy ρ e v t).holds e)).1 = (system (numIx ρ) 0 e).1 := drop_system hc
    cases (shownBy ρ e v t).value <;> exact this
  unfold accepts Tree.rest
  dsimp only
  rw [hn]
  refine tree_keep hrows (fun ls hl i hi => ?_) ht
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ t.leaves [], p.2.rows = ls := by rw [rows_leaves t []] at hl; exact List.mem_map.mp hl
  have hb : i < (tagged ρ e (some v)).length := by
    rw [rows_count]
    have := of_decide_eq_true (Bool.and_eq_true_iff.mp (leaves_ok ht p hp)).1
    exact this ▸ taken_bound hi
  unfold staysBy
  rw [List.getElem?_eq_getElem hb]
  have := taken_shown (ρ := ρ) (e := e) (v := v) hl hi (o := (tagged ρ e (some v))[i].1) (by rw [← tagged_origins, List.getElem?_map, List.getElem?_eq_getElem hb, Option.map_some])
  show kept _ _ (tagged ρ e (some v))[i].1 = true
  cases ho : (tagged ρ e (some v))[i].1 <;> rw [ho] at this <;> exact this

/-! ## Without a value -/

/-- **The check for the guards alone.** -/
def guardsOk (ρ : Env Γ) (e : Tm Γ a) (t : Tree) : Bool := treeOk (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 [] t

/-- The guards with a multiplier in some leaf, by their places in the query. -/
def guardsBy (e : Tm Γ a) (t : Tree) : Support := ⟨(gather ((t.rows.flatMap guards).filterMap ((guardOrigins e)[·]?))).guards, false⟩

theorem taken_guard {ls : List Int} (hx : ls ∈ t.rows) {i : Nat} (hi : taken ls i = true) {g : Nat} {d : M98Source.Side} (ho : (guardOrigins e)[i]? = some (.guard g d)) : (guardsBy e t).holds g = true :=
  gather_has (o := .guard g d) (List.mem_filterMap.mpr ⟨i, List.mem_flatMap.mpr ⟨ls, hx, mem_guards.mpr hi⟩, ho⟩)

/-- Every tree takes a guard: without one, zeros would refute the leaf that they belong to. -/
theorem clear_guardsBy (h : guardsOk ρ e t = true) : Clear (guardsBy e t).holds e := by
  cases hg : (guardsBy e t).guards with
  | cons g gs =>
    have hm : g ∈ (guardsBy e t).guards := by rw [hg]; exact .head _
    obtain ⟨d, hs⟩ := gather_from.1 g hm
    obtain ⟨i, -, ho⟩ := List.mem_filterMap.mp hs
    obtain ⟨_, _, h', hb⟩ := guard_origin _ (List.mem_of_getElem? ho)
    cases h'
    exact clear_of_kept hb (decide_eq_true hm)
  | nil =>
    obtain ⟨p, hp, hq⟩ := reached (y := List.replicate (system (numIx ρ) 0 e).1 0) h nofun
    have hx : p.2.rows ∈ t.rows := by rw [rows_leaves t []]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
    refine (leaf_refutes (leaves_ok h p hp) List.length_replicate hq fun i g hi ht => ?_).elim
    have hb : i < (guardOrigins e).length := by rw [M98Source.guardOrigins_length (pub := numIx ρ) (n := 0)]; exact (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨g', d, ho, -⟩ := guard_origin _ (List.getElem_mem hb)
    have := of_decide_eq_true (taken_guard hx ht (List.getElem?_eq_some_iff.mpr ⟨hb, ho⟩))
    rw [hg] at this; cases this

/-- **No result is left, with the shown guards alone.** -/
theorem nothing_tree (h : guardsOk ρ e t = true) : Excl ρ (drop (guardsBy e t).holds e) := fun v' hv hd => by
  have hc : Clear (guardsBy e t).holds e := clear_guardsBy h
  obtain ⟨y, h1, h2⟩ := system_sol (Under.zero ρ) hv hd
  obtain ⟨p, hp, hq⟩ := reached (y := y) h nofun
  have hx : p.2.rows ∈ t.rows := by rw [rows_leaves t []]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
  refine leaf_refutes (leaves_ok h p hp) (h1.trans (drop_system hc)) hq fun i g hi ht => ?_
  obtain ⟨c', hm', hb⟩ := kept_row hc hi fun g d ho => taken_guard hx ht ho
  obtain ⟨hb1, hb2⟩ := Prod.mk.inj hb
  have := h2 c' hm'
  unfold Con.holds at this ⊢
  rwa [show c'.cs = g.cs from hb1, show c'.k = g.k from hb2] at this

theorem nothing_original (h : guardsOk ρ e t = true) : Excl ρ e := fun v hv hd => nothing_tree h v hv (drop_derives hd)

/-- **And with any other guards beside the shown ones.** -/
theorem nothing_others (h : guardsOk ρ e t = true) (w : Other) : Excl ρ (others (guardsBy e t) w e) := fun v' hv hd => nothing_tree h v' hv <| by
  have := drop_derives (keep := (guardsBy e t).holds) hd
  unfold others at this
  rwa [drop_replace] at this

end Request

end Cleap.Bridge.M177Tree
