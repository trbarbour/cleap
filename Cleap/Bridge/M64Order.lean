import Cleap.Bridge.M43Order
import Cleap.Bridge.M52Norm
import Cleap.Bridge.M53Mixed

/-!
# Cleap.Bridge.M64Order: an order for hidden unknowns with any coefficients, and rows divided between the links (step M64, an experiment)

doc/TASK-LEAN-AFTER-692.md M64; doc/reports/REPORT-M64.md. Step M53 takes several hidden unknowns out in an order that it is given. Here the order is chosen, and
the rows can be cleaned by step M52 before each link. **Both steps are used as they are.** No rule and no table reads this module.

* `Path`: step M53's links with a cleaner before each. `path_iff`: **what is left holds at `y` exactly when `y` is the visible part of a solution of the original
  rows**, whatever the end is. `path_solution`: the hidden numbers put back. `path_same`: two paths that keep the same unknowns have the same relation.
* `run`: a path in a given order of original places. `run_kept`: what is kept at a complete end.
* `Less`: some of the rows, each up to a positive factor. `complete_less`: with fewer rows no order is lost. So a cleaner loses none against rows as they are
  (`none_lost`), and **a division alone doesn't gain one either** (`divide_same`).
* `Policy`, `search`, `find`: the unknowns as they are written, or first the one that leaves the fewest rows or the fewest bits. An advice only:
  the answer is a path, and `path_iff` holds of it. `search_all`: an order that is found comes to the end. `search_dead`: after a full search there is none.
-/

namespace Cleap.Bridge.M64Order

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding split_iff project_iff Stop
open Cleap.Bridge.M35Chain (leaves without_map at0_map without_idxOf erase_all_perm)
open Cleap.Bridge.M36Even hiding Stop
open Cleap.Bridge.M43Order (Reach perm_erase erase_length)
open Cleap.Bridge.M44Scale
open Cleap.Bridge.M52Norm (Cleaner Thin norm holds_map)
open Cleap.Bridge.M53Mixed hiding run

/-! ## Links with a cleaner between them -/

/-- **Step M53's outcomes, one after another.** Each begins with the cleaned rows, and only an outcome that has come to its end is followed by another. -/
inductive Path (C : Cleaner) : (n : Nat) → List Row → Type where
  | stop {n : Nat} {rows : List Row} (o : Outcome n (C.clean rows)) : Path C n rows
  | next {n : Nat} {rows : List Row} (o : Outcome n (C.clean rows)) (h : o.fin.isComplete = true) (rest : Path C o.m o.out) : Path C n rows

variable {α β : Type} {C : Cleaner} {n : Nat} {rows : List Row}

/-- A complete end leaves rows, for the unknowns that are there. -/
theorem size_complete {o : Outcome n rows} (h : o.fin.isComplete = true) : o.size = o.m := by
  unfold Outcome.size
  cases hf : o.fin with
  | complete => rfl
  | _ => rw [hf] at h; cases h

theorem holds_complete {o : Outcome n rows} (h : o.fin.isComplete = true) (y : List Nat) : o.Holds y ↔ Holds o.out y := by
  unfold Outcome.Holds
  cases hf : o.fin with
  | complete => exact Iff.rfl
  | _ => rw [hf] at h; cases h

namespace Path

def size : {n : Nat} → {rows : List Row} → Path C n rows → Nat
  | _, _, .stop o => o.size
  | _, _, .next _ _ rest => rest.size

/-- What is left: rows, or at a `residual` end rows and conditions on remainders. -/
def Holds : {n : Nat} → {rows : List Row} → Path C n rows → List Nat → Prop
  | _, _, .stop o, y => o.Holds y
  | _, _, .next _ _ rest, y => rest.Holds y

instance : {n : Nat} → {rows : List Row} → (p : Path C n rows) → (y : List Nat) → Decidable (p.Holds y)
  | _, _, .stop o, y => inferInstanceAs (Decidable (o.Holds y))
  | _, _, .next _ _ rest, y => instDecidableHolds rest y

/-- The visible part of a list. -/
def forget : {n : Nat} → {rows : List Row} → Path C n rows → List α → List α
  | _, _, .stop o, xs => o.forget xs
  | _, _, .next o _ rest, xs => rest.forget (o.forget xs)

/-- The hidden numbers put back. -/
def lift : {n : Nat} → {rows : List Row} → Path C n rows → List Nat → List Nat
  | _, _, .stop o, y => o.lift y
  | _, _, .next o _ rest, y => o.lift (rest.lift y)

/-- **The original places of the unknowns that are left.** -/
def kept (p : Path C n rows) : List Nat := p.forget (List.range n)

/-- All unknowns of the order are out, and only rows are left. -/
def complete : {n : Nat} → {rows : List Row} → Path C n rows → Bool
  | _, _, .stop o => o.fin.isComplete
  | _, _, .next _ _ rest => rest.complete

end Path

theorem outcome_forget_map (f : α → β) (o : Outcome n rows) (xs : List α) : o.forget (xs.map f) = (o.forget xs).map f := by
  unfold Outcome.forget; rw [Chain.forget_map, End.forget_map]

theorem path_forget_map (f : α → β) : ∀ {n : Nat} {rows : List Row} (p : Path C n rows) (xs : List α), p.forget (xs.map f) = (p.forget xs).map f
  | _, _, .stop o, xs => outcome_forget_map f o xs
  | _, _, .next o _ rest, xs => by
    show rest.forget (o.forget (xs.map f)) = (rest.forget (o.forget xs)).map f
    rw [outcome_forget_map, path_forget_map f rest]

theorem path_forget_length : ∀ {n : Nat} {rows : List Row} (p : Path C n rows) {xs : List α}, xs.length = n → (p.forget xs).length = p.size
  | _, _, .stop o, _, h => forget_length o h
  | _, _, .next o hc rest, _, h => path_forget_length rest ((forget_length o h).trans (size_complete hc))

theorem path_forget_eq (p : Path C n rows) {z : List Nat} (h : z.length = n) : p.forget z = p.kept.map (at0 z) := by
  subst h
  unfold Path.kept
  rw [← path_forget_map, at0_map]

/-- **The way back**: the hidden numbers make a solution of the original rows, and the visible ones stay as they are. -/
theorem path_solution : ∀ {n : Nat} {rows : List Row} (p : Path C n rows) {y : List Nat}, y.length = p.size → p.Holds y →
    (p.lift y).length = n ∧ Holds rows (p.lift y) ∧ p.forget (p.lift y) = y
  | _, _, .stop o, _, hy, h => by
    obtain ⟨h1, h2, h3⟩ := lift_solution o hy h
    exact ⟨h1, (C.ok _ _).mp h2, h3⟩
  | _, _, .next o hc rest, y, hy, h => by
    obtain ⟨h1, h2, h3⟩ := path_solution rest hy h
    obtain ⟨h4, h5, h6⟩ := lift_solution o (h1.trans (size_complete hc).symm) ((holds_complete hc _).mpr h2)
    exact ⟨h4, (C.ok _ _).mp h5, (congrArg rest.forget h6).trans h3⟩

theorem path_forget_holds : ∀ {n : Nat} {rows : List Row} (p : Path C n rows) {z : List Nat}, z.length = n → Holds rows z → p.Holds (p.forget z)
  | _, _, .stop o, z, hl, h => (outcome_iff o (forget_length o hl)).mpr ⟨z, hl, (C.ok _ _).mpr h, rfl⟩
  | _, _, .next o hc rest, z, hl, h =>
    path_forget_holds rest ((forget_length o hl).trans (size_complete hc))
      ((holds_complete hc _).mp ((outcome_iff o (forget_length o hl)).mpr ⟨z, hl, (C.ok _ _).mpr h, rfl⟩))

/-- **A path is exact for the original rows, whatever its end, its order and its cleaner are.** -/
theorem path_iff (p : Path C n rows) {y : List Nat} (hy : y.length = p.size) :
    p.Holds y ↔ ∃ z : List Nat, z.length = n ∧ Holds rows z ∧ p.kept.map (at0 z) = y :=
  ⟨fun h => have ⟨h1, h2, h3⟩ := path_solution p hy h; ⟨_, h1, h2, (path_forget_eq p h1).symm.trans h3⟩,
    fun ⟨_, hl, h, e⟩ => e ▸ path_forget_eq p hl ▸ path_forget_holds p hl h⟩

/-- **Paths that keep the same unknowns have the same relation.** Without this condition their points aren't about the same unknowns, and nothing is said. -/
theorem path_same {C' : Cleaner} (p : Path C n rows) (p' : Path C' n rows) (hk : p.kept = p'.kept) {y : List Nat} (hy : y.length = p.size) :
    p.Holds y ↔ p'.Holds y := by
  have hs : p.size = p'.size := by
    rw [← path_forget_length p (List.length_range (n := n)), ← path_forget_length p' (List.length_range (n := n))]
    exact congrArg List.length hk
  rw [path_iff p hy, path_iff p' (hs ▸ hy), hk]

/-! ## The driver for a given order -/

/-- **The order `order` of original places.** `names` has the places of the unknowns that are still there. -/
def go (C : Cleaner) (limit : Nat) : (order : List Nat) → (n : Nat) → (names : List Nat) → names.length = n → (rows : List Row) → Path C n rows
  | [], _, _, _, _ => .stop ⟨.done, .complete, [], []⟩
  | x :: order, n, names, hn, rows =>
    let o := M53Mixed.go limit n names hn [x] (C.clean rows)
    if h : o.fin.isComplete = true then .next o h (go C limit order o.m (o.forget names) ((forget_length o hn).trans (size_complete h)) o.out)
    else .stop o

def run (C : Cleaner) (limit n : Nat) (order : List Nat) (rows : List Row) : Path C n rows := go C limit order n (List.range n) List.length_range rows

/-- **One link, if it leaves only rows**: these rows. -/
def ahead (limit : Nat) (names : List Nat) (rows : List Row) (x : Nat) : Option (List Row) :=
  let o := M53Mixed.go limit names.length names rfl [x] rows
  if o.fin.isComplete then some o.out else none

theorem ahead_iff {limit : Nat} {names : List Nat} {x : Nat} {next : List Row} : ahead limit names rows x = some next ↔
    x ∈ names ∧ ∃ l, takeOutAny names.length (names.idxOf x) rows = .ok l ∧ leaves l.parts ≤ limit ∧ rowsOnly l.needs = some next := by
  have key : ∀ (n : Nat) (hn : names.length = n), ∀ o, o = M53Mixed.go limit n names hn [x] rows → ((if o.fin.isComplete then some o.out else none) = some next ↔
      x ∈ names ∧ ∃ l, takeOutAny n (names.idxOf x) rows = .ok l ∧ leaves l.parts ≤ limit ∧ rowsOnly l.needs = some next) := by
    intro n hn o ho
    cases n with
    | zero =>
      unfold M53Mixed.go at ho
      subst ho
      exact ⟨nofun, fun ⟨h, _⟩ => by rw [List.eq_nil_of_length_eq_zero hn] at h; cases h⟩
    | succ n =>
      unfold M53Mixed.go at ho
      by_cases hx : x ∈ names
      · rw [dite_eq_left hx] at ho
        dsimp only at ho
        generalize resultOf (takeOutAny (n + 1) (names.idxOf x) rows) _ = l at ho
        have hu : ∀ l', takeOutAny (n + 1) (names.idxOf x) rows = .ok l' → l' = l.1 := fun l' h => Except.ok.inj (h.symm.trans l.2)
        unfold step at ho
        by_cases hl : leaves l.1.parts ≤ limit
        · rw [ite_eq_left hl] at ho
          split at ho
          · rename_i s hs
            unfold M53Mixed.go at ho
            subst ho
            constructor
            · intro h; cases h; exact ⟨hx, _, l.2, hl, hs⟩
            · rintro ⟨-, l', h1, -, h3⟩
              cases hu l' h1
              rw [hs] at h3; cases h3; rfl
          · rename_i hs
            subst ho
            exact ⟨nofun, fun ⟨_, l', h1, _, h3⟩ => by cases hu l' h1; rw [hs] at h3; cases h3⟩
        · rw [ite_eq_right hl] at ho
          subst ho
          exact ⟨nofun, fun ⟨_, l', h1, h2, _⟩ => by cases hu l' h1; exact absurd h2 hl⟩
      · rw [dite_eq_right hx] at ho; subst ho; exact ⟨nofun, fun h => absurd h.1 hx⟩
  exact key _ rfl _ rfl

/-- What a complete link does to the places. -/
theorem link_forget {limit : Nat} {names : List Nat} (hn : names.length = n) {x : Nat} (h : (M53Mixed.go limit n names hn [x] rows).fin.isComplete = true) :
    (M53Mixed.go limit n names hn [x] rows).forget names = names.erase x := by
  revert h
  refine go_induct (limit := limit) (P := fun _ names order _ o => o.fin.isComplete = true → o.forget names = order.foldl List.erase names)
    (fun _ _ => rfl) (fun _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h) (fun _ _ _ _ _ h => nomatch h)
    (fun {_ names x _ _ _ _ o} _ hx _ _ _ ih h => ?_) n names hn [x] rows
  show o.forget (without (names.idxOf x) names) = _
  rw [(without_idxOf x names hx).1]; exact ih h

/-- **Whether an order comes to the end**, in terms of rows alone. -/
def ends (C : Cleaner) (limit : Nat) : (order names : List Nat) → (rows : List Row) → Bool
  | [], _, _ => true
  | x :: order, names, rows => match ahead limit names (C.clean rows) x with
    | some next => ends C limit order (names.erase x) next
    | none => false

theorem go_ends {limit : Nat} : ∀ {order : List Nat} {n : Nat} {names : List Nat} (hn : names.length = n) {rows : List Row},
    (go C limit order n names hn rows).complete = ends C limit order names rows
  | [], _, _, _, _ => rfl
  | x :: order, _, names, rfl, rows => by
    unfold go ends ahead
    dsimp only
    by_cases h : (M53Mixed.go limit names.length names rfl [x] (C.clean rows)).fin.isComplete = true
    · rw [dite_eq_left h, ite_eq_left h]
      show (go C limit order _ _ _ _).complete = _
      rw [go_ends, link_forget rfl h]
    · rw [dite_eq_right h, ite_eq_right h]
      exact Bool.eq_false_iff.mpr h

/-- **What is kept at a complete end**: the original places without those of the order. So all orders of the same unknowns keep the same ones. -/
theorem go_kept {limit : Nat} : ∀ {order : List Nat} {n : Nat} {names : List Nat} (hn : names.length = n) {rows : List Row},
    (go C limit order n names hn rows).complete = true → (go C limit order n names hn rows).forget names = order.foldl List.erase names
  | [], _, _, _, _, _ => rfl
  | x :: order, n, names, hn, rows, h => by
    unfold go at h ⊢
    dsimp only at h ⊢
    split at h
    · rename_i hc
      rw [dite_eq_left hc]
      have := go_kept _ h
      show (go C limit order _ _ _ _).forget (Outcome.forget _ names) = _
      rw [this, link_forget hn hc]; rfl
    · rename_i hc; exact absurd h hc

variable {limit : Nat} {order : List Nat}

theorem run_ends : (run C limit n order rows).complete = ends C limit order (List.range n) rows := go_ends _

theorem run_kept (h : (run C limit n order rows).complete = true) : (run C limit n order rows).kept = order.foldl List.erase (List.range n) := go_kept _ h

/-- **Two orders of the same unknowns that come to the end leave the same relation**, with any cleaners and limits. -/
theorem run_same {C' : Cleaner} {limit' : Nat} {order' : List Nat} (hp : order.Perm order') (h : (run C limit n order rows).complete = true)
    (h' : (run C' limit' n order' rows).complete = true) {y : List Nat} (hy : y.length = (run C limit n order rows).size) :
    (run C limit n order rows).Holds y ↔ (run C' limit' n order' rows).Holds y := path_same _ _ (by rw [run_kept h, run_kept h', erase_all_perm hp]) hy

/-! ## Fewer rows, each up to a positive factor -/

def times (a : Nat) (cs : List Int) : List Int := cs.map ((a : Int) * ·)

theorem times_times (a b : Nat) (cs : List Int) : times a (times b cs) = times (a * b) cs := by
  unfold times
  rw [List.map_map]
  exact List.map_congr_left fun c _ => by show (a : Int) * ((b : Int) * c) = ((a * b : Nat) : Int) * c; rw [Int.natCast_mul, Int.mul_assoc]

theorem times_inj {a : Nat} (ha : 0 < a) : ∀ {cs ds : List Int}, times a cs = times a ds → cs = ds
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | c :: cs, d :: ds, h => by
    obtain ⟨h1, h2⟩ := List.cons.inj (show (a : Int) * c :: times a cs = (a : Int) * d :: times a ds from h)
    rw [Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Int.natCast_pos.mpr ha)) h1, times_inj ha h2]

theorem times_plus (a : Nat) : ∀ cs ds : List Int, times a (plus cs ds) = plus (times a cs) (times a ds)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | c :: cs, d :: ds => by
    show (a : Int) * (c + d) :: times a (plus cs ds) = ((a : Int) * c + a * d) :: plus (times a cs) (times a ds)
    rw [Int.mul_add, times_plus a cs ds]

/-- The coefficients of `r'` and `r` are as `b` to `a`. The constants don't count: what a link does goes by the coefficients only. -/
def Ratio (a b : Nat) (r' r : Row) : Prop := times a r'.1 = times b r.1

/-- **The same row up to a positive factor**, the constant aside. -/
def Ray (r' r : Row) : Prop := ∃ a b : Nat, 0 < a ∧ 0 < b ∧ Ratio a b r' r

theorem Ray.refl (r : Row) : Ray r r := ⟨1, 1, Nat.one_pos, Nat.one_pos, rfl⟩

theorem Ray.symm {r' r : Row} : Ray r' r → Ray r r' := fun ⟨a, b, ha, hb, h⟩ => ⟨b, a, hb, ha, h.symm⟩

theorem Ray.trans {r₁ r₂ r₃ : Row} : Ray r₁ r₂ → Ray r₂ r₃ → Ray r₁ r₃ := fun ⟨a, b, ha, hb, h⟩ ⟨c, d, hc, hd, h'⟩ =>
  ⟨c * a, b * d, Nat.mul_pos hc ha, Nat.mul_pos hb hd, by
    unfold Ratio at h h' ⊢
    rw [← times_times, h, times_times, Nat.mul_comm c b, ← times_times, h', times_times]⟩

theorem ray_norm (r : Row) : Ray (norm r) r := by
  unfold norm
  split
  · exact .refl r
  · rename_i h
    refine ⟨_, 1, Nat.pos_of_ne_zero h, Nat.one_pos, ?_⟩
    show times _ (r.1.map _) = times 1 r.1
    unfold times
    rw [List.map_map]
    exact List.map_congr_left fun c hc => (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (M52Norm.common_emod hc))).trans (Int.one_mul c).symm

theorem Ratio.at {a b : Nat} {r' r : Row} (h : Ratio a b r' r) (i : Nat) : (a : Int) * cAt r'.1 i = b * cAt r.1 i := by
  rw [← cAt_scale, ← cAt_scale]; exact congrArg (cAt · i) h

theorem Ratio.without {a b : Nat} {r' r : Row} (h : Ratio a b r' r) (i : Nat) (k' k : Int) :
    Ratio a b (M29Range.without i r'.1, k') (M29Range.without i r.1, k) := by
  show List.map _ _ = List.map _ _
  rw [← without_map, ← without_map]; exact congrArg (M29Range.without i) h

theorem Ratio.plus {a b : Nat} {l' l u' u : Row} (hl : Ratio a b l' l) (hu : Ratio a b u' u) (k' k : Int) :
    Ratio a b (M29Range.plus l'.1 u'.1, k') (M29Range.plus l.1 u.1, k) := by
  show times a _ = times b _
  rw [times_plus, times_plus, show times a l'.1 = _ from hl, show times a u'.1 = _ from hu]

theorem even_iff {d : Nat} {r : Row} : even d r = true ↔ ∃ cs, r.1 = times d cs := by
  constructor
  · intro h
    refine ⟨r.1.map (· / (d : Int)), ?_⟩
    unfold times
    rw [List.map_map]
    exact (List.map_id _).symm.trans (List.map_congr_left fun c hc =>
      (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (beq_iff_eq.mp (List.all_eq_true.mp h c hc)))).symm)
  · rintro ⟨cs, h⟩
    refine List.all_eq_true.mpr fun c hc => beq_iff_eq.mpr ?_
    rw [h] at hc
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hc
    exact Int.mul_emod_right _ _

/-- **Whether a scaled row is a multiple of the magnitude** doesn't depend on the magnitude. -/
theorem Ratio.even {d d' : Nat} (hd : 0 < d) {r' r : Row} (h : Ratio d d' r' r) (he : M36Even.even d r = true) : M36Even.even d' r' = true := by
  obtain ⟨cs, hc⟩ := even_iff.mp he
  refine even_iff.mpr ⟨cs, times_inj hd ?_⟩
  rw [show times d r'.1 = _ from h, hc, times_times, times_times, Nat.mul_comm]

/-- Two rows on one ray, scaled for one place to the magnitudes `d'` and `d`, are as these. -/
theorem Ray.scaled {r' r : Row} (h : Ray r' r) {i d' d : Nat} (h0 : cAt r.1 i ≠ 0) (hd' : (cAt r'.1 i).natAbs ∣ d') (hd : (cAt r.1 i).natAbs ∣ d) :
    Ratio d d' (scaleRow d' i r') (scaleRow d i r) := by
  obtain ⟨a, b, ha, hb, h⟩ := h
  have hc := congrArg Int.natAbs (h.at i)
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hc
  have h0' : cAt r'.1 i ≠ 0 := fun e => by
    rw [e, Int.natAbs_zero, Nat.mul_zero] at hc
    exact Nat.ne_of_gt (Nat.mul_pos hb (Int.natAbs_pos.mpr h0)) hc.symm
  refine times_inj ha ?_
  show times a (times d (times (factor d' (cAt r'.1 i)) r'.1)) = times a (times d' (times (factor d (cAt r.1 i)) r.1))
  unfold factor
  rw [ite_eq_right h0, ite_eq_right h0']
  obtain ⟨f', hf'⟩ := hd'
  obtain ⟨f, hf⟩ := hd
  have e' : d' / (cAt r'.1 i).natAbs = f' := by rw [hf', Nat.mul_div_cancel_left _ (Int.natAbs_pos.mpr h0')]
  have e : d / (cAt r.1 i).natAbs = f := by rw [hf, Nat.mul_div_cancel_left _ (Int.natAbs_pos.mpr h0)]
  have hl : times a (times d (times f' r'.1)) = times (d * f') (times a r'.1) := by
    rw [times_times, times_times, times_times]; exact congrArg (times · r'.1) (by ac_rfl)
  rw [e, e', hl, show times a r'.1 = times b r.1 from h, times_times, times_times, times_times]
  refine congrArg (times · r.1) ?_
  calc d * f' * b = f * f' * (b * (cAt r.1 i).natAbs) := by rw [hf]; ac_rfl
    _ = f * f' * (a * (cAt r'.1 i).natAbs) := by rw [hc]
    _ = a * d' * f := by rw [hf']; ac_rfl

/-- **Some of the entries, in their order, each in the relation `R` to the old one.** -/
inductive Sub (R : α → β → Prop) : List α → List β → Prop where
  | nil : Sub R [] []
  | skip {xs : List α} {ys : List β} (y : β) : Sub R xs ys → Sub R xs (y :: ys)
  | keep {xs : List α} {ys : List β} {x : α} {y : β} : R x y → Sub R xs ys → Sub R (x :: xs) (y :: ys)

namespace Sub

variable {γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}

theorem length_le {xs : List α} {ys : List β} (h : Sub R xs ys) : xs.length ≤ ys.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | skip _ _ ih => exact Nat.le_succ_of_le ih
  | keep _ _ ih => exact Nat.succ_le_succ ih

theorem append {xs xs' : List α} {ys ys' : List β} (h : Sub R xs ys) (h' : Sub R xs' ys') : Sub R (xs ++ xs') (ys ++ ys') := by
  induction h with
  | nil => exact h'
  | skip y _ ih => exact .skip y ih
  | keep r _ ih => exact .keep r ih

theorem before {xs : List α} {ys : List β} (h : Sub R xs ys) : ∀ zs : List β, Sub R xs (zs ++ ys)
  | [] => h
  | z :: zs => .skip z (before h zs)

theorem map {f : α → γ} {g : β → δ} (hr : ∀ {x y}, R x y → S (f x) (g y)) {xs : List α} {ys : List β} (h : Sub R xs ys) : Sub S (xs.map f) (ys.map g) := by
  induction h with
  | nil => exact .nil
  | skip y _ ih => exact .skip _ ih
  | keep r _ ih => exact .keep (hr r) ih

theorem flatMap {f : α → List γ} {g : β → List δ} (hr : ∀ {x y}, R x y → Sub S (f x) (g y)) {xs : List α} {ys : List β} (h : Sub R xs ys) :
    Sub S (xs.flatMap f) (ys.flatMap g) := by
  induction h with
  | nil => exact .nil
  | skip y _ ih => rw [List.flatMap_cons]; exact ih.before _
  | keep r _ ih => rw [List.flatMap_cons, List.flatMap_cons]; exact (hr r).append ih

theorem refl {R : α → α → Prop} (hr : ∀ x, R x x) : ∀ xs : List α, Sub R xs xs
  | [] => .nil
  | x :: xs => .keep (hr x) (refl hr xs)

theorem trans {R : α → α → Prop} (hr : ∀ {x y z}, R x y → R y z → R x z) {xs ys zs : List α} (h : Sub R xs ys) (h' : Sub R ys zs) : Sub R xs zs := by
  induction h' generalizing xs with
  | nil => exact h
  | skip z _ ih => exact .skip z (ih h)
  | keep r _ ih =>
    cases h with
    | skip _ h => exact .skip _ (ih h)
    | keep r' h => exact .keep (hr r' r) (ih h)

end Sub

/-- **Fewer rows**: some of them, each up to a positive factor and with any constant. -/
abbrev Less : List Row → List Row → Prop := Sub Ray

theorem Less.trans {a b c : List Row} (h : Less a b) (h' : Less b c) : Less a c := Sub.trans (R := Ray) (fun h h' => Ray.trans h h') h h'

theorem Less.refl (rows : List Row) : Less rows rows := Sub.refl Ray.refl rows

theorem less_thin {rows' rows : List Row} (h : Thin rows' rows) : Less rows' rows := by
  induction h with
  | nil => exact .nil
  | skip r _ ih => exact .skip r ih
  | keep r _ ih => exact .keep (.refl r) ih
  | divided r _ ih => exact .keep (ray_norm r) ih

/-! ## One link with fewer rows -/

/-- Where the old need is a row, the new one is a row too, on the same ray. -/
def NeedLess (q' q : Need) : Prop := ∀ r, q = .row r → ∃ r', q' = .row r' ∧ Ray r' r

theorem join_less {d d' : Nat} (hd : 0 < d) (hd' : 0 < d') {l' l u' u : Row} (hl : Ratio d d' l' l) (hu : Ratio d d' u' u) :
    NeedLess (join d' l' u') (join d l u) := by
  intro r h
  unfold join at h
  by_cases h1 : even d l = true
  · rw [ite_eq_left h1] at h; cases h
    refine ⟨_, ?_, d, d', hd, hd', hl.plus hu (d' * ceil d' l'.2 + u'.2) _⟩
    unfold join; rw [ite_eq_left (hl.even hd h1)]
  · rw [ite_eq_right h1] at h
    by_cases h2 : even d u = true
    · rw [ite_eq_left h2] at h; cases h
      unfold join
      by_cases h3 : even d' l' = true
      · rw [ite_eq_left h3]; exact ⟨_, rfl, d, d', hd, hd', hl.plus hu _ _⟩
      · rw [ite_eq_right h3, ite_eq_left (hu.even hd h2)]; exact ⟨_, rfl, d, d', hd, hd', hl.plus hu _ _⟩
    · rw [ite_eq_right h2] at h; cases h

theorem rowsOnly_less : ∀ {qs' : List Need} {next : List Row}, Sub NeedLess qs' (next.map .row) → ∃ next', rowsOnly qs' = some next' ∧ Less next' next
  | _, [], h => by cases h; exact ⟨[], rfl, .nil⟩
  | _, r :: next, h => by
    cases h with
    | skip _ h => obtain ⟨s, h1, h2⟩ := rowsOnly_less h; exact ⟨s, h1, .skip r h2⟩
    | keep hq h =>
      obtain ⟨s, h1, h2⟩ := rowsOnly_less h
      obtain ⟨r', rfl, hr⟩ := hq r rfl
      exact ⟨r' :: s, by unfold rowsOnly; rw [h1]; rfl, .keep hr h2⟩

theorem cAt_scaleRow {d i : Nat} (r : Row) : cAt (scaleRow d i r).1 i = factor d (cAt r.1 i) * cAt r.1 i := cAt_scale _ _ _

theorem factor_sign {d : Nat} {c : Int} (h0 : c ≠ 0) (h : c.natAbs ∣ d) : (0 < c → (factor d c : Int) * c = d) ∧ (c < 0 → (factor d c : Int) * c = -d) := by
  unfold factor
  rw [ite_eq_right h0]
  have key : ((d / c.natAbs : Nat) : Int) * (c.natAbs : Int) = d := by rw [← Int.natCast_mul, Nat.div_mul_cancel h]
  constructor
  · intro hc; rwa [show (c.natAbs : Int) = c by omega] at key
  · intro hc; rw [← key, ← Int.mul_neg]; exact congrArg _ (by omega)

/-- **The parts of fewer rows are fewer**, and the bounds are as the two magnitudes. -/
theorem splitBy_less {i d d' : Nat} (hd : 0 < d) (hd' : 0 < d') {rows' rows : List Row} (h : Less rows' rows) : (∀ r ∈ rows', cAt r.1 i ≠ 0 → (cAt r.1 i).natAbs ∣ d') →
    (∀ r ∈ rows, cAt r.1 i ≠ 0 → (cAt r.1 i).natAbs ∣ d) → ∀ {j j' : Nat} {p : Parts}, splitBy d i j (scaled d i rows) = .ok p →
    ∃ p', splitBy d' i j' (scaled d' i rows') = .ok p' ∧ Less p'.free p.free ∧ Sub (Ratio d d') p'.lowers p.lowers ∧ Sub (Ratio d d') p'.uppers p.uppers := by
  have dn : (d : Int) ≠ 0 := by omega
  have dn' : (d' : Int) ≠ 0 := by omega
  induction h with
  | nil => intro _ _ _ _ _ h; cases h; exact ⟨⟨[], [], []⟩, rfl, .nil, .nil, .nil⟩
  | skip r _ ih =>
    intro h1 h2 j j' p h
    have ih := @ih h1 fun s hs => h2 s (.tail _ hs)
    unfold scaled at h
    rw [List.map_cons] at h
    unfold splitBy at h
    dsimp only at h
    split at h
    · obtain ⟨q, hq, rfl⟩ := map_ok h
      obtain ⟨p', a, b, c, e⟩ := ih (j' := j') hq
      exact ⟨p', a, .skip _ b, c, e⟩
    · split at h
      · obtain ⟨q, hq, rfl⟩ := map_ok h
        obtain ⟨p', a, b, c, e⟩ := ih (j' := j') hq
        exact ⟨p', a, b, .skip _ c, e⟩
      · split at h
        · obtain ⟨q, hq, rfl⟩ := map_ok h
          obtain ⟨p', a, b, c, e⟩ := ih (j' := j') hq
          exact ⟨p', a, b, c, .skip _ e⟩
        · cases h
  | @keep _ _ r' r hr _ ih =>
    intro h1 h2 j j' p h
    have ih := @ih (fun s hs => h1 s (.tail _ hs)) fun s hs => h2 s (.tail _ hs)
    have h1 := h1 r' (.head _)
    have h2 := h2 r (.head _)
    unfold scaled at h ⊢
    rw [List.map_cons] at h ⊢
    unfold splitBy at h ⊢
    dsimp only at h ⊢
    rw [cAt_scaleRow] at h ⊢
    obtain ⟨a, b, ha, hb, hab⟩ := id hr
    have hc := hab.at i
    have ha' : (0 : Int) < a := by omega
    have hb' : (0 : Int) < b := by omega
    rcases Int.lt_trichotomy (cAt r.1 i) 0 with h0 | h0 | h0
    · have h0' : cAt r'.1 i < 0 := by
        have : (a : Int) * cAt r'.1 i < 0 := hc ▸ Int.mul_neg_of_pos_of_neg hb' h0
        exact Int.not_le.mp fun hn => Int.not_le.mpr this (Int.mul_nonneg (Int.le_of_lt ha') hn)
      have hn := Int.ne_of_lt h0
      have hn' := Int.ne_of_lt h0'
      rw [(factor_sign hn (h2 hn)).2 h0, ite_eq_right (by omega), ite_eq_left rfl] at h
      rw [(factor_sign hn' (h1 hn')).2 h0', ite_eq_right (by omega), ite_eq_left rfl]
      obtain ⟨q, hq, rfl⟩ := map_ok h
      obtain ⟨p', a, b, c, e⟩ := ih (j' := j' + 1) hq
      unfold scaled at a
      rw [a]
      exact ⟨_, rfl, b, .keep ((hr.scaled hn (h1 hn') (h2 hn)).without i _ _) c, e⟩
    · have h0' : cAt r'.1 i = 0 := by
        rw [h0, Int.mul_zero] at hc
        exact (Int.mul_eq_zero.mp hc).resolve_left (Int.ne_of_gt ha')
      rw [h0, Int.mul_zero, ite_eq_left rfl] at h
      rw [h0', Int.mul_zero, ite_eq_left rfl]
      obtain ⟨q, hq, rfl⟩ := map_ok h
      obtain ⟨p', a', b', c, e⟩ := ih (j' := j' + 1) hq
      unfold scaled at a'
      rw [a']
      refine ⟨_, rfl, .keep ⟨a, b, ha, hb, Ratio.without ?_ i _ _⟩ b', c, e⟩
      have one : ∀ (d : Nat) (s : Row), cAt s.1 i = 0 → scaleRow d i s = s := fun d s h => by
        unfold scaleRow factor; rw [ite_eq_left h]; exact scale_one s
      rw [one d' r' h0', one d r h0]; exact hab
    · have h0' : 0 < cAt r'.1 i := by
        have : 0 < (a : Int) * cAt r'.1 i := hc ▸ Int.mul_pos hb' h0
        exact Int.not_le.mp fun hn => Int.not_le.mpr this (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt ha') hn)
      have hn := Int.ne_of_gt h0
      have hn' := Int.ne_of_gt h0'
      rw [(factor_sign hn (h2 hn)).1 h0, ite_eq_right dn, ite_eq_right (by omega), ite_eq_left rfl] at h
      rw [(factor_sign hn' (h1 hn')).1 h0', ite_eq_right dn', ite_eq_right (by omega), ite_eq_left rfl]
      obtain ⟨q, hq, rfl⟩ := map_ok h
      obtain ⟨p', a, b, c, e⟩ := ih (j' := j' + 1) hq
      unfold scaled at a
      rw [a]
      exact ⟨_, rfl, b, c, .keep ((hr.scaled hn (h1 hn') (h2 hn)).without i _ _) e⟩

/-- **A link that leaves only rows does so with fewer rows too, and leaves fewer.** -/
theorem ahead_less {limit : Nat} {names : List Nat} {x : Nat} {rows' rows next : List Row} (h : Less rows' rows) (hn : ahead limit names rows x = some next) :
    ∃ next', ahead limit names rows' x = some next' ∧ Less next' next := by
  obtain ⟨hx, l, ok, hl, hs⟩ := ahead_iff.mp hn
  obtain ⟨hm, hi, hp⟩ := takeOutAny_ok ok
  obtain ⟨l', ok'⟩ := takeOutAny_total hi rows'
  obtain ⟨hm', -, hp'⟩ := takeOutAny_ok ok'
  have hd := common_pos (names.idxOf x) rows
  have hd' := common_pos (names.idxOf x) rows'
  obtain ⟨p', h1, h2, h3, h4⟩ := splitBy_less hd hd' h dvd_common dvd_common (j' := 0) hp
  rw [hp'] at h1; cases h1
  have hq : Sub NeedLess l'.needs l.needs := by
    unfold Left.needs M36Even.needs
    rw [hm, hm']
    refine (Sub.map (R := Ray) (fun hr r e => by cases e; exact ⟨_, rfl, hr⟩) (h2.append ?_)).append (h3.flatMap (R := Ratio _ _)
      (f := fun l => l'.parts.uppers.map (join (common (names.idxOf x) rows') l)) (g := fun l_1 => l.parts.uppers.map (join (common (names.idxOf x) rows) l_1))
      fun hl => h4.map fun hu => join_less hd hd' hl hu)
    exact List.map_id l'.parts.uppers ▸ List.map_id l.parts.uppers ▸ h4.map (f := id) (g := id) fun hr => ⟨_, _, hd, hd', hr⟩
  have hc : leaves l'.parts ≤ limit := by
    rw [← needs_length l'.magnitude]
    exact Nat.le_trans hq.length_le (by rw [show l.needs.length = _ from needs_length l.magnitude l.parts]; exact hl)
  rw [rowsOnly_some hs] at hq
  obtain ⟨next', h5, h6⟩ := rowsOnly_less hq
  exact ⟨next', ahead_iff.mpr ⟨hx, l', ok', hc, h5⟩, h6⟩

theorem ends_less {C' C : Cleaner} (hc : ∀ {rows' rows : List Row}, Less rows' rows → Less (C'.clean rows') (C.clean rows)) {limit : Nat} :
    ∀ {order names : List Nat} {rows' rows : List Row}, Less rows' rows → ends C limit order names rows = true → ends C' limit order names rows' = true
  | [], _, _, _, _, _ => rfl
  | x :: order, names, rows', rows, h, he => by
    unfold ends at he ⊢
    split at he
    · rename_i next hn
      obtain ⟨next', h1, h2⟩ := ahead_less (hc h) hn
      rw [h1]; exact ends_less hc h2 he
    · cases he

/-- The rows as they are. -/
def asIs : Cleaner := ⟨id, fun _ _ => Iff.rfl, fun rows => .of_sublist (List.Sublist.refl rows)⟩

theorem less_divided : ∀ rows : List Row, Less rows (rows.map norm)
  | [] => .nil
  | r :: rows => .keep (ray_norm r).symm (less_divided rows)

/-- Each row divided by the common divisor of its coefficients, and none left out. -/
def divided : Cleaner := ⟨(·.map norm), fun rows y => holds_map y rows, .map⟩

/-- **No cleaner loses an order** that comes to the end without one. -/
theorem none_lost (C : Cleaner) (h : (run asIs limit n order rows).complete = true) : (run C limit n order rows).complete = true := by
  rw [run_ends] at h ⊢
  exact ends_less (fun hl => Less.trans (less_thin (C.thin _)) hl) (Less.refl rows) h

/-- **To divide the rows doesn't gain an order either.** Only leaving rows out does. -/
theorem divide_same : (run divided limit n order rows).complete = (run asIs limit n order rows).complete := by
  refine Bool.eq_iff_iff.mpr ⟨fun h => ?_, none_lost divided⟩
  rw [run_ends] at h ⊢
  refine ends_less (C' := asIs) (fun {rows' rows} hl => ?_) (Less.refl rows) h
  refine Less.trans hl ?_
  show Less rows (rows.map norm)
  exact less_divided rows

/-- **Without a cleaner the path is step M53's**: the two come to the end in the same orders. -/
theorem as_is_same : (run asIs limit n order rows).complete = (M53Mixed.run limit n order rows).fin.isComplete := by
  have key : ∀ (order : List Nat) (n : Nat) (names : List Nat) (hn : names.length = n) (rows : List Row),
      ends asIs limit order names rows = (M53Mixed.go limit n names hn order rows).fin.isComplete := by
    refine fun order n names hn rows => go_induct (limit := limit) (P := fun n names order rows o => ends asIs limit order names rows = o.fin.isComplete)
      (fun _ => rfl) (fun hn hx => ?_) (fun hn hx ok hl => ?_) (fun hn hx ok hl hs => ?_) (fun hn hx ok hl hs ih => ?_) n names hn order rows
    all_goals subst_eqs
    · unfold ends
      split
      · rename_i h; exact absurd (ahead_iff.mp h).1 hx
      · rfl
    · unfold ends
      split
      · rename_i h
        obtain ⟨-, l', h1, h2, -⟩ := ahead_iff.mp h
        rw [hn] at h1; cases Except.ok.inj (h1.symm.trans ok); omega
      · rfl
    · unfold ends
      split
      · rename_i h
        obtain ⟨-, l', h1, -, h3⟩ := ahead_iff.mp h
        rw [hn] at h1; cases Except.ok.inj (h1.symm.trans ok); rw [hs] at h3; cases h3
      · rfl
    · unfold ends
      rw [ahead_iff.mpr ⟨hx, _, by rw [hn]; exact ok, hl, hs⟩]
      exact ih
  rw [run_ends]; exact key ..

/-! ## Which unknown goes first -/

/-- The binary digits of a number, without its sign. -/
def bits (z : Int) : Nat := if z = 0 then 0 else Nat.log2 z.natAbs + 1

def rowBits (r : Row) : Nat := r.1.foldr (fun c b => bits c + b) (bits r.2)

inductive Policy where
  /-- As the hidden unknowns were given. Only this one doesn't look at all of them first. -/
  | written
  /-- The one that leaves the fewest rows, after the cleaner. -/
  | rows
  /-- The one whose rows have the fewest binary digits in all, after the cleaner. -/
  | bits
  deriving DecidableEq, Repr

def Policy.score : Policy → List Row → Nat
  | .written, _ => 0
  | .rows, next => next.length
  | .bits, next => next.foldr (fun r b => rowBits r + b) 0

/-- An unknown with the reply for it. `cost` counts the links that are computed when the reply is read. -/
structure Cand (look : Nat → Option (List Row)) where
  name : Nat
  cost : Nat
  reply : Unit → Option (List Row)
  same : reply () = look name

variable {look : Nat → Option (List Row)}

/-- An unknown that can't go now comes after those that can. -/
def noLater : Option Nat → Option Nat → Bool
  | some a, some b => a ≤ b
  | _, none => true
  | none, some _ => false

def insert (c : Option Nat × Cand look) : List (Option Nat × Cand look) → List (Option Nat × Cand look)
  | [] => [c]
  | d :: ds => if noLater c.1 d.1 then c :: d :: ds else d :: insert c ds

theorem mem_insert {b c : Option Nat × Cand look} : ∀ {ds : List (Option Nat × Cand look)}, b ∈ insert c ds ↔ b = c ∨ b ∈ ds
  | [] => List.mem_cons
  | d :: ds => by
    unfold insert
    by_cases h : noLater c.1 d.1 = true
    · rw [ite_eq_left h]; exact List.mem_cons
    · rw [ite_eq_right h, List.mem_cons, mem_insert, List.mem_cons]
      exact ⟨fun h => h.elim (.inr ∘ .inl) fun h => h.elim .inl (.inr ∘ .inr), fun h => h.elim (.inr ∘ .inl) fun h => h.elim .inl (.inr ∘ .inr)⟩

/-- **The links that a policy computes at once** for `k` hidden unknowns: a score needs the reply for each of them. -/
def Policy.atOnce : Policy → Nat → Nat
  | .written, _ => 0
  | .rows, k | .bits, k => k

/-- **The hidden unknowns in the order in which they are tried.** This computes `p.atOnce hidden.length` links. So it asks for a proof that as many are
`left`, and a search can't come here before it has checked this. -/
def ranked (p : Policy) (C : Cleaner) (look : Nat → Option (List Row)) (hidden : List Nat) (left : Nat) (_ : p.atOnce hidden.length ≤ left) : List (Cand look) :=
  match p with
  | .written => hidden.map fun x => ⟨x, 1, fun _ => look x, rfl⟩
  | p => ((hidden.map fun x => let r := look x; (r.map (p.score ∘ C.clean), (⟨x, 0, fun _ => r, rfl⟩ : Cand look))).foldr insert []).map (·.2)

theorem mem_ranked {p : Policy} {hidden : List Nat} {left : Nat} {h : p.atOnce hidden.length ≤ left} {x : Nat} :
    (∃ c ∈ ranked p C look hidden left h, c.name = x) ↔ x ∈ hidden := by
  have key : ∀ f : Nat → Option Nat × Cand look, (∀ x, (f x).2.name = x) →
      ((∃ c ∈ ((hidden.map f).foldr insert []).map (·.2), c.name = x) ↔ x ∈ hidden) := fun f hf => by
    have hs : ∀ (xs : List (Option Nat × Cand look)) b, b ∈ xs.foldr insert [] ↔ b ∈ xs := fun xs b => by
      induction xs with
      | nil => exact Iff.rfl
      | cons c xs ih => show b ∈ insert c (xs.foldr insert []) ↔ _; rw [mem_insert, ih, List.mem_cons]
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ((hs _ _).mp hb)
      rw [hf]; exact hy
    · exact fun h => ⟨_, List.mem_map_of_mem ((hs _ _).mpr (List.mem_map_of_mem h)), hf x⟩
  cases p with
  | written =>
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc; exact hy
    · exact fun h => ⟨_, List.mem_map_of_mem h, rfl⟩
  | rows | bits => exact key _ fun _ => rfl

/-! ## The search -/

/-- **What a search says.** `dead` and `spent` come with the most unknowns that were taken out one after another. None of these says that the rows have no
solution. -/
inductive Found where
  | all (order : List Nat)
  /-- Everything that the reach allows was tried. -/
  | dead (most : List Nat)
  /-- The links were used up. -/
  | spent (most : List Nat)
  deriving DecidableEq, Repr

def Found.chosen : Found → List Nat
  | .all xs | .dead xs | .spent xs => xs

def longer (xs ys : List Nat) : List Nat := if xs.length < ys.length then ys else xs

/-- The unknowns one after another, with `f` for what comes after each. The number is the links that may still be computed. -/
def tries (t : Reach) (f : Nat → List Row → Nat → Found × Nat) : List (Cand look) → List Nat → Nat → Found × Nat
  | [], best, left => (.dead best, left)
  | c :: cs, best, left =>
    if left < c.cost then (.spent best, left) else match c.reply () with
    | none => tries t f cs best (left - c.cost)
    | some next => match f c.name next (left - c.cost) with
      | (.all xs, l) => (.all (c.name :: xs), l)
      | (.spent xs, l) => (.spent (longer best (c.name :: xs)), l)
      | (.dead xs, l) => match t with
        | .one => (.dead (longer best (c.name :: xs)), l)
        | .all => tries .all f cs (longer best (c.name :: xs)) l

/-- **The search**, for `k` hidden unknowns. The rows of each link are step M53's. -/
def search (C : Cleaner) (p : Policy) (t : Reach) (limit : Nat) : (k : Nat) → (names hidden : List Nat) → (rows : List Row) → (left : Nat) → Found × Nat
  | 0, _, _, _, left => (.all [], left)
  | k + 1, names, hidden, rows, left =>
    if h : p.atOnce hidden.length ≤ left then
      tries t (fun x next left => search C p t limit k (names.erase x) (hidden.erase x) next left)
        (ranked p C (ahead limit names (C.clean rows)) hidden left h) [] (left - p.atOnce hidden.length)
    else (.spent [], left)

theorem tries_all {t : Reach} {f : Nat → List Row → Nat → Found × Nat} : ∀ {cs : List (Cand look)} {best : List Nat} {left l : Nat} {xs : List Nat},
    tries t f cs best left = (.all xs, l) → ∃ c ∈ cs, ∃ next, look c.name = some next ∧ ∃ (ys : List Nat) (a b : Nat), xs = c.name :: ys ∧ f c.name next a = (.all ys, b)
  | [], _, _, _, _, h => by cases h
  | c :: cs, best, left, l, xs, h => by
    have more : ∀ {best left}, tries t f cs best left = (.all xs, l) → ∃ c' ∈ c :: cs, ∃ next, look c'.name = some next ∧
        ∃ (ys : List Nat) (a b : Nat), xs = c'.name :: ys ∧ f c'.name next a = (.all ys, b) := fun h =>
      have ⟨d, hd, h⟩ := tries_all h; ⟨d, .tail _ hd, h⟩
    unfold tries at h
    split at h
    · cases h
    · split at h
      · exact more h
      · rename_i next hr
        split at h
        · rename_i ys _ hf; cases h; exact ⟨c, .head _, next, c.same ▸ hr, ys, _, _, rfl, hf⟩
        · cases h
        · split at h
          · cases h
          · exact more h

theorem tries_dead {f : Nat → List Row → Nat → Found × Nat} : ∀ {cs : List (Cand look)} {best : List Nat} {left l : Nat} {b : List Nat},
    tries .all f cs best left = (.dead b, l) → ∀ c ∈ cs, ∀ next, look c.name = some next → ∃ (b' : List Nat) (a a' : Nat), f c.name next a = (.dead b', a')
  | [], _, _, _, _, _ => nofun
  | c :: cs, best, left, l, b, h => by
    unfold tries at h
    split at h
    · cases h
    · split at h
      · rename_i hr
        refine List.forall_mem_cons.mpr ⟨fun next hn => ?_, tries_dead h⟩
        rw [← c.same, hr] at hn; cases hn
      · rename_i next hr
        split at h
        · cases h
        · cases h
        · rename_i xs a hf
          refine List.forall_mem_cons.mpr ⟨fun next' hn => ?_, tries_dead h⟩
          rw [← c.same, hr] at hn; cases hn
          exact ⟨_, _, _, hf⟩

/-- **An order that is found has all hidden unknowns, and it comes to the end.** -/
theorem search_all {p : Policy} {t : Reach} : ∀ {k : Nat} {names hidden : List Nat} {rows : List Row} {left l : Nat} {xs : List Nat}, hidden.length = k →
    search C p t limit k names hidden rows left = (.all xs, l) → xs.Perm hidden ∧ ends C limit xs names rows = true
  | 0, _, _, _, _, _, _, hk, h => by cases h; cases List.eq_nil_of_length_eq_zero hk; exact ⟨.nil, rfl⟩
  | k + 1, names, hidden, rows, left, l, xs, hk, h => by
    unfold search at h
    split at h
    case isFalse => cases h
    · obtain ⟨c, hc, next, hn, ys, _, _, rfl, hs⟩ := tries_all h
      have hx := mem_ranked.mp ⟨c, hc, rfl⟩
      obtain ⟨h1, h2⟩ := search_all (erase_length hx hk) hs
      exact ⟨(h1.cons _).trans (perm_erase hx).symm, by unfold ends; rw [hn]; exact h2⟩

/-- **After a full search without a result no order comes to the end**, within this limit on rows. -/
theorem search_dead {p : Policy} : ∀ {k : Nat} {names hidden : List Nat} {rows : List Row} {left l : Nat} {b : List Nat}, hidden.length = k →
    search C p .all limit k names hidden rows left = (.dead b, l) → ∀ ord : List Nat, ord.Perm hidden → ends C limit ord names rows = false
  | 0, _, _, _, _, _, _, _, h => by cases h
  | k + 1, names, hidden, rows, left, l, b, hk, h => by
    intro ord ho
    unfold search at h
    split at h
    case isFalse => cases h
    · rename_i hl
      cases ord with
      | nil => rw [← ho.length_eq] at hk; cases hk
      | cons x ord =>
        have hx : x ∈ hidden := ho.mem_iff.mp (.head _)
        obtain ⟨c, hc, rfl⟩ := (mem_ranked (p := p) (C := C) (look := ahead limit names (C.clean rows)) (h := hl)).mpr hx
        unfold ends
        split
        · rename_i next hn
          obtain ⟨_, _, _, hs⟩ := tries_dead h c hc next hn
          exact search_dead (erase_length hx hk) hs ord (ho.trans (perm_erase hx)).cons_inv
        · rfl

/-! ## The answer -/

structure Answer (C : Cleaner) (n : Nat) (rows : List Row) where
  found : Found
  /-- The links that were computed for the choice. -/
  used : Nat
  /-- The order: what was chosen, and then the other hidden unknowns as they were given. -/
  order : List Nat
  path : Path C n rows

/-- **The unknowns `hidden` out of the rows of `n` unknowns, in an order that is searched for**, with at most `links` links computed for the choice. Where no
order is found, the path goes as far as the longest that was seen, and one step on: this step can leave a condition on remainders. -/
def find (C : Cleaner) (p : Policy) (t : Reach) (limit links n : Nat) (hidden : List Nat) (rows : List Row) : Answer C n rows :=
  let r := search C p t limit hidden.length (List.range n) hidden rows links
  let order := r.1.chosen ++ r.1.chosen.foldl List.erase hidden
  ⟨r.1, links - r.2, order, run C limit n order rows⟩

variable {p : Policy} {t : Reach} {links : Nat} {hidden : List Nat}

/-- **Where an order is found, the path comes to the end**, and exactly the hidden unknowns are out. By `path_iff` the rows say what the original ones say. -/
theorem find_all {xs : List Nat} (h : (find C p t limit links n hidden rows).found = .all xs) :
    (find C p t limit links n hidden rows).path.complete = true ∧ (find C p t limit links n hidden rows).path.kept = hidden.foldl List.erase (List.range n) := by
  obtain ⟨hp, he⟩ := search_all (l := (search C p t limit hidden.length (List.range n) hidden rows links).2) rfl (Prod.ext h rfl)
  have hr : ∀ {xs ys : List Nat}, xs.Perm ys → xs.foldl List.erase ys = [] := fun {xs ys} hp => by
    rw [erase_all_perm hp]
    clear hp h
    induction ys with
    | nil => rfl
    | cons y ys ih => show ys.foldl List.erase ((y :: ys).erase y) = []; rw [List.erase_cons_head]; exact ih
  have ho : (find C p t limit links n hidden rows).path = run C limit n xs rows := by
    show run C limit n (Found.chosen _ ++ _) rows = _
    rw [show (search C p t limit hidden.length (List.range n) hidden rows links).1 = .all xs from h]
    show run C limit n (xs ++ xs.foldl List.erase hidden) rows = _
    rw [hr hp, List.append_nil]
  have hc : (run C limit n xs rows).complete = true := run_ends.trans he
  rw [ho]
  exact ⟨hc, (run_kept hc).trans (erase_all_perm hp _)⟩

/-- **A full search that finds none**: no order of the hidden unknowns comes to the end with this cleaner and this limit on rows. -/
theorem find_dead {b : List Nat} (h : (find C p .all limit links n hidden rows).found = .dead b) {order : List Nat} (ho : order.Perm hidden) :
    (run C limit n order rows).complete = false :=
  run_ends.trans (search_dead (l := (search C p .all limit hidden.length (List.range n) hidden rows links).2) rfl (Prod.ext h rfl) order ho)

/-- **The policy can't change the answer**: two searches that find an order leave the same relation, with any cleaners, policies and limits. -/
theorem find_same {C' : Cleaner} {p' : Policy} {t' : Reach} {limit' links' : Nat} {xs xs' : List Nat} (h : (find C p t limit links n hidden rows).found = .all xs)
    (h' : (find C' p' t' limit' links' n hidden rows).found = .all xs') {y : List Nat} (hy : y.length = (find C p t limit links n hidden rows).path.size) :
    (find C p t limit links n hidden rows).path.Holds y ↔ (find C' p' t' limit' links' n hidden rows).path.Holds y :=
  path_same _ _ ((find_all h).2.trans (find_all h').2.symm) hy

/-! ## The values of a term -/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.ValueAnswer (reachOk_sound)

/-- **The values of the term, from what is left**, in step M29's grammar, where the first unknown is the result and stays. The end can be any. -/
theorem derives_iff_visible {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} (hf : FirstResult ρ e = true)
    (o : Path C (system (numIx ρ) 0 e).1 (rowsOf (system (numIx ρ) 0 e).2)) (hk : o.kept.head? = some 0) {v : Val a} (hv : Total v) {m : Nat}
    (hm : v.num? = some m) : Derives ρ e v ↔ ∃ ys : List Nat, ys.length + 1 = o.size ∧ o.Holds (m :: ys) := by
  obtain ⟨ks, hks⟩ : ∃ ks, o.kept = 0 :: ks := by
    cases hc : o.kept with
    | nil => rw [hc] at hk; cases hk
    | cons k ks => rw [hc] at hk; cases hk; exact ⟨ks, rfl⟩
  constructor
  · intro hd
    obtain ⟨y, m', h1, h2, -, h3, h4⟩ := equation_sol (Under.zero ρ) hv hd (first_result hf).2
    rw [hm] at h3; cases h3
    rw [dot_first_only] at h4
    have hl : ((0 :: ks).map (at0 y)).length = o.size := by rw [List.length_map, ← hks]; exact path_forget_length o List.length_range
    refine ⟨ks.map (at0 y), hl, ?_⟩
    have := (path_iff o hl).mpr ⟨y, h1, rowsOf_holds.mpr h2, by rw [hks]⟩
    rwa [List.map_cons, show at0 y 0 = m by omega] at this
  · rintro ⟨ys, hl, h1⟩
    obtain ⟨z, hz, hh, he⟩ := (path_iff o (y := m :: ys) hl).mp h1
    rw [hks, List.map_cons] at he
    exact (reachOk_sound (reachOk_of_first hf hm hz (rowsOf_holds.mp hh) (List.cons.inj he).1)).derives

end Cleap.Bridge.M64Order
