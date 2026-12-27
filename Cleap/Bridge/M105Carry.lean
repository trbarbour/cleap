import Cleap.Bridge.M89Stop
import Cleap.Bridge.M94Again

/-!
# Cleap.Bridge.M105Carry: "no solution" carried from one system of a stream to the next (step M105, an experiment)

doc/TASK-LEAN-AFTER-867.md M105; doc/reports/REPORT-M105.md. Step M89's driver ends with evidence when it meets a row that can't hold. Step M94 keeps the cleaned rows while a system changes.
Here both work together: rows are added, dropped or changed, and after each change there is a completion, a stop, or evidence that the rows of that moment have no solution.
**No rule of the library and no table reads this module.**

* `Dead.core`: **the rows of the system that step M89's evidence uses**, found by going back through the links. `core_mem`: they are among the rows. `core_excl`: they alone have no solution.
* `Gone n rows`: such rows, and that the rows of this moment still say as much. `add`: always after a row more. `turn`: for any other list, by comparing each used row with the new
  ones (`stands`). So a row that isn't used can go, and a used one can get stronger. A used row that goes or gets weaker ends it.
* `resume`: step M89's driver for rows that are clean already. `resume_run`: the same reply.
* `State`: what is kept between two moments. `start`, `add`, `drop`, `turn`: the changes. `State.sound`: **"no solution" is always true.** `State.ordinary`: **a completion or a stop is
  step M52's own reply for the kept rows**, and `State.goes`: the order comes to the end for them exactly if it does for the rows of that moment.
* `drop_same`: a row that isn't among the cleaned ones can go, and nothing changes.
* `ofLast`: the same evidence from the last rows of step M53, which names all rows as used.
-/

namespace Cleap.Bridge.M105Carry

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding Stop Reply
open Cleap.Bridge.M35Chain (Stop leaves without_idxOf)
open Cleap.Bridge.M42Thin (negative)
open Cleap.Bridge.M52Norm (Cleaner Result norm norm_iff)
open Cleap.Bridge.M68Reuse (having split_parts)
open Cleap.Bridge.M78Compare (cleaner scaled scaled_ordered beats covers covers_iff covers_ok mem_clean clean_nodup)
open Cleap.Bridge.M89Stop
open Cleap.Bridge.M94Again

variable {R : Cleaner} {n limit : Nat} {order : List Nat} {rows rows' : List Row}

/-! ## The rows that the evidence uses -/

/-- What is left of a row without the unknown at `i`. -/
def cut (i : Nat) (r : Row) : Row := (without i r.1, r.2)

theorem value_cut {i : Nat} {z : List Nat} (hi : i < z.length) (r : Row) : value r z = cAt r.1 i * at0 z i + value (cut i r) (without i z) := by
  have h := dot_insertAt i (at0 z i) r.1 (without i z)
  rw [insertAt_without hi] at h
  show dot r.1 z + r.2 = _ + (dot (without i r.1) (without i z) + r.2)
  omega

/-- A row as a cleaner can leave it, and the row that it comes from. -/
structure Face (rows : List Row) where
  shown : Row
  source : Row
  mem : source ∈ rows
  ok : ∀ y : List Nat, value source y ≤ 0 → value shown y ≤ 0

/-- Each row as it is and divided. -/
def faces : (rows : List Row) → List (Face rows)
  | [] => []
  | r :: rows => ⟨r, r, .head _, fun _ h => h⟩ :: ⟨norm r, r, .head _, fun y h => (norm_iff r y).mpr h⟩ :: (faces rows).map fun f => ⟨f.shown, f.source, .tail _ f.mem, f.ok⟩

theorem faces_all : ∀ {rows : List Row}, ∀ r ∈ rows, (∃ f ∈ faces rows, f.shown = r) ∧ ∃ f ∈ faces rows, f.shown = norm r
  | _ :: _, _, .head _ => ⟨⟨_, .head _, rfl⟩, ⟨_, .tail _ (.head _), rfl⟩⟩
  | _ :: _, r, .tail _ h =>
    have ⟨⟨_, hf, e⟩, ⟨_, hg, e'⟩⟩ := faces_all r h
    ⟨⟨_, .tail _ (.tail _ (List.mem_map_of_mem hf)), e⟩, ⟨_, .tail _ (.tail _ (List.mem_map_of_mem hg)), e'⟩⟩

/-- **No cleaner leaves anything else.** -/
theorem faces_clean {r : Row} (h : r ∈ R.clean rows) : ∃ f ∈ faces rows, f.shown = r := by
  rcases thin_mem (R.thin rows) r h with hr | ⟨s, hs, rfl⟩
  · exact (faces_all r hr).1
  · exact (faces_all s hs).2

/-- The row that a cleaned one comes from. -/
def origin (rows : List Row) (r : Row) : List Row := (((faces rows).find? fun f => decide (f.shown = r)).map fun f => [f.source]).getD []

/-- The row without the hidden unknown comes from this one alone: a row without it, or an upper bound against zero. -/
def alone (i : Nat) (r q : Row) : Bool := (decide (cAt q.1 i = 0) || decide (cAt q.1 i = 1)) && decide (cut i q = r)

/-- It comes from this lower and this upper bound. -/
def both (i : Nat) (r l u : Row) : Bool := decide (cAt u.1 i = 1) && decide (meet (cut i l) (cut i u) = r)

/-- The upper bound for one that is lower. -/
def partner (i : Nat) (r : Row) (fs : List (Face rows)) (l : Face rows) : Option (List Row) :=
  if cAt l.shown.1 i = -1 then (fs.find? fun u => both i r l.shown u.shown).map fun u => [l.source, u.source] else none

/-- **One or two rows from which `r` comes** when the unknown at `i` is taken out. -/
def parents (i : Nat) (fs : List (Face rows)) (r : Row) : List Row :=
  match fs.find? fun f => alone i r f.shown with
  | some f => [f.source]
  | none => (fs.findSome? (partner i r fs)).getD []

theorem mem_two {a b x : Row} {xs : List Row} (h : x ∈ [a, b]) (ha : a ∈ xs) (hb : b ∈ xs) : x ∈ xs := by
  cases h with
  | head => exact ha
  | tail _ h => cases h with
    | head => exact hb
    | tail _ h => cases h

theorem partner_some {i : Nat} {r : Row} {fs : List (Face rows)} {l : Face rows} {xs : List Row} (h : partner i r fs l = some xs) :
    ∃ u : Face rows, xs = [l.source, u.source] ∧ cAt l.shown.1 i = -1 ∧ cAt u.shown.1 i = 1 ∧ meet (cut i l.shown) (cut i u.shown) = r := by
  unfold partner at h
  split at h
  · rename_i hl
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    have hb := List.find?_some hu
    unfold both at hb
    rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at hb
    exact ⟨u, rfl, hl, hb.1, hb.2⟩
  · cases h

theorem parents_mem {i : Nat} {fs : List (Face rows)} {r : Row} : ∀ q ∈ parents i fs r, q ∈ rows := by
  unfold parents
  split
  · rename_i f _; intro q hq; cases hq with
    | head => exact f.mem
    | tail _ h => cases h
  · cases h : fs.findSome? (partner i r fs) with
    | none => exact nofun
    | some xs =>
      obtain ⟨l, -, hl⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨u, rfl, -⟩ := partner_some hl
      exact fun q hq => mem_two hq l.mem u.mem

/-- **The parents say it.** -/
theorem parents_ok {i : Nat} {p : Parts} {r : Row} (ok : split i 0 (R.clean rows) = .ok p) (hr : r ∈ p.project) {z : List Nat} (hi : i < z.length)
    (h : Holds (parents i (faces rows) r) z) : value r (without i z) ≤ 0 := by
  obtain ⟨-, h0, h1, h2⟩ := split_parts ok
  have from_ : ∀ {c : Int} {r : Row}, r ∈ having i c (R.clean rows) → ∃ f ∈ faces rows, cAt f.shown.1 i = c ∧ cut i f.shown = r := fun hr => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hq, hc⟩ := List.mem_filter.mp hq
    obtain ⟨f, hf, rfl⟩ := faces_clean hq
    exact ⟨f, hf, of_decide_eq_true hc, rfl⟩
  unfold parents at h
  split at h
  · rename_i f hf
    have ha := List.find?_some hf
    unfold alone at ha
    rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff] at ha
    have hv := f.ok z (h _ (.head _))
    rw [value_cut hi, ha.2] at hv
    rcases ha.1 with e | e <;> rw [e] at hv <;> omega
  · rename_i hn
    have hn := List.find?_eq_none.mp hn
    have none_ : ∀ {c : Int}, c = 0 ∨ c = 1 → r ∈ having i c (R.clean rows) → False := fun hc hm => by
      obtain ⟨f, hf, e, e'⟩ := from_ hm
      refine hn f hf ?_
      unfold alone
      rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, e]
      exact ⟨hc, e'⟩
    have hm : r ∈ p.lowers.flatMap fun l => p.uppers.map (meet l) := by
      rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · exact (none_ (.inl rfl) (h0 ▸ hr)).elim
        · exact (none_ (.inr rfl) (h2 ▸ hr)).elim
      · exact hr
    cases hs : (faces rows).findSome? (partner i r (faces rows)) with
    | none =>
      obtain ⟨l, hl, hu⟩ := List.mem_flatMap.mp hm
      obtain ⟨u, hu, e⟩ := List.mem_map.mp hu
      obtain ⟨fl, hfl, cl, el⟩ := from_ (h1 ▸ hl)
      obtain ⟨fu, hfu, cu, eu⟩ := from_ (h2 ▸ hu)
      have := List.findSome?_eq_none_iff.mp hs fl hfl
      unfold partner at this
      rw [ite_eq_left cl, Option.map_eq_none_iff] at this
      refine absurd ?_ (List.find?_eq_none.mp this fu hfu)
      unfold both
      rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, el, eu]
      exact ⟨cu, e⟩
    | some xs =>
      rw [hs] at h
      obtain ⟨l, -, hl⟩ := List.exists_of_findSome?_eq_some hs
      obtain ⟨u, rfl, cl, cu, e⟩ := partner_some hl
      have vl := l.ok z (h _ (.head _))
      have vu := u.ok z (h _ (.tail _ (.head _)))
      rw [value_cut hi, cl] at vl
      rw [value_cut hi, cu] at vu
      rw [← e, value_meet]; omega

/-- The rows in `xs` that aren't in `ys` yet, and `ys`. -/
def join (xs ys : List Row) : List Row := xs.foldr (fun x ys => if x ∈ ys then ys else x :: ys) ys

theorem mem_join {x : Row} {ys : List Row} : ∀ {xs : List Row}, x ∈ join xs ys ↔ x ∈ xs ∨ x ∈ ys
  | [] => ⟨.inr, fun h => h.elim nofun id⟩
  | a :: xs => by
    have ih := mem_join (x := x) (ys := ys) (xs := xs)
    show x ∈ (if a ∈ join xs ys then join xs ys else a :: join xs ys) ↔ _
    split
    · rename_i ha
      refine ih.trans ⟨fun h => h.imp (.tail _) id, fun h => ?_⟩
      rcases h with h | h
      · cases h with
        | head => exact ih.mp ha
        | tail _ h => exact .inl h
      · exact .inr h
    · constructor
      · intro h
        cases h with
        | head => exact .inl (.head _)
        | tail _ h => exact (ih.mp h).imp (.tail _) id
      · rintro (h | h)
        · cases h with
          | head => exact .head _
          | tail _ h => exact .tail _ (ih.mpr (.inl h))
        · exact .tail _ (ih.mpr (.inr h))

/-- Each row once. -/
def collect (f : Row → List Row) (rs : List Row) : List Row := rs.foldr (fun r xs => join (f r) xs) []

theorem mem_collect {f : Row → List Row} {x : Row} : ∀ {rs : List Row}, x ∈ collect f rs ↔ ∃ r ∈ rs, x ∈ f r
  | [] => ⟨nofun, fun ⟨_, h, _⟩ => nomatch h⟩
  | r :: rs => by
    show x ∈ join (f r) (collect f rs) ↔ _
    rw [mem_join, mem_collect]
    constructor
    · rintro (h | ⟨s, hs, h⟩)
      · exact ⟨r, .head _, h⟩
      · exact ⟨s, .tail _ hs, h⟩
    · rintro ⟨s, hs, h⟩
      cases hs with
      | head => exact .inl h
      | tail _ hs => exact .inr ⟨s, hs, h⟩

end Cleap.Bridge.M105Carry

namespace Cleap.Bridge.M89Stop

open Cleap.Bridge.M25Box
open Cleap.Bridge.M52Norm (Cleaner)
open Cleap.Bridge.M105Carry

/-- **The rows of the system that the evidence uses.** Nothing is cleaned again for it: a cleaned row is one of those that were made, as it was or divided. -/
def Dead.core {R : Cleaner} : {n : Nat} → {rows : List Row} → Dead R n rows → List Row
  | _, _, .made b => [b.row]
  | _, rows, .cleaned b => origin rows b.row
  | _, rows, .link i _ _ _ rest => let fs := faces rows; collect (parents i fs) rest.core

end Cleap.Bridge.M89Stop

namespace Cleap.Bridge.M105Carry

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding Stop Reply
open Cleap.Bridge.M35Chain (Stop leaves without_idxOf)
open Cleap.Bridge.M42Thin (negative)
open Cleap.Bridge.M52Norm (Cleaner Result norm norm_iff)
open Cleap.Bridge.M78Compare (cleaner scaled scaled_ordered beats covers covers_iff covers_ok mem_clean clean_nodup)
open Cleap.Bridge.M89Stop
open Cleap.Bridge.M94Again

variable {R : Cleaner} {n limit : Nat} {order : List Nat} {rows rows' : List Row}

theorem core_mem : ∀ {n : Nat} {rows : List Row} (d : M89Stop.Dead R n rows), ∀ r ∈ d.core, r ∈ rows
  | _, _, .made b, r, h => by
    unfold M89Stop.Dead.core at h
    cases h with
    | head => exact b.mem
    | tail _ h => cases h
  | _, rows, .cleaned b, r, h => by
    unfold M89Stop.Dead.core origin at h
    cases hf : (faces rows).find? fun f => decide (f.shown = b.row) with
    | none => rw [hf] at h; cases h
    | some f => rw [hf] at h; cases h with
      | head => exact f.mem
      | tail _ h => cases h
  | _, _, .link _ _ _ _ _, _, h => let ⟨_, _, h⟩ := mem_collect.mp h; parents_mem _ h

/-- **The rows that are used have no solution by themselves.** -/
theorem core_excl : ∀ {n : Nat} {rows : List Row} (d : M89Stop.Dead R n rows) (z : List Nat), z.length = n → ¬ Holds d.core z
  | _, _, .made b, z, _, h => by unfold M89Stop.Dead.core at h; exact never_out b.bad z (h _ (.head _))
  | _, rows, .cleaned b, z, _, h => by
    unfold M89Stop.Dead.core origin at h
    cases hf : (faces rows).find? fun f => decide (f.shown = b.row) with
    | none =>
      obtain ⟨f, hm, e⟩ := faces_clean b.mem
      exact List.find?_eq_none.mp hf f hm (decide_eq_true e)
    | some f =>
      rw [hf] at h
      have := f.ok z (h _ (.head _))
      have e := List.find?_some hf
      rw [of_decide_eq_true e] at this
      exact never_out b.bad z this
  | _, rows, .link i hi p ok rest, z, hl, h => by
    have hi' : i < z.length := hl ▸ hi
    exact core_excl rest (without i z) (by have := length_without hi'; omega) fun r hr =>
      parents_ok ok (core_mem rest r hr) hi' fun q hq => h q (mem_collect.mpr ⟨r, hr, hq⟩)

/-! ## The evidence after a change -/

/-- **These rows have no solution**, because of the rows `used`. These needn't be there any more, but what is there says as much. They are worked out when they are asked
for the first time, so a stream that only grows never pays for them. -/
structure Gone (n : Nat) (rows : List Row) where
  named : Thunk (List Row)
  empty : ∀ z : List Nat, z.length = n → ¬ Holds named.get z
  backed : ∀ z : List Nat, Holds rows z → Holds named.get z

def Gone.used (g : Gone n rows) : List Row := g.named.get

theorem Gone.excl (g : Gone n rows) (z : List Nat) (hl : z.length = n) : ¬ Holds rows z := fun h => g.empty z hl (g.backed z h)

/-- From one run of step M89's driver. -/
def Gone.ofDead (d : M89Stop.Dead R n rows) : Gone n rows := ⟨.mk fun _ => d.core, core_excl d, fun _ h r hr => h r (core_mem d r hr)⟩

/-- For rows with at least these solutions. -/
def Gone.mono (g : Gone n rows) (h : ∀ z, Holds rows' z → Holds rows z) : Gone n rows' := ⟨g.named, g.empty, fun z hz => g.backed z (h z hz)⟩

/-- **A row more needs no check.** -/
def Gone.add (g : Gone n rows) (s : Row) : Gone n (s :: rows) := g.mono fun _ h r hr => h r (.tail _ hr)

/-- Each of the rows `used` is there, or a row that says as much up to a factor. The first question is much cheaper, so it is asked of all rows before the second. -/
def stands (used rows : List Row) : Bool := used.all fun r => decide (r ∈ rows) || rows.any fun s => covers (norm s) r

theorem stands_ok {used rows : List Row} (h : stands used rows = true) (z : List Nat) (hz : Holds rows z) : Holds used z := fun r hr => by
  rcases Bool.or_eq_true .. ▸ List.all_eq_true.mp h r hr with hc | hc
  · exact hz r (of_decide_eq_true hc)
  · obtain ⟨s, hs, hc⟩ := List.any_eq_true.mp hc
    exact covers_ok (covers_iff.mp hc) z ((norm_iff s z).mpr (hz s hs))

/-- Rows that are all there stand, in any order. -/
theorem stands_mem {used rows : List Row} (h : ∀ r ∈ used, r ∈ rows) : stands used rows = true :=
  List.all_eq_true.mpr fun r hr => by rw [decide_eq_true (h r hr)]; rfl

/-- **For any other rows**, if what is used is still there. Otherwise it says nothing. -/
def Gone.turn (g : Gone n rows) (rows' : List Row) : Option (Gone n rows') := if h : stands g.used rows' = true then some ⟨g.named, g.empty, stands_ok h⟩ else none

/-- **A dropped or changed row that isn't used does no harm**, and neither does another order. -/
theorem Gone.turn_mem (g : Gone n rows) (h : ∀ r ∈ g.used, r ∈ rows') : ∃ g', g.turn rows' = some g' ∧ g'.used = g.used := by
  unfold Gone.turn; rw [dite_eq_left (stands_mem h)]; exact ⟨_, rfl, rfl⟩

/-! ## Rows that are clean already -/

theorem alone_only {R : M42Thin.Rule} : ∀ {rows : List Row}, (∀ r ∈ rows, R.alone r = false) → rows.Pairwise (fun r s => R.from_ r s = false ∧ R.from_ s r = false) → R.clean rows = rows
  | [], _, _ => rfl
  | r :: rows, ha, hp => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hp
    rw [M78Compare.clean_cons, alone_only (fun s hs => ha s (.tail _ hs)) h2, ha r (.head _), Bool.false_or]
    have hn : rows.any (R.from_ · r) = false := Bool.eq_false_iff.mpr fun h => by
      obtain ⟨s, hs, hf⟩ := List.any_eq_true.mp h
      rw [(h1 s hs).2] at hf; cases hf
    rw [hn, ite_eq_right nofun]
    exact congrArg _ (List.filter_eq_self.mpr fun s hs => by rw [(h1 s hs).1]; rfl)

/-- **Cleaning twice is cleaning once**, with the rows in the same order. -/
theorem clean_clean (rows : List Row) : cleaner.clean (cleaner.clean rows) = cleaner.clean rows := by
  have hm : (cleaner.clean rows).map norm = cleaner.clean rows := by
    conv => rhs; rw [← List.map_id (cleaner.clean rows)]
    exact List.map_congr_left fun r hr => M52Norm.normal_norm r hr
  show scaled.clean ((cleaner.clean rows).map norm) = _
  rw [hm]
  show scaled.clean (scaled.clean (rows.map norm)) = scaled.clean (rows.map norm)
  refine alone_only (fun r hr => ((mem_clean scaled_ordered).mp hr).2.1) ((clean_nodup scaled_ordered _).imp_of_mem fun {r s} hr hs hne => ?_)
  obtain ⟨r1, r2, r3⟩ := (mem_clean scaled_ordered).mp hr
  obtain ⟨s1, s2, s3⟩ := (mem_clean scaled_ordered).mp hs
  exact ⟨Bool.eq_false_iff.mpr fun h => hne (s3 r r1 r2 h), Bool.eq_false_iff.mpr fun h => hne (r3 s s1 s2 h).symm⟩

theorem cleaner_keeps : Keeps cleaner := normal_keeps scaled

/-- **Step M89's driver for clean rows.** They aren't looked at and aren't cleaned again before the first link. -/
def resume (limit n : Nat) (order : List Nat) (kept : List Row) (hc : kept = R.clean kept) : Reply R n kept :=
  match order with
  | [] => .complete (nothing hc)
  | x :: order =>
    if hx : x ∈ List.range n then
      have hw := without_idxOf x (List.range n) hx
      have hi : (List.range n).idxOf x < n := by have := hw.2.2; rwa [List.length_range] at this
      match ok : split ((List.range n).idxOf x) 0 kept with
      | .error why => .stopped (.unsupported x 0 why)
      | .ok p =>
        if leaves p ≤ limit then (go .made R limit order ((List.range n).erase x) (n - 1) (by have := List.length_range (n := n); omega) 1 p.project).link ((List.range n).idxOf x) hi p hc ok
        else .stopped (.rows x 0 (leaves p))
    else .stopped (.absent x 0)

theorem given {α : Type} {X c : List Row} (f : (c : List Row) → c = X → α) (h : c = X) : f c h = f X rfl := by subst h; rfl

/-- **It is that driver**, where no row is refused by itself. -/
theorem resume_run {kept : List Row} {hc : kept = R.clean kept} (hl : look kept = none) : resume limit n order kept hc = run .made R limit n order kept := by
  unfold run
  cases order with
  | nil =>
    unfold resume go opened
    dsimp only
    rw [hl]
    exact given (fun c hc => Reply.complete (nothing hc)) hc
  | cons x order =>
    unfold resume
    conv => rhs; unfold go
    unfold opened
    dsimp only
    rw [hl]
    exact given (fun c hc =>
      if hx : x ∈ List.range n then
        match ok : split ((List.range n).idxOf x) 0 c with
        | .error why => Reply.stopped (.unsupported x 0 why)
        | .ok p =>
          if leaves p ≤ limit then
            (go .made R limit order ((List.range n).erase x) (n - 1) (by have := without_idxOf x _ hx; have := List.length_range (n := n); omega) 1 p.project).link ((List.range n).idxOf x)
              (by have := (without_idxOf x _ hx).2.2; rwa [List.length_range] at this) p hc ok
          else .stopped (.rows x 0 (leaves p))
      else .stopped (.absent x 0)) hc

/-! ## What is kept -/

/-- **Between two moments**: evidence that there is no solution, or the cleaned rows with step M52's reply for them. The type says for which rows it is. -/
inductive State (limit n : Nat) (order : List Nat) (rows : List Row) where
  | gone (g : Gone n rows)
  | live (kept : List Row) (clean : cleaner.clean kept = kept) (clear : look kept = none) (same : Same kept rows) (reply : Except Stop (Result cleaner kept)) (is : M52Norm.run cleaner limit n order kept = reply)

theorem same_trans {rows rows' rows'' : List Row} (h : Same rows rows') (h' : Same rows' rows'') : Same rows rows'' := fun r => (h r).trans (h' r)

/-- The rows and those that are kept have the same solutions. -/
theorem same_holds (h : Same rows rows') (z : List Nat) : Holds rows z ↔ Holds rows' z := by
  have go : ∀ {rows rows' : List Row}, Same rows rows' → Holds rows z → Holds rows' z := fun h hz => (cleaner.ok _ z).mp fun r hr => (cleaner.ok _ z).mpr hz r ((h r).mpr hr)
  exact ⟨go h, go h.symm⟩

/-- The driver's reply for clean rows, as the next state. -/
def State.ofKept (limit n : Nat) (order : List Nat) (kept : List Row) (clean : cleaner.clean kept = kept) (hl : look kept = none) (same : Same kept rows) : State limit n order rows :=
  match h : resume limit n order kept clean.symm with
  | .impossible d => .gone ((Gone.ofDead d).mono fun z hz => (same_holds same z).mpr hz)
  | .complete r => .live kept clean hl same (.ok r) (by
      rcases run_same (w := .made) (R := cleaner) (limit := limit) (n := n) (order := order) (rows := kept) with ⟨d, hd⟩ | hr
      · rw [← resume_run (hc := clean.symm) hl, h] at hd; cases hd
      · rw [← resume_run (hc := clean.symm) hl, h] at hr
        cases hm : M52Norm.run cleaner limit n order kept with
        | ok r' => rw [hm] at hr; cases hr; rfl
        | error s => rw [hm] at hr; cases hr)
  | .stopped s => .live kept clean hl same (.error s) (by
      rcases run_same (w := .made) (R := cleaner) (limit := limit) (n := n) (order := order) (rows := kept) with ⟨d, hd⟩ | hr
      · rw [← resume_run (hc := clean.symm) hl, h] at hd; cases hd
      · rw [← resume_run (hc := clean.symm) hl, h] at hr
        cases hm : M52Norm.run cleaner limit n order kept with
        | ok r' => rw [hm] at hr; cases hr
        | error s' => rw [hm] at hr; cases hr; rfl)

/-- **From nothing.** The rows are looked at before they are cleaned. -/
def State.start (limit n : Nat) (order : List Nat) (rows : List Row) : State limit n order rows :=
  match h : look rows with
  | some b => .gone (.ofDead (R := cleaner) (.made b))
  | none => .ofKept limit n order (cleaner.clean rows) (clean_clean rows) ((keeps_look cleaner_keeps).mpr h) fun r => by rw [clean_clean]

theorem mem_push {s r : Row} {kept : List Row} : r ∈ push s kept ↔ if idle s kept = true then r ∈ kept else r = norm s ∨ r ∈ kept ∧ beats (norm s) r = false := by
  have e : push s kept = if idle s kept = true then kept else norm s :: kept.filter fun q => !beats (norm s) q := rfl
  rw [e]
  split
  · exact Iff.rfl
  · rw [List.mem_cons, List.mem_filter, Bool.not_eq_true']

/-- **Only the members of the kept rows matter for the next ones.** -/
theorem same_cons (s : Row) (h : Same rows rows') : Same (s :: rows) (s :: rows') := fun r => by
  have hi : idle s (cleaner.clean rows) = idle s (cleaner.clean rows') := by
    rw [Bool.eq_iff_iff]
    unfold idle
    dsimp only
    rw [Bool.or_eq_true, Bool.or_eq_true, List.any_eq_true, List.any_eq_true]
    exact or_congr Iff.rfl ⟨fun ⟨q, hq, hb⟩ => ⟨q, (h q).mp hq, hb⟩, fun ⟨q, hq, hb⟩ => ⟨q, (h q).mpr hq, hb⟩⟩
  rw [clean_push, clean_push, mem_push, mem_push, hi, h r]

/-- After a row that changes nothing. -/
theorem same_idle {s : Row} {kept : List Row} (hc : cleaner.clean kept = kept) (h : idle s kept = true) : Same kept (s :: kept) := fun r => by
  rw [clean_push, hc, push_idle.mpr h]

/-- **A row more.** Evidence stays without a check. A row that can't hold is evidence by itself. One that changes nothing leaves the reply, and otherwise only the new row is compared. -/
def State.add (s : Row) : State limit n order rows → State limit n order (s :: rows)
  | .gone g => .gone (g.add s)
  | .live kept clean clear same reply is =>
    if hs : never s = true then .gone (.ofDead (R := cleaner) (.made ⟨s, .head _, hs⟩))
    else match h : pushNew s kept with
      | none => .live kept clean clear (same_trans (same_idle clean (pushNew_idle.mp h)) (same_cons s same)) reply is
      | some kept' =>
        have e : cleaner.clean (s :: kept) = kept' := by rw [clean_push, clean, pushNew_push, h]; rfl
        .ofKept limit n order kept' (by rw [← e, clean_clean]) (by
          rw [← e, keeps_look cleaner_keeps, look_none]
          exact List.forall_mem_cons.mpr ⟨Bool.eq_false_iff.mpr hs, look_none.mp clear⟩) (fun r => by rw [← e, clean_clean]; exact same_cons s same r)

/-- The same rows in another order, or with repetitions. -/
def sameRows (xs ys : List Row) : Bool := xs.all (fun r => decide (r ∈ ys)) && ys.all fun r => decide (r ∈ xs)

theorem sameRows_iff {xs ys : List Row} : sameRows xs ys = true ↔ ∀ r, r ∈ xs ↔ r ∈ ys := by
  unfold sameRows
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  exact ⟨fun h r => ⟨fun hr => of_decide_eq_true (h.1 r hr), fun hr => of_decide_eq_true (h.2 r hr)⟩, fun h => ⟨fun r hr => decide_eq_true ((h r).mp hr), fun r hr => decide_eq_true ((h r).mpr hr)⟩⟩

/-- **Any other rows.** Evidence is kept if what it uses is still there. Otherwise, and for a completion or a stop, the new rows are looked at and cleaned, and the driver runs only if other
rows are left. -/
def State.turn (rows' : List Row) : State limit n order rows → State limit n order rows'
  | .gone g => match g.turn rows' with
    | some g' => .gone g'
    | none => .start limit n order rows'
  | .live kept clean clear _ reply is => match hb : look rows' with
    | some b => .gone (.ofDead (R := cleaner) (.made b))
    | none =>
      let c := cleaner.clean rows'
      if h : sameRows kept c = true then .live kept clean clear (fun r => by rw [clean]; exact sameRows_iff.mp h r) reply is
      else .ofKept limit n order c (clean_clean rows') ((keeps_look cleaner_keeps).mpr hb) fun r => by rw [clean_clean]

/-- **A row that isn't among the cleaned ones can go**, and they stay. -/
theorem drop_same {s : Row} {as bs : List Row} (h : norm s ∉ cleaner.clean (as ++ s :: bs)) : Same (as ++ s :: bs) (as ++ bs) := by
  have hm : Same (as ++ s :: bs) (s :: (as ++ bs)) := fun r => (M78Compare.cleaner_perm fun r => ((List.perm_middle (a := s) (l₁ := as) (l₂ := bs)).map norm).mem_iff).mem_iff
  have hi : idle s (cleaner.clean (as ++ bs)) = true := by
    cases hi : idle s (cleaner.clean (as ++ bs)) with
    | true => rfl
    | false =>
      refine absurd ((hm _).mpr ?_) h
      rw [clean_push, mem_push, hi]
      exact .inl rfl
  exact fun r => (idle_same hi r).symm

/-- **A row goes.** Evidence that doesn't use it stays. If it isn't among the kept rows, nothing changes, and nothing is cleaned. Otherwise rows that it covered can come back, so all are
cleaned again. -/
def State.drop (as : List Row) (s : Row) (bs : List Row) (st : State limit n order (as ++ s :: bs)) : State limit n order (as ++ bs) :=
  match st with
  | .gone g => State.turn (as ++ bs) (.gone g)
  | .live kept clean clear same reply is =>
    if h : norm s ∈ kept then .start limit n order (as ++ bs)
    else .live kept clean clear (same_trans same (drop_same fun hm => h (by have := (same (norm s)).mpr hm; rwa [clean] at this))) reply is

/-! ## What a state says -/

/-- **"No solution" is always true**, however the state came about. -/
theorem State.sound {st : State limit n order rows} {g : Gone n rows} (_ : st = .gone g) (z : List Nat) (hl : z.length = n) : ¬ Holds rows z := g.excl z hl

/-- What is seen of a state: step M52's reply for the kept rows, or nothing where there is evidence. -/
def State.ordinary : State limit n order rows → Option (List Row × Option Stop)
  | .gone _ => none
  | .live kept _ _ _ reply _ => some (kept, match reply with | .ok _ => none | .error s => some s)

/-- **A stop is step M52's own stop, for the kept rows.** So neither the unknown nor the coefficient nor the number of rows is lost, and it is never shown as "no solution". -/
theorem State.stops {st : State limit n order rows} {kept : List Row} {s : Stop} (h : st.ordinary = some (kept, some s)) : M52Norm.run cleaner limit n order kept = .error s ∧ Same kept rows := by
  cases st with
  | gone g => cases h
  | live kept' _ _ same reply is =>
    cases reply with
    | ok r => cases h
    | error s' => cases h; exact ⟨is, same⟩

/-- **The order comes to the end for the rows of the moment exactly if it did for the kept ones**, although the driver never saw the former. -/
theorem State.goes {st : State limit n order rows} {kept : List Row} {o : Option Stop} (h : st.ordinary = some (kept, o)) :
    o = none ↔ ∃ r, M52Norm.run cleaner limit n order rows = .ok r := by
  cases st with
  | gone g => cases h
  | live kept' _ _ same reply is =>
    rw [← goes_same same, is]
    cases reply with
    | ok r => cases h; exact ⟨fun _ => ⟨r, rfl⟩, fun _ => rfl⟩
    | error s => cases h; exact ⟨nofun, nofun⟩

/-- **Rows with a solution always have an ordinary reply.** -/
theorem State.solution (st : State limit n order rows) {z : List Nat} (hl : z.length = n) (h : Holds rows z) : st.ordinary ≠ none := by
  cases st with
  | gone g => exact absurd h (g.excl z hl)
  | live => exact nofun

/-- **Evidence stays under every change that keeps the rows that it uses**: rows can be added, the others can go, and the order doesn't matter. -/
theorem State.turn_gone {g : Gone n rows} (h : ∀ r ∈ g.used, r ∈ rows') : ∃ g' : Gone n rows', State.turn rows' (.gone (limit := limit) (order := order) g) = .gone g' ∧ g'.used = g.used := by
  obtain ⟨g', hg, hu⟩ := g.turn_mem h
  exact ⟨g', by show (match g.turn rows' with | some g' => State.gone g' | none => .start limit n order rows') = _; rw [hg], hu⟩

/-! ## The last rows of step M53 -/

/-- **One look at what step M53 has left**, whatever its end is. The rows on the way aren't known here, so all rows count as used. -/
def ofLast (o : M53Mixed.Outcome n rows) : Option (Gone n rows) :=
  match look o.out with
  | some b => some ⟨.pure rows, fun z hl h => b.out _ (o.chain.forget_holds hl h), fun _ h => h⟩
  | none => match hf : o.fin with
    | .residual a i l ok why => match Mixed.lookNeeds l.needs with
      | some b => some ⟨.pure rows, fun z hl h => by
          have h' := M53Mixed.End.forget_holds o.fin (o.chain.forget_length hl) (o.chain.forget_holds hl h)
          rw [hf] at h'
          exact never_out b.bad _ (h' _ b.mem), fun _ h => h⟩
      | none => none
    | _ => none

/-! ## On the original term -/

section Request

open Cleap.Source (Ctx Ty Tm Env)
open Cleap.Bridge.SumFibre (numIx)

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a}

/-- **Evidence for the rows of a term: it has no total value.** -/
theorem Gone.excl_term (g : Gone (system (numIx ρ) 0 e).1 (rowsOf (system (numIx ρ) 0 e).2)) : Cleap.Bridge.AbsRules.Excl ρ e := M89Stop.excl_of_rows g.excl

end Request

end Cleap.Bridge.M105Carry
