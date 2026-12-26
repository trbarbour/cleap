import Cleap.Bridge.M52Norm
import Cleap.Bridge.M70Before

/-!
# Cleap.Bridge.M89Stop: an elimination that ends at a row that can't hold (step M89, an experiment)

doc/TASK-LEAN-AFTER-811.md M89; doc/reports/REPORT-M89.md. The drivers of steps M52 and M53 take hidden unknowns out of rows, one after another. On the way a
row can come up that no natural numbers satisfy, such as `y + 1 ≤ 0`. Then the original rows have no solution, but the drivers go on, and many runs end with
a refusal. Here both have a third reply. **No rule of the library and no table reads this module.**

* `never`: the check of one row. `never_iff`: **it accepts exactly the rows that no natural numbers satisfy.**
* `Dead R n rows`: the evidence for step M52: the links up to the row, and the row. `Dead.excl`: **the original rows have no solution.** `Dead.derivation`:
  step M23 has a derivation for the original rows. The way back is step M70's.
* `run`: step M52's driver with that reply, looking at the rows as they are made or as they are left (`When`). `run_same`: **without that reply it is step M52's
  reply**, a completion or a stop. `run_when`: both times of looking give the same reply, with the same number of links, for the cleaners of steps M42 and M52.
* `Mixed.Dead`, `Mixed.run` and their theorems: the same for step M53, where a condition on remainders can be left.
-/

namespace Cleap.Bridge.M89Stop

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding Stop
open Cleap.Bridge.M35Chain (Stop leaves without_idxOf)
open Cleap.Bridge.M42Thin (Rule)
open Cleap.Bridge.M52Norm (Cleaner Chain Result Thin norm norm_iff ofRule normal around)
open Cleap.Bridge.M23Round (Derivation check divide)
open Cleap.Bridge.M70Before (Follows Never putRow pairs derivation_iff needs_follow pairs_consOf)

/-! ## One row -/

/-- **No natural numbers satisfy it**: no coefficient is negative, and the constant is positive. -/
def never (r : Row) : Bool := decide (0 < r.2) && r.1.all fun c => decide (0 ≤ c)

theorem never_never {r : Row} : never r = true ↔ Never r := by
  unfold never Never
  rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_iff]
  exact ⟨fun h => ⟨fun c hc => of_decide_eq_true (h.2 c hc), h.1⟩, fun h => ⟨h.2, fun c hc => decide_eq_true (h.1 c hc)⟩⟩

theorem never_out {r : Row} (h : never r = true) (y : List Nat) : ¬ value r y ≤ 0 := fun hy => by
  have h := never_never.mp h
  have h1 := M42Thin.dot_nonneg h.1 y
  have h2 := h.2
  have hy : dot r.1 y + r.2 ≤ 0 := hy
  omega

/-- With a negative coefficient, one large number is enough. -/
theorem escape {c : Int} (hc : c < 0) (k : Int) : ∀ {cs : List Int}, c ∈ cs → ∃ y : List Nat, dot cs y + k ≤ 0
  | _ :: cs, .head _ => ⟨[k.natAbs], by
      have h1 : c * (k.natAbs : Int) ≤ (-1) * (k.natAbs : Int) := Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
      have h2 : dot cs [] = 0 := by cases cs <;> rfl
      show c * (k.natAbs : Int) + dot cs [] + k ≤ 0
      omega⟩
  | d :: cs, .tail _ h => by
    obtain ⟨y, hy⟩ := escape hc k h
    refine ⟨0 :: y, ?_⟩
    show d * ((0 : Nat) : Int) + dot cs y + k ≤ 0
    rw [Int.natCast_zero, Int.mul_zero, Int.zero_add]; exact hy

theorem some_negative : ∀ {cs : List Int}, (cs.all fun c => decide (0 ≤ c)) = false → ∃ c ∈ cs, c < 0
  | c :: cs, h => by
    by_cases hc : c < 0
    · exact ⟨c, .head _, hc⟩
    · rw [List.all_cons, decide_eq_true (Int.not_lt.mp hc), Bool.true_and] at h
      obtain ⟨d, hd, hn⟩ := some_negative h
      exact ⟨d, .tail _ hd, hn⟩

/-- **The check is exact for one row.** -/
theorem never_iff {r : Row} : never r = true ↔ ∀ y : List Nat, ¬ value r y ≤ 0 := by
  refine ⟨never_out, fun h => ?_⟩
  cases hn : never r with
  | true => rfl
  | false =>
    unfold never at hn
    rcases Bool.and_eq_false_iff.mp hn with hk | hc
    · have hk := of_decide_eq_false hk
      refine absurd ?_ (h [])
      have h2 : dot r.1 [] = 0 := by cases r.1 <;> rfl
      show dot r.1 [] + r.2 ≤ 0
      omega
    · obtain ⟨c, hm, hc⟩ := some_negative hc
      obtain ⟨y, hy⟩ := escape hc r.2 hm
      exact absurd hy (h y)

/-- **A negative coefficient lets the row escape.** -/
theorem never_escape {r : Row} {c : Int} (hm : c ∈ r.1) (hc : c < 0) : never r = false := by
  cases h : never r with
  | false => rfl
  | true => exact absurd ((never_never.mp h).1 c hm) (Int.not_le.mpr hc)

/-- One of the rows that can't hold. -/
structure Bad (rows : List Row) where
  row : Row
  mem : row ∈ rows
  bad : never row = true

/-- The first of them. -/
def look (rows : List Row) : Option (Bad rows) :=
  match h : rows.find? never with
  | none => none
  | some r => some ⟨r, List.mem_of_find?_eq_some h, List.find?_some h⟩

theorem look_none {rows : List Row} : look rows = none ↔ ∀ r ∈ rows, never r = false := by
  unfold look
  split
  · rename_i h
    exact ⟨fun _ r hr => Bool.eq_false_iff.mpr (List.find?_eq_none.mp h r hr), fun _ => rfl⟩
  · rename_i r h
    refine ⟨nofun, fun ha => ?_⟩
    have := ha r (List.mem_of_find?_eq_some h)
    rw [List.find?_some h] at this; cases this

theorem Bad.out {rows : List Row} (b : Bad rows) (y : List Nat) : ¬ Holds rows y := fun h => never_out b.bad y (h _ b.mem)

/-! ## Cleaning keeps such a row -/

/-- There is a row that can't hold after the cleaning exactly if there was one before it. -/
def Keeps (R : Cleaner) : Prop := ∀ rows : List Row, (∃ r ∈ R.clean rows, never r = true) ↔ ∃ r ∈ rows, never r = true

/-- **Dividing a row doesn't change the answer.** -/
theorem never_norm (r : Row) : never (norm r) = never r := by
  rw [Bool.eq_iff_iff, never_iff, never_iff]
  exact forall_congr' fun y => not_congr (norm_iff r y)

/-- **No rule of step M42's kind can lose it.** What another row says can't hold only if that one can't. -/
theorem rule_keeps {R : Rule} : ∀ {rows : List Row}, (∃ r ∈ rows, never r = true) → ∃ r ∈ R.clean rows, never r = true
  | [], ⟨_, h, _⟩ => nomatch h
  | r :: rows, ⟨b, hb, hn⟩ => by
    have beside : ∀ {s t : Row}, never t = true → R.from_ s t = true → never s = true := fun ht hf => never_iff.mpr fun y hy => never_out ht y (R.from_ok hf y hy)
    unfold Rule.clean
    dsimp only
    split
    · rename_i hc
      cases hb with
      | tail _ hb => exact rule_keeps ⟨b, hb, hn⟩
      | head =>
        cases ha : R.alone r with
        | true => exact absurd (R.alone_ok ha []) (never_out hn [])
        | false =>
          rw [ha, Bool.false_or] at hc
          obtain ⟨s, hs, hf⟩ := List.any_eq_true.mp hc
          exact ⟨s, hs, beside hn hf⟩
    · cases hb with
      | head => exact ⟨r, .head _, hn⟩
      | tail _ hb =>
        obtain ⟨s, hs, hsn⟩ := rule_keeps (R := R) ⟨b, hb, hn⟩
        cases hf : R.from_ r s with
        | true => exact ⟨r, .head _, beside hsn hf⟩
        | false => exact ⟨s, .tail _ (List.mem_filter.mpr ⟨hs, by rw [hf]; rfl⟩), hsn⟩

theorem rule_iff {R : Rule} (rows : List Row) : (∃ r ∈ R.clean rows, never r = true) ↔ ∃ r ∈ rows, never r = true :=
  ⟨fun ⟨r, hr, h⟩ => ⟨r, (M42Thin.clean_sublist rows).subset hr, h⟩, rule_keeps⟩

theorem norm_keeps_iff (rows : List Row) : (∃ r ∈ rows.map norm, never r = true) ↔ ∃ r ∈ rows, never r = true :=
  ⟨fun ⟨_, hs, h⟩ => by obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs; exact ⟨r, hr, (never_norm r).symm.trans h⟩,
    fun ⟨r, hr, h⟩ => ⟨_, List.mem_map_of_mem hr, (never_norm r).trans h⟩⟩

theorem ofRule_keeps (R : Rule) : Keeps (ofRule R) := rule_iff
theorem normal_keeps (R : Rule) : Keeps (normal R) := fun rows => (rule_iff _).trans (norm_keeps_iff rows)
theorem around_keeps (R : Rule) : Keeps (around R) := fun rows => (rule_iff _).trans ((norm_keeps_iff _).trans (rule_iff rows))

variable {R : Cleaner} {rows : List Row} {n : Nat}

theorem keeps_look (hk : Keeps R) : look (R.clean rows) = none ↔ look rows = none := by
  have all : ∀ {rs : List Row}, look rs = none ↔ ¬ ∃ r ∈ rs, never r = true := look_none.trans
    ⟨fun h ⟨r, hr, hn⟩ => (by rw [h r hr] at hn; cases hn), fun h r hr => Bool.eq_false_iff.mpr fun hn => h ⟨r, hr, hn⟩⟩
  exact all.trans ((not_congr (hk rows)).trans all.symm)

/-! ## The evidence, for step M52 -/

/-- **How the rows of `n` unknowns lead to a row that can't hold**: it is one of them, or one of those that are left after cleaning, or it comes after a link. -/
inductive Dead (R : Cleaner) : (n : Nat) → List Row → Type where
  | made {n : Nat} {rows : List Row} (b : Bad rows) : Dead R n rows
  | cleaned {n : Nat} {rows : List Row} (b : Bad (R.clean rows)) : Dead R n rows
  | link {n : Nat} {rows : List Row} (i : Nat) (hi : i < n) (p : Parts) (ok : split i 0 (R.clean rows) = .ok p) (rest : Dead R (n - 1) p.project) : Dead R n rows

/-- The number of links before the row came up. -/
def Dead.links : {n : Nat} → {rows : List Row} → Dead R n rows → Nat
  | _, _, .made _ | _, _, .cleaned _ => 0
  | _, _, .link _ _ _ _ rest => rest.links + 1

/-- The row, about the unknowns that were left. -/
def Dead.row : {n : Nat} → {rows : List Row} → Dead R n rows → Row
  | _, _, .made b => b.row
  | _, _, .cleaned b => b.row
  | _, _, .link _ _ _ _ rest => rest.row

/-- **The original rows have no solution.** -/
theorem Dead.excl : ∀ {n : Nat} {rows : List Row}, Dead R n rows → ∀ z : List Nat, z.length = n → ¬ Holds rows z
  | _, _, .made b, z, _, h => b.out z h
  | _, _, .cleaned b, z, _, h => b.out z ((R.ok _ z).mpr h)
  | _, _, .link i hi p ok rest, z, hl, h => by
    have hi' : i < z.length := hl ▸ hi
    refine rest.excl (without i z) (by have := length_without hi'; omega) ((project_iff ok _).mpr ⟨at0 z i, ?_⟩)
    rw [insertAt_without hi']; exact (R.ok _ z).mpr h

theorem thin_mem {rows' rows : List Row} (h : Thin rows' rows) : ∀ r ∈ rows', r ∈ rows ∨ ∃ s ∈ rows, r = norm s := by
  have more : ∀ {r t : Row} {rows : List Row}, (r ∈ rows ∨ ∃ s ∈ rows, r = norm s) → r ∈ t :: rows ∨ ∃ s ∈ t :: rows, r = norm s :=
    fun h => h.imp (.tail _) fun ⟨s, hs, e⟩ => ⟨s, .tail _ hs, e⟩
  induction h with
  | nil => exact nofun
  | skip _ _ ih => exact fun r hr => more (ih r hr)
  | keep t _ ih =>
    intro r hr
    cases hr with
    | head => exact .inl (.head _)
    | tail _ hr => exact more (ih r hr)
  | divided t _ ih =>
    intro r hr
    cases hr with
    | head => exact .inr ⟨t, .head _, rfl⟩
    | tail _ hr => exact more (ih r hr)

theorem follows_norm {r : Row} (h : Follows n rows r) : Follows n rows (norm r) := by
  unfold norm
  split
  · exact h
  · rename_i hd; exact .div hd (fun c hc => M52Norm.common_emod hc) h

theorem clean_follows (hn : ∀ r ∈ rows, r.1.length = n) : ∀ r ∈ R.clean rows, Follows n rows r := fun r hr => by
  rcases thin_mem (R.thin rows) r hr with h | ⟨s, hs, rfl⟩
  · exact .row h (hn r h)
  · exact follows_norm (.row hs (hn s hs))

/-- **A row that can't hold follows from the original ones**, by the rules of step M23. -/
theorem Dead.follows : ∀ {n : Nat} {rows : List Row}, Dead R n rows → (∀ r ∈ rows, r.1.length = n) → ∃ r, Follows n rows r ∧ Never r
  | _, _, .made b, hn => ⟨_, .row b.mem (hn _ b.mem), never_never.mp b.bad⟩
  | _, _, .cleaned b, hn => ⟨_, clean_follows hn _ b.mem, never_never.mp b.bad⟩
  | 0, _, .link _ hi _ _ _, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, rows, .link i hi p ok rest, hn => by
    have hc : ∀ r ∈ R.clean rows, r.1.length = n + 1 := fun r hr => (clean_follows hn r hr).length
    have ht := M53Mixed.takeOutAny_units hi ok
    have hs : ∀ s ∈ p.project, Follows (n + 1) (R.clean rows) (putRow i s) := fun s hs =>
      needs_follow hc ht.1 (by rw [M53Mixed.rowsOnly_some ht.2]; exact List.mem_map.mpr ⟨s, hs, rfl⟩)
    have hl : ∀ s ∈ p.project, s.1.length = n := fun s hm => by
      have := (hs s hm).length
      unfold putRow at this
      rw [M70Before.put_length] at this; exact Nat.succ.inj this
    obtain ⟨r, h, hr⟩ := rest.follows hl
    exact ⟨_, (Follows.back (Nat.le_of_lt_succ hi) hs h).mono (clean_follows hn), hr.putRow⟩

/-- **Step M23 has a derivation for the original rows.** -/
theorem Dead.derivation (d : Dead R n rows) (hn : ∀ r ∈ rows, r.1.length = n) : ∃ D : Derivation, check n (consOf rows) D = none :=
  derivation_iff.mpr (by rw [pairs_consOf]; exact d.follows hn)

/-! ## The driver of step M52 with the third reply -/

/-- **When the rows are looked at**: as they are made, or as they are left. -/
inductive When where
  | made
  | cleaned
  deriving DecidableEq, Repr

/-- **The three replies.** Only `impossible` says that there is no solution. -/
inductive Reply (R : Cleaner) (n : Nat) (rows : List Row) : Type where
  /-- All unknowns of the order are out, and no row was seen that can't hold. -/
  | complete (r : Result R rows)
  /-- The original rows have no solution. -/
  | impossible (d : Dead R n rows)
  /-- Step M52's stop: a coefficient, the limit on rows, or an unknown that isn't there. It says nothing of solutions. -/
  | stopped (s : Stop)

/-- Step M52's reply as one of these. -/
def Reply.ofRun : Except Stop (Result R rows) → Reply R n rows
  | .ok r => .complete r
  | .error s => .stopped s

/-- One link in front, for a chain from the cleaned rows `c`. **The rows are fields of a link**, so they are given as `c`. With `R.clean rows` in their place the compiled
program cleans the rows a second time. -/
def linked {i : Nat} {p : Parts} {c out : List Row} (hc : c = R.clean rows) (ok : split i 0 c = .ok p) (chain : Chain R (R.clean p.project) out) :
    Chain R (R.clean rows) out :=
  have link : Chain R c out := .take (rows := c) i p ok chain
  hc ▸ link

/-- One link in front. -/
def Reply.link (i : Nat) (hi : i < n) (p : Parts) {c : List Row} (hc : c = R.clean rows) (ok : split i 0 c = .ok p) : Reply R (n - 1) p.project → Reply R n rows
  | .complete r => .complete ⟨r.out, linked hc ok r.chain⟩
  | .impossible d => .impossible (.link i hi p (hc ▸ ok) d)
  | .stopped s => .stopped s

/-- The rows are looked at and cleaned, or cleaned and looked at. `next` gets the cleaned rows, so that they are made once. -/
def opened (w : When) (R : Cleaner) (rows : List Row) (next : (c : List Row) → c = R.clean rows → Reply R n rows) : Reply R n rows :=
  match w with
  | .made => match look rows with
    | some b => .impossible (.made b)
    | none => next (R.clean rows) rfl
  | .cleaned =>
    let c := R.clean rows
    match look c with
    | some b => .impossible (.cleaned b)
    | none => next c rfl

/-- The chain without links. -/
def nothing {c : List Row} (hc : c = R.clean rows) : Result R rows :=
  have chain : Chain R c c := .done (rows := c)
  ⟨c, hc ▸ chain⟩

/-- **Step M52's driver**, for the rows as they are made. The rows are looked at before each link and at the end. The limit is asked first. -/
def go (w : When) (R : Cleaner) (limit : Nat) : (order names : List Nat) → (n : Nat) → names.length = n → (after : Nat) → (rows : List Row) → Reply R n rows
  | [], _, _, _, _, rows => opened w R rows fun _ hc => .complete (nothing hc)
  | x :: order, names, n, hn, after, rows => opened w R rows fun c hc =>
    if hx : x ∈ names then
      have hw := without_idxOf x names hx
      match ok : split (names.idxOf x) 0 c with
      | .error why => .stopped (.unsupported x after why)
      | .ok p =>
        if leaves p ≤ limit then
          (go w R limit order (names.erase x) (n - 1) (by omega) (after + 1) p.project).link (names.idxOf x) (hn ▸ hw.2.2) p hc ok
        else .stopped (.rows x after (leaves p))
    else .stopped (.absent x after)

/-- For the rows of `n` unknowns. -/
def run (w : When) (R : Cleaner) (limit n : Nat) (order : List Nat) (rows : List Row) : Reply R n rows :=
  go w R limit order (List.range n) n List.length_range 0 rows

/-! ## It is step M52's driver otherwise -/

variable {w : When} {limit : Nat} {order : List Nat}

theorem opened_cases (next : (c : List Row) → c = R.clean rows → Reply R n rows) :
    (∃ d, opened w R rows next = .impossible d) ∨ opened w R rows next = next _ rfl := by
  cases w with
  | made =>
    unfold opened
    dsimp only
    generalize look rows = l
    cases l with
    | some b => exact .inl ⟨_, rfl⟩
    | none => exact .inr rfl
  | cleaned =>
    unfold opened
    dsimp only
    generalize look (R.clean rows) = l
    cases l with
    | some b => exact .inl ⟨_, rfl⟩
    | none => exact .inr rfl

/-- What step M52's driver says for the rows after cleaning, as a reply for those before it. -/
def lifted : Except Stop ((out : List Row) × Chain R (R.clean rows) out) → Reply R n rows
  | .ok r => .complete ⟨r.1, r.2⟩
  | .error s => .stopped s

section Before

variable {names : List Nat} {x after : Nat}

theorem before_error {why : Unsupported} (hx : x ∈ names) (ok : split (names.idxOf x) 0 rows = .error why) :
    M52Norm.go R limit names (x :: order) after rows = .error (.unsupported x after why) := by
  unfold M52Norm.go
  rw [ite_eq_left hx]
  split
  · rename_i ok'; rw [ok] at ok'; cases ok'; rfl
  · rename_i ok'; rw [ok] at ok'; cases ok'

theorem before_ok {p : Parts} (hx : x ∈ names) (ok : split (names.idxOf x) 0 rows = .ok p) :
    M52Norm.go R limit names (x :: order) after rows = if leaves p ≤ limit then
      match M52Norm.go R limit (names.erase x) order (after + 1) (R.clean p.project) with
      | .error s => .error s
      | .ok r => .ok ⟨r.1, .take (names.idxOf x) p ok r.2⟩
    else .error (.rows x after (leaves p)) := by
  conv => lhs; unfold M52Norm.go
  rw [ite_eq_left hx]
  split
  · rename_i ok'; rw [ok] at ok'; cases ok'
  · rename_i p' ok'
    have : p = p' := Except.ok.inj (ok.symm.trans ok')
    subst this; rfl

end Before

theorem go_same : ∀ {order names : List Nat} {n : Nat} {hn : names.length = n} {after : Nat} {rows : List Row},
    (∃ d, go w R limit order names n hn after rows = .impossible d) ∨
      go w R limit order names n hn after rows = lifted (M52Norm.go R limit names order after (R.clean rows))
  | [], names, n, hn, after, rows => by
    unfold go M52Norm.go
    exact opened_cases _
  | x :: order, names, n, hn, after, rows => by
    unfold go
    refine (opened_cases _).elim .inl fun e => ?_
    rw [e]
    by_cases hx : x ∈ names
    · rw [dite_eq_left hx]
      split
      · rename_i why ok; rw [before_error hx ok]; exact .inr rfl
      · rename_i p ok
        rw [before_ok hx ok]
        by_cases hl : leaves p ≤ limit
        · rw [ite_eq_left hl, ite_eq_left hl]
          have hw := without_idxOf x names hx
          rcases go_same (order := order) (names := names.erase x) (n := n - 1) (hn := by omega) (after := after + 1) (rows := p.project) with ⟨d, hd⟩ | hd
          · left; rw [hd]; exact ⟨_, rfl⟩
          · right; rw [hd]
            cases M52Norm.go R limit (names.erase x) order (after + 1) (R.clean p.project) with
            | error s => rfl
            | ok r => rfl
        · rw [ite_eq_right hl, ite_eq_right hl]; exact .inr rfl
    · unfold M52Norm.go; rw [dite_eq_right hx, ite_eq_right hx]; exact .inr rfl

/-- **Without the third reply it is step M52's**: the same completion, with the same chain, or the same stop. -/
theorem run_same : (∃ d, run w R limit n order rows = .impossible d) ∨ run w R limit n order rows = .ofRun (M52Norm.run R limit n order rows) := by
  refine go_same.imp id fun h => h.trans ?_
  unfold M52Norm.run
  cases M52Norm.go R limit (List.range n) order 0 (R.clean rows) with
  | error s => rfl
  | ok r => rfl

/-- **Rows with a solution never get the third reply.** So there the replies are step M52's. -/
theorem run_solution {z : List Nat} (hl : z.length = n) (h : Holds rows z) : run w R limit n order rows = .ofRun (M52Norm.run R limit n order rows) :=
  run_same.resolve_left fun ⟨d, _⟩ => d.excl z hl h

/-! ## Both times of looking -/

/-- What is there to see in a reply: what is left, or the number of links before the row came up, or the stop. -/
inductive Seen where
  | complete (out : List Row)
  | impossible (links : Nat)
  | stopped (s : Stop)

def Reply.seen : Reply R n rows → Seen
  | .complete r => .complete r.out
  | .impossible d => .impossible d.links
  | .stopped s => .stopped s

theorem link_seen {i : Nat} {hi : i < n} {p : Parts} {c : List Row} {hc : c = R.clean rows} {ok : split i 0 c = .ok p} {a b : Reply R (n - 1) p.project}
    (h : a.seen = b.seen) : (a.link i hi p hc ok).seen = (b.link i hi p hc ok).seen := by
  cases a <;> cases b <;> first
    | exact congrArg Seen.complete (Seen.complete.inj h)
    | exact congrArg (fun k => Seen.impossible (k + 1)) (Seen.impossible.inj h)
    | exact h
    | cases h

theorem opened_seen (hk : Keeps R) {a b : (c : List Row) → c = R.clean rows → Reply R n rows} (h : (a _ rfl).seen = (b _ rfl).seen) :
    (opened .made R rows a).seen = (opened .cleaned R rows b).seen := by
  have hl := keeps_look (rows := rows) hk
  unfold opened
  dsimp only
  generalize look rows = l at hl
  generalize look (R.clean rows) = l' at hl
  cases l with
  | none => rw [hl.mpr rfl]; exact h
  | some b =>
    cases l' with
    | none => cases hl.mp rfl
    | some b' => rfl

theorem go_when (hk : Keeps R) : ∀ {order names : List Nat} {n : Nat} {hn : names.length = n} {after : Nat} {rows : List Row},
    (go .made R limit order names n hn after rows).seen = (go .cleaned R limit order names n hn after rows).seen
  | [], _, _, _, _, _ => by unfold go; exact opened_seen hk rfl
  | x :: order, names, n, hn, after, rows => by
    unfold go
    refine opened_seen hk ?_
    by_cases hx : x ∈ names
    · rw [dite_eq_left hx, dite_eq_left hx]
      split
      · rfl
      · rename_i p ok
        by_cases hl : leaves p ≤ limit
        · rw [ite_eq_left hl, ite_eq_left hl]; exact link_seen (go_when hk)
        · rw [ite_eq_right hl, ite_eq_right hl]
    · rw [dite_eq_right hx, dite_eq_right hx]

/-- **Looking before or after the cleaning gives the same reply**, after the same number of links, wherever the cleaner keeps such rows. All cleaners of steps
M42 and M52 do. So only the time can differ. -/
theorem run_when (hk : Keeps R) : (run .made R limit n order rows).seen = (run .cleaned R limit n order rows).seen := go_when hk

/-- **A completion leaves no row that can't hold.** -/
theorem go_clear (hk : Keeps R) : ∀ {order names : List Nat} {n : Nat} {hn : names.length = n} {after : Nat} {rows : List Row} {r : Result R rows},
    go w R limit order names n hn after rows = .complete r → ∀ s ∈ r.out, never s = false
  | [], names, n, hn, after, rows, r, h => by
    have clear : look (R.clean rows) = none := by
      unfold go opened at h
      cases w with
      | made =>
        dsimp only at h
        refine (keeps_look hk).mpr ?_
        cases hl : look rows with
        | none => rfl
        | some b => rw [hl] at h; cases h
      | cleaned =>
        dsimp only at h
        cases hl : look (R.clean rows) with
        | none => rfl
        | some b => rw [hl] at h; cases h
    rcases go_same (w := w) (R := R) (limit := limit) (order := []) (names := names) (hn := hn) (after := after) (rows := rows) with ⟨d, hd⟩ | hd
    · rw [hd] at h; cases h
    · rw [hd] at h; unfold M52Norm.go at h; cases h; exact look_none.mp clear
  | x :: order, names, n, hn, after, rows, r, h => by
    unfold go at h
    generalize hf : (fun (c : List Row) (hc : c = R.clean rows) => (_ : Reply R n rows)) = f at h
    rcases opened_cases (w := w) f with ⟨d, hd⟩ | hd
    · rw [hd] at h; cases h
    · rw [hd, ← hf] at h
      dsimp only at h
      split at h
      · rename_i hx
        split at h
        · cases h
        · rename_i p ok
          split at h
          · generalize hg : go w R limit order (names.erase x) (n - 1) _ (after + 1) p.project = g at h
            cases g with
            | complete r' => cases h; have ih := go_clear hk hg; exact ih
            | impossible d => cases h
            | stopped s => cases h
          · cases h
      · cases h

theorem run_clear (hk : Keeps R) {r : Result R rows} (h : run w R limit n order rows = .complete r) : ∀ s ∈ r.out, never s = false := go_clear hk h

/-! ## Step M53: any coefficients -/

namespace Mixed

open Cleap.Bridge.M36Even (Need)
open Cleap.Bridge.M44Scale (Left takeOutAny takeOutAny_iff takeOutAny_ok takeOutAny_total)
open Cleap.Bridge.M53Mixed (Outcome rowsOnly rowsOnly_iff rowsOnly_some resultOf place_lt)

/-- One of the needs, a row, that can't hold. There can be conditions on remainders beside it. -/
structure BadNeed (qs : List Need) where
  row : Row
  mem : Need.row row ∈ qs
  bad : never row = true

/-- The first of them. -/
def lookNeeds : (qs : List Need) → Option (BadNeed qs)
  | [] => none
  | .row r :: qs => if h : never r = true then some ⟨r, .head _, h⟩ else (lookNeeds qs).map fun b => ⟨b.row, .tail _ b.mem, b.bad⟩
  | .parity _ _ :: qs => (lookNeeds qs).map fun b => ⟨b.row, .tail _ b.mem, b.bad⟩

/-- **How the rows of `n` unknowns lead to a row that can't hold**, with step M44's links. -/
inductive Dead : (n : Nat) → List Row → Type where
  | here {n : Nat} {rows : List Row} (b : Bad rows) : Dead n rows
  /-- After the last link, where a condition on remainders is left too. -/
  | beside {n : Nat} {rows : List Row} (i : Nat) (l : Left) (ok : takeOutAny (n + 1) i rows = .ok l) (b : BadNeed l.needs) : Dead (n + 1) rows
  | link {n : Nat} {rows next : List Row} (i : Nat) (l : Left) (ok : takeOutAny (n + 1) i rows = .ok l) (suffice : rowsOnly l.needs = some next)
      (rest : Dead n next) : Dead (n + 1) rows

def Dead.links : {n : Nat} → {rows : List Row} → Dead n rows → Nat
  | _, _, .here _ => 0
  | _, _, .beside _ _ _ _ => 1
  | _, _, .link _ _ _ _ rest => rest.links + 1

variable {n : Nat} {rows : List Row}

theorem needs_hold {i : Nat} {l : Left} (ok : takeOutAny (n + 1) i rows = .ok l) {z : List Nat} (hl : z.length = n + 1) (h : Holds rows z) :
    l.Holds (without i z) ∧ (without i z).length = n := by
  have hi : i < z.length := hl ▸ place_lt ok
  refine ⟨(takeOutAny_iff ok _).mpr ⟨at0 z i, by rw [insertAt_without hi]; exact h⟩, ?_⟩
  have := length_without hi; omega

/-- **The original rows have no solution.** -/
theorem Dead.excl : ∀ {n : Nat} {rows : List Row}, Dead n rows → ∀ z : List Nat, z.length = n → ¬ Holds rows z
  | _, _, .here b, z, _, h => b.out z h
  | _, _, .beside _ _ ok b, _, hl, h => never_out b.bad _ ((needs_hold ok hl h).1 _ b.mem)
  | _, _, .link _ _ ok hs rest, _, hl, h => rest.excl _ (needs_hold ok hl h).2 ((rowsOnly_iff hs _).mp (needs_hold ok hl h).1)

theorem Dead.follows : ∀ {n : Nat} {rows : List Row}, Dead n rows → (∀ r ∈ rows, r.1.length = n) → ∃ r, Follows n rows r ∧ Never r
  | _, _, .here b, hn => ⟨_, .row b.mem (hn _ b.mem), never_never.mp b.bad⟩
  | _, _, .beside _ _ ok b, hn => ⟨_, needs_follow hn ok b.mem, (never_never.mp b.bad).putRow⟩
  | n + 1, rows, .link (next := next) i l ok hs rest, hn => by
    have hf : ∀ s ∈ next, Follows (n + 1) rows (putRow i s) := fun s hm => needs_follow hn ok (by rw [rowsOnly_some hs]; exact List.mem_map.mpr ⟨s, hm, rfl⟩)
    obtain ⟨r, h, hr⟩ := rest.follows fun s hm => by
      have := (hf s hm).length
      unfold putRow at this
      rw [M70Before.put_length] at this; exact Nat.succ.inj this
    exact ⟨_, Follows.back (Nat.le_of_lt_succ (place_lt ok)) hf h, hr.putRow⟩

/-- **Step M23 has a derivation for the original rows.** -/
theorem Dead.derivation (d : Dead n rows) (hn : ∀ r ∈ rows, r.1.length = n) : ∃ D : Derivation, check n (consOf rows) D = none :=
  derivation_iff.mpr (by rw [pairs_consOf]; exact d.follows hn)

/-- Step M53's outcome, or that there is no solution. An outcome's end says whether it is complete or why not (`M53Mixed.End`). -/
inductive Reply (n : Nat) (rows : List Row) : Type where
  | reached (o : Outcome n rows)
  | impossible (d : Dead n rows)

def Reply.link (x i : Nat) (l : Left) (ok : takeOutAny (n + 1) i rows = .ok l) {next : List Row} (suffice : rowsOnly l.needs = some next) :
    Reply n next → Reply (n + 1) rows
  | .reached o => .reached (o.cons x i l ok suffice)
  | .impossible d => .impossible (.link i l ok suffice d)

/-- One step, as step M53's. The needs are made once, for both questions about them. -/
def step (limit x i : Nat) (order : List Nat) (l : { l // takeOutAny (n + 1) i rows = .ok l }) (rest : (next : List Row) → Reply n next) : Reply (n + 1) rows :=
  if leaves l.1.parts ≤ limit then
    let qs := l.1.needs
    match hs : rowsOnly qs with
    | some next => (rest next).link x i l.1 l.2 hs
    | none => match lookNeeds qs with
      | some b => .impossible (.beside i l.1 l.2 b)
      | none => .reached ⟨.done, .residual x i l.1 l.2 hs, [x], order⟩
  else .reached ⟨.done, .wide x (leaves l.1.parts), [], x :: order⟩

/-- The rows are looked at first. -/
def opened (rows : List Row) (next : Unit → Reply n rows) : Reply n rows :=
  match look rows with
  | some b => .impossible (.here b)
  | none => next ()

/-- **Step M53's driver with the third reply.** -/
def go (limit : Nat) : (n : Nat) → (names : List Nat) → names.length = n → (order : List Nat) → (rows : List Row) → Reply n rows
  | _, _, _, [], rows => opened rows fun _ => .reached ⟨.done, .complete, [], []⟩
  | 0, _, _, x :: order, rows => opened rows fun _ => .reached ⟨.done, .absent x, [], x :: order⟩
  | n + 1, names, hn, x :: order, rows => opened rows fun _ =>
    if hx : x ∈ names then
      have hw := without_idxOf x names hx
      step limit x (names.idxOf x) order (resultOf (takeOutAny (n + 1) (names.idxOf x) rows) (takeOutAny_total (hn ▸ hw.2.2) rows))
        (go limit n (names.erase x) (by omega) order)
    else .reached ⟨.done, .absent x, [], x :: order⟩

/-- For the rows of `n` unknowns. -/
def run (limit n : Nat) (order : List Nat) (rows : List Row) : Reply n rows := go limit n (List.range n) List.length_range order rows

variable {limit : Nat} {order : List Nat}

theorem opened_cases (next : Unit → Reply n rows) : (∃ d, opened rows next = .impossible d) ∨ opened rows next = next () := by
  unfold opened
  generalize look rows = l
  cases l with
  | some b => exact .inl ⟨_, rfl⟩
  | none => exact .inr rfl

theorem step_same {x i : Nat} {l : { l // takeOutAny (n + 1) i rows = .ok l }} {f : (next : List Row) → Reply n next} {g : (next : List Row) → Outcome n next}
    (h : ∀ next, (∃ d, f next = .impossible d) ∨ f next = .reached (g next)) :
    (∃ d, step limit x i order l f = .impossible d) ∨ step limit x i order l f = .reached (M53Mixed.step limit x i order l g) := by
  unfold step M53Mixed.step
  by_cases hl : leaves l.1.parts ≤ limit
  · rw [ite_eq_left hl, ite_eq_left hl]
    dsimp only
    split
    · rename_i next hs
      split
      · rename_i next' hs'
        have : next = next' := Option.some.inj (hs.symm.trans hs')
        subst this
        rcases h next with ⟨d, hd⟩ | hd
        · left; rw [hd]; exact ⟨_, rfl⟩
        · right; rw [hd]; rfl
      · rename_i hs'; rw [hs] at hs'; cases hs'
    · rename_i hs
      generalize lookNeeds l.1.needs = b
      cases b with
      | some b => exact .inl ⟨_, rfl⟩
      | none =>
        right
        refine congrArg Reply.reached ?_
        split
        · rename_i hs'; rw [hs] at hs'; cases hs'
        · rfl
  · rw [ite_eq_right hl, ite_eq_right hl]; exact .inr rfl

theorem go_same : ∀ {n : Nat} {names : List Nat} {hn : names.length = n} {order : List Nat} {rows : List Row},
    (∃ d, go limit n names hn order rows = .impossible d) ∨ go limit n names hn order rows = .reached (M53Mixed.go limit n names hn order rows)
  | _, _, _, [], _ => by unfold go M53Mixed.go; exact opened_cases _
  | 0, _, _, _ :: _, _ => by unfold go M53Mixed.go; exact opened_cases _
  | n + 1, names, hn, x :: order, rows => by
    unfold go M53Mixed.go
    refine (opened_cases _).elim .inl fun e => ?_
    rw [e]
    by_cases hx : x ∈ names
    · rw [dite_eq_left hx, dite_eq_left hx]; exact step_same fun next => go_same
    · rw [dite_eq_right hx, dite_eq_right hx]; exact .inr rfl

/-- **Without the third reply it is step M53's outcome**, with the same chain, end and lists. -/
theorem run_same : (∃ d, run limit n order rows = .impossible d) ∨ run limit n order rows = .reached (M53Mixed.run limit n order rows) := go_same

/-- **Rows with a solution never get the third reply.** -/
theorem run_solution {z : List Nat} (hl : z.length = n) (h : Holds rows z) : run limit n order rows = .reached (M53Mixed.run limit n order rows) :=
  run_same.resolve_left fun ⟨d, _⟩ => d.excl z hl h

end Mixed

/-! ## On the original term -/

section Request

open Cleap.Source (Ctx Ty Tm Env)
open Cleap.Bridge.SumFibre (numIx)

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a}

theorem excl_of_rows (h : ∀ z : List Nat, z.length = (system (numIx ρ) 0 e).1 → ¬ Holds (rowsOf (system (numIx ρ) 0 e).2) z) : Cleap.Bridge.AbsRules.Excl ρ e :=
  fun _ hv hd => let ⟨z, hl, hz⟩ := system_sol (Under.zero ρ) hv hd; h z hl (rowsOf_holds.mpr hz)

/-- **The third reply, for the rows of a term: it has no total value.** -/
theorem Dead.excl_term (d : Dead R (system (numIx ρ) 0 e).1 (rowsOf (system (numIx ρ) 0 e).2)) : Cleap.Bridge.AbsRules.Excl ρ e := excl_of_rows d.excl

theorem Mixed.Dead.excl_term (d : Mixed.Dead (system (numIx ρ) 0 e).1 (rowsOf (system (numIx ρ) 0 e).2)) : Cleap.Bridge.AbsRules.Excl ρ e := excl_of_rows d.excl

end Request

end Cleap.Bridge.M89Stop
