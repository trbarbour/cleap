import Cleap.Bridge.REP116Place

/-!
# Cleap.Bridge.REP125Layers: a text laid out at places, and calls of such texts (step REP125)

doc/TASK-LEAN-AFTER-1147.md (#1203), "REP125"; doc/DESIGN.md D12, D23, D24, Q22; doc/reports/REPORT-REP125.md. Step
REP106 writes one layer of calls out and says where each draw of the longer text is. Its definitions make no calls. Here
a definition is a **`Laid`** text: a text without calls, and the place of each of its numbers. A caller of such texts is
one again (`Laid.of`), so any number of layers comes from one theorem.

* `Laid.names`: the places as names, for a program at the place `s`. No two are equal, and no other list is taken:
  **`lay`** is the check, and `lay_twice` says that it refuses a place that occurs twice.
* `Laid.leaf`: a text without calls, with its own numbers.
* `Body.deep`: the places in a caller. **`deep_trans`**: the caller is the translation of the longer text at them.
* **`Stands q u`**: the generated program `q` is the translation of `u`. `Stands.of`: for a caller, from its calls.
* **`Stands.setting`**, `Stands.judge`: the premises of step REP96 and its judgement, at every place.
  `Stands.fueled`, `Stands.enough`: when it is `justified`.
* `called_deep`: for one layer the calls are those of step REP106.

**No command, rule or table reads this module, and the generator is unchanged.**
-/

namespace Cleap.REP125

open KicsLean Cleap.REP24 Cleap.REP31 Cleap.REP35 Cleap.REP51 Cleap.REP56 Cleap.REP59 Cleap.REP69 Cleap.REP96
open Cleap.REP106 Cleap.REP116

/-! ## Texts at places -/

/-- **A text without calls, and the place of each of its numbers.** Each place ends in a number below `top`, and no
place occurs twice. -/
structure Laid where
  text : Raw 0
  places : List Supply
  top : Nat
  length : places.length = text.labels
  nodup : places.Nodup
  low : Between 0 top places

namespace Laid

/-- The names that a program at the place `s` gives to the text. -/
def names (u : Laid) (s : Supply) : Names where
  site := siteOf s u.top u.places
  inj := siteOf_inj u.nodup u.low

/-- The term that a program with this text gives. -/
def run (u : Laid) (n : Nat) (s : Supply) : Ref := (u.text.trans (u.names s) n nobody 0).1

theorem between_range (c : Nat) : ∀ j, Between j (j + c) ((List.range' j c).map fun i => [i]) := fun j q hq => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  exact ⟨[], i, rfl, (List.mem_range'_1.mp hi).1, (List.mem_range'_1.mp hi).2⟩

/-- A text without calls has its own numbers as places. -/
def leaf (r : Raw 0) : Laid where
  text := r
  places := (List.range' 0 r.labels).map fun i => [i]
  top := r.labels
  length := by rw [List.length_map, List.length_range']
  nodup := List.pairwise_map.mpr ((Raw.range_nodup 0 r.labels).imp fun ne e => ne (List.cons.inj e).1)
  low := by have h := between_range r.labels 0; rwa [Nat.zero_add] at h

end Laid

theorem siteOf_range (s : Supply) : ∀ c j x : Nat,
    siteOf s (j + c) ((List.range' j c).map fun i => [i]) x = (j + x) :: s
  | 0, _, _ => rfl
  | _ + 1, _, 0 => rfl
  | c + 1, j, x + 1 => by
    show siteOf s (j + (c + 1)) ((List.range' (j + 1) c).map fun i => [i]) x = _
    rw [show j + (c + 1) = j + 1 + c by omega, siteOf_range s c (j + 1) x, show j + 1 + x = j + (x + 1) by omega]

/-- **Its names are those of the text itself.** -/
theorem Laid.leaf_site (r : Raw 0) (s : Supply) (x : Nat) : ((leaf r).names s).site x = x :: s := by
  have h := siteOf_range s r.labels 0 x
  rw [Nat.zero_add, Nat.zero_add] at h
  exact h

theorem Laid.leaf_run (r : Raw 0) (n : Nat) (s : Supply) : (leaf r).run n s = (r.trans (.at s) n nobody 0).1 :=
  trans_names n r nobody 0 0 fun _ _ => leaf_site r s _

/-! ## The check -/

/-- **A text at given places, if they are right**: one for each number, none twice, and each with a last number. -/
def lay (r : Raw 0) (places : List Supply) : Option Laid :=
  let top := places.foldl (fun t q => max t (q.getLastD 0 + 1)) 0
  if h : places.length = r.labels ∧ places.Nodup ∧ ∀ q ∈ places, q ≠ [] ∧ q.getLastD 0 < top then
    some ⟨r, places, top, h.1, h.2.1, fun q hq => by
      obtain ⟨ne, lt⟩ := h.2.2 q hq
      refine ⟨q.dropLast, q.getLastD 0, ?_, Nat.zero_le _, lt⟩
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast ne]
      exact (List.dropLast_concat_getLast ne).symm⟩
  else none

/-- **A map of numbers to places that isn't injective is refused.** -/
theorem lay_twice {r : Raw 0} {places : List Supply} (h : ¬ places.Nodup) : lay r places = none := by
  unfold lay
  exact dite_eq_right_iff.mpr fun a => absurd a.2.1 h

end Cleap.REP125

/-! ## The places of a caller -/

namespace Cleap.REP56.Body

variable {m : Nat}

/-- **The places of all draws and equalities of a caller**, with its next number, as `Body.paths`. A definition has its
own places, and a call at the number `k` puts `k` behind each of them. -/
def deep (defs : Fin m → REP125.Laid) : {Γ : Nat} → Body m Γ → Nat → List KicsLean.Supply × Nat
  | _, lit _, k | _, var _, k => ([], k)
  | _, free, k | _, pick .., k => ([[k]], k + 1)
  | _, or a b, k | _, eq a b, k =>
    let a' := deep defs a (k + 1)
    let b' := deep defs b a'.2
    ([k] :: (a'.1 ++ b'.1), b'.2)
  | _, bind a b, k | _, post a b, k =>
    let a' := deep defs a k
    let b' := deep defs b a'.2
    (a'.1 ++ b'.1, b'.2)
  | _, test e t f, k =>
    let e' := deep defs e k
    let t' := deep defs t e'.2
    let f' := deep defs f t'.2
    (e'.1 ++ (t'.1 ++ f'.1), f'.2)
  | _, call f, k => ((defs f).places.map (· ++ [k]), k + min 1 (defs f).text.labels)

end Cleap.REP56.Body

namespace Cleap.REP125

open KicsLean Cleap.REP24 Cleap.REP31 Cleap.REP35 Cleap.REP51 Cleap.REP56 Cleap.REP59 Cleap.REP69 Cleap.REP96
open Cleap.REP106 Cleap.REP116

variable {m : Nat} {defs : Fin m → Laid}

/-- The texts of the definitions. -/
abbrev texts (defs : Fin m → Laid) (f : Fin m) : Raw 0 := (defs f).text

theorem deep_length {Γ : Nat} (p : Body m Γ) : ∀ k, (p.deep defs k).1.length = (p.inline (texts defs)).labels := by
  induction p with
  | lit | var | free | pick => exact fun _ => rfl
  | or _ _ iha ihb | eq _ _ iha ihb =>
    intro k; simp only [Body.deep, Body.inline, Raw.labels, List.length_cons, List.length_append, iha, ihb,
      Nat.add_comm]
  | bind _ _ iha ihb | post _ _ iha ihb =>
    intro k; simp only [Body.deep, Body.inline, Raw.labels, List.length_append, iha, ihb]
  | test _ _ _ ihe iht ihf =>
    intro k; simp only [Body.deep, Body.inline, Raw.labels, List.length_append, ihe, iht, ihf]
  | call f =>
    intro k
    show ((defs f).places.map _).length = ((defs f).text.rename _).labels
    rw [rename_labels, List.length_map]; exact (defs f).length

/-- **No place twice**, in every caller. -/
theorem deep_apart {Γ : Nat} (p : Body m Γ) : ∀ k,
    (p.deep defs k).1.Nodup ∧ k ≤ (p.deep defs k).2 ∧ Between k (p.deep defs k).2 (p.deep defs k).1 := by
  induction p with
  | lit | var => exact fun k => ⟨.nil, Nat.le_refl k, fun _ h => nomatch h⟩
  | free | pick => exact apart_one
  | or a b iha ihb | eq a b iha ihb => exact fun k => apart_append (apart_one k) (apart_append (iha _) (ihb _))
  | bind a b iha ihb | post a b iha ihb => exact fun k => apart_append (iha _) (ihb _)
  | test e t f ihe iht ihf => exact fun k => apart_append (ihe _) (apart_append (iht _) (ihf _))
  | call f =>
    refine fun k => ⟨?_, Nat.le_add_right k _, fun q hq => ?_⟩
    · exact List.pairwise_map.mpr ((defs f).nodup.imp fun ne e => ne (List.append_cancel_right e))
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
      have hl : 0 < (defs f).text.labels := (defs f).length ▸ List.length_pos_of_mem ha
      refine ⟨a, k, rfl, Nat.le_refl k, ?_⟩
      show k < k + min 1 (defs f).text.labels
      omega

/-- **A caller of laid texts is a laid text**: the calls written out, at the caller's places. -/
def Laid.of (defs : Fin m → Laid) (p : Body m 0) : Laid where
  text := p.inline (texts defs)
  places := (p.deep defs 0).1
  top := (p.deep defs 0).2
  length := deep_length p 0
  nodup := (deep_apart p 0).1
  low := (deep_apart p 0).2.2

/-- **A call at the number `k`**: the definition runs at `k :: s` with its own names, and the caller goes on at
`k + 1`, or at `k` if the definition has no number. -/
def calls (defs : Fin m → Laid) (n : Nat) (s : Supply) (f : Fin m) (k : Nat) : Ref × Nat :=
  ((defs f).run n (k :: s), k + min 1 (defs f).text.labels)

theorem fits_call {ι : Names} {s : Supply} {k top : Nat} : ∀ {l : List Supply} {j : Nat},
    Fits ι s j (l.map (· ++ [k])) → ∀ x < l.length, ι.site (j + x) = siteOf (k :: s) top l x
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | q :: _, _, h, 0, _ => h.1.trans (List.append_assoc q [k] s)
  | _ :: l, j, h, x + 1, hx => by
    rw [show j + (x + 1) = j + 1 + x by omega]
    exact fits_call h.2 x (Nat.lt_of_succ_lt_succ hx)

/-- **The caller is the translation of the longer text**, under any names that have its places. -/
theorem deep_trans {ι : Names} (n : Nat) (s : Supply) {Γ : Nat} (p : Body m Γ) :
    ∀ (env : Fin Γ → Ref) (k j : Nat), Fits ι s j (p.deep defs k).1 →
    p.trans (.at s) n (calls defs n s) env k = (((p.inline (texts defs)).trans ι n env j).1, (p.deep defs k).2) := by
  induction p with
  | lit | var => exact fun _ _ _ _ => rfl
  | free => intro _ k j h; exact congrArg (fun p => (KicsLean.Bool.L.hole (Supply.id p), k + 1)) h.1.symm
  | pick b bs => intro _ k j h; exact congrArg (fun p => (bits (Supply.id p) (b :: bs), k + 1)) h.1.symm
  | or a b iha ihb =>
    intro env k j h
    obtain ⟨h₀, h⟩ := h
    obtain ⟨ha, hb⟩ := fits_append.mp h
    rw [deep_length] at hb
    simp only [Body.trans, Body.inline, Raw.trans, Raw.trans_next, Body.deep, iha env _ _ ha, ihb env _ _ hb]
    rw [show ι.id j = (Names.at s).id k from congrArg Supply.id h₀]
    rfl
  | eq a b iha ihb =>
    intro env k j h
    obtain ⟨h₀, h⟩ := h
    obtain ⟨ha, hb⟩ := fits_append.mp h
    rw [deep_length] at hb
    simp only [Body.trans, Body.inline, Raw.trans, Raw.trans_next, Body.deep, iha env _ _ ha, ihb env _ _ hb]
    rw [show ι.site j = (Names.at s).site k from h₀]
  | bind a b iha ihb | post a b iha ihb =>
    intro env k j h
    obtain ⟨ha, hb⟩ := fits_append.mp h
    rw [deep_length] at hb
    simp only [Body.trans, Body.inline, Raw.trans, Raw.trans_next, Body.deep, iha env _ _ ha, ihb _ _ _ hb]
  | test e t f ihe iht ihf =>
    intro env k j h
    obtain ⟨he, h⟩ := fits_append.mp h
    obtain ⟨ht, hf⟩ := fits_append.mp h
    rw [deep_length] at ht hf
    rw [deep_length] at hf
    simp only [Body.trans, Body.inline, Raw.trans, Raw.trans_next, Body.deep, ihe env _ _ he, iht env _ _ ht,
      ihf env _ _ hf]
  | call f =>
    intro env k j h
    refine Prod.ext ?_ rfl
    show ((defs f).text.trans ((defs f).names (k :: s)) n nobody 0).1 = (((defs f).text.rename _).trans ι n env j).1
    rw [Raw.rename_trans, Raw.nobody_eq (fun x : Fin 0 => env x.elim0)]
    refine (trans_names n (defs f).text nobody j 0 fun x hx => ?_).symm
    rw [Nat.zero_add]
    exact fits_call h x ((defs f).length ▸ hx)

theorem fits_places (u : Laid) (s : Supply) : Fits (u.names s) s 0 u.places := by
  have go : ∀ (ι : Names) (l : List Supply) (j : Nat), (∀ x, ι.site (j + x) = siteOf s u.top l x) → Fits ι s j l := by
    intro ι l
    induction l with
    | nil => exact fun _ _ => trivial
    | cons q l ih => exact fun j h => ⟨h 0, ih (j + 1) fun x => by rw [Nat.add_assoc, Nat.add_comm 1]; exact h (x + 1)⟩
  exact go _ _ 0 fun x => congrArg _ (Nat.zero_add x)

/-- **Writing the calls out**, for definitions that have calls themselves. -/
theorem deep_inline (p : Body m 0) (n : Nat) (s : Supply) :
    (p.trans (.at s) n (calls defs n s) nobody 0).1 = (Laid.of defs p).run n s :=
  (Prod.ext_iff.mp (deep_trans n s p nobody 0 0 (fits_places (Laid.of defs p) s))).1

/-- **For one layer the calls are those of step REP106.** -/
theorem called_deep (raw : Fin m → Raw 0) (n : Nat) (s : Supply) :
    calls (fun f => .leaf (raw f)) n s = called raw n s :=
  funext fun f => funext fun k => congrArg (·, k + min 1 (raw f).labels) (Laid.leaf_run (raw f) n (k :: s))

/-! ## Generated programs -/

/-- **The generated program is the translation of the laid text**, at every fuel and place. -/
def Stands (q : Program _root_.Bool.L) (u : Laid) : Prop := ∀ (n : Nat) (s : Supply), (q n s).toRef = u.run n s

/-- A query without calls stands for its own text. -/
theorem Stands.leaf {q : Program _root_.Bool.L} {r : Raw 0}
    (h : ∀ (n : Nat) (s : Supply), (q n s).toRef = (r.trans (.at s) n nobody 0).1) : Stands q (.leaf r) :=
  fun n s => (h n s).trans (Laid.leaf_run r n s).symm

/-- A caller, from what its calls give. -/
theorem Stands.of {q : Program _root_.Bool.L} {p : Body m 0}
    (h : ∀ (n : Nat) (s : Supply), (q n s).toRef = (p.trans (.at s) n (calls defs n s) nobody 0).1) :
    Stands q (.of defs p) := fun n s => (h n s).trans (deep_inline p n s)

/-- One layer is step REP106's statement. -/
theorem Called.of {raw : Fin m → Raw 0} {q : Program _root_.Bool.L} {p : Body m 0}
    (h : ∀ (n : Nat) (s : Supply), (q n s).toRef = (p.trans (.at s) n (calls (fun f => .leaf (raw f)) n s)
      nobody 0).1) :
    Called q raw p := fun n s => (h n s).trans (by rw [called_deep]; rfl)

/-- The world of the program at the place `s`. -/
def Laid.world (u : Laid) (s : Supply) : REP51.World := textWorld (u.names s) u.text

section Judge

variable {q : Program _root_.Bool.L} {u : Laid} {o : Option (Raw 0)}

theorem Stands.start (h : Stands q u) (s : Supply) : startAt q s = runAt (u.names s) u.text :=
  funext fun n => funext fun _ => h n s

/-- The program refines with fuel. -/
def Stands.refining (h : Stands q u) (s : Supply) : Refining Ref where
  run := startAt q s
  refines s' hn := by rw [h.start s]; exact (refiningAt _ _).refines s' hn

/-- **The premises of step REP96**, at every place, whatever the number of layers. `o` is the text as `source%` reads
it, with all calls written out. -/
theorem Stands.setting (h : Stands q u) (ho : o.map Raw.given = some u.text) (hS : REP76.reads o = true)
    (s : Supply) : Setting (u.world s) bit (h.refining s) (REP76.ways o) := by
  match o, ho, hS with
  | some r, ho, hS =>
    have ho : r.given = u.text := Option.some.inj ho
    have hS : u.text.settled = true := ho ▸ hS
    have hw : r.ways = u.text.ways := funext fun v => by rw [← ho]; exact (r.given_ways v).symm
    have S := setting_at (u.names s) hS
    have e : (h.refining s).run = (refiningAt (u.names s) u.text).run := h.start s
    show Setting _ bit _ r.ways
    rw [hw]
    exact ⟨fun n => e ▸ S.typed n, fun n b => e ▸ S.reads n b, fun n => e ▸ S.reached n⟩

variable (h : Stands q u) (ho : o.map Raw.given = some u.text) (hS : REP76.reads o = true) (s : Supply)
  (n budget : Nat)

/-- **The judgement of a query with any number of layers of calls.** -/
def Stands.judge : Judged (REP51.valued (u.world s) (startAt q s n Supply.root)) (REP76.ways o) :=
  REP96.judge (h.setting ho hS s) n budget

/-- **At a positive fuel `justified` is `exact`.** -/
theorem Stands.fueled : (h.judge ho hS s (n + 1) budget).known = .justified ↔
    (count (u.world s) bit (startAt q s) (n + 1) budget).exact = true := by
  have cut := uncut_at (u.names s) (r := u.text) n (u.world s) budget
  rw [← h.start s] at cut
  refine (REP108.judge_iff (h.setting ho hS s) (n + 1) budget).trans ⟨fun hj => hj.elim (fun hf => ?_) And.left,
    fun he => .inr ⟨he, cut⟩⟩
  exact (REP108.full_empty (h.setting ho hS s) (n + 1) budget hf).1

/-- **From the node bound of the text on it comes.** -/
theorem Stands.enough (hb : REP76.nodes o ≤ budget) : (h.judge ho hS s (n + 1) budget).known = .justified := by
  refine (h.fueled ho hS s n budget).mpr ?_
  rw [h.start s]
  refine exact_at _ _ ?_
  match o, ho, hb with
  | some r, ho, hb => rw [← (Option.some.inj ho : r.given = _), r.given_nodes]; exact hb

end Judge

end Cleap.REP125
