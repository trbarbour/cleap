import Cleap.Bridge.REP53Quick
import Cleap.Tests.REP46Five

/-!
# Cleap.Tests.REP53Six: 1,099 orders for six shared fields (step REP53)

doc/TASK-LEAN-AFTER-754.md; results in doc/reports/REPORT-REP53.md. The review of 26 December has a list of 326 tails for
six fields that are left (doc/NOTE-REP53.md). Here its text is data that nothing relies on until it is checked.

* `text`, `table`, `table_read`: the text of the note, and the tails that a reader in Lean finds there. The reader refuses
  a word with a letter other than `a` to `f`, or with a letter twice.
* **`six_passes`** (the certificate): the list passes the condition of step REP46, one lemma for each field.
* **`candidate_iff`** (the theorem about clients): the 1,099 orders decide every client, for up to six bits in any nesting.
* **`counts`, `candidate_least`** (the restricted claim): no family that meets the condition is smaller. A smaller family
  that decides without meeting the condition isn't excluded.
* **`no_extension`**: the tails for five fields, written for each five of the six, can't be extended to a list of this size.
* Controls: `without_one` and `exchanged` for every tail, three cases computed (`computed`), and texts that `parse`
  refuses (`refused`). `swap_same` and `swap_differs` run all orders for two pairs of programs with six fields.
-/

namespace Cleap.Tests.REP53Six

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv
open Cleap.Tests.TraceCount (Bit)
open Cleap.Tests.REP27Env (toss)

attribute [-instance] Fin.instLinearOrderPackage

/-! ## The data -/

section Data

/-- The table of doc/NOTE-REP53.md, line by line. -/
def text : List String := [
  "epsilon",
  "ab ac ad ae af bc bd be bf cd ce cf",
  "de df ef",
  "cba dba dca dcb eba eca ecb eda edb edc fba fca",
  "fcb fda fdb fdc fea feb fec fed",
  "acbd acbe acbf adbc adbe adbf adce adcf aebc aebd aebf aecd",
  "aecf aedf afbc afbd afbe afcd afce afde bcad bcae bcaf bdac",
  "bdae bdaf bdce bdcf beac bead beaf becd becf bedf bfac bfad",
  "bfae bfcd bfce bfde cdab cdae cdaf cdbe cdbf ceab cead ceaf",
  "cebd cebf cefd cfab cfad cfae cfbd cfbe dcfe deab deac deaf",
  "debc debf defc dfab dfac dfae dfbc dfbe ecdf efab efac efad",
  "efbc efbd fcde",
  "abced abcef abcfd abdec abdef abdfc abfec abfed acdeb acdfb acdfe acfeb",
  "adfeb aefdc baedc baefc baefd bafdc bcdea bcdfa bcdfe bcfea bdfea befdc",
  "cadef caedb caefb cafdb cafed cbade cbadf cbafe cbdef cbeda cbefa cbfda",
  "cbfed cedfa cedfb cfdea cfdeb dacef daecb daefb dafcb dafec dbace dbacf",
  "dbafe dbcef dbeca dbefa dbfca dbfec dcabe dcabf dceba dcfba decfa decfb",
  "dfcea dfceb eacfd eadcb eadfc eafcb eafdb ebacd ebacf ebadf ebcfd ebdca",
  "ebdfc ebfca ebfda ecabd ecabf ecdba ecfba edabc edabf edcaf edcbf edfba",
  "efcda efcdb faced fadcb fadec faecb faedb fbacd fbace fbade fbced fbdca",
  "fbdec fbeca fbeda fcabd fcabe fcdba fceba fdabc fdabe fdcae fdcbe fdeba",
  "feabc feabd fecad fecbd fedac fedbc",
  "acbedf acbfde acefdb adbecf adbfce adcebf adcfbe adefcb aebdcf aebfcd aecdbf aecfbd",
  "aedfbc afbdce afbecd afcdbe afcebd afdebc afedcb bacdef bacfed badfec bcaedf bcafde",
  "bcefda bdaecf bdafce bdceaf bdcfae bdefca beadcf beafcd becdaf becfad bedfac bfadce",
  "bfaecd bfcdae bfcead bfdeac bfedca cabdfe cabefd cdaebf cdafbe cdbeaf cdbfae cdefba",
  "cdfeab ceadbf ceafbd cebdaf cebfad cfadbe cfaebd cfbdae cfbead cfedba dabcfe dabefc",
  "dcafeb dcbaef dcbfea dcefab deacbf deafbc debcaf debfac dfacbe dfaebc dfbcae dfbeac",
  "dfecba eabcdf eabfdc ecadfb ecbafd ecbdfa ecfdab edacfb edbafc edbcfa edfcab efacbd",
  "efadbc efbcad efbdac efdcba fabcde fabedc fcadeb fcbaed fcbdea fcedab fdaceb fdbaec",
  "fdbcea fdecab feacdb febadc febcda"]

private abbrev a : Fin 6 := 0
private abbrev b : Fin 6 := 1
private abbrev c : Fin 6 := 2
private abbrev d : Fin 6 := 3
private abbrev e : Fin 6 := 4
private abbrev f : Fin 6 := 5

/-- The same as tails, printed by `scripts/rep53/tails.py --lean`. `table_read` checks it against the text. -/
def table : List (List (List (Fin 6))) := [
  [[]],
  [[a, b], [a, c], [a, d], [a, e], [a, f], [b, c], [b, d], [b, e], [b, f], [c, d], [c, e], [c, f]],
  [[d, e], [d, f], [e, f]],
  [[c, b, a], [d, b, a], [d, c, a], [d, c, b], [e, b, a], [e, c, a], [e, c, b], [e, d, a], [e, d, b], [e, d, c], [f,
    b, a], [f, c, a]],
  [[f, c, b], [f, d, a], [f, d, b], [f, d, c], [f, e, a], [f, e, b], [f, e, c], [f, e, d]],
  [[a, c, b, d], [a, c, b, e], [a, c, b, f], [a, d, b, c], [a, d, b, e], [a, d, b, f], [a, d, c, e], [a, d, c, f],
    [a, e, b, c], [a, e, b, d], [a, e, b, f], [a, e, c, d]],
  [[a, e, c, f], [a, e, d, f], [a, f, b, c], [a, f, b, d], [a, f, b, e], [a, f, c, d], [a, f, c, e], [a, f, d, e],
    [b, c, a, d], [b, c, a, e], [b, c, a, f], [b, d, a, c]],
  [[b, d, a, e], [b, d, a, f], [b, d, c, e], [b, d, c, f], [b, e, a, c], [b, e, a, d], [b, e, a, f], [b, e, c, d],
    [b, e, c, f], [b, e, d, f], [b, f, a, c], [b, f, a, d]],
  [[b, f, a, e], [b, f, c, d], [b, f, c, e], [b, f, d, e], [c, d, a, b], [c, d, a, e], [c, d, a, f], [c, d, b, e],
    [c, d, b, f], [c, e, a, b], [c, e, a, d], [c, e, a, f]],
  [[c, e, b, d], [c, e, b, f], [c, e, f, d], [c, f, a, b], [c, f, a, d], [c, f, a, e], [c, f, b, d], [c, f, b, e],
    [d, c, f, e], [d, e, a, b], [d, e, a, c], [d, e, a, f]],
  [[d, e, b, c], [d, e, b, f], [d, e, f, c], [d, f, a, b], [d, f, a, c], [d, f, a, e], [d, f, b, c], [d, f, b, e],
    [e, c, d, f], [e, f, a, b], [e, f, a, c], [e, f, a, d]],
  [[e, f, b, c], [e, f, b, d], [f, c, d, e]],
  [[a, b, c, e, d], [a, b, c, e, f], [a, b, c, f, d], [a, b, d, e, c], [a, b, d, e, f], [a, b, d, f, c], [a, b, f, e,
    c], [a, b, f, e, d], [a, c, d, e, b], [a, c, d, f, b], [a, c, d, f, e], [a, c, f, e, b]],
  [[a, d, f, e, b], [a, e, f, d, c], [b, a, e, d, c], [b, a, e, f, c], [b, a, e, f, d], [b, a, f, d, c], [b, c, d, e,
    a], [b, c, d, f, a], [b, c, d, f, e], [b, c, f, e, a], [b, d, f, e, a], [b, e, f, d, c]],
  [[c, a, d, e, f], [c, a, e, d, b], [c, a, e, f, b], [c, a, f, d, b], [c, a, f, e, d], [c, b, a, d, e], [c, b, a, d,
    f], [c, b, a, f, e], [c, b, d, e, f], [c, b, e, d, a], [c, b, e, f, a], [c, b, f, d, a]],
  [[c, b, f, e, d], [c, e, d, f, a], [c, e, d, f, b], [c, f, d, e, a], [c, f, d, e, b], [d, a, c, e, f], [d, a, e, c,
    b], [d, a, e, f, b], [d, a, f, c, b], [d, a, f, e, c], [d, b, a, c, e], [d, b, a, c, f]],
  [[d, b, a, f, e], [d, b, c, e, f], [d, b, e, c, a], [d, b, e, f, a], [d, b, f, c, a], [d, b, f, e, c], [d, c, a, b,
    e], [d, c, a, b, f], [d, c, e, b, a], [d, c, f, b, a], [d, e, c, f, a], [d, e, c, f, b]],
  [[d, f, c, e, a], [d, f, c, e, b], [e, a, c, f, d], [e, a, d, c, b], [e, a, d, f, c], [e, a, f, c, b], [e, a, f, d,
    b], [e, b, a, c, d], [e, b, a, c, f], [e, b, a, d, f], [e, b, c, f, d], [e, b, d, c, a]],
  [[e, b, d, f, c], [e, b, f, c, a], [e, b, f, d, a], [e, c, a, b, d], [e, c, a, b, f], [e, c, d, b, a], [e, c, f, b,
    a], [e, d, a, b, c], [e, d, a, b, f], [e, d, c, a, f], [e, d, c, b, f], [e, d, f, b, a]],
  [[e, f, c, d, a], [e, f, c, d, b], [f, a, c, e, d], [f, a, d, c, b], [f, a, d, e, c], [f, a, e, c, b], [f, a, e, d,
    b], [f, b, a, c, d], [f, b, a, c, e], [f, b, a, d, e], [f, b, c, e, d], [f, b, d, c, a]],
  [[f, b, d, e, c], [f, b, e, c, a], [f, b, e, d, a], [f, c, a, b, d], [f, c, a, b, e], [f, c, d, b, a], [f, c, e, b,
    a], [f, d, a, b, c], [f, d, a, b, e], [f, d, c, a, e], [f, d, c, b, e], [f, d, e, b, a]],
  [[f, e, a, b, c], [f, e, a, b, d], [f, e, c, a, d], [f, e, c, b, d], [f, e, d, a, c], [f, e, d, b, c]],
  [[a, c, b, e, d, f], [a, c, b, f, d, e], [a, c, e, f, d, b], [a, d, b, e, c, f], [a, d, b, f, c, e], [a, d, c, e,
    b, f], [a, d, c, f, b, e], [a, d, e, f, c, b], [a, e, b, d, c, f], [a, e, b, f, c, d], [a, e, c, d, b, f], [a, e,
    c, f, b, d]],
  [[a, e, d, f, b, c], [a, f, b, d, c, e], [a, f, b, e, c, d], [a, f, c, d, b, e], [a, f, c, e, b, d], [a, f, d, e,
    b, c], [a, f, e, d, c, b], [b, a, c, d, e, f], [b, a, c, f, e, d], [b, a, d, f, e, c], [b, c, a, e, d, f], [b, c,
    a, f, d, e]],
  [[b, c, e, f, d, a], [b, d, a, e, c, f], [b, d, a, f, c, e], [b, d, c, e, a, f], [b, d, c, f, a, e], [b, d, e, f,
    c, a], [b, e, a, d, c, f], [b, e, a, f, c, d], [b, e, c, d, a, f], [b, e, c, f, a, d], [b, e, d, f, a, c], [b, f,
    a, d, c, e]],
  [[b, f, a, e, c, d], [b, f, c, d, a, e], [b, f, c, e, a, d], [b, f, d, e, a, c], [b, f, e, d, c, a], [c, a, b, d,
    f, e], [c, a, b, e, f, d], [c, d, a, e, b, f], [c, d, a, f, b, e], [c, d, b, e, a, f], [c, d, b, f, a, e], [c, d,
    e, f, b, a]],
  [[c, d, f, e, a, b], [c, e, a, d, b, f], [c, e, a, f, b, d], [c, e, b, d, a, f], [c, e, b, f, a, d], [c, f, a, d,
    b, e], [c, f, a, e, b, d], [c, f, b, d, a, e], [c, f, b, e, a, d], [c, f, e, d, b, a], [d, a, b, c, f, e], [d, a,
    b, e, f, c]],
  [[d, c, a, f, e, b], [d, c, b, a, e, f], [d, c, b, f, e, a], [d, c, e, f, a, b], [d, e, a, c, b, f], [d, e, a, f,
    b, c], [d, e, b, c, a, f], [d, e, b, f, a, c], [d, f, a, c, b, e], [d, f, a, e, b, c], [d, f, b, c, a, e], [d, f,
    b, e, a, c]],
  [[d, f, e, c, b, a], [e, a, b, c, d, f], [e, a, b, f, d, c], [e, c, a, d, f, b], [e, c, b, a, f, d], [e, c, b, d,
    f, a], [e, c, f, d, a, b], [e, d, a, c, f, b], [e, d, b, a, f, c], [e, d, b, c, f, a], [e, d, f, c, a, b], [e, f,
    a, c, b, d]],
  [[e, f, a, d, b, c], [e, f, b, c, a, d], [e, f, b, d, a, c], [e, f, d, c, b, a], [f, a, b, c, d, e], [f, a, b, e,
    d, c], [f, c, a, d, e, b], [f, c, b, a, e, d], [f, c, b, d, e, a], [f, c, e, d, a, b], [f, d, a, c, e, b], [f, d,
    b, a, e, c]],
  [[f, d, b, c, e, a], [f, d, e, c, a, b], [f, e, a, c, d, b], [f, e, b, a, d, c], [f, e, b, c, d, a]]]

/-- The words between spaces. `w` is the word so far, from its end. -/
def tokens : List Char → List Char → List (List Char)
  | [], w => if w.isEmpty then [] else [w.reverse]
  | x :: xs, w =>
    if x = ' ' then if w.isEmpty then tokens xs [] else w.reverse :: tokens xs [] else tokens xs (x :: w)

def letter (x : Char) : Option (Fin 6) := ['a', 'b', 'c', 'd', 'e', 'f'].finIdxOf? x

/-- A tail, or `none` if this isn't one. -/
def word (w : List Char) : Option (List (Fin 6)) :=
  if w = ['e', 'p', 's', 'i', 'l', 'o', 'n'] then some [] else
    (w.mapM letter).bind fun t => if t.Nodup then some t else none

/-- All tails of a line, or `none` if one of the words isn't a tail. -/
def parse (s : List Char) : Option (List (List (Fin 6))) := (tokens s []).mapM word

/-- A line for some tails. -/
def print : List (List (Fin 6)) → List Char
  | [] => []
  | [w] => one w
  | w :: ws => one w ++ ' ' :: print ws
where
  one : List (Fin 6) → List Char
    | [] => ['e', 'p', 's', 'i', 'l', 'o', 'n']
    | w => w.map fun i => ['a', 'b', 'c', 'd', 'e', 'f'].get i

/-- **The table is what the note says**: the kernel prints it, which gives the text, and reads what it printed. To take
the strings apart instead would cost the kernel 12 seconds more. That `String.toList` gives back the
letters that a string was made of is a theorem of the library, but it uses the axiom of choice, so it isn't used. -/
theorem table_read : (text = table.map fun ws => String.ofList (print ws)) ∧
    ∀ ws ∈ table, parse (print ws) = some ws := by decide +kernel

/-- The 326 tails. -/
def six : List (List (Fin 6)) := table.flatten

/-- Texts that aren't tables: a letter that is no field, a field twice, and `epsilon` with something after it. -/
theorem refused : parse ['a', 'b', ' ', 'a', 'g'] = none ∧ parse ['a', 'b', 'a'] = none ∧
    parse ['e', 'p', 's', 'i', 'l', 'o', 'n', 'a'] = none := by decide +kernel

end Data

/-! ## The certificate -/

section Certificate

theorem six_length : six.length = 326 ∧ low 6 = 326 := by decide +kernel
/-- How many tails have so many fields. -/
theorem six_lengths : ((List.range 7).map fun n => six.countP fun w => w.length == n) = [1, 0, 15, 20, 75, 114, 101] := by
  decide +kernel

theorem at_a : quickAt six (digits 6) a = true := by decide +kernel
theorem at_b : quickAt six (digits 6) b = true := by decide +kernel
theorem at_c : quickAt six (digits 6) c = true := by decide +kernel
theorem at_d : quickAt six (digits 6) d = true := by decide +kernel
theorem at_e : quickAt six (digits 6) e = true := by decide +kernel
theorem at_f : quickAt six (digits 6) f = true := by decide +kernel

theorem six_quick : quick six (digits 6) = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, List.all_eq_true.mpr fun m _ => ?_⟩
  match m with
  | 0 => exact at_a
  | 1 => exact at_b
  | 2 => exact at_c
  | 3 => exact at_d
  | 4 => exact at_e
  | 5 => exact at_f

/-- **The certificate**: the tails pass the condition of step REP46 with six fields left, for any targets. -/
theorem six_passes {ts : List (List (Fin 6))} (ht : ∀ t ∈ ts, t ∈ seqs (digits 6) 6) : Passes six ts (digits 6) :=
  quick_passes six_quick ht

theorem digits_six : (digits 6).Nodup ∧ (digits 6).length = 6 ∧ wanted (digits 6) = targets 6 :=
  ⟨List.nodup_finRange 6, rfl, rfl⟩

theorem six_wanted : Passes six (wanted (digits 6)) (digits 6) := six_passes fun _ ht => (List.mem_filter.mp ht).1

/-- **No tail is there twice, and each is a list of fields without repetitions.** This follows from the certificate and
the number. -/
theorem six_nodup : six.Nodup ∧ ∀ w ∈ six, w.Nodup :=
  have h := nodup digits_six.1 (by decide) six_wanted (by decide +kernel)
  ⟨h.1, fun w hw => (h.2 w hw).1⟩

/-- The tails for six fields, and those of step REP46 for fewer. -/
def candidate : Patterns
  | 6 => six
  | k => REP46Five.candidate k

theorem candidate_passes : ∀ k ≤ 6, passes (candidate k) (targets k) (digits k) = true := fun k hk => by
  rcases Nat.lt_or_eq_of_le hk with h | rfl
  · match k, h with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => exact REP46Five.candidate_passes _ (by decide)
  · exact passes_iff.mpr six_wanted

end Certificate

/-! ## The theorem about clients -/

section Clients

variable {c : Ty} {d : Tm [] c} {e e' : Tm [.shared c] .bit}

theorem candidate_meets (h : (Leaf.all c).length ≤ 6) : Meets (family candidate c) :=
  family_meets fun k hk => candidate_passes k (Nat.le_trans hk h)

/-- **These orders decide every client** that shares the result of a piece, for up to six bits in any nesting. -/
theorem candidate_iff (h : (Leaf.all c).length ≤ 6) : (∀ o ∈ family candidate c, SameOn d e e' (order o.1 o.2)) ↔
    ∀ {b : Ty} (t : Tm [.shared .bit, .shared c] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t)) :=
  enough (candidate_meets h)

/-- The same, computed for given programs. -/
def decides (d : Tm [] c) (e e' : Tm [.shared c] .bit) : Bool :=
  (family candidate c).all fun o => sameWhole d e e' o.1 o.2

theorem decides_iff (h : (Leaf.all c).length ≤ 6) : decides d e e' = true ↔
    ∀ {b : Ty} (t : Tm [.shared .bit, .shared c] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t)) :=
  (List.all_eq_true.trans (forall_congr' fun _ => imp_congr Iff.rfl sameWhole_iff)).trans (candidate_iff h)

/-! ## The numbers -/

theorem numbers : ∀ n : Fin 7, total (fun k => (candidate k).length) n = total low n := by decide +kernel

/-- **1,099 orders** for six fields, in every nesting. -/
theorem counts (h : (Leaf.all c).length = 6) : (family candidate c).length = 1099 := by
  have h' : total (fun k => (candidate k).length) 6 = 1099 := by decide +kernel
  rw [family_length, h, h']

/-- **No family that meets the condition is smaller.** -/
theorem candidate_least (h : (Leaf.all c).length ≤ 6) {F : List (List (Leaf c) × List (Leaf c))} (hF : Meets F) :
    (family candidate c).length ≤ F.length := by
  rw [family_length, numbers ⟨_, Nat.lt_succ_of_le h⟩]
  exact least hF

end Clients

/-! ## Controls for the certificate -/

section Controls

/-- **A tail left out**: without any one of its tails the list fails. -/
theorem without_one : ∀ w ∈ six, ¬ Passes (six.erase w) (targets 6) (digits 6) := fun w hw h => by
  have h : low 6 ≤ (six.erase w).length := h.length digits_six.1
  have e := REP46Five.erase_length hw
  have := six_length.1
  have := six_length.2
  omega

/-- **A tail exchanged**: no tail can be replaced by anything else, whether by another tail that is there already or by
the same one with a letter changed. -/
theorem exchanged {p q : List (List (Fin 6))} {w v : List (Fin 6)} (h : six = p ++ w :: q) (hv : v ≠ w) :
    ¬ Passes (p ++ v :: q) (targets 6) (digits 6) := fun h' =>
  hv (no_exchange digits_six.1 (by decide) (by decide +kernel) (h ▸ by decide +kernel) (h ▸ six_wanted) h').symm

/-- Three cases, computed: the last letter of the last tail changed, a tail with every field left out, and that tail
exchanged for the one before. -/
theorem computed : six.getLast? = some [f, e, b, c, d, a] ∧
    quick (six.dropLast ++ [[f, e, b, c, d, b]]) (digits 6) = false ∧ quick six.dropLast (digits 6) = false ∧
    quick (six.dropLast ++ [[f, e, b, a, d, c]]) (digits 6) = false ∧ [f, e, b, a, d, c] ∈ six := by decide +kernel

end Controls

/-! ## The construction that fails -/

section Extension

/-- The tails of step REP46 for five fields, for each five of the six in their order. -/
def copies : List (List (Fin 6)) := (digits 6).flatMap fun m =>
  (REP46Five.candidate 5).map (List.map fun i : Fin 5 => if i.val < m.val then i.castSucc else i.succ)

/-- They are 225 tails. None becomes `a, b, d, e, c` without the field `f`. -/
theorem copies_miss : copies.eraseDups.length = 225 ∧ ∀ w ∈ copies, without f w ≠ [a, b, d, e, c] := by decide +kernel

/-- The seven tails that would do. -/
def fits : List (List (Fin 6)) := [[a, b, d, e, c], [f, a, b, d, e, c], [a, f, b, d, e, c], [a, b, f, d, e, c],
  [a, b, d, f, e, c], [a, b, d, e, f, c], [a, b, d, e, c, f]]

theorem fits_all : ∀ w ∈ seqs (digits 6) 6, without f w = [a, b, d, e, c] → w ∈ fits := by decide +kernel

/-- Each of them does, without some field, the work of a tail that is there already. -/
theorem fits_clash : ∀ w ∈ fits, ∃ m ∈ digits 6, ∃ v ∈ copies, v ≠ w ∧ without m v = without m w := by decide +kernel

/-- **The five-field tails can't be extended to a least list for six fields.** So the 326 tails had to be found in
another way. -/
theorem no_extension {ws : List (List (Fin 6))} (hc : ∀ w ∈ copies, w ∈ ws) (hl : ws.length ≤ 326) :
    ¬ Passes ws (targets 6) (digits 6) := fun h => by
  have hl : ws.length ≤ low (digits 6).length := six_length.2 ▸ hl
  obtain ⟨w, hw, e⟩ := List.mem_map.mp (Passes.onto digits_six.1 h (m := f) (List.mem_finRange _) [a, b, d, e, c]
    (by decide +kernel))
  have hn := ((nodup digits_six.1 (by decide) h hl).2 w hw).1
  obtain ⟨m, hm, v, hv, ne, e'⟩ := fits_clash w (fits_all w (mem_seqs_of hn (fun i _ => List.mem_finRange i)
    (length_le_of_nodup hn fun i _ => List.mem_finRange i)) e)
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hw
  refine (one_each digits_six.1 (by decide) h hl hm).2 v ?_ e'
  rcases List.mem_append.mp (hc v hv) with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ ((List.mem_cons.mp h).resolve_left ne)

end Extension

/-! ## Six fields, computed -/

section Six

/-- Six bits, `((x₁, x₂), (x₃, (x₄, (x₅, x₆))))`. -/
abbrev Six : Ty := .pair (.pair Bit Bit) (.pair Bit (.pair Bit (.pair Bit Bit)))

/-- `x₁` and `x₂` wait for one coin and `x₂` shows it, `x₃` and `x₆` show another coin, and `x₄` and `x₅` wait for one of
the two. -/
def env : Tm [] Six :=
  let s : Tm [.shared Bit, .shared Bit] Bit := .var (.there .here)
  let u : Tm [.shared Bit, .shared Bit] Bit := .var .here
  .letS toss (.letS toss (.pair (.pair (REP29Three.waits s) s)
    (.pair u (.pair (REP29Three.waits s) (.pair (REP29Three.waits u) u)))))

abbrev Piece : Type := Tm [.shared Six] Bit
def f₁ : Piece := .fst (.fst (.var .here))
def f₂ : Piece := .snd (.fst (.var .here))
def f₃ : Piece := .fst (.snd (.var .here))
def both (x y : Piece) : Piece := REP29Three.thenDo x (REP29Three.thenDo y (.lit false))

/-- **Two fields with one coin, in either order**: no client sees a difference. All 1,099 orders are computed. -/
theorem swap_same : ∀ {b : Ty} (t : Tm [.shared .bit, .shared Six] b),
    Agree (.letS env (.letS (both f₁ f₂) t)) (.letS env (.letS (both f₂ f₁) t)) :=
  (decides_iff (Nat.le_of_ble_eq_true rfl)).mp (by decide +kernel)

/-- With two coins some client does. -/
theorem swap_differs : ¬ ∀ {b : Ty} (t : Tm [.shared .bit, .shared Six] b),
    Agree (.letS env (.letS (both f₂ f₃) t)) (.letS env (.letS (both f₃ f₂) t)) := fun h =>
  absurd ((decides_iff (Nat.le_of_ble_eq_true rfl)).mpr h) (by decide +kernel)

end Six

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP53Six.table_read' depends on axioms: [propext] -/
#guard_msgs in #print axioms table_read
/-- info: 'Cleap.Tests.REP53Six.six_passes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms six_passes
/-- info: 'Cleap.Tests.REP53Six.candidate_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms candidate_iff
/-- info: 'Cleap.Tests.REP53Six.counts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms counts
/-- info: 'Cleap.Tests.REP53Six.candidate_least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms candidate_least
/-- info: 'Cleap.Tests.REP53Six.six_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms six_nodup
/-- info: 'Cleap.Tests.REP53Six.without_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms without_one
/-- info: 'Cleap.Tests.REP53Six.exchanged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exchanged
/-- info: 'Cleap.Tests.REP53Six.computed' depends on axioms: [propext] -/
#guard_msgs in #print axioms computed
/-- info: 'Cleap.Tests.REP53Six.no_extension' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_extension
/-- info: 'Cleap.Tests.REP53Six.swap_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms swap_same

end Cleap.Tests.REP53Six
