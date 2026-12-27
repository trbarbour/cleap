import Cleap.Bridge.M23Round

/-!
# Cleap.Bridge.M150Sparse: derivations whose rows leave out the zeros (step M150, an experiment)

doc/TASK-LEAN-AFTER-1147.md M150; doc/reports/REPORT-M150.md. Step M141 found that long derivations spend their time on adding rows as wide as the request, most of whose numbers are zero. Here a row is a list of positions with their coefficients. Lines are found as in step M23.

* `Terms`, `coeff`, `expand`: any list of pairs, also with a position twice, out of order or with a zero, and the row that it stands for.
* `pack`: a row without its zeros, in order. This is the one form that the check makes and accepts.
* `addTo`: `m` times one list and another, zeros left out. `coeff_addTo`: **it stands for the sum, for any two lists.** `addTo_pack`: on packed rows it gives the packed sum.
* `checkThin`: step M23's check on thin rows, with the same reasons. `checkThin_eq`: **on a packed derivation it says what `check` says**, with the same first wrong line and reason. `checkThin_sound`: what it accepts, whatever the evidence looks like, has no solution.
* `checkPacked`: the same for step M23's own evidence, which it packs first. `checkPacked_eq`: it is `check`.
* `scan`, `scanFast`: the pass over a row of the request, which also counts it. The second is written with `List.rec`, which the kernel runs in about half the time. `Scans` is what the checks need of a pass, so `checkThinFast` and `checkPackedFast` have the same theorems.

**No rule, table or command reads this module.**
-/

namespace Cleap.Bridge.M150Sparse

open Cleap.Bridge.LeastPoint (Con Sol)
open Cleap.Bridge.AbsCases (unit lin2)
open Cleap.Bridge.M15Sum (firstNeg)
open Cleap.Bridge.M23Round

/-! ## Terms -/

/-- Positions with coefficients. -/
abbrev Terms : Type := List (Nat × Int)

/-- A row `Σ c · y + k ≤ 0` as terms. -/
abbrev Thin : Type := Terms × Int

/-- The coefficient at `j`: all that the list has for it, added up. -/
def coeff (j : Nat) : Terms → Int
  | [] => 0
  | (i, c) :: ts => (if i = j then c else 0) + coeff j ts

/-- The coefficients at `0 … n - 1`. -/
def expand (n : Nat) (ts : Terms) : List Int := (List.range n).map fun j => coeff j ts

/-- Whether a number is 0, by the kernel's own comparison of natural numbers. -/
def isZero : Int → Bool
  | .ofNat n => Nat.beq n 0
  | .negSucc _ => false

theorem isZero_iff {c : Int} : isZero c = true ↔ c = 0 := by
  cases c with
  | ofNat n => exact ⟨fun h => congrArg Int.ofNat (Nat.eq_of_beq_eq_true h), fun h => by cases h; rfl⟩
  | negSucc n => exact ⟨nofun, nofun⟩

theorem isZero_false {c : Int} : isZero c = false ↔ c ≠ 0 := by
  rw [← Bool.not_eq_true, isZero_iff]

/-- A term in front, unless it is 0. -/
def put (i : Nat) (c : Int) (ts : Terms) : Terms := bif isZero c then ts else (i, c) :: ts

theorem put_zero {i : Nat} {c : Int} {ts : Terms} (h : c = 0) : put i c ts = ts := by unfold put; rw [isZero_iff.mpr h]; rfl
theorem put_other {i : Nat} {c : Int} {ts : Terms} (h : c ≠ 0) : put i c ts = (i, c) :: ts := by unfold put; rw [isZero_false.mpr h]; rfl

theorem coeff_put (j i : Nat) (c : Int) (ts : Terms) : coeff j (put i c ts) = coeff j ((i, c) :: ts) := by
  by_cases h : c = 0
  · rw [put_zero h, h]
    show _ = (if i = j then (0 : Int) else 0) + _
    split <;> exact (Int.zero_add _).symm
  · rw [put_other h]

/-- **A row without its zeros**, from position `i` on. -/
def pack : Nat → List Int → Terms
  | _, [] => []
  | i, c :: cs => put i c (pack (i + 1) cs)

theorem pack_above : ∀ {cs : List Int} {i : Nat}, ∀ p ∈ pack (i + 1) cs, i < p.1
  | [], _, _, h => nomatch h
  | c :: cs, i, p, h => by
    unfold pack at h
    by_cases hc : c = 0
    · rw [put_zero hc] at h; exact Nat.lt_of_succ_lt (pack_above p h)
    · rw [put_other hc] at h
      cases h with
      | head => exact Nat.lt_succ_self i
      | tail _ h => exact Nat.lt_of_succ_lt (pack_above p h)

theorem coeff_above {j : Nat} : ∀ {ts : Terms}, (∀ p ∈ ts, j < p.1) → coeff j ts = 0
  | [], _ => rfl
  | (i, c) :: ts, h => by
    show (if i = j then c else 0) + coeff j ts = 0
    rw [ite_eq_right (Nat.ne_of_gt (h _ (.head _))), coeff_above fun p hp => h p (.tail _ hp)]; rfl

theorem coeff_pack : ∀ (cs : List Int) (i j : Nat), coeff (i + j) (pack i cs) = cs.getD j 0
  | [], _, _ => rfl
  | c :: cs, i, 0 => by
    unfold pack
    rw [coeff_put]
    show (if i = i + 0 then c else 0) + coeff (i + 0) (pack (i + 1) cs) = c
    rw [ite_eq_left (Nat.add_zero i).symm, coeff_above fun p hp => pack_above p hp]; exact Int.add_zero c
  | c :: cs, i, j + 1 => by
    unfold pack
    rw [coeff_put]
    show (if i = i + (j + 1) then c else 0) + coeff (i + (j + 1)) (pack (i + 1) cs) = cs.getD j 0
    rw [ite_eq_right (by omega), Int.zero_add, show i + (j + 1) = i + 1 + j by omega]
    exact coeff_pack cs (i + 1) j

/-- **Nothing is lost.** -/
theorem expand_pack (cs : List Int) : expand cs.length (pack 0 cs) = cs := by
  refine List.ext_getElem (by simp [expand]) fun j h1 h2 => ?_
  have := coeff_pack cs 0 j
  rw [Nat.zero_add] at this
  simp [expand, this, h2]

/-! ## Sums -/

/-- The term `(i, c)` and then `rest`, put into the terms at their place: behind the smaller positions, and added to a term at the same one. -/
def place (i : Nat) (c : Int) (rest : Terms → Terms) : Terms → Terms
  | [] => put i c (rest [])
  | (j, b) :: ts => bif Nat.blt i j then put i c (rest ((j, b) :: ts)) else bif Nat.beq i j then put i (c + b) (rest ts) else (j, b) :: place i c rest ts

/-- **`m` times the first terms, and the second ones.** Zeros are left out. One step for each term, if both are in order. -/
def addTo (m : Int) : Terms → Terms → Terms
  | [], ts => ts
  | (i, a) :: rs, ts => place i (m * a) (addTo m rs) ts

theorem coeff_place (j i : Nat) (c x : Int) (rest : Terms → Terms) (h : ∀ ts, coeff j (rest ts) = x + coeff j ts) :
    ∀ ts, coeff j (place i c rest ts) = (if i = j then c else 0) + x + coeff j ts
  | [] => by
    unfold place
    rw [coeff_put]
    show _ + coeff j (rest []) = _
    rw [h, Int.add_assoc]
  | (k, b) :: ts => by
    unfold place
    cases hlt : Nat.blt i k with
    | true =>
      show coeff j (put i c _) = _
      rw [coeff_put]
      show _ + coeff j (rest _) = _
      rw [h, Int.add_assoc]
    | false =>
      cases he : Nat.beq i k with
      | true =>
        have he := Nat.eq_of_beq_eq_true he
        subst he
        show coeff j (put i (c + b) _) = _
        rw [coeff_put]
        show (if i = j then c + b else 0) + coeff j (rest ts) = _ + ((if i = j then b else 0) + coeff j ts)
        rw [h]
        split <;> omega
      | false =>
        show (if k = j then b else 0) + coeff j (place i c rest ts) = _ + ((if k = j then b else 0) + coeff j ts)
        rw [coeff_place j i c x rest h ts]
        omega

/-- **The sum stands for the sum**, whatever the two lists look like: positions twice, out of order, zeros, terms that cancel. -/
theorem coeff_addTo (m : Int) (j : Nat) : ∀ rs ts : Terms, coeff j (addTo m rs ts) = m * coeff j rs + coeff j ts
  | [], ts => by show coeff j ts = m * 0 + _; omega
  | (i, a) :: rs, ts => by
    show coeff j (place i (m * a) (addTo m rs) ts) = m * ((if i = j then a else 0) + coeff j rs) + _
    rw [coeff_place j i (m * a) (m * coeff j rs) _ (coeff_addTo m j rs), Int.mul_add]
    split
    · rfl
    · rw [Int.mul_zero]

/-- The same for the whole row. -/
theorem expand_addTo (n : Nat) (m : Int) (rs ts : Terms) : expand n (addTo m rs ts) = lin2 m (expand n rs) 1 (expand n ts) := by
  unfold expand lin2
  rw [List.zipWith_map, List.zipWith_self]
  exact List.map_congr_left fun j _ => by rw [coeff_addTo, Int.one_mul]

theorem place_first {i : Nat} {c : Int} {rest : Terms → Terms} : ∀ {ts : Terms}, (∀ p ∈ ts, i < p.1) → place i c rest ts = put i c (rest ts)
  | [], _ => rfl
  | (j, b) :: ts, h => by
    unfold place
    rw [Nat.blt_eq.mpr (h _ (.head _))]; rfl

theorem addTo_first {m : Int} {i : Nat} {b : Int} {ts : Terms} : ∀ {rs : Terms}, (∀ p ∈ rs, i < p.1) → addTo m rs ((i, b) :: ts) = (i, b) :: addTo m rs ts
  | [], _ => rfl
  | (j, a) :: rs, h => by
    have h := h _ (.head _)
    show place j (m * a) (addTo m rs) ((i, b) :: ts) = _
    unfold place
    rw [show Nat.blt j i = false from Bool.eq_false_iff.mpr fun e => Nat.lt_asymm h (Nat.blt_eq.mp e),
      show Nat.beq j i = false from Bool.eq_false_iff.mpr fun e => Nat.ne_of_gt h (Nat.eq_of_beq_eq_true e)]
    rfl

/-- **On packed rows the sum is the packed sum.** -/
theorem addTo_pack (m : Int) : ∀ (rs ts : List Int) (i : Nat), rs.length = ts.length → addTo m (pack i rs) (pack i ts) = pack i (lin2 m rs 1 ts)
  | [], [], _, _ => rfl
  | [], _ :: _, _, h | _ :: _, [], _, h => nomatch h
  | x :: rs, y :: ts, i, h => by
    have ih := addTo_pack m rs ts (i + 1) (Nat.succ.inj h)
    show addTo m (put i x _) (put i y _) = put i (m * x + 1 * y) (pack (i + 1) (lin2 m rs 1 ts))
    rw [← ih, Int.one_mul]
    by_cases hx : x = 0 <;> by_cases hy : y = 0
    · rw [put_zero hx, put_zero hy, put_zero (by rw [hx, hy, Int.mul_zero]; rfl)]
    · rw [put_zero hx, put_other hy, addTo_first fun p hp => pack_above p hp, hx, Int.mul_zero, Int.zero_add, put_other hy]
    · rw [put_other hx, put_zero hy, hy, Int.add_zero]
      exact place_first fun p hp => pack_above p hp
    · rw [put_other hx, put_other hy]
      show place i (m * x) _ _ = _
      unfold place
      rw [show Nat.blt i i = false from Bool.eq_false_iff.mpr fun e => Nat.lt_irrefl i (Nat.blt_eq.mp e), Nat.beq_refl]
      rfl

/-! ## The other parts of a check -/

/-- The first coefficient that `d` doesn't divide. -/
def thinLeft (d : Nat) : Terms → Option (Nat × Int)
  | [] => none
  | (i, c) :: ts => if c % (d : Int) = 0 then thinLeft d ts else some (i, c)

theorem thinLeft_pack (d : Nat) : ∀ (cs : List Int) (i : Nat), thinLeft d (pack i cs) = firstLeft d cs i
  | [], _ => rfl
  | c :: cs, i => by
    unfold pack firstLeft
    by_cases h : c = 0
    · rw [put_zero h, h, ite_eq_left (Int.zero_emod _)]; exact thinLeft_pack d cs (i + 1)
    · rw [put_other h, ← thinLeft_pack d cs (i + 1)]; rfl

/-- The first negative coefficient. -/
def thinNeg : Terms → Option (Nat × Int)
  | [] => none
  | (i, c) :: ts => if c < 0 then some (i, c) else thinNeg ts

theorem thinNeg_pack : ∀ (cs : List Int) (i : Nat), thinNeg (pack i cs) = firstNeg cs i
  | [], _ => rfl
  | c :: cs, i => by
    unfold pack firstNeg
    by_cases h : c = 0
    · rw [put_zero h, h, ite_eq_right (by decide)]; exact thinNeg_pack cs (i + 1)
    · rw [put_other h, ← thinNeg_pack cs (i + 1)]; rfl

def thinDivide (d : Nat) (r : Thin) : Thin := (r.1.map fun p => (p.1, p.2 / (d : Int)), ceil r.2 d)

theorem divide_pack {d : Nat} : ∀ {cs : List Int} {i : Nat}, (∀ c ∈ cs, c % (d : Int) = 0) →
    (pack i cs).map (fun p => (p.1, p.2 / (d : Int))) = pack i (cs.map (· / (d : Int)))
  | [], _, _ => rfl
  | c :: cs, i, h => by
    have ih := divide_pack (cs := cs) (i := i + 1) fun c hc => h c (.tail _ hc)
    show (put i c (pack (i + 1) cs)).map _ = put i (c / (d : Int)) (pack (i + 1) (cs.map (· / (d : Int))))
    rw [← ih]
    by_cases hc : c = 0
    · rw [put_zero hc, hc, Int.zero_ediv, put_zero rfl]
    · have : c / (d : Int) ≠ 0 := fun e => hc (by have := Int.mul_ediv_add_emod c d; rw [e, h c (.head _), Int.mul_zero] at this; exact this.symm)
      rw [put_other hc, put_other this]; rfl

theorem pack_zeros : ∀ (n i : Nat), pack i (List.replicate n 0) = []
  | 0, _ => rfl
  | n + 1, i => by rw [List.replicate_succ]; unfold pack; rw [put_zero rfl]; exact pack_zeros n (i + 1)

theorem pack_unit {l : Int} (hl : l ≠ 0) : ∀ {n j : Nat} (i : Nat), j < n → pack i (unit n j l) = [(i + j, l)]
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, i, _ => by unfold unit pack; rw [put_other hl, pack_zeros]; rfl
  | n + 1, j + 1, i, h => by
    unfold unit pack
    rw [put_zero rfl, pack_unit hl (i + 1) (Nat.lt_of_succ_lt_succ h), Nat.add_right_comm, Nat.add_assoc]

/-! ## From a row of the request to terms

The request has all its zeros, so somebody has to look at each of them once. One pass here also counts them. -/

/-- What a pass has to give: the packed row, if it has `n` numbers. -/
def Scans (n : Nat) (scan : List Int → Option Terms) : Prop := ∀ cs, scan cs = if cs.length = n then some (pack 0 cs) else none

/-- A term in front of what comes, if anything comes. -/
def cons? (i : Nat) (c : Int) : Option Terms → Option Terms
  | some ts => some ((i, c) :: ts)
  | none => none

/-- The pass, as a recursive function. -/
def scanFrom (n : Nat) : List Int → Nat → Option Terms
  | [], i => bif Nat.beq i n then some [] else none
  | c :: cs, i => bif isZero c then scanFrom n cs (Nat.succ i) else cons? i c (scanFrom n cs (Nat.succ i))

/-- **The same pass, written with the recursor of lists.** The kernel does this in under half the time: a recursive function is a term that builds a table of all earlier calls, and here there is none. Lean makes no program of it, and `scanFrom` is one. -/
noncomputable def scanRaw (n : Nat) (cs : List Int) : Nat → Option Terms :=
  List.rec (motive := fun _ => Nat → Option Terms) (fun i => bif Nat.beq i n then some [] else none)
    (fun c _ next i => bif isZero c then next (Nat.succ i) else cons? i c (next (Nat.succ i))) cs

theorem scanRaw_eq (n : Nat) : ∀ (cs : List Int) (i : Nat), scanRaw n cs i = scanFrom n cs i
  | [], _ => rfl
  | c :: cs, i => by
    show (bif isZero c then scanRaw n cs _ else cons? i c (scanRaw n cs _)) = _
    rw [scanRaw_eq n cs]; rfl

theorem scanFrom_eq (n : Nat) : ∀ (cs : List Int) (i : Nat), scanFrom n cs i = if i + cs.length = n then some (pack i cs) else none
  | [], i => by
    unfold scanFrom
    cases h : Nat.beq i n with
    | true => exact (ite_eq_left (Nat.eq_of_beq_eq_true h)).symm
    | false => exact (ite_eq_right fun e => Nat.ne_of_beq_eq_false h e).symm
  | c :: cs, i => by
    show (bif isZero c then scanFrom n cs _ else cons? i c (scanFrom n cs _)) = if i + (cs.length + 1) = n then some (put i c (pack (i + 1) cs)) else none
    rw [scanFrom_eq n cs, show i + (cs.length + 1) = i.succ + cs.length by omega]
    by_cases hc : c = 0
    · rw [put_zero hc, isZero_iff.mpr hc]; rfl
    · rw [put_other hc, isZero_false.mpr hc]
      by_cases h : i.succ + cs.length = n
      · rw [ite_eq_left h, ite_eq_left h]; rfl
      · rw [ite_eq_right h, ite_eq_right h]; rfl

def scan (n : Nat) (cs : List Int) : Option Terms := scanFrom n cs 0
theorem scan_ok (n : Nat) : Scans n (scan n) := fun cs => by unfold scan; rw [scanFrom_eq, Nat.zero_add]
noncomputable def scanFast (n : Nat) (cs : List Int) : Option Terms := scanRaw n cs 0
theorem scanFast_ok (n : Nat) : Scans n (scanFast n) := fun cs => (scanRaw_eq n cs 0).trans (scan_ok n cs)

/-! ## Derivations -/

structure ThinLine where
  how : Rule
  says : Thin
  deriving DecidableEq, Repr

structure ThinDerivation where
  lines : List ThinLine
  last : Src
  deriving DecidableEq, Repr

def packRow (r : Row) : Thin := (pack 0 r.1, r.2)
def packLine (l : Line) : ThinLine := ⟨l.how, packRow l.says⟩
/-- Step M23's evidence without the zeros. -/
def packed (D : Derivation) : ThinDerivation := ⟨D.lines.map packLine, D.last⟩

/-- The rows as they are written in step M23's evidence. -/
def expandRow (n : Nat) (r : Thin) : Row := (expand n r.1, r.2)
def expanded (n : Nat) (E : ThinDerivation) : Derivation := ⟨E.lines.map fun l => ⟨l.how, expandRow n l.says⟩, E.last⟩

/-- `find`, on thin rows. The rows of the request are packed by `scan` where they are named. -/
def thinFind (scan : List Int → Option Terms) (n : Nat) (gs : List Con) (ls : List ThinLine) (before : Nat) : Src → Except Why Thin
  | .row i => match gs[i]? with
    | some c => match scan c.cs with
      | some ts => .ok (ts, c.k)
      | none => .error (.width i c.cs.length)
    | none => .error (.noRow i)
  | .line i => match ls[i]? with
    | some l => if i < before then .ok l.says else .error (.notEarlier i)
    | none => .error (.notEarlier i)
  | .unknown j => if j < n then .ok ([(j, -1)], 0) else .error (.noUnknown j)

def thinTotal (look : Src → Except Why Thin) : List (Int × Src) → Except Why Thin
  | [] => .ok ([], 0)
  | (m, s) :: ps =>
    if m < 0 then .error (.negative m) else
    match look s, thinTotal look ps with
    | .ok r, .ok t => .ok (addTo m r.1 t.1, m * r.2 + t.2)
    | .error w, _ | .ok _, .error w => .error w

def thinDerive (look : Src → Except Why Thin) : Rule → Except Why Thin
  | .sum ps => thinTotal look ps
  | .div d s =>
    if d = 0 then .error .byZero else
    match look s with
    | .error w => .error w
    | .ok r => match thinLeft d r.1 with
      | some (i, c) => .error (.remainder i c)
      | none => .ok (thinDivide d r)

/-- One line. What it says must be the packed row itself, so another way to write the same row is refused. -/
def thinWrong (n : Nat) (look : Src → Except Why Thin) (l : ThinLine) : Option Why :=
  match thinDerive look l.how with
  | .error w => some w
  | .ok r => if r = l.says then none else some (.differs (expandRow n r))

def thinFirst (scan : List Int → Option Terms) (n : Nat) (gs : List Con) (all : List ThinLine) : Nat → List ThinLine → Option Refused
  | _, [] => none
  | i, l :: ls => match thinWrong n (thinFind scan n gs all i) l with
    | some w => some (.line i w)
    | none => thinFirst scan n gs all (i + 1) ls

def thinEnds (r : Thin) : Option Why := match thinNeg r.1 with
  | some (i, c) => some (.leftover i c)
  | none => if 0 < r.2 then none else some (.holds r.2)

/-- The check on thin rows, with any pass. -/
def checkWith (scan : List Int → Option Terms) (n : Nat) (gs : List Con) (E : ThinDerivation) : Option Refused :=
  match thinFirst scan n gs E.lines 0 E.lines with
  | some r => some r
  | none => match thinFind scan n gs E.lines E.lines.length E.last with
    | .error w => some (.last w)
    | .ok r => (thinEnds r).map .last

/-- **The check on thin rows**, as a program. -/
def checkThin (n : Nat) : List Con → ThinDerivation → Option Refused := checkWith (scan n) n
/-- The same for the kernel. -/
noncomputable def checkThinFast (n : Nat) : List Con → ThinDerivation → Option Refused := checkWith (scanFast n) n

/-! ## It is step M23's check -/

section Same

variable {n : Nat} {gs : List Con} {scan : List Int → Option Terms}

/-- The dense row has `n` numbers, and the thin one is the same row. The errors are the same. -/
def Same (n : Nat) : Except Why Row → Except Why Thin → Prop
  | .ok r, .ok t => r.1.length = n ∧ t = packRow r
  | .error w, .error w' => w = w'
  | _, _ => False

theorem expandRow_pack {r : Row} (h : r.1.length = n) : expandRow n (packRow r) = r := by
  subst h; exact Prod.ext (expand_pack r.1) rfl

theorem find_same (hs : Scans n scan) {ls : List Line} {b : Nat} (h : ∀ l ∈ ls, l.says.1.length = n) (s : Src) : Same n (find n gs ls b s) (thinFind scan n gs (ls.map packLine) b s) := by
  cases s with
  | row i =>
    dsimp only [find, thinFind]
    cases gs[i]? with
    | none => exact rfl
    | some c =>
      dsimp only
      by_cases hc : c.cs.length = n
      · rw [hs, ite_eq_left hc, ite_eq_left hc]; exact ⟨hc, rfl⟩
      · rw [hs, ite_eq_right hc, ite_eq_right hc]; exact rfl
  | line i =>
    dsimp only [find, thinFind]
    rw [List.getElem?_map]
    cases hl : ls[i]? with
    | none => exact rfl
    | some l =>
      dsimp only [Option.map]
      by_cases hi : i < b
      · rw [ite_eq_left hi, ite_eq_left hi]; exact ⟨h l (List.mem_of_getElem? hl), rfl⟩
      · rw [ite_eq_right hi, ite_eq_right hi]; exact rfl
  | unknown j =>
    dsimp only [find, thinFind]
    by_cases hj : j < n
    · rw [ite_eq_left hj, ite_eq_left hj]
      exact ⟨unit_length .., Prod.ext (by show [(j, -1)] = pack 0 (unit n j (-1)); rw [pack_unit (by decide) 0 hj, Nat.zero_add]) rfl⟩
    · rw [ite_eq_right hj, ite_eq_right hj]; exact rfl

variable {look : Src → Except Why Row} {thin : Src → Except Why Thin}

theorem total_same (h : ∀ s, Same n (look s) (thin s)) : ∀ ps, Same n (total n look ps) (thinTotal thin ps)
  | [] => ⟨List.length_replicate, by show _ = (pack 0 _, _); rw [pack_zeros]⟩
  | (m, s) :: ps => by
    have h1 := h s
    have h2 := total_same h ps
    unfold total thinTotal
    by_cases hm : m < 0
    · rw [ite_eq_left hm, ite_eq_left hm]; exact rfl
    · rw [ite_eq_right hm, ite_eq_right hm]
      revert h1 h2
      cases look s <;> cases thin s <;> cases total n look ps <;> cases thinTotal thin ps <;> intro h1 h2 <;> first
        | exact h1.elim | exact h2.elim | exact h1 | exact h2
        | obtain ⟨l1, rfl⟩ := h1
          obtain ⟨l2, rfl⟩ := h2
          exact ⟨plus_length l1 l2, Prod.ext (addTo_pack m _ _ 0 (l1.trans l2.symm)) rfl⟩

theorem derive_same (h : ∀ s, Same n (look s) (thin s)) (R : Rule) : Same n (derive n look R) (thinDerive thin R) := by
  cases R with
  | sum ps => exact total_same h ps
  | div d s =>
    have h1 := h s
    dsimp only [derive, thinDerive]
    by_cases hd : d = 0
    · rw [ite_eq_left hd, ite_eq_left hd]; exact rfl
    · rw [ite_eq_right hd, ite_eq_right hd]
      revert h1
      cases look s <;> cases thin s <;> intro h1
      · exact h1
      · exact h1.elim
      · exact h1.elim
      · rename_i r t
        obtain ⟨l1, rfl⟩ := h1
        dsimp only [packRow]
        rw [thinLeft_pack]
        cases hl : firstLeft d r.1 0 with
        | some p => exact rfl
        | none => exact ⟨(List.length_map _).trans l1, Prod.ext (divide_pack (firstLeft_none hl)) rfl⟩

theorem wrong_same (h : ∀ s, Same n (look s) (thin s)) {l : Line} (hl : l.says.1.length = n) : thinWrong n thin (packLine l) = wrong n look l := by
  have h1 := derive_same h l.how
  unfold thinWrong wrong
  show (match thinDerive thin l.how with | .error w => some w | .ok r => _) = _
  revert h1
  cases derive n look l.how <;> cases thinDerive thin l.how <;> intro h1
  · exact congrArg some h1.symm
  · exact h1.elim
  · exact h1.elim
  · rename_i r t
    obtain ⟨l1, rfl⟩ := h1
    dsimp only
    rw [expandRow_pack l1]
    by_cases e : r = l.says
    · rw [ite_eq_left e, ite_eq_left (by rw [e]; rfl)]
    · rw [ite_eq_right e, ite_eq_right fun e' => e ?_]
      have := congrArg (expandRow n) (show packRow r = packRow l.says from e')
      rwa [expandRow_pack l1, expandRow_pack hl] at this

theorem first_same (hc : Scans n scan) {all : List Line} (h : ∀ l ∈ all, l.says.1.length = n) : ∀ {ls : List Line} {i : Nat}, (∀ l ∈ ls, l.says.1.length = n) →
    thinFirst scan n gs (all.map packLine) i (ls.map packLine) = firstWrong n gs all i ls
  | [], _, _ => rfl
  | l :: ls, i, hs => by
    rw [List.map_cons]
    unfold thinFirst firstWrong
    rw [wrong_same (find_same hc h) (hs l (.head _)), first_same hc h fun l hl => hs l (.tail _ hl)]
    rfl

theorem ends_same (r : Row) : thinEnds (packRow r) = ends r := by
  unfold thinEnds ends packRow; rw [thinNeg_pack]; rfl

/-- **The same answer on the same evidence**, packed: accepted, or the same first refusal with its reason. The lines must be as wide as the request. -/
theorem checkWith_eq (hs : Scans n scan) {D : Derivation} (h : ∀ l ∈ D.lines, l.says.1.length = n) : checkWith scan n gs (packed D) = check n gs D := by
  unfold checkWith check packed
  dsimp only
  rw [first_same hs h h, List.length_map]
  cases firstWrong n gs D.lines 0 D.lines with
  | some r => rfl
  | none =>
    have := find_same (gs := gs) (b := D.lines.length) hs h D.last
    dsimp only
    revert this
    cases find n gs D.lines D.lines.length D.last <;> cases thinFind scan n gs (D.lines.map packLine) D.lines.length D.last <;> intro h1
    · exact congrArg (some ∘ Refused.last) h1.symm
    · exact h1.elim
    · exact h1.elim
    · obtain ⟨-, rfl⟩ := h1
      exact congrArg (Option.map Refused.last) (ends_same _)

theorem checkThin_eq {D : Derivation} (h : ∀ l ∈ D.lines, l.says.1.length = n) : checkThin n gs (packed D) = check n gs D := checkWith_eq (scan_ok n) h

/-- **The two passes give the same check**, on any evidence. -/
theorem checkThinFast_eq (E : ThinDerivation) : checkThinFast n gs E = checkThin n gs E := by
  unfold checkThinFast checkThin
  rw [show scanFast n = M150Sparse.scan n from funext fun cs => (scanFast_ok n cs).trans (scan_ok n cs).symm]

end Same

/-! ## Any evidence -/

section Any

variable {n : Nat} {gs : List Con} {scan : List Int → Option Terms} {E : ThinDerivation}

/-- A thin row that is a packed one of `n` numbers: in order, each position once and below `n`, no zero. -/
def Packed (n : Nat) (t : Thin) : Prop := ∃ r : Row, r.1.length = n ∧ t = packRow r

theorem Same.right {look : Src → Except Why Row} {thin : Src → Except Why Thin} {s : Src} {t : Thin} (h : Same n (look s) (thin s)) (e : thin s = .ok t) : Packed n t := by
  rw [e] at h
  cases hr : look s with
  | error => rw [hr] at h; exact h.elim
  | ok r => rw [hr] at h; exact ⟨r, h⟩

/-- What a rule makes from packed rows is packed. -/
theorem derive_packed {thin : Src → Except Why Thin} (h : ∀ s t, thin s = .ok t → Packed n t) {R : Rule} {t : Thin} (e : thinDerive thin R = .ok t) : Packed n t := by
  have same : ∀ s, Same n (match thin s with | .ok t => .ok (expandRow n t) | .error w => .error w) (thin s) := fun s => by
    cases hs : thin s with
    | error => exact rfl
    | ok t =>
      obtain ⟨r, hr, rfl⟩ := h s t hs
      dsimp only
      rw [expandRow_pack hr]; exact ⟨hr, rfl⟩
  have := derive_same same R
  rw [e] at this
  revert this
  cases derive n _ R with
  | error => exact False.elim
  | ok r => exact fun h => ⟨r, h⟩

theorem find_packed (hs : Scans n scan) {ls : List ThinLine} {b : Nat} (h : ∀ (i : Nat) (l : ThinLine), i < b → ls[i]? = some l → Packed n l.says) (s : Src) (t : Thin) (e : thinFind scan n gs ls b s = .ok t) : Packed n t := by
  cases s with
  | row i =>
    dsimp only [thinFind] at e
    split at e
    · rename_i c _
      split at e
      · rename_i ts ht
        cases e
        rw [hs] at ht
        split at ht
        · rename_i hc; cases ht; exact ⟨(c.cs, c.k), hc, rfl⟩
        · cases ht
      · cases e
    · cases e
  | line i =>
    dsimp only [thinFind] at e
    split at e
    · rename_i l hl
      split at e
      · rename_i hi; cases e; exact h i l hi hl
      · cases e
    · cases e
  | unknown j => exact Same.right (look := find n gs [] 0) (thin := thinFind scan n gs [] 0) (find_same hs (ls := []) nofun (.unknown j)) e

theorem thinFirst_none {all : List ThinLine} : ∀ {ls : List ThinLine} {i : Nat}, thinFirst scan n gs all i ls = none →
    ∀ (k : Nat) (l : ThinLine), ls[k]? = some l → thinDerive (thinFind scan n gs all (i + k)) l.how = .ok l.says
  | [], _, _, _, _, e => nomatch e
  | l :: ls, i, h, k, l', e => by
    unfold thinFirst at h
    split at h
    · cases h
    · rename_i hl
      cases k with
      | zero =>
        cases e
        unfold thinWrong at hl
        split at hl
        · cases hl
        · rename_i r hr
          split at hl
          · rename_i e; rw [Nat.add_zero, hr, e]
          · cases hl
      | succ k =>
        have := thinFirst_none h k l' e
        rwa [Nat.add_right_comm, Nat.add_assoc] at this

/-- Where no line is wrong, every line is packed. -/
theorem lines_packed (hs : Scans n scan) {ls : List ThinLine} (h : thinFirst scan n gs ls 0 ls = none) : ∀ (b i : Nat) (l : ThinLine), i < b → ls[i]? = some l → Packed n l.says
  | 0, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | b + 1, i, l, hi, e => by
    have hl := thinFirst_none h i l e
    rw [Nat.zero_add] at hl
    exact derive_packed (find_packed hs fun j l' hj e' => lines_packed hs h b j l' (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ hi)) e') hl

/-- **What is accepted is a packed derivation**, whatever was handed in. -/
theorem accepted_packed (hs : Scans n scan) (h : checkWith scan n gs E = none) : packed (expanded n E) = E ∧ ∀ l ∈ (expanded n E).lines, l.says.1.length = n := by
  have hl : thinFirst scan n gs E.lines 0 E.lines = none := by
    unfold checkWith at h
    split at h
    · cases h
    · assumption
  refine ⟨?_, fun l hm => ?_⟩
  · unfold packed expanded
    rw [List.map_map]
    refine congrArg (ThinDerivation.mk · E.last) ((List.map_congr_left fun l hm => ?_).trans (List.map_id _))
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    obtain ⟨r, hr, e⟩ := lines_packed hs hl (i + 1) i l (Nat.lt_succ_self i) hi
    show ThinLine.mk l.how (packRow (expandRow n l.says)) = l
    rw [e, expandRow_pack hr, ← e]
  · obtain ⟨l', _, rfl⟩ := List.mem_map.mp hm
    exact (List.length_map _).trans List.length_range

/-- **Step M23's check accepts the same evidence with the zeros written out.** -/
theorem checkThin_expanded (h : checkThin n gs E = none) : check n gs (expanded n E) = none := by
  obtain ⟨h1, h2⟩ := accepted_packed (scan_ok n) h
  rw [← checkThin_eq h2, h1, h]

/-- **Soundness**, for any evidence. -/
theorem checkThin_sound {y : List Nat} (h : checkThin n gs E = none) : ¬ Sol gs y := check_sound (checkThin_expanded h)

theorem checkThinFast_sound {y : List Nat} (h : checkThinFast n gs E = none) : ¬ Sol gs y := checkThin_sound ((checkThinFast_eq E).symm.trans h)

end Any

/-! ## Step M23's own evidence -/

/-- The lines without their zeros, if each is as wide as the request. -/
def thinLines (scan : List Int → Option Terms) : List Line → Option (List ThinLine)
  | [] => some []
  | l :: ls => match scan l.says.1, thinLines scan ls with
    | some ts, some ls => some (⟨l.how, ts, l.says.2⟩ :: ls)
    | _, _ => none

theorem thinLines_some {n : Nat} {scan : List Int → Option Terms} (hs : Scans n scan) : ∀ {ls : List Line} {ts : List ThinLine}, thinLines scan ls = some ts →
    ts = ls.map packLine ∧ ∀ l ∈ ls, l.says.1.length = n
  | [], _, h => by cases h; exact ⟨rfl, nofun⟩
  | l :: ls, ts, h => by
    unfold thinLines at h
    split at h
    · rename_i t ts' h1 h2
      cases h
      obtain ⟨rfl, hl⟩ := thinLines_some hs h2
      rw [hs] at h1
      split at h1
      · rename_i hn
        cases h1
        exact ⟨rfl, fun l hm => by cases hm with | head => exact hn | tail _ hm => exact hl l hm⟩
      · cases h1
    · cases h

/-- `check` with thin sums and any pass: the evidence is packed first. A line of another width is refused anyway, and `check` says why. -/
def packedWith (scan : List Int → Option Terms) (n : Nat) (gs : List Con) (D : Derivation) : Option Refused :=
  match thinLines scan D.lines with
  | some ls => checkWith scan n gs ⟨ls, D.last⟩
  | none => check n gs D

theorem packedWith_eq {n : Nat} {gs : List Con} {D : Derivation} {scan : List Int → Option Terms} (hs : Scans n scan) : packedWith scan n gs D = check n gs D := by
  unfold packedWith
  split
  · rename_i ls h
    obtain ⟨rfl, hl⟩ := thinLines_some hs h
    exact checkWith_eq hs hl
  · rfl

/-- **`check` with thin sums**, as a program. -/
def checkPacked (n : Nat) : List Con → Derivation → Option Refused := packedWith (scan n) n
/-- The same for the kernel. -/
noncomputable def checkPackedFast (n : Nat) : List Con → Derivation → Option Refused := packedWith (scanFast n) n

theorem checkPacked_eq {n : Nat} {gs : List Con} {D : Derivation} : checkPacked n gs D = check n gs D := packedWith_eq (scan_ok n)
theorem checkPackedFast_eq {n : Nat} {gs : List Con} {D : Derivation} : checkPackedFast n gs D = check n gs D := packedWith_eq (scanFast_ok n)

end Cleap.Bridge.M150Sparse
