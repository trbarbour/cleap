import Cleap.Bridge.M151Names
import Cleap.Bridge.M160Fewer

/-!
# Cleap.Bridge.M160Replay: a derivation for every "no solution" that is kept (step M160, an experiment)

doc/TASK-LEAN-AFTER-1201.md M160; doc/reports/REPORT-M160.md. Step M151 knows sometimes that rows have no solution and has no derivation to show: beside a condition on remainders, and where the names of the rows stay
while a new search on the rows of the moment finds nothing. **Here whoever is told "no solution" can have a derivation**, which step M23's check accepts for the rows of the moment. No rule of the library and no table
reads this module.

* `evidence`: **every contradiction that step M53 shows has a derivation**, also beside a condition on remainders (`beside`).
* `bring`, `bringAll`: an old row, or a tighter one, derived in at most three lines from the row that stands in its place and says as much. `graft`: a derivation about the old rows goes on after these lines.
* `Proof`: a derivation about old rows, with the places of the rows that say as much. `Proof.shown`: written for the rows of the moment, on demand. `stays`: it stays where its names would. `Proof.renew`: if the new row says
  less, the derivation may still hold for it.
* `Names`: only the old rows, enough for the search to show the contradiction again. `Names.prove`: the derivation, found again.
* `Way`: after a question, keep the derivation or only the names. `State`, `start`, `turn`: a stream of edits. There is no third state, of a contradiction without a derivation.
* **`always`: whoever asks gets a derivation exactly if "no solution" is known.** `asks_nothing`: asking doesn't change what is known at that moment. `State.sound`, `State.finds`, `State.excl_term`: as in step M142.
-/

namespace Cleap.Bridge.M160Replay

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding Holds Row
open Cleap.Bridge.AbsCases (lin2 unit)
open Cleap.Bridge.M25Box (Row Holds rowsOf)
open Cleap.Bridge.M29Range (consOf consOf_holds value)
open Cleap.Bridge.M36Even (Need)
open Cleap.Bridge.M44Scale (scale takeOutAny takeOutAny_ok)
open Cleap.Bridge.M52Norm (norm common)
open Cleap.Bridge.M53Mixed (Chain Outcome run rowsOnly rowsOnly_some)
open Cleap.Bridge.M70Before (Right Never putRow blank find_more derive_more firstWrong_of_right firstLeft_of ends_iff)
open Cleap.Bridge.M88Plan
open Cleap.Bridge.M89Stop (never never_never)
open Cleap.Bridge.M99Keep (Tighter Over replay replay_check)
open Cleap.Bridge.M109Parents (firstRow refused at_first)
open Cleap.Bridge.M114Keep (Good)
open Cleap.Bridge.M125Lazy (Edit Asked At serves shows shows_eq at_add at_put at_drop moved serves_self serves_ok)
open Cleap.Bridge.M160Fewer (inOrder mem_inOrder named_show)

variable {n limit : Nat} {order : List Nat} {rows : List Row}

/-- Every row is about the `n` unknowns. -/
def Wide (n : Nat) (rows : List Row) : Prop := ∀ r ∈ rows, r.1.length = n

instance : Decidable (Wide n rows) := inferInstanceAs (Decidable (∀ r ∈ rows, r.1.length = n))

/-- A row that comes with an edit is about the `n` unknowns. -/
def EditWide (n : Nat) : Edit → Prop
  | .add r => r.1.length = n
  | .drop _ => True
  | .put _ r => r.1.length = n

instance : (e : Edit) → Decidable (EditWide n e)
  | .add _ => inferInstanceAs (Decidable (_ = _))
  | .drop _ => inferInstanceAs (Decidable True)
  | .put _ _ => inferInstanceAs (Decidable (_ = _))

theorem Wide.on (h : Wide n rows) {e : Edit} (he : EditWide n e) : Wide n (e.on rows) := by
  cases e with
  | add r => exact fun s hs => (List.mem_append.mp hs).elim (h s) fun hs => by rw [List.mem_singleton.mp hs]; exact he
  | drop i => exact fun s hs => h s (List.mem_of_mem_eraseIdx hs)
  | put i r => exact fun s hs => (List.mem_or_eq_of_mem_set hs).elim (h s) fun e => by rw [e]; exact he

/-! ## A derivation about other rows, once these are derived -/

/-- `D`, after the lines `ls`. Where its rows are now, `env` says. -/
def graft (ls : List Line) (env : Env) (D : Derivation) : Derivation :=
  let f := move [] env ls.length
  ⟨ls ++ D.lines.map fun l => ⟨moveRule f l.how, l.says⟩, f D.last⟩

/-- **It is accepted where these lines are right and give the rows that `D` names.** Step M88 shows the same for the lines of its chain. -/
theorem graft_check {gs : List Con} {ls : List Line} {env : Env} {D : Derivation} (h1 : Right n gs ls) (h3 : Knows n gs ls [] rows env (named D))
    (h : check n (consOf rows) D = none) : check n gs (graft ls env D) = none := by
  unfold graft
  dsimp only
  have h2 : Places n [] n := .nil
  unfold check at h
  split at h
  · cases h
  · rename_i hw
    split at h
    · cases h
    · rename_i r hr
      have right : ∀ (j : Nat) (l : Line), D.lines[j]? = some l → derive n (find n (consOf rows) D.lines j) l.how = .ok l.says := fun j l hl => by
        have := wrong_none (firstWrong_none hw j l hl)
        rwa [Nat.zero_add] at this
      let f := move [] env ls.length
      let new := ls ++ D.lines.map fun l => (⟨moveRule f l.how, l.says⟩ : Line)
      have look : ∀ (b : Nat), (∀ (j : Nat) (l : Line), j < b → D.lines[j]? = some l → l.says.1.length = n) → ∀ s r, (∀ k ∈ rowOf s, k ∈ named D) →
          find n (consOf rows) D.lines b s = .ok r → r.1.length = n ∧ find n gs new (ls.length + b) (f s) = .ok r := fun b hb s r hs e => by
        cases s with
        | row k =>
          have hk := hs k (.head _)
          dsimp only [find] at e
          split at e
          · rename_i g hg
            split at e
            · rename_i hl
              cases e
              refine ⟨hl, ?_⟩
              obtain ⟨u, hu, e'⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans hg)
              cases e'
              exact find_more (Nat.le_add_right ..) (h3 k hk _ hu)
            · cases e
          · cases e
        | line j =>
          dsimp only [find] at e
          split at e
          · rename_i l hl
            split at e
            · rename_i hj
              cases e
              refine ⟨hb j l hj hl, ?_⟩
              show (match new[ls.length + j]? with | some l => _ | none => _) = _
              rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, List.getElem?_map, hl]
              exact ite_eq_left (Nat.add_lt_add_left hj _)
            · cases e
          · cases e
        | unknown j =>
          dsimp only [find] at e
          split at e
          · rename_i hj
            cases e
            exact ⟨unit_length .., ite_eq_left hj⟩
          · cases e
      have each : ∀ (b j : Nat) (l : Line), j < b → D.lines[j]? = some l →
          l.says.1.length = n ∧ derive n (find n gs new (ls.length + j)) (moveRule f l.how) = .ok l.says := fun b => by
        induction b with
        | zero => exact fun _ _ hj => absurd hj (Nat.not_lt_zero _)
        | succ b ih =>
          intro j l hj hl
          exact derive_move h2 (fun s r hs e => look j (fun j' l' hj' hl' => (ih j' l' (Nat.lt_of_lt_of_le hj' (Nat.le_of_lt_succ hj)) hl').1) s r
            (fun k hk => List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, List.mem_of_getElem? hl, hs k hk⟩)) e) (right j l hl)
      have hnew : Right n gs new := fun j l hl => by
        rcases Nat.lt_or_ge j ls.length with hj | hj
        · rw [List.getElem?_append_left hj] at hl
          exact derive_more (fun s r => find_more (Nat.le_refl _)) (h1 j l hl)
        · rw [List.getElem?_append_right hj, List.getElem?_map] at hl
          obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp hl
          have := (each _ _ l' (Nat.lt_succ_self _) hl').2
          rwa [Nat.add_sub_cancel' hj] at this
      have hlast := (look D.lines.length (fun j l hj hl => (each _ j l hj hl).1) D.last r (fun k hk => List.mem_append_right _ hk) hr).2
      unfold check
      dsimp only
      rw [firstWrong_of_right (all := new) (i := 0) fun k l hk => by rw [Nat.zero_add]; exact hnew k l hk]
      dsimp only
      have hlen : new.length = ls.length + D.lines.length := by rw [List.length_append, List.length_map]
      rw [hlen, hlast]
      exact h

/-! ## Every contradiction of step M53 has a derivation -/

theorem check_one {gs : List Con} {ls : List Line} {s : Src} {r : Row} (h1 : Right n gs ls) (h2 : find n gs ls ls.length s = .ok r) (h3 : Never r) : check n gs ⟨ls, s⟩ = none := by
  unfold check
  dsimp only
  rw [firstWrong_of_right (all := ls) (i := 0) fun k l hk => by rw [Nat.zero_add]; exact h1 k l hk]
  dsimp only
  rw [h2]
  dsimp only
  rw [ends_iff.mpr h3]; rfl

theorem find_row {gs : List Row} {ls : List Line} {b k : Nat} {r : Row} (h : gs[k]? = some r) (hl : r.1.length = n) : find n (consOf gs) ls b (.row k) = .ok r := by
  dsimp only [find]
  rw [show (consOf gs)[k]? = some ⟨0, r.1, r.2⟩ from (List.getElem?_map ..).trans (by rw [h]; rfl)]
  exact ite_eq_left hl

/-- One of the last rows can't hold. -/
theorem last_check {out : List Row} {k : Nat} (hw : Wide n out) (h : firstRow out = some k) : check n (consOf out) ⟨[], .row k⟩ = none := by
  obtain ⟨r, hr, hn⟩ := at_first h
  exact check_one nofun (find_row hr (hw r (List.mem_of_getElem? hr))) (never_never.mp hn)

/-- **For a row beside a condition on remainders**: the last link has left it, so it follows from one or two rows by the recipe of step M88. -/
def beside (d i k : Nat) (out : List Row) : Derivation := match pick (made d i out) k with
  | some p => let (ls, s) := writeOne [] d i [] [] p; ⟨ls, s⟩
  | none => ⟨[], .row 0⟩

theorem beside_check {m i k : Nat} {out : List Row} {l : M44Scale.Left} (hw : Wide m out) (ok : takeOutAny m i out = .ok l) (h : l.needs.findIdx? refused = some k) :
    check m (consOf out) (beside l.magnitude i k out) = none := by
  obtain ⟨q, hq, hn⟩ := at_first h
  cases q with
  | parity _ _ => cases hn
  | row s =>
    have hi := (takeOutAny_ok ok).2.1
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [← made_needs ok, List.getElem?_map] at hq
    obtain ⟨⟨rc, q⟩, h4, h5⟩ := Option.map_eq_some_iff.mp hq
    cases h5
    unfold beside
    have hp : pick (made l.magnitude i out) k = some ⟨k, rc, s⟩ := by unfold pick; rw [h4]
    rw [hp]
    dsimp only
    obtain ⟨-, h1, h2⟩ := writeOne_ok (n := m + 1) (gs := consOf out) (ls := []) (env := []) (p := ⟨k, rc, s⟩) (d := l.magnitude) nofun .nil (Nat.le_of_lt_succ hi) hw
      (made_gives hw ok (List.mem_of_getElem? h4)) fun k _ r hr => find_row hr (hw r (List.mem_of_getElem? hr))
    exact check_one h1 h2 (M70Before.Never.putRow (never_never.mp hn))

/-- The rows after a chain have the right length. -/
theorem out_wide : ∀ {n m : Nat} {rows out : List Row} (_ : Chain n rows m out), Wide n rows → Wide m out
  | _, _, _, _, .done, h => h
  | _, _, _, _, .take _ _ ok hs rest, h => out_wide rest (next_length h ok hs)

/-- The derivation about the last rows. -/
def closing (o : Outcome n rows) : Derivation := match firstRow o.out with
  | some k => ⟨[], .row k⟩
  | none => match o.fin with
    | .residual _ i l _ _ => beside l.magnitude i ((l.needs.findIdx? refused).getD 0) o.out
    | _ => ⟨[], .row 0⟩

theorem closing_check {o : Outcome n rows} (hw : Wide n rows) (h : shows o = true) : check o.m (consOf o.out) (closing o) = none := by
  have ho := out_wide o.chain hw
  unfold shows at h
  unfold closing
  cases hf : firstRow o.out with
  | some k => exact last_check ho hf
  | none =>
    rw [hf] at h
    dsimp only
    split at h
    · rename_i at_ i l ok why he
      rw [he]
      dsimp only
      cases hk : l.needs.findIdx? refused with
      | some k => exact beside_check ho ok hk
      | none => rw [hk] at h; cases h
    · cases h

/-- **Every contradiction that step M53 shows has a derivation about the original rows**, also where it stands beside a condition on remainders. -/
def evidence (o : Outcome n rows) (hw : Wide n rows) (h : shows o = true) : Good n rows :=
  ⟨translate true o.chain (closing o), M142Edits.translate_rows (M142Edits.rowsOf_cons rows) (fun g hg => by obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg; exact hw r hr) o.chain (closing_check hw h)⟩


/-! ## An old row, derived from the one that stands in its place -/

/-- What has to be taken away from the unknowns, from number `j` on. -/
def slack : Nat → List Int → List (Int × Src)
  | _, [] => []
  | j, d :: ds => if d = 0 then slack (j + 1) ds else (d, .unknown j) :: slack (j + 1) ds

theorem minus_unit (d : Int) : ∀ {j : Nat} {ts : List Int} {n : Nat}, j + 1 + ts.length = n → lin2 d (unit n j (-1)) 1 (List.replicate (j + 1) 0 ++ ts) = List.replicate j 0 ++ -d :: ts
  | 0, ts, n, h => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    show (d * -1 + 1 * 0) :: lin2 d (List.replicate n 0) 1 ts = -d :: ts
    rw [M70Before.lin2_zero_left d (by omega)]
    exact congrArg (· :: ts) (by omega)
  | j + 1, ts, n, h => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    show (d * 0 + 1 * 0) :: lin2 d (unit n j (-1)) 1 (List.replicate (j + 1) 0 ++ ts) = 0 :: (List.replicate j 0 ++ -d :: ts)
    rw [minus_unit d (by omega)]
    exact congrArg (· :: _) (by omega)

theorem replicate_snoc {α : Type} (x : α) : ∀ (j : Nat) (ts : List α), List.replicate j x ++ x :: ts = List.replicate (j + 1) x ++ ts
  | 0, _ => rfl
  | j + 1, ts => congrArg (x :: ·) (replicate_snoc x j ts)

theorem slack_total {look : Src → Except Why Row} (hl : ∀ j, j < n → look (.unknown j) = .ok (unit n j (-1), 0)) : ∀ {ds : List Int} {j : Nat}, j + ds.length = n → (∀ d ∈ ds, 0 ≤ d) →
    total n look (slack j ds) = .ok (List.replicate j 0 ++ ds.map (- ·), 0)
  | [], j, h, _ => by cases (show j = n from h); rw [List.map_nil, List.append_nil]; rfl
  | d :: ds, j, h, hd => by
    have hj : j + 1 + ds.length = n := by rw [← h, List.length_cons]; omega
    have ih := slack_total hl (j := j + 1) hj fun e he => hd e (.tail _ he)
    unfold slack
    split
    · rename_i h0
      rw [ih, List.map_cons, h0, Int.neg_zero, replicate_snoc]
    · unfold total
      rw [ite_eq_right (Int.not_lt.mpr (hd d (.head _))), hl j (by omega), ih]
      show Except.ok (lin2 d (unit n j (-1)) 1 (List.replicate (j + 1) 0 ++ ds.map (- ·)), d * 0 + (0 : Int)) = _
      rw [minus_unit d (by rw [List.length_map]; exact hj), Int.mul_zero]; rfl

/-- `a` times a row less `b` times another one, in each coefficient. -/
def gaps (a b : Nat) (q r : List Int) : List Int := List.zipWith (fun x y => (a : Int) * x - b * y) q r

theorem gaps_nonneg {a b : Nat} : ∀ {q r : List Int}, (∀ i, (b : Int) * cAt r i ≤ a * cAt q i) → ∀ d ∈ gaps a b q r, 0 ≤ d
  | [], _, _, _, h => nomatch h
  | _ :: _, [], _, _, h => nomatch h
  | x :: q, y :: r, h, d, hd => by
    rcases List.mem_cons.mp (show d ∈ _ :: gaps a b q r from hd) with rfl | hd
    · exact Int.sub_nonneg_of_le (show (b : Int) * y ≤ a * x from h 0)
    · exact gaps_nonneg (fun i => h (i + 1)) d hd

theorem gaps_sum {a b : Nat} : ∀ {q r : List Int}, q.length = r.length → lin2 a q 1 ((gaps a b q r).map (- ·)) = r.map ((b : Int) * ·)
  | [], [], _ => rfl
  | x :: q, y :: r, h => by
    show ((a : Int) * x + 1 * -(a * x - b * y)) :: lin2 a q 1 ((gaps a b q r).map (- ·)) = (b * y) :: r.map ((b : Int) * ·)
    rw [gaps_sum (Nat.succ.inj h)]
    exact congrArg (· :: _) (by omega)

instance {r s : Row} : Decidable (Tighter r s) := inferInstanceAs (Decidable (s.1 = r.1 ∧ r.2 ≤ s.2))

/-- **From the row `s`, which stands at `p`, to the old row `r`**, or a tighter one, after the lines `ls`: the lines, where the row is, and what it says. `s` is divided by its common divisor, multiplied, made weaker in
single unknowns, and divided again. -/
def bring (p : Nat) (s r : Row) (ls : List Line) : List Line × Src × Row :=
  if Tighter r s then (ls, .row p, s) else
  let q := norm s
  let (ls, src) := if q = s then (ls, .row p) else (ls ++ [⟨.div (common s.1) (.row p), q⟩], .line ls.length)
  if Tighter r q then (ls, src, q) else
  let t := M78Compare.factor q r
  let m : Row := (r.1.map ((t.2 : Int) * ·), t.1 * q.2)
  let ls' := ls ++ [⟨.sum ((t.1, src) :: slack 0 (gaps t.1 t.2 q.1 r.1)), m⟩]
  if t.2 = 1 then (ls', .line ls.length, m) else (ls' ++ [⟨.div t.2 (.line ls.length), divide t.2 m⟩], .line ls'.length, divide t.2 m)

/-- What `bring` gives. -/
def Brings (n : Nat) (gs : List Con) (ls : List Line) (r : Row) (x : List Line × Src × Row) : Prop :=
  (∃ more, x.1 = ls ++ more) ∧ Right n gs x.1 ∧ find n gs x.1 x.1.length x.2.1 = .ok x.2.2 ∧ Tighter r x.2.2

theorem tight_scaled {b : Nat} (hb : 0 < b) {r : Row} {k : Int} (h : (b : Int) * r.2 ≤ k) : Tighter r (divide b (r.1.map ((b : Int) * ·), k)) := by
  have hb' : (0 : Int) < b := Int.natCast_pos.mpr hb
  constructor
  · show (r.1.map _).map _ = r.1
    rw [List.map_map]
    exact (List.map_congr_left fun c _ => Int.mul_ediv_cancel_left c (Int.ne_of_gt hb')).trans (List.map_id _)
  · show r.2 ≤ -(-k / (b : Int))
    have h1 : -k / (b : Int) ≤ (b : Int) * -r.2 / b := Int.ediv_le_ediv hb' (by rw [Int.mul_neg]; omega)
    rw [Int.mul_ediv_cancel_left _ (Int.ne_of_gt hb')] at h1
    omega

theorem never_impossible {s : Row} (h : M78Compare.impossible s = true) : never s = true := by
  unfold M78Compare.impossible at h
  unfold never
  rw [Bool.and_comm]; exact h

/-- **What serves can be derived**, unless it can't hold itself. -/
theorem bring_ok {p : Nat} {s r : Row} {ls : List Line} (hs : rows[p]? = some s) (hw : s.1.length = n) (hr : r.1.length = n) (h : serves s r = true) (hn : never s = false)
    (hls : Right n (consOf rows) ls) : Brings n (consOf rows) ls r (bring p s r ls) := by
  unfold bring
  split
  · rename_i ht; exact ⟨⟨[], (List.append_nil _).symm⟩, hls, find_row hs hw, ht⟩
  rename_i ht
  have hc : M78Compare.covers (norm s) r = true := (Bool.or_eq_true .. ▸ h).resolve_left fun e => ht (of_decide_eq_true e ▸ .refl _)
  have hf : 0 < (M78Compare.factor (norm s) r).2 ∧ M78Compare.fits (M78Compare.factor (norm s) r).1 (M78Compare.factor (norm s) r).2 (norm s) r = true := by
    unfold M78Compare.covers at hc
    rcases Bool.or_eq_true .. ▸ hc with hc | hc
    · have := never_impossible hc
      rw [M89Stop.never_norm, hn] at this; cases this
    · have hc := Bool.and_eq_true_iff.mp hc
      exact ⟨of_decide_eq_true hc.1, hc.2⟩
  have hq : (norm s).1.length = n := (M52Norm.norm_length s).trans hw
  -- the divided row
  have first : ∀ x : List Line × Src, x = (if norm s = s then (ls, .row p) else (ls ++ [⟨.div (common s.1) (.row p), norm s⟩], .line ls.length)) →
      (∃ more, x.1 = ls ++ more) ∧ Right n (consOf rows) x.1 ∧ find n (consOf rows) x.1 x.1.length x.2 = .ok (norm s) := by
    rintro x rfl
    split
    · rename_i e; exact ⟨⟨[], (List.append_nil _).symm⟩, hls, by rw [e]; exact find_row hs hw⟩
    · rename_i e
      have h0 : common s.1 ≠ 0 := fun h0 => e (ite_eq_left h0)
      have hd : derive n (find n (consOf rows) ls ls.length) (.div (common s.1) (.row p)) = .ok (norm s) := by
        dsimp only [derive]
        rw [ite_eq_right h0, find_row hs hw]
        dsimp only
        rw [firstLeft_of fun c hc => M52Norm.common_emod hc]
        dsimp only
        unfold norm
        rw [ite_eq_right h0]
      obtain ⟨h1, h2⟩ := hls.push hd
      exact ⟨⟨_, rfl⟩, h1, h2⟩
  dsimp only
  have first := first _ rfl
  revert first
  generalize (if norm s = s then (ls, Src.row p) else (ls ++ [⟨.div (common s.1) (.row p), norm s⟩], .line ls.length)) = x
  obtain ⟨ls1, src⟩ := x
  rintro ⟨⟨m1, e1⟩, r1, f1⟩
  dsimp only at e1 r1 f1 ⊢
  split
  · rename_i ht; exact ⟨⟨m1, e1⟩, r1, f1, ht⟩
  obtain ⟨hp, hf⟩ := hf
  generalize M78Compare.factor (norm s) r = t at hp hf ⊢
  obtain ⟨a, b⟩ := t
  obtain ⟨g1, g2⟩ := M78Compare.fits_iff.mp hf
  dsimp only at hp g1 g2 ⊢
  have hlen : (gaps a b (norm s).1 r.1).length = n := by unfold gaps; rw [List.length_zipWith, hq, hr, Nat.min_self]
  have hsum : derive n (find n (consOf rows) ls1 ls1.length) (.sum ((a, src) :: slack 0 (gaps a b (norm s).1 r.1))) = .ok (r.1.map ((b : Int) * ·), a * (norm s).2) := by
    show total n _ _ = _
    unfold total
    rw [ite_eq_right (Int.not_lt.mpr (Int.natCast_nonneg a)), f1, slack_total (fun j hj => ite_eq_left hj) (by rw [hlen]; exact Nat.zero_add n) (gaps_nonneg g1)]
    show Except.ok (lin2 a (norm s).1 1 ((gaps a b (norm s).1 r.1).map (- ·)), (a : Int) * (norm s).2 + 0) = _
    rw [gaps_sum (hq.trans hr.symm), Int.add_zero]
  obtain ⟨r2, f2⟩ := r1.push hsum
  split
  · rename_i hb
    subst hb
    refine ⟨⟨_, by rw [e1, List.append_assoc]⟩, r2, f2, ?_, by have := g2; rwa [show ((1 : Nat) : Int) * r.2 = r.2 from Int.one_mul _] at this⟩
    exact (List.map_congr_left fun c _ => Int.one_mul c).trans (List.map_id _)
  · have hd : derive n (find n (consOf rows) (ls1 ++ [(⟨.sum ((a, src) :: slack 0 (gaps a b (norm s).1 r.1)), (r.1.map ((b : Int) * ·), a * (norm s).2)⟩ : Line)])
        (ls1 ++ [(⟨.sum ((a, src) :: slack 0 (gaps a b (norm s).1 r.1)), (r.1.map ((b : Int) * ·), a * (norm s).2)⟩ : Line)]).length) (.div b (.line ls1.length)) =
          .ok (divide b (r.1.map ((b : Int) * ·), a * (norm s).2)) := by
      dsimp only [derive]
      rw [ite_eq_right (Nat.ne_of_gt hp), f2]
      dsimp only
      rw [firstLeft_of fun c hc => by obtain ⟨c', -, rfl⟩ := List.mem_map.mp hc; exact Int.emod_eq_zero_of_dvd (Int.dvd_mul_right ..)]
    obtain ⟨r3, f3⟩ := r2.push hd
    exact ⟨⟨m1 ++ _, by rw [e1, List.append_assoc, List.append_assoc]⟩, r3, f3, tight_scaled hp g2⟩

/-- All old rows, the first with number `k`. With the lines, where each row is, and what it says. -/
def bringAll (rows : List Row) : Nat → List (Nat × Row) → List Line → List Line × Env × List Row
  | _, [], ls => (ls, [], [])
  | k, (p, r) :: ps, ls =>
    let (ls, src, s) := bring p ((rows[p]?).getD ([], 0)) r ls
    let (ls, env, now) := bringAll rows (k + 1) ps ls
    (ls, (k, src) :: env, s :: now)

theorem bringAll_ok (hw : Wide n rows) (hn : ∀ r ∈ rows, never r = false) : ∀ {ps : List (Nat × Row)} {k : Nat} {ls : List Line}, (∀ p ∈ ps, At rows p.1 p.2 ∧ p.2.1.length = n) →
    Right n (consOf rows) ls → (∃ more, (bringAll rows k ps ls).1 = ls ++ more) ∧ Right n (consOf rows) (bringAll rows k ps ls).1 ∧ (bringAll rows k ps ls).2.2.length = ps.length ∧
      ∀ j p r, ps[j]? = some (p, r) → ∃ s, (bringAll rows k ps ls).2.2[j]? = some s ∧ Tighter r s ∧
        find n (consOf rows) (bringAll rows k ps ls).1 (bringAll rows k ps ls).1.length (srcAt (bringAll rows k ps ls).2.1 (k + j)) = .ok s
  | [], _, ls, _, hls => ⟨⟨[], (List.append_nil _).symm⟩, hls, rfl, nofun⟩
  | (p, r) :: ps, k, ls, h, hls => by
    obtain ⟨⟨s, hs, hv⟩, hr⟩ := h _ (.head _)
    have hm := List.mem_of_getElem? hs
    unfold bringAll
    rw [hs, Option.getD_some]
    obtain ⟨⟨m1, e1⟩, h1, f1, t1⟩ := bring_ok hs (hw s hm) hr hv (hn s hm) hls
    revert e1 h1 f1 t1
    generalize bring p s r ls = x
    obtain ⟨ls1, src, s'⟩ := x
    intro e1 h1 f1 t1
    dsimp only at e1 h1 f1 t1 ⊢
    obtain ⟨⟨m2, e2⟩, h2, l2, f2⟩ := bringAll_ok hw hn (k := k + 1) (fun p hp => h p (.tail _ hp)) h1
    refine ⟨⟨m1 ++ m2, by rw [e2, e1, List.append_assoc]⟩, h2, congrArg (· + 1) l2, fun j p' r' hj => ?_⟩
    cases j with
    | zero =>
      cases hj
      refine ⟨s', rfl, t1, ?_⟩
      unfold srcAt
      rw [ite_eq_left (show k = k + 0 from rfl), e2]
      exact find_append f1
    | succ j =>
      obtain ⟨s2, h3, h4, h5⟩ := f2 j p' r' hj
      refine ⟨s2, h3, h4, ?_⟩
      unfold srcAt
      rw [ite_eq_right (by omega), show k + (j + 1) = k + 1 + j by omega]
      exact h5

/-! ## A derivation that is kept -/

/-- **A derivation about old rows, and at which places there are rows now that say as much**, by the comparison of step M105. So it is evidence and names in one. -/
structure Proof (n : Nat) (rows : List Row) where
  needed : List (Nat × Row)
  how : Derivation
  ok : check n (consOf (needed.map (·.2))) how = none
  wide : ∀ p ∈ needed, p.2.1.length = n
  served : ∀ p ∈ needed, At rows p.1 p.2

/-- **The names.** -/
def Proof.names (p : Proof n rows) : Asked n rows where
  needed := p.needed
  empty := fun z _ h => check_sound p.ok (y := z) (consOf_holds.mpr h)
  served := p.served

theorem Proof.excl (p : Proof n rows) : ∀ z : List Nat, z.length = n → ¬ Holds rows z := p.names.excl

/-- The derivation about the rows of the moment. -/
def Proof.write (p : Proof n rows) : Derivation := match firstRow rows with
  | some k => ⟨[], .row k⟩
  | none =>
    let (ls, env, now) := bringAll rows 0 p.needed []
    graft ls env (replay n (consOf now) id p.how)

theorem Proof.write_check (p : Proof n rows) (hw : Wide n rows) : check n (consOf rows) p.write = none := by
  unfold Proof.write
  cases hf : firstRow rows with
  | some k => exact last_check hw hf
  | none =>
    obtain ⟨-, h1, h2, h3⟩ := bringAll_ok (k := 0) (ls := []) hw (M109Parents.first_none hf) (fun q hq => ⟨p.served q hq, p.wide q hq⟩) nofun
    revert h1 h2 h3
    dsimp only
    generalize bringAll rows 0 p.needed [] = x
    obtain ⟨ls, env, now⟩ := x
    intro h1 h2 h3
    dsimp only at h1 h2 h3 ⊢
    refine graft_check (rows := now) h1 (fun k _ r hr => ?_) (replay_check p.ok fun i _ c hc => ?_)
    · have hk : k < p.needed.length := h2 ▸ (List.getElem?_eq_some_iff.mp hr).1
      obtain ⟨s, h4, -, h5⟩ := h3 k _ _ (List.getElem?_eq_getElem hk)
      rw [Nat.zero_add] at h5
      rw [h4] at hr
      cases hr; exact h5
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp ((M142Edits.cons_at ..).symm.trans hc)
      rw [List.getElem?_map] at hr
      obtain ⟨⟨q, r⟩, hq, rfl⟩ := Option.map_eq_some_iff.mp hr
      obtain ⟨s, h4, h5, -⟩ := h3 i q r hq
      exact ⟨⟨0, s.1, s.2⟩, (M142Edits.cons_at ..).trans (congrArg (Option.map fun r : Row => (⟨0, r.1, r.2⟩ : Con)) h4), h5⟩

/-- **There is always one to show.** -/
def Proof.shown (p : Proof n rows) (hw : Wide n rows) : Good n rows := ⟨p.write, p.write_check hw⟩

/-- **From an accepted derivation, only the rows that it names**, once each. `look` has their places and what they say. -/
def Proof.of {base : List Row} (g : Good n base) (look : Nat → Nat × Row) (h : ∀ (k : Nat) (r : Row), base[k]? = some r → (look k).2 = r ∧ r.1.length = n ∧ At rows (look k).1 r) : Proof n rows :=
  let ks := distinct (named g.1)
  have at_ : ∀ k ∈ named g.1, ∃ r, base[k]? = some r := fun k hk => by
    have := M99Keep.named_row g.2 hk
    unfold consOf at this
    rw [List.length_map] at this
    exact ⟨_, List.getElem?_eq_getElem this⟩
  have mem : ∀ p ∈ ks.map look, p.2.1.length = n ∧ At rows p.1 p.2 := fun p hp => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
    obtain ⟨r, hr⟩ := at_ k (mem_distinct.mp hk)
    obtain ⟨h1, h2, h3⟩ := h k r hr
    rw [h1]; exact ⟨h2, h3⟩
  { needed := ks.map look
    how := replay n (consOf ((ks.map look).map (·.2))) (ks.idxOf ·) g.1
    ok := replay_check g.2 fun i hi c hc => by
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp ((M142Edits.cons_at ..).symm.trans hc)
      refine ⟨⟨0, r.1, r.2⟩, ?_, .refl _⟩
      rw [M142Edits.cons_at, List.map_map, M99Keep.map_idxOf (mem_distinct.mpr hi)]
      exact congrArg (fun r : Row => some (⟨0, r.1, r.2⟩ : Con)) (h i r hr).1
    wide := fun p hp => (mem p hp).1
    served := fun p hp => (mem p hp).2 }

/-! ### An edit -/

/-- The old derivation about other rows, if the check accepts it. -/
def Proof.about (p : Proof n rows) (needed : List (Nat × Row)) (rows' : List Row) (wide : ∀ p ∈ needed, p.2.1.length = n) (served : ∀ p ∈ needed, At rows' p.1 p.2) : Option (Proof n rows') :=
  let gs := consOf (needed.map (·.2))
  let D := replay n gs id p.how
  if h : check n gs D = none then some ⟨needed, D, h, wide, served⟩ else none

/-- The row that stands at the place now. -/
def current (rows : List Row) (p : Nat × Row) : Nat × Row := (p.1, (rows[p.1]?).getD p.2)

theorem current_ok (hw : Wide n rows) {ps : List (Nat × Row)} (h : ∀ p ∈ ps, p.1 < rows.length) : ∀ q ∈ ps.map (current rows), q.2.1.length = n ∧ At rows q.1 q.2 := fun q hq => by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  have hr := List.getElem?_eq_getElem (h p hp)
  unfold current
  rw [hr, Option.getD_some]
  exact ⟨hw _ (List.getElem_mem _), _, hr, serves_self _⟩

/-- **The derivation with the new row in place of the one it no longer serves**, and the other old rows. If that isn't accepted, with all rows as they are now. -/
def Proof.renew (p : Proof n rows) (i : Nat) (r : Row) (hw : Wide n (rows.set i r)) : Option (Proof n (rows.set i r)) :=
  have lt : ∀ q ∈ p.needed, q.1 < (rows.set i r).length := fun q hq => by
    obtain ⟨s, hs, -⟩ := p.served q hq
    rw [List.length_set]; exact (List.getElem?_eq_some_iff.mp hs).1
  have one : ∀ q ∈ p.needed.map (fun q => if q.1 = i then (i, r) else q), q.2.1.length = n ∧ At (rows.set i r) q.1 q.2 := fun q hq => by
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    split
    · rename_i e
      have := lt q' hq'
      rw [e, List.length_set] at this
      have hr : (rows.set i r)[i]? = some r := List.getElem?_set_self this
      exact ⟨hw r (List.mem_of_getElem? hr), r, hr, serves_self r⟩
    · rename_i e; exact ⟨p.wide q' hq', at_put (p.served q' hq') fun e' => absurd e' e⟩
  match p.about _ (rows.set i r) (fun q hq => (one q hq).1) fun q hq => (one q hq).2 with
  | some p => some p
  | none => p.about _ (rows.set i r) (fun q hq => (current_ok hw lt q hq).1) fun q hq => (current_ok hw lt q hq).2

/-- **After an edit.** Nothing is worked out as long as the rows still serve. If a named row goes, the derivation is lost. -/
def Proof.turn (p : Proof n rows) : (e : Edit) → Wide n (e.on rows) → Option (Proof n (e.on rows))
  | .add r, _ => some ⟨p.needed, p.how, p.ok, p.wide, fun q hq => at_add (p.served q hq) r⟩
  | .put i r, hw => if h : ∀ q ∈ p.needed, q.1 = i → serves r q.2 = true then some ⟨p.needed, p.how, p.ok, p.wide, fun q hq => at_put (p.served q hq) (h q hq)⟩ else p.renew i r hw
  | .drop i, _ => if h : ∀ q ∈ p.needed, q.1 ≠ i then some ⟨p.needed.map fun q => (moved i q.1, q.2), p.how, by rw [List.map_map]; exact p.ok,
      fun q hq => by obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq; exact p.wide q' hq', fun q hq => by obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq; exact at_drop (p.served q' hq') (h q' hq')⟩ else none

/-- **Where the names stay, the derivation stays.** -/
theorem stays (p : Proof n rows) (e : Edit) (hw : Wide n (e.on rows)) (h : (p.names.turn e).isSome = true) : (p.turn e hw).isSome = true := by
  cases e with
  | add r => rfl
  | put i r =>
    unfold Asked.turn at h
    dsimp only at h
    split at h
    · rename_i hs; exact (congrArg Option.isSome (dite_eq_left hs) :)
    · cases h
  | drop i =>
    unfold Asked.turn at h
    dsimp only at h
    split at h
    · rename_i hs; exact (congrArg Option.isSome (dite_eq_left hs) :)
    · cases h

/-! ## Names that can be replayed -/

/-- **The old rows behind a contradiction, on which the search shows it again**, and at which places there are rows now that say as much. -/
structure Names (limit n : Nat) (order : List Nat) (rows : List Row) where
  needed : List (Nat × Row)
  finds : shows (run limit n order (needed.map (·.2))) = true
  wide : ∀ p ∈ needed, p.2.1.length = n
  served : ∀ p ∈ needed, At rows p.1 p.2

/-- **The names of an outcome that shows a contradiction.** By `named_show` nothing has to be run for the proof. -/
def Names.of (o : Outcome n rows) (he : o = run limit n order rows) (h : shows o = true) (hw : Wide n rows) : Names limit n order rows :=
  let s := (M109Parents.support o).get (shows_eq o ▸ h)
  { needed := inOrder rows s.named
    finds := named_show (s := s) (by rw [← he]; exact (Option.some_get _).symm)
    wide := fun p hp => hw _ (List.mem_of_getElem? (mem_inOrder.mp hp).1)
    served := fun p hp => ⟨p.2, (mem_inOrder.mp hp).1, serves_self _⟩ }

/-- **The derivation, found again by the search on the old rows alone.** It is always there. -/
def Names.prove (a : Names limit n order rows) : Proof n rows :=
  .of (evidence (run limit n order (a.needed.map (·.2))) (fun r hr => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr; exact a.wide p hp) a.finds) (fun k => (a.needed[k]?).getD (0, ([], 0))) fun k r hr => by
    rw [List.getElem?_map] at hr
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hr
    rw [hp]
    exact ⟨rfl, a.wide p (List.mem_of_getElem? hp), a.served p (List.mem_of_getElem? hp)⟩

theorem Names.excl (a : Names limit n order rows) : ∀ z : List Nat, z.length = n → ¬ Holds rows z := a.prove.excl

def Names.turn (a : Names limit n order rows) : (e : Edit) → Option (Names limit n order (e.on rows))
  | .add r => some ⟨a.needed, a.finds, a.wide, fun p hp => at_add (a.served p hp) r⟩
  | .put i r => if h : ∀ p ∈ a.needed, p.1 = i → serves r p.2 = true then some ⟨a.needed, a.finds, a.wide, fun p hp => at_put (a.served p hp) (h p hp)⟩ else none
  | .drop i => if h : ∀ p ∈ a.needed, p.1 ≠ i then some ⟨a.needed.map fun p => (moved i p.1, p.2), by rw [List.map_map]; exact a.finds,
      fun q hq => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact a.wide p hp, fun q hq => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact at_drop (a.served p hp) (h p hp)⟩ else none

/-- The derivation of an outcome that is at hand. -/
def first (o : Outcome n rows) (h : shows o = true) (hw : Wide n rows) : Proof n rows :=
  .of (evidence o hw h) (fun k => (k, (rows[k]?).getD ([], 0))) fun k r hr => by
    rw [hr]; exact ⟨rfl, hw r (List.mem_of_getElem? hr), r, hr, serves_self r⟩

/-! ## A stream -/

/-- What stays of a derivation that someone has asked for. -/
inductive Way where
  /-- The derivation. -/
  | kept
  /-- Only the names. It is found again for each question. -/
  | rebuilt
  deriving DecidableEq, Repr

/-- **What is known.** Both kinds of evidence can be replayed. -/
inductive State (limit n : Nat) (order : List Nat) (rows : List Row) where
  | quiet (h : shows (run limit n order rows) = false)
  | names (a : Names limit n order rows)
  | proof (p : Proof n rows)

/-- "No solution" is known. -/
def State.gone : State limit n order rows → Bool
  | .quiet _ => false
  | _ => true

abbrev Reply (limit n : Nat) (order : List Nat) (rows : List Row) : Type := State limit n order rows × Option (Good n rows)

/-- **A run on all rows.** `wanted` says if someone asks for a derivation now. -/
def start (way : Way) (wanted : Bool) (limit n : Nat) (order : List Nat) (rows : List Row) (hw : Wide n rows) : Reply limit n order rows :=
  let o := run limit n order rows
  if h : shows o = true then
    if wanted then
      let p := first o h hw
      (match way with
        | .kept => .proof p
        | .rebuilt => .names (.of o rfl h hw), some (p.shown hw))
    else (.names (.of o rfl h hw), none)
  else (.quiet (Bool.eq_false_iff.mpr h), none)

/-- **An answer to the one who asks.** -/
def State.ask (way : Way) (hw : Wide n rows) : State limit n order rows → Reply limit n order rows
  | .quiet h => (.quiet h, none)
  | .proof p => (.proof p, some (p.shown hw))
  | .names a =>
    let p := a.prove
    (match way with
      | .kept => .proof p
      | .rebuilt => .names a, some (p.shown hw))

/-- What stays after an edit. If nothing does, that is said by `none`. -/
def State.turn (e : Edit) (hw : Wide n (e.on rows)) : State limit n order rows → Option (State limit n order (e.on rows))
  | .quiet _ => none
  | .names a => (a.turn e).map .names
  | .proof p => (p.turn e hw).map .proof

/-- **After an edit.** Where nothing stays, there is a new run. -/
def turn (way : Way) (wanted : Bool) (e : Edit) (hw : Wide n (e.on rows)) (st : State limit n order rows) : Reply limit n order (e.on rows) := match st.turn e hw with
  | some st => if wanted then st.ask way hw else (st, none)
  | none => start way wanted limit n order (e.on rows) hw

/-! ## What the reply says -/

/-- **"No solution" is true.** -/
theorem State.sound {st : State limit n order rows} (h : st.gone = true) (z : List Nat) (hl : z.length = n) : ¬ Holds rows z := by
  cases st with
  | quiet _ => cases h
  | names a => exact a.excl z hl
  | proof p => exact p.excl z hl

/-- **Nothing is missed that a new run finds.** -/
theorem State.finds (st : State limit n order rows) (h : shows (run limit n order rows) = true) : st.gone = true := by
  cases st with
  | quiet h' => rw [h] at h'; cases h'
  | names _ => rfl
  | proof _ => rfl

theorem State.ask_shows (way : Way) (hw : Wide n rows) (st : State limit n order rows) : (st.ask way hw).2.isSome = st.gone ∧ (st.ask way hw).1.gone = st.gone := by
  cases st with
  | quiet _ => exact ⟨rfl, rfl⟩
  | proof _ => exact ⟨rfl, rfl⟩
  | names _ => cases way <;> exact ⟨rfl, rfl⟩

theorem start_shows (way : Way) (hw : Wide n rows) : (start way true limit n order rows hw).2.isSome = (start way true limit n order rows hw).1.gone := by
  unfold start
  dsimp only
  split
  · cases way <;> rfl
  · rfl

/-- **Whoever asks and is told that there is no solution gets a derivation**, after any edit, in both ways. There is none without that. -/
theorem always (way : Way) (e : Edit) (hw : Wide n (e.on rows)) (st : State limit n order rows) : (turn way true e hw st).2.isSome = (turn way true e hw st).1.gone := by
  unfold turn
  split
  · rename_i st' _; exact (st'.ask_shows way hw).1.trans (st'.ask_shows way hw).2.symm
  · exact start_shows way hw

theorem start_gone (way : Way) (wanted : Bool) (hw : Wide n rows) : (start way wanted limit n order rows hw).1.gone = shows (run limit n order rows) := by
  unfold start
  dsimp only
  split
  · rename_i h
    rw [h]
    cases wanted <;> cases way <;> rfl
  · rename_i h; exact (Bool.eq_false_iff.mpr h).symm

/-- **To ask changes nothing of what is known at that moment.** -/
theorem asks_nothing (way : Way) (e : Edit) (hw : Wide n (e.on rows)) (st : State limit n order rows) : (turn way true e hw st).1.gone = (turn way false e hw st).1.gone := by
  unfold turn
  split
  · rename_i st' _; exact (st'.ask_shows way hw).2
  · exact (start_gone way true hw).trans (start_gone way false hw).symm

section Request

open Cleap.Source (Ctx Ty Tm Env)
open Cleap.Bridge.SumFibre (numIx)

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a}

/-- The rows of a term are about its unknowns. -/
theorem term_wide : Wide (system (numIx ρ) 0 e).1 (rowsOf (system (numIx ρ) 0 e).2) := fun r hr => by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
  exact system_length g hg

/-- **The term has no total value.** -/
theorem State.excl_term {st : State limit (system (numIx ρ) 0 e).1 order (rowsOf (system (numIx ρ) 0 e).2)} (h : st.gone = true) : Cleap.Bridge.AbsRules.Excl ρ e :=
  M89Stop.excl_of_rows (st.sound h)

end Request

end Cleap.Bridge.M160Replay
