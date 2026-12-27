import Cleap.Bridge.M99Keep
import Cleap.Bridge.M101Prune
import Cleap.Bridge.M105Carry

/-!
# Cleap.Bridge.M114Keep: what to keep of "no solution" while a system changes (step M114, an experiment)

doc/TASK-LEAN-AFTER-928.md M114; doc/reports/REPORT-M114.md. Step M105 keeps the names of the rows that step M89's evidence uses. Step M99 keeps a derivation of step M23. **Here one stream
can keep either of them**, so that they can be compared. No rule of the library, no table and no finder reads this module.

* `write`: step M89's evidence as a derivation about the original rows, line by line. **`write_check`: step M23's check accepts it.**
* `admit`: a derivation from outside is checked as it is, before anything is left out of it. **What it returns otherwise is the original refusal.** `Kept.small`: without the lines and the
  rows that aren't used.
* `verdict`: **where the rows are found again, an edit can make only the end wrong, and only because it holds now.** `small_verdict`: `compact` has the same end with the same number.
* `Keeper`: evidence for the rows of a moment, and what becomes of it when they change. `parents`: step M105's. `whole`, `small`: a derivation. `again?`: a derivation from the parents.
* `Held`: step M105's stream with any keeper. `Held.sound`: "no solution" is always true.
-/

namespace Cleap.Bridge.M114Keep

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding Holds
open Cleap.Bridge.AbsCases (lin2 unit)
open Cleap.Bridge.M25Box (Holds rowsOf)
open Cleap.Bridge.M29Range (without Parts split meet consOf consOf_holds length_without)
open Cleap.Bridge.M52Norm (Cleaner norm)
open Cleap.Bridge.M68Reuse (having split_parts)
open Cleap.Bridge.M70Before
open Cleap.Bridge.M88Plan (lift place Places lift_length lift_plus lift_divide lift_unit lift_never mem_lift sum_two find_append skip)
open Cleap.Bridge.M89Stop (Dead Bad never never_never)
open Cleap.Bridge.M105Carry (Face faces faces_clean cut join mem_join both alone)

/-! ## Step M89's evidence, written down -/

variable {R : Cleaner} {n m i : Nat} {rows : List Row}

theorem faces_shape : ∀ {rows : List Row}, ∀ f ∈ faces rows, f.shown = f.source ∨ f.shown = norm f.source
  | _ :: _, _, .head _ => .inl rfl
  | _ :: _, _, .tail _ (.head _) => .inr rfl
  | _ :: _, _, .tail _ (.tail _ h) => by obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h; exact faces_shape f hf

/-- **How a row after a link comes from the rows before it**: from one of them, which is cleaned and may be divided for that, or from two. -/
inductive How (rows : List Row) where
  | one (f : Face rows)
  | two (l u : Face rows)

def How.sources : How rows → List Row
  | .one f => [f.source]
  | .two l u => [l.source, u.source]

theorem How.sources_mem : ∀ (h : How rows), ∀ r ∈ h.sources, r ∈ rows
  | .one f, _, .head _ => f.mem
  | .two l _, _, .head _ => l.mem
  | .two _ u, _, .tail _ (.head _) => u.mem

/-- The first way, found as in step M105. -/
def how (i : Nat) (fs : List (Face rows)) (r : Row) : Option (How rows) :=
  match fs.find? fun f => alone i r f.shown with
  | some f => some (.one f)
  | none => fs.findSome? fun l => if cAt l.shown.1 i = -1 then (fs.find? fun u => both i r l.shown u.shown).map (.two l) else none

/-- What it says of `r`. -/
def How.Says (i : Nat) (r : Row) : How rows → Prop
  | .one f => f ∈ faces rows ∧ (cAt f.shown.1 i = 0 ∨ cAt f.shown.1 i = 1) ∧ cut i f.shown = r
  | .two l u => l ∈ faces rows ∧ u ∈ faces rows ∧ cAt l.shown.1 i = -1 ∧ cAt u.shown.1 i = 1 ∧ meet (cut i l.shown) (cut i u.shown) = r

theorem how_says {r : Row} {h : How rows} (e : how i (faces rows) r = some h) : h.Says i r := by
  unfold how at e
  split at e
  · rename_i f hf
    cases e
    have ha := List.find?_some hf
    unfold alone at ha
    rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff] at ha
    exact ⟨List.mem_of_find?_eq_some hf, ha.1, ha.2⟩
  · obtain ⟨l, hl, e⟩ := List.exists_of_findSome?_eq_some e
    split at e
    · rename_i hc
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp e
      have hb := List.find?_some hu
      unfold both at hb
      rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at hb
      exact ⟨hl, List.mem_of_find?_eq_some hu, hc, hb.1, hb.2⟩
    · cases e

/-- **Every row after a link has one.** -/
theorem how_some {p : Parts} {r : Row} (ok : split i 0 (R.clean rows) = .ok p) (hr : r ∈ p.project) : ∃ h, how i (faces rows) r = some h := by
  obtain ⟨-, h0, h1, h2⟩ := split_parts ok
  have from_ : ∀ {c : Int} {r : Row}, r ∈ having i c (R.clean rows) → ∃ f ∈ faces rows, cAt f.shown.1 i = c ∧ cut i f.shown = r := fun hr => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hq, hc⟩ := List.mem_filter.mp hq
    obtain ⟨f, hf, rfl⟩ := faces_clean hq
    exact ⟨f, hf, of_decide_eq_true hc, rfl⟩
  unfold how
  split
  · exact ⟨_, rfl⟩
  · rename_i hn
    have none_ : ∀ {c : Int}, c = 0 ∨ c = 1 → r ∈ having i c (R.clean rows) → False := fun hc hm => by
      obtain ⟨f, hf, e, e'⟩ := from_ hm
      refine List.find?_eq_none.mp hn f hf ?_
      unfold alone
      rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, e]
      exact ⟨hc, e'⟩
    have hm : r ∈ p.lowers.flatMap fun l => p.uppers.map (meet l) := by
      rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · exact (none_ (.inl rfl) (h0 ▸ hr)).elim
        · exact (none_ (.inr rfl) (h2 ▸ hr)).elim
      · exact hr
    obtain ⟨l, hl, hu⟩ := List.mem_flatMap.mp hm
    obtain ⟨u, hu, e⟩ := List.mem_map.mp hu
    obtain ⟨fl, hfl, cl, el⟩ := from_ (h1 ▸ hl)
    obtain ⟨fu, hfu, cu, eu⟩ := from_ (h2 ▸ hu)
    refine Option.ne_none_iff_exists'.mp fun hs => ?_
    have := List.findSome?_eq_none_iff.mp hs fl hfl
    rw [ite_eq_left cl, Option.map_eq_none_iff] at this
    refine List.find?_eq_none.mp this fu hfu ?_
    unfold both
    rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, el, eu]
    exact ⟨cu, e⟩

/-- Where the needed rows are. -/
abbrev Env : Type := Row → Src

/-- The row of the face, divided if it has to be. -/
def writeFace (ps : List Nat) (env : Env) (ls : List Line) (f : Face rows) : List Line × Src :=
  if f.shown = f.source then (ls, env f.source) else (ls ++ [⟨.div (M52Norm.common f.source.1) (env f.source), lift ps f.shown⟩], .line ls.length)

/-- The lines for the row `r` after the link at `i`. A row with the hidden unknown gets `0 ≤ t` added. -/
def writeOne (ps : List Nat) (i : Nat) (env : Env) (ls : List Line) (r : Row) : How rows → List Line × Src
  | .one f =>
    let (ls, s) := writeFace ps env ls f
    if cAt f.shown.1 i = 0 then (ls, s) else (ls ++ [⟨.sum [((1 : Nat), .unknown (place ps i)), ((1 : Nat), s)], lift (i :: ps) r⟩], .line ls.length)
  | .two l u =>
    let (ls, s) := writeFace ps env ls l
    let (ls, t) := writeFace ps env ls u
    (ls ++ [⟨.sum [((1 : Nat), s), ((1 : Nat), t)], lift (i :: ps) r⟩], .line ls.length)

/-- One needed row after the other, with where each is afterwards. -/
def writeAll (ps : List Nat) (i : Nat) (env : Env) : List Line → List (Row × How rows) → List Line × Env
  | ls, [] => (ls, fun _ => .row 0)
  | ls, (r, h) :: picks =>
    let (ls, s) := writeOne ps i env ls r h
    let (ls, env') := writeAll ps i env ls picks
    (ls, fun q => if q = r then s else env' q)

/-- The rows that are needed, and with the places that were taken out before, where they are, and the lines so far: all lines, and the row that can't hold. -/
structure Walk where
  needed : List Row
  write : List Nat → Env → List Line → List Line × Src

/-- **From the end to the start for the rows that are needed, and from the start to the end for the lines.** Each row is written once for each link. -/
def walk : {n : Nat} → {rows : List Row} → Dead R n rows → Walk
  | _, _, .made b => ⟨[b.row], fun _ env ls => (ls, env b.row)⟩
  | _, rows, .cleaned b => match (faces rows).find? fun f => decide (f.shown = b.row) with
    | some f => ⟨[f.source], fun ps env ls => writeFace ps env ls f⟩
    | none => ⟨[], fun _ _ ls => (ls, .row 0)⟩
  | _, rows, .link i _ _ _ rest =>
    let w := walk rest
    let fs := faces rows
    let picks := w.needed.filterMap fun r => (how i fs r).map (r, ·)
    ⟨picks.foldr (fun p xs => join p.2.sources xs) [], fun ps env ls =>
      let (ls, env) := writeAll ps i env ls picks
      w.write (i :: ps) env ls⟩

/-! ## The lines are right -/

variable {gs : List Con} {ps : List Nat} {env : Env} {ls : List Line}

/-- The row `r` about the unknowns that are left is there, at `s`. -/
def At (n : Nat) (gs : List Con) (ps : List Nat) (ls : List Line) (s : Src) (r : Row) : Prop := find n gs ls ls.length s = .ok (lift ps r)

theorem At.append {more : List Line} {s : Src} {r : Row} (h : At n gs ps ls s r) : At n gs ps (ls ++ more) s r := find_append h

/-- The new lines come after the old ones and follow. -/
structure Grown (n : Nat) (gs : List Con) (ls ls' : List Line) : Prop where
  more : ∃ xs, ls' = ls ++ xs
  right : Right n gs ls'

theorem Grown.trans {ls' ls'' : List Line} (h : Grown n gs ls ls') (h' : Grown n gs ls' ls'') : Grown n gs ls ls'' := by
  obtain ⟨xs, rfl⟩ := h.more
  obtain ⟨ys, rfl⟩ := h'.more
  exact ⟨⟨xs ++ ys, List.append_assoc ..⟩, h'.right⟩

theorem Grown.at {ls' : List Line} (h : Grown n gs ls ls') {s : Src} {r : Row} (ha : At n gs ps ls s r) : At n gs ps ls' s r := by
  obtain ⟨xs, rfl⟩ := h.more; exact ha.append

theorem norm_common {r : Row} (h : norm r ≠ r) : M52Norm.common r.1 ≠ 0 ∧ norm r = divide (M52Norm.common r.1) r := by
  unfold norm at h ⊢
  split
  · rename_i h0; rw [ite_eq_left h0] at h; exact (h rfl).elim
  · rename_i h0; exact ⟨h0, rfl⟩

theorem writeFace_ok {f : Face rows} (hf : f ∈ faces rows) (hls : Right n gs ls) (h : At n gs ps ls (env f.source) f.source) :
    Grown n gs ls (writeFace ps env ls f).1 ∧ At n gs ps (writeFace ps env ls f).1 (writeFace ps env ls f).2 f.shown := by
  unfold writeFace
  split
  · rename_i e
    exact ⟨⟨⟨[], (List.append_nil _).symm⟩, hls⟩, by rw [e]; exact h⟩
  · rename_i ne
    have e := (faces_shape f hf).resolve_left ne
    obtain ⟨h0, hn⟩ := norm_common (fun h => ne (e.trans h))
    have h1 : derive n (find n gs ls ls.length) (.div (M52Norm.common f.source.1) (env f.source)) = .ok (lift ps f.shown) := by
      dsimp only [derive]
      rw [ite_eq_right h0, h]
      dsimp only
      rw [firstLeft_of fun c hc => (mem_lift hc).elim (fun e => by rw [e]; exact Int.zero_emod _) M52Norm.common_emod, e, hn, lift_divide]
    obtain ⟨h2, h3⟩ := hls.push h1
    exact ⟨⟨⟨_, rfl⟩, h2⟩, h3⟩

/-- The row before the link, with its coefficient apart. -/
theorem put_cut {r : Row} (h : i < r.1.length) : r = (put i (cAt r.1 i) (cut i r).1, (cut i r).2) := Prod.ext (put_without h).symm rfl

theorem cut_length {r : Row} (h : r.1.length = m + 1) (hi : i ≤ m) : (cut i r).1.length = m := by
  have := length_without (y := r.1) (i := i) (by omega)
  unfold cut; dsimp only; omega

theorem faces_length (hn : ∀ r ∈ rows, r.1.length = m) {f : Face rows} (hf : f ∈ faces rows) : f.shown.1.length = m := by
  rcases faces_shape f hf with e | e <;> rw [e]
  · exact hn _ f.mem
  · exact (M52Norm.norm_length _).trans (hn _ f.mem)

theorem plus_one : ∀ {xs ys : List Int}, xs.length = ys.length → lin2 1 xs 1 ys = M29Range.plus xs ys := fun {xs ys} h => by
  rw [M88Plan.lin2_eq _ h]
  exact congrArg (M29Range.plus · ys) (List.map_id'' (fun c => Int.one_mul c) xs)

theorem How.Says.length (hn : ∀ r ∈ rows, r.1.length = m + 1) (hi : i ≤ m) {r : Row} : ∀ {h : How rows}, h.Says i r → r.1.length = m
  | .one _, ⟨hf, _, e⟩ => e ▸ cut_length (faces_length hn hf) hi
  | .two l u, ⟨hl, hu, _, _, e⟩ => by
    have h1 := cut_length (faces_length hn hl) hi
    have h2 := cut_length (faces_length hn hu) hi
    rw [← e]
    show (M29Range.plus _ _).length = m
    rw [← plus_one (h1.trans h2.symm)]
    exact (plus_length (m := 1) (r := cut i l.shown) (t := cut i u.shown) h1 h2)

theorem writeOne_ok (hp : Places n ps (m + 1)) (hi : i ≤ m) (hn : ∀ r ∈ rows, r.1.length = m + 1) {r : Row} {h : How rows} (hs : h.Says i r) (hls : Right n gs ls)
    (hk : ∀ q ∈ h.sources, At n gs ps ls (env q) q) :
    Grown n gs ls (writeOne ps i env ls r h).1 ∧ At n gs (i :: ps) (writeOne ps i env ls r h).1 (writeOne ps i env ls r h).2 r := by
  cases h with
  | one f =>
    obtain ⟨hf, hc, rfl⟩ := hs
    obtain ⟨g1, a1⟩ := writeFace_ok hf hls (hk _ (.head _))
    have hl := faces_length hn hf
    unfold writeOne
    dsimp only
    split
    · rename_i h0
      refine ⟨g1, ?_⟩
      have : putRow i (cut i f.shown) = f.shown := by
        conv => rhs; rw [put_cut (r := f.shown) (i := i) (by omega), h0]
        rfl
      show _ = Except.ok (lift ps (putRow i (cut i f.shown)))
      rw [this]; exact a1
    · rename_i h0
      have h1 := hc.resolve_left h0
      have hu := lift_unit hp (Nat.lt_succ_of_le hi)
      have h2 := sum_two (n := n) (look := find n gs (writeFace ps env ls f).1 (writeFace ps env ls f).1.length) (a := 1) (b := 1) (s := .unknown (place ps i)) (ite_eq_left hu.1) a1
        (lift_length hp hl)
      have e : plus (1 : Nat) (unit (m + 1) i (-1), 0) f.shown = putRow i (cut i f.shown) := by
        have hz : (List.replicate m (0 : Int)).length = (cut i f.shown).1.length := by rw [List.length_replicate, cut_length hl hi]
        conv => lhs; rw [put_cut (r := f.shown) (i := i) (by omega), h1, unit_self (-1) hi]
        unfold plus putRow
        refine Prod.ext ?_ (by show (((1 : Nat) : Int)) * 0 + _ = _; rw [Int.mul_zero, Int.zero_add])
        show lin2 _ (put i (-1) _) 1 (put i 1 _) = _
        rw [lin2_put _ _ _ _ i hz, lin2_zero_left _ (cut_length hl hi)]; rfl
      rw [← hu.2, M44Scale.scale_one, ← lift_plus hp _ (unit_length ..) hl, e] at h2
      obtain ⟨h3, h4⟩ := g1.right.push h2
      exact ⟨g1.trans ⟨⟨_, rfl⟩, h3⟩, h4⟩
  | two l u =>
    obtain ⟨hl, hu, cl, cu, rfl⟩ := hs
    obtain ⟨g1, a1⟩ := writeFace_ok hl hls (hk _ (.head _))
    obtain ⟨g2, a2⟩ := writeFace_ok (env := env) hu g1.right (g1.at (hk _ (.tail _ (.head _))))
    have ll := faces_length hn hl
    have lu := faces_length hn hu
    have h2 := sum_two (n := n) (a := 1) (b := 1) (g2.at a1) a2 (lift_length hp lu)
    have e : plus (1 : Nat) l.shown u.shown = putRow i (meet (cut i l.shown) (cut i u.shown)) := by
      have hz : (cut i l.shown).1.length = (cut i u.shown).1.length := by rw [cut_length ll hi, cut_length lu hi]
      conv => lhs; rw [put_cut (r := l.shown) (i := i) (by omega), put_cut (r := u.shown) (i := i) (by omega), cl, cu]
      unfold plus putRow meet
      refine Prod.ext ?_ (by show ((1 : Nat) : Int) * _ + _ = _; rw [Int.natCast_one, Int.one_mul])
      show lin2 _ (put i (-1) _) 1 (put i 1 _) = _
      rw [lin2_put _ _ _ _ i hz, Int.natCast_one, plus_one hz]; rfl
    rw [M44Scale.scale_one, ← lift_plus hp _ ll lu, e] at h2
    obtain ⟨h3, h4⟩ := g2.right.push h2
    exact ⟨g1.trans (g2.trans ⟨⟨_, rfl⟩, h3⟩), h4⟩

theorem writeAll_ok (hp : Places n ps (m + 1)) (hi : i ≤ m) (hn : ∀ r ∈ rows, r.1.length = m + 1) : ∀ {picks : List (Row × How rows)} {ls : List Line}, Right n gs ls →
    (∀ p ∈ picks, p.2.Says i p.1 ∧ ∀ q ∈ p.2.sources, At n gs ps ls (env q) q) →
    Grown n gs ls (writeAll ps i env ls picks).1 ∧ ∀ p ∈ picks, At n gs (i :: ps) (writeAll ps i env ls picks).1 ((writeAll ps i env ls picks).2 p.1) p.1
  | [], ls, hls, _ => ⟨⟨⟨[], (List.append_nil _).symm⟩, hls⟩, nofun⟩
  | (r, h) :: picks, ls, hls, hk => by
    obtain ⟨g1, a1⟩ := writeOne_ok hp hi hn (hk _ (.head _)).1 hls (hk _ (.head _)).2
    obtain ⟨g2, a2⟩ := writeAll_ok (picks := picks) hp hi hn g1.right fun p hp => ⟨(hk p (.tail _ hp)).1, fun q hq => g1.at ((hk p (.tail _ hp)).2 q hq)⟩
    refine ⟨g1.trans g2, fun p hm => ?_⟩
    show At n gs (i :: ps) _ (if p.1 = r then _ else _) p.1
    split
    · rename_i e; rw [e]; exact g2.at a1
    · rename_i ne
      cases hm with
      | head => exact (ne rfl).elim
      | tail _ hm => exact a2 p hm

theorem mem_needed {picks : List (Row × How rows)} {q : Row} : ∀ {p : Row × How rows}, p ∈ picks → q ∈ p.2.sources → q ∈ picks.foldr (fun p xs => join p.2.sources xs) [] := by
  induction picks with
  | nil => exact nofun
  | cons a picks ih =>
    intro p hp hq
    rw [List.foldr_cons, mem_join]
    cases hp with
    | head => exact .inl hq
    | tail _ hp => exact .inr (ih hp hq)

/-- The rows that are needed are among those of the system. -/
theorem needed_mem : ∀ {n : Nat} {rows : List Row} (d : Dead R n rows), ∀ q ∈ (walk d).needed, q ∈ rows
  | _, _, .made b, q, h => by
    unfold walk at h
    cases h with
    | head => exact b.mem
    | tail _ h => cases h
  | _, rows, .cleaned b, q, h => by
    unfold walk at h
    split at h
    · rename_i f _; cases h with
      | head => exact f.mem
      | tail _ h => cases h
    · cases h
  | _, rows, .link i _ _ _ rest, q, h => by
    have key : ∀ (picks : List (Row × How rows)), q ∈ picks.foldr (fun p xs => join p.2.sources xs) [] → q ∈ rows := fun picks => by
      induction picks with
      | nil => exact nofun
      | cons a picks ih => rw [List.foldr_cons, mem_join]; exact fun h => h.elim (a.2.sources_mem q) ih
    exact key _ h

/-- **All lines follow, and the last source can't hold.** -/
theorem walk_ok : ∀ {n' : Nat} {rows : List Row} (d : Dead R n' rows) {ps : List Nat} {env : Env} {ls : List Line}, (∀ r ∈ rows, r.1.length = n') → Places n ps n' → Right n gs ls →
    (∀ q ∈ (walk d).needed, At n gs ps ls (env q) q) →
    Right n gs ((walk d).write ps env ls).1 ∧ ∃ r, find n gs ((walk d).write ps env ls).1 ((walk d).write ps env ls).1.length ((walk d).write ps env ls).2 = .ok r ∧ Never r
  | _, _, .made b, _, _, _, _, _, hls, hk => by
    unfold walk at hk ⊢
    exact ⟨hls, _, hk _ (.head _), lift_never (never_never.mp b.bad)⟩
  | _, rows, .cleaned b, ps, env, ls, _, _, hls, hk => by
    unfold walk at hk ⊢
    split at hk
    · rename_i f hf
      obtain ⟨g, a⟩ := writeFace_ok (List.mem_of_find?_eq_some hf) hls (hk _ (.head _))
      refine ⟨g.right, _, a, lift_never ?_⟩
      have e := List.find?_some hf
      rw [of_decide_eq_true e]; exact never_never.mp b.bad
    · rename_i hf
      obtain ⟨f, hm, e⟩ := faces_clean b.mem
      exact absurd (decide_eq_true e) (List.find?_eq_none.mp hf f hm)
  | 0, _, .link _ hi _ _ _, _, _, _, _, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | m + 1, rows, .link i hi p ok rest, ps, env, ls, hn, hp, hls, hk => by
    have hi' : i ≤ m := Nat.le_of_lt_succ hi
    obtain ⟨g, a⟩ := writeAll_ok (env := env) (picks := (walk rest).needed.filterMap fun r => (how i (faces rows) r).map (r, ·)) hp hi' hn hls fun x hx => by
      obtain ⟨r, -, e⟩ := List.mem_filterMap.mp hx
      obtain ⟨h, hh, rfl⟩ := Option.map_eq_some_iff.mp e
      exact ⟨how_says hh, fun q hq => hk q (mem_needed hx hq)⟩
    refine walk_ok rest (fun r hr => ?_) (.cons hp hi') g.right fun r hr => ?_
    · obtain ⟨h, hh⟩ := how_some ok hr
      exact (how_says hh).length hn hi'
    · obtain ⟨h, hh⟩ := how_some ok (needed_mem rest r hr)
      exact a (r, h) (List.mem_filterMap.mpr ⟨r, hr, by rw [hh]; rfl⟩)

/-! ## The derivation -/

/-- The rows `kept` are those of `rows`, some of them divided. -/
def Shown (rows kept : List Row) : Prop := ∀ c ∈ kept, ∃ f ∈ faces rows, f.shown = c

def writeFaces (env : Env) : List Line → List (Row × Face rows) → List Line × Env
  | ls, [] => (ls, fun _ => .row 0)
  | ls, (c, f) :: picks =>
    let (ls, s) := writeFace [] env ls f
    let (ls, env') := writeFaces env ls picks
    (ls, fun q => if q = c then s else env' q)

theorem writeFaces_ok : ∀ {picks : List (Row × Face rows)} {ls : List Line}, Right n gs ls → (∀ r ∈ rows, find n gs ls ls.length (env r) = .ok r) →
    (∀ p ∈ picks, p.2 ∈ faces rows ∧ p.2.shown = p.1) →
    Grown n gs ls (writeFaces env ls picks).1 ∧ ∀ p ∈ picks, At n gs [] (writeFaces env ls picks).1 ((writeFaces env ls picks).2 p.1) p.1
  | [], ls, hls, _, _ => ⟨⟨⟨[], (List.append_nil _).symm⟩, hls⟩, nofun⟩
  | (c, f) :: picks, ls, hls, he, hk => by
    obtain ⟨hf, e⟩ := hk _ (.head _)
    obtain ⟨g1, a1⟩ := writeFace_ok (ps := []) (env := env) hf hls (he _ f.mem)
    obtain ⟨g2, a2⟩ := writeFaces_ok (picks := picks) g1.right (fun r hr => g1.at (ps := []) (he r hr)) fun p hp => hk p (.tail _ hp)
    refine ⟨g1.trans g2, fun p hm => ?_⟩
    show At n gs [] _ (if p.1 = c then _ else _) p.1
    split
    · rename_i e'; rw [e', ← show f.shown = c from e]; exact g2.at a1
    · rename_i ne
      cases hm with
      | head => exact (ne rfl).elim
      | tail _ hm => exact a2 p hm

/-- **Evidence about the cleaned rows, as a derivation about the original ones.** -/
def write (rows : List Row) {kept : List Row} (d : Dead R n kept) : Derivation :=
  let w := walk d
  let fs := faces rows
  let (ls, env) := writeFaces (fun r => .row (rows.idxOf r)) [] (w.needed.filterMap fun c => (fs.find? fun f => decide (f.shown = c)).map (c, ·))
  let (ls, s) := w.write [] env ls
  ⟨ls, s⟩

theorem getElem?_idxOf {r : Row} : ∀ {rows : List Row}, r ∈ rows → rows[rows.idxOf r]? = some r
  | x :: rows, h => by
    rw [List.idxOf_cons]
    cases e : x == r with
    | true => cases eq_of_beq e; rfl
    | false =>
      refine getElem?_idxOf ((List.mem_cons.mp h).resolve_left fun h => ?_)
      rw [h, LawfulBEq.toReflBEq.rfl] at e; cases e

theorem check_never {s : Src} {r : Row} (h : Right n gs ls) (hr : find n gs ls ls.length s = .ok r) (hv : Never r) : check n gs ⟨ls, s⟩ = none := by
  unfold check
  dsimp only
  rw [firstWrong_of_right fun k l hk => by rw [Nat.zero_add]; exact h k l hk]
  dsimp only
  rw [hr]
  dsimp only
  rw [ends_iff.mpr hv]; rfl

/-- **Step M23's check accepts it.** -/
theorem write_check (hn : ∀ r ∈ rows, r.1.length = n) {kept : List Row} (hk : Shown rows kept) (d : Dead R n kept) : check n (consOf rows) (write rows d) = none := by
  obtain ⟨g, a⟩ := writeFaces_ok (n := n) (gs := consOf rows) (rows := rows) (env := fun r => .row (rows.idxOf r)) (ls := [])
    (picks := (walk d).needed.filterMap fun c => ((faces rows).find? fun f => decide (f.shown = c)).map (c, ·)) nofun (fun r hr => by
      show (match (consOf rows)[rows.idxOf r]? with | some c => _ | none => _) = _
      unfold consOf
      rw [List.getElem?_map, getElem?_idxOf hr]
      exact ite_eq_left (hn r hr)) fun p hp => by
      obtain ⟨c, -, e⟩ := List.mem_filterMap.mp hp
      obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp e
      have e' := List.find?_some hf
      exact ⟨List.mem_of_find?_eq_some hf, of_decide_eq_true e'⟩
  obtain ⟨h1, r, h2, h3⟩ := walk_ok (n := n) (gs := consOf rows) d (ps := []) (fun r hr => by obtain ⟨f, hf, rfl⟩ := hk r hr; exact faces_length hn hf) .nil g.right fun q hq => by
    obtain ⟨f, hf, e⟩ := hk q (needed_mem d q hq)
    cases hs : (faces rows).find? fun f => decide (f.shown = q) with
    | none => exact absurd (decide_eq_true e) (List.find?_eq_none.mp hs f hf)
    | some f => exact a (q, f) (List.mem_filterMap.mpr ⟨q, hq, by rw [hs]; rfl⟩)
  exact check_never h1 h2 h3

/-! ## What is kept, and what is refused -/

open Cleap.Bridge.M99Keep (Kept replay again best best_spec at_ named_row moveSrc moveRule find_more)
open Cleap.Bridge.M88Plan (named ruleRows rowOf)
open Cleap.Bridge.M101Prune (compact compact_check needed needed_closed Closed lineOf ruleLines)

/-- **A derivation from outside is checked as it is.** If it is refused, this is the refusal that `#logic_neg_confirm` shows, also where the wrong line is one that nothing uses. -/
def admit (n : Nat) (gs : List Con) (D : Derivation) : Except Refused (Kept n) := match h : check n gs D with
  | some r => .error r
  | none => .ok ⟨gs, D, h⟩

/-- **No refusal is lost, and none is new.** -/
theorem admit_error {gs : List Con} {D : Derivation} {r : Refused} : admit n gs D = .error r ↔ check n gs D = some r := by
  unfold admit
  split
  · rename_i h; rw [h]; exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩
  · rename_i h; exact ⟨nofun, fun h' => by rw [h] at h'; cases h'⟩

/-- **The lines and the rows that are used**, for a derivation that is accepted already. -/
def _root_.Cleap.Bridge.M99Keep.Kept.small (K : Kept n) : Kept n := Kept.narrow ⟨K.rows, compact K.how, compact_check K.ok⟩

/-- Why a kept derivation can't be used for other rows. -/
inductive Lost where
  /-- No row has these coefficients. -/
  | row (c : Con)
  | refused (r : Refused)
  deriving DecidableEq, Repr

/-- `places`, with the first row that isn't found. -/
def placed : List Con → List Con → Except Con (List Nat)
  | [], _ => .ok []
  | c :: rows, gs => match best c.cs gs with
    | none => .error c
    | some (j, _) => (placed rows gs).map (j :: ·)

/-- **Step M99's reuse, with the reason where it finds nothing.** -/
def after (K : Kept n) (gs : List Con) : Except Lost Derivation := match placed K.rows gs with
  | .error c => .error (.row c)
  | .ok m => let E := replay n gs (at_ m) K.how; match check n gs E with
    | none => .ok E
    | some r => .error (.refused r)

theorem placed_places {gs : List Con} : ∀ {rows : List Con}, (placed rows gs).toOption = M99Keep.places rows gs
  | [] => rfl
  | c :: rows => by
    have ih := placed_places (gs := gs) (rows := rows)
    unfold placed M99Keep.places
    cases best c.cs gs with
    | none => rfl
    | some p =>
      rw [← ih]
      cases placed rows gs <;> rfl

theorem after_reuse {K : Kept n} {gs : List Con} : (after K gs).toOption = K.reuse gs := by
  unfold after Kept.reuse
  rw [← placed_places]
  cases placed K.rows gs with
  | error c => rfl
  | ok m =>
    dsimp only [Except.toOption]
    cases check n gs (replay n gs (at_ m) K.how) with
    | none => rfl
    | some r => rfl

/-! ## An edit can only make the end wrong -/

/-- The row at `j` has the coefficients of the one at `i`. Its constant may be any. -/
def Level (gs gs' : List Con) (i j : Nat) : Prop := ∀ c, gs[i]? = some c → ∃ c', gs'[j]? = some c' ∧ c'.cs = c.cs

variable {gs' : List Con} {f : Nat → Nat} {D : Derivation}

/-- The first `b` lines, old and new. -/
def Beside (b : Nat) (all new : List Line) : Prop := ∀ j, j < b → ∀ l, all[j]? = some l → ∃ l', new[j]? = some l' ∧ l'.says.1 = l.says.1

theorem find_level {all new : List Line} {b : Nat} (hb : Beside b all new) {s : Src} (hs : ∀ i ∈ rowOf s, Level gs gs' i (f i)) {r : Row} (h : find n gs all b s = .ok r) :
    ∃ r', find n gs' new b (moveSrc f s) = .ok r' ∧ r'.1 = r.1 := by
  cases s with
  | row i =>
    dsimp only [find] at h
    split at h
    · rename_i c hc
      split at h
      · rename_i hl
        cases h
        obtain ⟨c', hc', ht⟩ := hs i (.head _) c hc
        refine ⟨(c'.cs, c'.k), ?_, ht⟩
        dsimp only [moveSrc, find]
        rw [hc']
        exact ite_eq_left ((congrArg List.length ht).trans hl)
      · cases h
    · cases h
  | line j =>
    dsimp only [find] at h
    split at h
    · rename_i l hl
      split at h
      · rename_i hj
        cases h
        obtain ⟨l', hl', ht⟩ := hb j hj l hl
        refine ⟨_, ?_, ht⟩
        dsimp only [moveSrc, find]
        rw [hl']
        exact ite_eq_left hj
      · cases h
    · cases h
  | unknown j => exact ⟨r, h, rfl⟩

theorem total_level {g g' : Src → Except Why Row} : ∀ {ps : List (Int × Src)} {r : Row}, (∀ p ∈ ps, ∀ r, g p.2 = .ok r → ∃ r', g' (moveSrc f p.2) = .ok r' ∧ r'.1 = r.1) →
    total n g ps = .ok r → ∃ r', total n g' (ps.map fun p => (p.1, moveSrc f p.2)) = .ok r' ∧ r'.1 = r.1
  | [], r, _, h => ⟨r, h, rfl⟩
  | (m, s) :: ps, r, hp, h => by
    dsimp only [total] at h
    split at h
    · cases h
    · rename_i hm
      split at h
      · rename_i a t ha ht
        cases h
        obtain ⟨a', ha', h1⟩ := hp _ (.head _) a ha
        obtain ⟨t', ht', h2⟩ := total_level (fun p hq => hp p (.tail _ hq)) ht
        refine ⟨plus m a' t', ?_, by show lin2 m a'.1 1 t'.1 = lin2 m a.1 1 t.1; rw [h1, h2]⟩
        rw [List.map_cons]
        dsimp only [total] at ha' ⊢
        rw [ite_eq_right hm, ha', ht']
      · cases h
      · cases h

theorem derive_level {g g' : Src → Except Why Row} {R : Rule} {r : Row} (hg : ∀ s, (∀ i ∈ rowOf s, i ∈ ruleRows R) → ∀ r, g s = .ok r → ∃ r', g' (moveSrc f s) = .ok r' ∧ r'.1 = r.1)
    (h : derive n g R = .ok r) : ∃ r', derive n g' (moveRule f R) = .ok r' ∧ r'.1 = r.1 := by
  cases R with
  | sum ps => exact total_level (fun p hp => hg p.2 fun i hi => List.mem_flatMap.mpr ⟨p, hp, hi⟩) h
  | div d s =>
    dsimp only [derive, moveRule] at h ⊢
    split at h
    · cases h
    · rename_i hd
      split at h
      · cases h
      · rename_i a ha
        split at h
        · cases h
        · rename_i hl
          cases h
          obtain ⟨a', ha', ht⟩ := hg s (fun i hi => hi) a ha
          refine ⟨divide d a', ?_, congrArg (List.map (· / (d : Int))) ht⟩
          rw [ite_eq_right hd, ha']
          dsimp only
          rw [ht, hl]

/-- **The lines follow again**, with the same coefficients. -/
theorem again_level {all : List Line} (ha : M99Keep.Right n gs all) (hr : ∀ l ∈ all, ∀ i ∈ ruleRows l.how, Level gs gs' i (f i)) :
    ∀ {ls done pre : List Line}, all = pre ++ ls → pre.length = done.length → M99Keep.Right n gs' done → Beside done.length all done →
      M99Keep.Right n gs' (again n gs' f done ls) ∧ (again n gs' f done ls).length = all.length ∧ Beside all.length all (again n gs' f done ls)
  | [], done, pre, e, hl, h1, h2 => by
    rw [List.append_nil] at e
    subst e
    exact ⟨h1, hl.symm, hl ▸ h2⟩
  | l :: ls, done, pre, e, hl, h1, h2 => by
    have h0 : all[done.length]? = some l := by rw [e, ← hl, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    obtain ⟨r', hr', ht⟩ := derive_level (g' := find n gs' done done.length) (fun s hs r h => find_level h2 (fun i hi => hr l (List.mem_of_getElem? h0) i (hs i hi)) h) (ha _ l h0)
    unfold again
    dsimp only
    rw [hr']
    dsimp only
    refine again_level ha hr (pre := pre ++ [l]) (by rw [e, List.append_assoc]; rfl) (by rw [List.length_append, List.length_append, hl]; rfl) (h1.snoc hr') fun j hj x hx => ?_
    rw [List.length_append, List.length_singleton] at hj
    by_cases hj' : j < done.length
    · obtain ⟨l', hl', ht'⟩ := h2 j hj' x hx
      exact ⟨l', (List.getElem?_append_left hj').trans hl', ht'⟩
    · have : j = done.length := by omega
      subst this
      rw [h0] at hx
      cases hx
      exact ⟨_, by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl, ht⟩

/-- The lines of a replayed derivation, and its end. -/
theorem replay_level (h : check n gs D = none) (hr : ∀ i ∈ named D, Level gs gs' i (f i)) : M99Keep.Right n gs' (replay n gs' f D).lines ∧
    ∃ r, find n gs' (replay n gs' f D).lines (replay n gs' f D).lines.length (replay n gs' f D).last = .ok r ∧ ∀ c ∈ r.1, 0 ≤ c := by
  unfold check at h
  split at h
  · cases h
  · rename_i hw
    obtain ⟨h1, h2, h3⟩ := again_level (M99Keep.right_iff.mp hw) (fun l hl i hi => hr i (List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, hl, hi⟩))) (f := f) (gs' := gs') (ls := D.lines)
      (done := []) (pre := []) rfl rfl nofun (fun _ hj => absurd hj (Nat.not_lt_zero _))
    split at h
    · cases h
    · rename_i r hf
      obtain ⟨r', hf', ht⟩ := find_level h3 (fun i hi => hr i (List.mem_append_right _ hi)) hf
      refine ⟨h1, r', ?_, ht ▸ (ends_iff.mp (Option.map_eq_none_iff.mp h)).1⟩
      unfold replay
      dsimp only
      rw [h2]; exact hf'

theorem check_right (h : M99Keep.Right n gs D.lines) {r : Row} (hr : find n gs D.lines D.lines.length D.last = .ok r) : check n gs D = (ends r).map .last := by
  unfold check; rw [M99Keep.right_iff.mpr h]; dsimp only; rw [hr]

/-- **Where the rows are found again, whatever their constants are now, only the end can be refused**, and only because it holds with every unknown 0. So a weaker row that isn't used does no
harm, and neither does one that is, as long as the constant at the end is still positive. -/
theorem verdict (h : check n gs D = none) (hr : ∀ i ∈ named D, Level gs gs' i (f i)) : check n gs' (replay n gs' f D) = none ∨ ∃ k ≤ 0, check n gs' (replay n gs' f D) = some (.last (.holds k)) := by
  obtain ⟨h1, r, h2, h3⟩ := replay_level h hr
  rw [check_right h1 h2]
  by_cases hk : 0 < r.2
  · exact .inl (Option.map_eq_none_iff.mpr (ends_iff.mpr ⟨h3, hk⟩))
  · refine .inr ⟨r.2, Int.not_lt.mp hk, ?_⟩
    have hf : ∀ {cs : List Int} {i : Nat}, (∀ c ∈ cs, 0 ≤ c) → M15Sum.firstNeg cs i = none := fun {cs} => by
      induction cs with
      | nil => exact fun _ => rfl
      | cons c cs ih => exact fun h => (ite_eq_right (Int.not_lt.mpr (h c (.head _)))).trans (ih fun c hc => h c (.tail _ hc))
    unfold ends
    rw [hf h3, ite_eq_right hk]; rfl

/-! ## The same verdict without the unused lines -/

open Cleap.Bridge.M101Prune (renumber renumberRule pick prune rank pick_yes pick_no pick_length find_kept derive_kept check_kept report endWrong ends_named rank_succ_of rank_succ_not)

variable {keep : Nat → Bool}

theorem move_renumber (s : Src) : moveSrc f (renumber keep s) = renumber keep (moveSrc f s) := by cases s <;> rfl

theorem moveRule_renumber (R : Rule) : moveRule f (renumberRule keep R) = renumberRule keep (moveRule f R) := by
  cases R with
  | sum ps =>
    show Rule.sum _ = Rule.sum _
    rw [List.map_map, List.map_map]
    exact congrArg _ (List.map_congr_left fun p _ => congrArg _ (move_renumber p.2))
  | div d s => exact congrArg (Rule.div d) (move_renumber s)

theorem lineOf_move (s : Src) : lineOf (moveSrc f s) = lineOf s := by cases s <;> rfl

theorem ruleLines_move (R : Rule) : ruleLines (moveRule f R) = ruleLines R := by
  cases R with
  | sum ps =>
    show (ps.map _).flatMap _ = ps.flatMap _
    rw [List.flatMap_map]
    exact congrArg (List.flatMap · ps) (funext fun p => lineOf_move p.2)
  | div d s => exact lineOf_move s

theorem pick_append : ∀ {ls : List Line} {i : Nat} {l : Line}, pick keep i (ls ++ [l]) = pick keep i ls ++ pick keep (i + ls.length) [l]
  | [], _, _ => rfl
  | x :: ls, i, l => by
    have ih := pick_append (ls := ls) (i := i + 1) (l := l)
    rw [show i + 1 + ls.length = i + (x :: ls).length by rw [List.length_cons]; omega] at ih
    rw [List.cons_append]
    cases h : keep i with
    | true => rw [pick_yes h, pick_yes h, ih]; rfl
    | false => rw [pick_no h, pick_no h, ih]

/-- Lines can be left out before or after they are worked out again. -/
theorem again_pick : ∀ {ls done : List Line}, (∀ (k : Nat) (l : Line), ls[k]? = some l → keep (done.length + k) = true → ∀ j ∈ ruleLines l.how, j < done.length + k → keep j = true) →
    again n gs' f (pick keep 0 done) (pick keep done.length ls) = pick keep 0 (again n gs' f done ls)
  | [], _, _ => rfl
  | l :: ls, done, hc => by
    have next : ∀ x : Line, ∀ (k : Nat) (l : Line), ls[k]? = some l → keep ((done ++ [x]).length + k) = true → ∀ j ∈ ruleLines l.how, j < (done ++ [x]).length + k → keep j = true := fun x k l' hl => by
      rw [show (done ++ [x]).length + k = done.length + (k + 1) by rw [List.length_append, List.length_singleton]; omega]
      exact hc (k + 1) l' hl
    have hlen : ∀ x : Line, (done ++ [x]).length = done.length + 1 := fun x => List.length_append
    cases hk : keep done.length with
    | false =>
      rw [pick_no hk]
      conv => rhs; unfold again
      dsimp only
      rw [← again_pick (next _), hlen, pick_append, Nat.zero_add, pick_no hk]
      exact congrArg (again n gs' f · _) (List.append_nil _).symm
    | true =>
      rw [pick_yes hk]
      unfold again
      dsimp only
      rw [← again_pick (next _), hlen, pick_append, Nat.zero_add, pick_yes hk]
      have hr : rank keep done.length = (pick keep 0 done).length := by
        have := pick_length (keep := keep) (ls := done) (i := 0)
        rw [Nat.zero_add] at this
        exact this.symm.trans (Nat.zero_add _)
      have hs := derive_kept (n := n) (R := moveRule f l.how) (keep := keep) (f := find n gs' done done.length) (g := find n gs' (pick keep 0 done) (pick keep 0 done).length) fun s hs => by
        have := find_kept (keep := keep) (n := n) (gs := gs') (D := ⟨done, .row 0⟩) (i := done.length) (Nat.le_refl _) (s := s) fun j hj hlt =>
          hc 0 l rfl (by rw [Nat.add_zero]; exact hk) j (ruleLines_move (f := f) l.how ▸ hs j hj) (by rw [Nat.add_zero]; exact hlt)
        rw [hr] at this
        exact this
      rw [← moveRule_renumber] at hs
      generalize derive n (find n gs' done done.length) (moveRule f l.how) = a at hs ⊢
      generalize derive n (find n gs' (pick keep 0 done) (pick keep 0 done).length) (moveRule f (renumberRule keep l.how)) = b at hs ⊢
      cases a <;> cases b <;> first | exact hs.elim | skip
      · rw [moveRule_renumber]; rfl
      · rename_i x y
        have hs : y = x := by first | exact hs | exact hs.symm
        rw [moveRule_renumber, hs]; rfl

theorem replay_prune (hc : Closed keep D) : replay n gs' f (prune keep D) = prune keep (replay n gs' f D) := by
  unfold replay prune
  dsimp only
  rw [move_renumber]
  exact congrArg (Derivation.mk · _) (again_pick (ls := D.lines) (done := []) fun k l hl => by
    rw [show ([] : List Line).length + k = k from Nat.zero_add k]; exact hc.lines k l hl)

theorem again_how : ∀ {ls done : List Line}, (again n gs' f done ls).map (·.how) = done.map (·.how) ++ ls.map fun l => moveRule f l.how
  | [], _ => (List.append_nil _).symm
  | l :: ls, done => by
    unfold again
    dsimp only
    rw [again_how, List.map_append, List.append_assoc]; rfl

theorem replay_closed (hc : Closed keep D) : Closed keep (replay n gs' f D) where
  lines i l hl hk j hj hlt := by
    have h : ((replay n gs' f D).lines.map (·.how))[i]? = some l.how := by rw [List.getElem?_map, hl]; rfl
    rw [show (replay n gs' f D).lines.map (·.how) = _ from again_how, List.map_nil, List.nil_append, List.getElem?_map] at h
    obtain ⟨l', hl', e⟩ := Option.map_eq_some_iff.mp h
    rw [← e, ruleLines_move] at hj
    exact hc.lines i l' hl' hk j hj hlt
  last j hj hlt := by
    have : (replay n gs' f D).lines.length = D.lines.length := by
      have := congrArg List.length (again_how (n := n) (gs' := gs') (f := f) (ls := D.lines) (done := []))
      rw [List.length_map, List.map_nil, List.nil_append, List.length_map] at this; exact this
    exact hc.last j (lineOf_move D.last ▸ hj) (this ▸ hlt)

/-- **After every edit the short derivation has the verdict of the whole one**, with the same number at the end. So leaving lines out loses nothing and hides nothing, once the derivation was
accepted. -/
theorem small_verdict (h : check n gs D = none) (hr : ∀ i ∈ named D, Level gs gs' i (f i)) : check n gs' (replay n gs' f (compact D)) = check n gs' (replay n gs' f D) := by
  obtain ⟨h1, r, h2, -⟩ := replay_level h hr
  have hc := replay_closed (n := n) (gs' := gs') (f := f) (needed_closed (D := D))
  show check n gs' (replay n gs' f (prune (needed D) D)) = _
  rw [replay_prune needed_closed, check_right h1 h2, check_kept hc]
  have hk : M101Prune.firstKept n gs' (needed D) (replay n gs' f D).lines 0 (replay n gs' f D).lines = none := by
    cases hf : M101Prune.firstKept n gs' (needed D) (replay n gs' f D).lines 0 (replay n gs' f D).lines with
    | none => rfl
    | some p =>
      obtain ⟨j, w⟩ := p
      obtain ⟨k, l, e, hl, -, hw, -⟩ := M101Prune.firstKept_iff.mp hf
      rw [Nat.zero_add] at e
      subst e
      unfold wrong at hw
      rw [h1 _ l hl] at hw
      dsimp only at hw
      rw [ite_eq_left rfl] at hw; cases hw
  unfold report endWrong
  rw [hk, h2]
  dsimp only
  cases he : ends r with
  | none => rfl
  | some w => exact congrArg (fun w => some (Refused.last w)) (ends_named he)

/-! ## Keepers -/

open Cleap.Bridge.M35Chain (Stop)
open Cleap.Bridge.M52Norm (Result norm_iff)
open Cleap.Bridge.M78Compare (cleaner)
open Cleap.Bridge.M89Stop (look look_none run_same)
open Cleap.Bridge.M94Again (Same clean_push idle pushNew pushNew_push pushNew_idle)
open Cleap.Bridge.M105Carry (Gone faces_all clean_clean cleaner_keeps resume resume_run same_trans same_idle same_cons same_holds sameRows sameRows_iff drop_same)

theorem Shown.holds {kept : List Row} (h : Shown rows kept) {z : List Nat} (hz : Holds rows z) : Holds kept z := fun c hc => by
  obtain ⟨f, _, rfl⟩ := h c hc
  exact f.ok z (hz _ f.mem)

theorem shown_self : Shown rows rows := fun c hc => (faces_all c hc).1

theorem shown_same {kept : List Row} (hc : cleaner.clean kept = kept) (h : Same kept rows) : Shown rows kept := fun c hm => faces_clean (R := cleaner) ((h c).mp (hc.symm ▸ hm))

/-- **Evidence that the rows of the moment have no solution**, and what becomes of it. `turn` may give up, and says nothing then. -/
structure Keeper where
  E : (n : Nat) → List Row → Type
  of : {n : Nat} → {kept rows : List Row} → Dead cleaner n kept → Shown rows kept → E n rows
  excl : {n : Nat} → {rows : List Row} → E n rows → ∀ z : List Nat, z.length = n → ¬ Holds rows z
  add : {n : Nat} → {rows : List Row} → E n rows → (s : Row) → E n (s :: rows)
  turn : {n : Nat} → {rows : List Row} → E n rows → (rows' : List Row) → Option (E n rows')

/-- **The rows that the evidence uses, and nothing else** (step M105). -/
def parents : Keeper where
  E := Gone
  of d h := (Gone.ofDead d).mono fun _ hz => h.holds hz
  excl := Gone.excl
  add := Gone.add
  turn := Gone.turn

/-- A derivation that is accepted for these rows. -/
abbrev Good (n : Nat) (rows : List Row) : Type := { D : Derivation // check n (consOf rows) D = none }

/-- **The derivation for the original rows.** Rows that don't all have `n` coefficients have none. -/
def certify (n : Nat) (rows : List Row) {kept : List Row} (d : Dead cleaner n kept) (h : Shown rows kept) : Option (Good n rows) :=
  if hn : ∀ r ∈ rows, r.1.length = n then some ⟨write rows d, write_check hn h d⟩ else none

/-- Step M99's reuse for these rows. -/
def reuse (K : Kept n) (rows : List Row) : Option (Good n rows) := match h : K.reuse (consOf rows) with
  | some D => some ⟨D, M99Keep.reuse_check h⟩
  | none => none

/-- What is kept, and what there is to show for the rows of the moment. Both are worked out when they are asked for the first time. `kept` is about the rows in which the evidence was found, so
nothing is lost by a constant that gets smaller and larger again. -/
structure Cert (n : Nat) (rows : List Row) where
  kept : Thunk (Option (Kept n))
  now : Thunk (Option (Good n rows))
  excl : ∀ z : List Nat, z.length = n → ¬ Holds rows z

/-- **A derivation for the rows of the moment.** The type says that it is accepted. -/
def Cert.shown (c : Cert n rows) : Option (Good n rows) := c.now.get

/-- A keeper of derivations. `pack` is what is done with a new one before it is kept. -/
def certs (pack : {n : Nat} → Kept n → Kept n) : Keeper where
  E := Cert
  of {n _ rows} d h :=
    let first := Thunk.mk fun _ => certify n rows d h
    ⟨.mk fun _ => first.get.map fun D => pack ⟨consOf rows, D.1, D.2⟩, first, fun z hl hz => M89Stop.Dead.excl d z hl (h.holds hz)⟩
  excl c := c.excl
  add {_ rows} c s := ⟨c.kept, .mk fun _ => c.kept.get.bind (reuse · (s :: rows)), fun z hl hz => c.excl z hl fun r hr => hz r (.tail _ hr)⟩
  turn c rows' := match c.kept.get.bind (reuse · rows') with
    | some D => some ⟨c.kept, .pure (some D), fun _ _ hz => check_sound D.2 (consOf_holds.mpr hz)⟩
    | none => none

/-- **"No solution" is forgotten** at the next change but a row more. This is what keeping is compared with. -/
def nothing : Keeper where
  E n rows := PLift (∀ z : List Nat, z.length = n → ¬ Holds rows z)
  of d h := ⟨fun z hl hz => M89Stop.Dead.excl d z hl (h.holds hz)⟩
  excl e := e.down
  add e _ := ⟨fun z hl hz => e.down z hl fun r hr => hz r (.tail _ hr)⟩
  turn _ _ := none

/-- **The derivation as it is written**, about all rows. -/
def whole : Keeper := certs id
/-- **Without what isn't used.** -/
def small : Keeper := certs Kept.small

/-! ## The stream -/

variable {k : Keeper} {limit : Nat} {order : List Nat} {rows' : List Row}

/-- **Step M105's state with another kind of evidence.** Completions and stops are kept as there. -/
inductive Held (k : Keeper) (limit n : Nat) (order : List Nat) (rows : List Row) where
  | gone (e : k.E n rows)
  | live (kept : List Row) (clean : cleaner.clean kept = kept) (clear : look kept = none) (same : Same kept rows) (reply : Except Stop (Result cleaner kept)) (is : M52Norm.run cleaner limit n order kept = reply)

/-- As step M105's `State.ofKept`. -/
def Held.ofKept (k : Keeper) (limit n : Nat) (order : List Nat) (kept : List Row) (clean : cleaner.clean kept = kept) (hl : look kept = none) (same : Same kept rows) : Held k limit n order rows :=
  match h : resume limit n order kept clean.symm with
  | .impossible d => .gone (k.of d (shown_same clean same))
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

/-- **From nothing.** -/
def Held.start (k : Keeper) (limit n : Nat) (order : List Nat) (rows : List Row) : Held k limit n order rows :=
  match h : look rows with
  | some b => .gone (k.of (.made b) shown_self)
  | none => .ofKept k limit n order (cleaner.clean rows) (clean_clean rows) ((M89Stop.keeps_look cleaner_keeps).mpr h) fun r => by rw [clean_clean]

/-- **A row more.** -/
def Held.add (s : Row) : Held k limit n order rows → Held k limit n order (s :: rows)
  | .gone e => .gone (k.add e s)
  | .live kept clean clear same reply is =>
    if hs : never s = true then .gone (k.of (.made ⟨s, .head _, hs⟩) shown_self)
    else match h : pushNew s kept with
      | none => .live kept clean clear (same_trans (same_idle clean (pushNew_idle.mp h)) (same_cons s same)) reply is
      | some kept' =>
        have e : cleaner.clean (s :: kept) = kept' := by rw [clean_push, clean, pushNew_push, h]; rfl
        .ofKept k limit n order kept' (by rw [← e, clean_clean]) (by
          rw [← e, M89Stop.keeps_look cleaner_keeps, look_none]
          exact List.forall_mem_cons.mpr ⟨Bool.eq_false_iff.mpr hs, look_none.mp clear⟩) (fun r => by rw [← e, clean_clean]; exact same_cons s same r)

/-- **Any other rows.** -/
def Held.turn (rows' : List Row) : Held k limit n order rows → Held k limit n order rows'
  | .gone e => match k.turn e rows' with
    | some e' => .gone e'
    | none => .start k limit n order rows'
  | .live kept clean clear _ reply is => match hb : look rows' with
    | some b => .gone (k.of (.made b) shown_self)
    | none =>
      let c := cleaner.clean rows'
      if h : sameRows kept c = true then .live kept clean clear (fun r => by rw [clean]; exact sameRows_iff.mp h r) reply is
      else .ofKept k limit n order c (clean_clean rows') ((M89Stop.keeps_look cleaner_keeps).mpr hb) fun r => by rw [clean_clean]

/-- **A row goes.** -/
def Held.drop (as : List Row) (s : Row) (bs : List Row) (st : Held k limit n order (as ++ s :: bs)) : Held k limit n order (as ++ bs) :=
  match st with
  | .gone e => Held.turn (as ++ bs) (.gone e)
  | .live kept clean clear same reply is =>
    if h : norm s ∈ kept then .start k limit n order (as ++ bs)
    else .live kept clean clear (same_trans same (drop_same fun hm => h (by have := (same (norm s)).mpr hm; rwa [clean] at this))) reply is

/-- **"No solution" is always true**, whatever is kept, and however the state came about. -/
theorem Held.sound {st : Held k limit n order rows} {e : k.E n rows} (_ : st = .gone e) (z : List Nat) (hl : z.length = n) : ¬ Holds rows z := k.excl e z hl

/-- What is seen of a state: step M52's reply for the kept rows, or nothing where there is evidence. -/
def Held.ordinary : Held k limit n order rows → Option (List Row × Option Stop)
  | .gone _ => none
  | .live kept _ _ _ reply _ => some (kept, match reply with | .ok _ => none | .error s => some s)

/-- **A stop is step M52's own**, for the kept rows. -/
theorem Held.stops {st : Held k limit n order rows} {kept : List Row} {s : Stop} (h : st.ordinary = some (kept, some s)) : M52Norm.run cleaner limit n order kept = .error s ∧ Same kept rows := by
  cases st with
  | gone e => cases h
  | live kept' _ _ same reply is =>
    cases reply with
    | ok r => cases h
    | error s' => cases h; exact ⟨is, same⟩

/-! ## A derivation from the parents alone -/

/-- The rows of the moment that stand for the used ones. -/
def standing (used rows : List Row) : List Row := used.filterMap fun r => if r ∈ rows then some r else rows.find? fun s => M78Compare.covers (norm s) r

/-- **Step M89's driver on these rows alone**, and its evidence written down for all rows of the moment. It may find nothing, because the order can stop earlier with fewer rows. -/
def again? (limit n : Nat) (order : List Nat) (used rows : List Row) : Option (Good n rows) :=
  let few := standing used rows
  match M89Stop.run .made cleaner limit n order few with
  | .impossible d =>
    let D := replay n (consOf rows) (fun i => rows.idxOf ((few[i]?).getD ([], 0))) (write few d)
    if h : check n (consOf rows) D = none then some ⟨D, h⟩ else none
  | _ => none

/-! ## On the original term -/

section Request

open Cleap.Source (Ctx Ty Tm)

variable {Γ : Ctx} {a : Ty} {ρ : Cleap.Source.Env Γ} {e : Tm Γ a}

/-- **Evidence of any kind for the rows of a term: it has no total value.** -/
theorem Keeper.excl_term (g : k.E (system (SumFibre.numIx ρ) 0 e).1 (rowsOf (system (SumFibre.numIx ρ) 0 e).2)) : AbsRules.Excl ρ e := M89Stop.excl_of_rows (k.excl g)

end Request

end Cleap.Bridge.M114Keep
