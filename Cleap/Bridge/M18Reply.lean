import Cleap.Bridge.M14Find
import Cleap.Bridge.M15Sum

/-!
# Cleap.Bridge.M18Reply: what a second search may claim (step M18, a model)

doc/TASK-LEAN-AFTER-476.md M18; doc/reports/REPORT-M18.md. A table's reply can say more than its certificate: that no rule applies, and
that a listing is complete. Both are claims about **every** certificate of a language. So they depend on that language, and a second
search has to answer for them. **No rule and no table reads this module.**

* The status that a user reads is the library's `ruleStatusAt`. After a miss it reads no listing (`miss_hides_listing`), so the flag that
  step M14's `retry` loses there changes no reply (`retry_status`).
* `passes`: several searches by root, one after the other, over **one** language. The first certificate stays (`passes_keep`), what was
  listed stays (`passes_list_keep`), and no claim is lost (`passes_exact_mono`, `passes_listExact_mono`).
* `join`: the same for two whole checkers, where a supplied one says nothing by root.
* `extend`: a language with one more kind of certificate under a root that it has. `lift` takes an old search there, and asks for a
  proof about the new kind before it repeats an old claim about that root.
* `valueSums`: that kind for step M15's sum. `noSums` is the proof: the equation isn't read, or numbers satisfy every row.
* `Note`: what a bounded search has to say about its limit, beside the status and never in it.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M18Reply

variable {L : RuleLib} {Γ : Ctx} {a : Ty} {tbl : Table L.Root} {ρ : Env Γ} {e : Tm Γ a} {v : Val a}

/-! ## What a user reads of a checker -/

/-! The library has it: `replyRules_status` says that a table's reply shows `ruleStatusAt` of its checker. -/

theorem status_some {ck : TableChecker L} {direct asked : Bool} {c : L.Cert} (h : ck.check tbl ρ e v = some c) :
    ruleStatusAt ck tbl ρ e v direct asked =
      .certified c (listingOf L.root asked (ck.listExact tbl ρ e v) (if asked then ck.listAll tbl ρ e v else [])) := by
  unfold ruleStatusAt; rw [h]

theorem status_none {ck : TableChecker L} {direct asked : Bool} (h : ck.check tbl ρ e v = none) :
    ruleStatusAt ck tbl ρ e v direct asked =
      if ck.exactAt tbl ρ e v then (if direct then .excluded else .noRule)
      else if direct then .excludedUnknown ⟨ck.name, ck.gaps tbl ρ e v⟩ else .noCertificate ⟨ck.name, ck.gaps tbl ρ e v⟩ := by
  unfold ruleStatusAt; rw [h]

/-- **After a miss the listing and its flag can't be seen**: checkers that agree on the rest show the same status, whatever was asked. -/
theorem miss_hides_listing {ck ck' : TableChecker L} (direct asked : Bool) (h : ck.check tbl ρ e v = none)
    (h' : ck'.check tbl ρ e v = none) (hx : ck.exactAt tbl ρ e v = ck'.exactAt tbl ρ e v)
    (hg : (⟨ck.name, ck.gaps tbl ρ e v⟩ : Gaps L.Root) = ⟨ck'.name, ck'.gaps tbl ρ e v⟩) :
    ruleStatusAt ck tbl ρ e v direct asked = ruleStatusAt ck' tbl ρ e v direct asked := by
  unfold ruleStatusAt; rw [h, h', hx, hg]

/-- **Nor by way of an absence.** A certified "no result" is shown for a value too, with the value's listing (`Absent.toExplained`). At an
exact miss there is no such certificate. -/
theorem no_absent_at_exact_miss {ck : TableChecker L} (h : ck.check tbl ρ e v = none) (hx : ck.exactAt tbl ρ e v = true)
    (A : Absent L tbl ρ e) : False := ck.exact_spec hx h A.c A.enabled (A.adm v)

/-- And beside a value search that missed, its listing is never called exact. -/
theorem absent_beside_miss {ck : TableChecker L} (h : ck.check tbl ρ e v = none) (A : Absent L tbl ρ e) :
    ck.listExact tbl ρ e v = false := by
  cases hx : ck.listExact tbl ρ e v with
  | false => rfl
  | true =>
    have hm := (ck.list_exact hx (r := L.root A.c)).mpr ⟨A.enabled, A.c, rfl, A.adm v⟩
    rw [ck.coherent h] at hm; cases hm

/-- **One result settles every claim about a value**, in any language: no certificate is admissible. -/
theorem no_cert_of_derives (hv : Total v) (hd : Derives ρ e v) (c : L.Cert) : ¬ L.Adm c ρ e v := fun h => L.excl h hv hd

/-! ## Step M14's retry -/

section Retry
open Cleap.Bridge.M14Find (retry retry_check)

variable {ck ck' : TableChecker L}

/-- **At an exact miss the flag of the listing is lost**, though the empty listing is complete there (`exact_miss_complete`). -/
theorem retry_flag_lost (h : ck.check tbl ρ e v = none) : (retry ck ck').listExact tbl ρ e v = false := by
  show ((ck.check tbl ρ e v).isSome && _) = false; rw [h]; rfl

/-- What the flag would say. -/
theorem exact_miss_complete (h : ck.check tbl ρ e v = none) (hx : ck.exactAt tbl ρ e v = true) (r : L.Root) :
    r ∈ (ck.listAll tbl ρ e v).map L.root ↔ r ∈ tbl.names ∧ ∃ c, L.root c = r ∧ L.Adm c ρ e v := by
  rw [ck.coherent h]
  constructor
  · intro hm; cases hm
  · rintro ⟨hr, c, rfl, ha⟩; exact (ck.exact_spec hx h c hr ha).elim

/-- **Every status that rests on a certificate or on an exact miss is kept**, for each kind of request. What can change is an inexact
miss, and there at least the checker's name does. -/
theorem retry_status (direct asked : Bool) (h : (ck.check tbl ρ e v).isSome = true ∨ ck.exactAt tbl ρ e v = true) :
    ruleStatusAt (retry ck ck') tbl ρ e v direct asked = ruleStatusAt ck tbl ρ e v direct asked := by
  cases hc : ck.check tbl ρ e v with
  | some c =>
    have hl : (retry ck ck').listAll tbl ρ e v = ck.listAll tbl ρ e v := by
      show (match ck.check tbl ρ e v with | some _ => _ | none => _) = _; rw [hc]
    have hx : (retry ck ck').listExact tbl ρ e v = ck.listExact tbl ρ e v := by
      show ((ck.check tbl ρ e v).isSome && _) = _; rw [hc]; rfl
    unfold ruleStatusAt; rw [retry_check hc, hc, hl, hx]
  | none =>
    have hx : ck.exactAt tbl ρ e v = true := h.resolve_left (by rw [hc]; exact Bool.false_ne_true)
    have hr : (retry ck ck').check tbl ρ e v = none := by
      show (match ck.check tbl ρ e v with | some _ => _ | none => _) = _; rw [hc]; exact ite_eq_left hx
    unfold ruleStatusAt; rw [hr, hc]
    dsimp only
    rw [show (retry ck ck').exactAt tbl ρ e v = true from hx, hx]; rfl

/-- The same for a request for any result, which has no listing. -/
theorem retry_any_status (w : Option (Val a)) (g : Option (SelectionLaw × Val a))
    (h : (ck.absent tbl ρ e).isSome = true ∨ ck.absentExact tbl ρ e = true) :
    anyStatusAt (retry ck ck') tbl ρ e w g = anyStatusAt ck tbl ρ e w g := by
  have ha : (retry ck ck').absent tbl ρ e = ck.absent tbl ρ e := by
    show (match ck.absent tbl ρ e with | some c => some c | none => _) = _
    cases hc : ck.absent tbl ρ e with
    | some c => rfl
    | none => exact ite_eq_left (h.resolve_left (by rw [hc]; exact Bool.false_ne_true))
  cases w with
  | some v => rfl
  | none =>
    cases g with
    | some g => rfl
    | none =>
      unfold anyStatusAt
      dsimp only
      rw [ha]
      cases hc : ck.absent tbl ρ e with
      | some c => rfl
      | none =>
        have hx : ck.absentExact tbl ρ e = true := h.resolve_left (by rw [hc]; exact Bool.false_ne_true)
        dsimp only
        rw [show (retry ck ck').absentExact tbl ρ e = true from hx, hx]; rfl

end Retry

/-! ## Several searches over one language -/

/-- The first certificate with a root, asking the searches in their order. -/
def firstAt (ss : List (RootSearch L)) (r : L.Root) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Option L.Cert := ss.findSome? (·.find r ρ e v)

/-- Whether some search is exact for the root. -/
def anyExact (ss : List (RootSearch L)) (r : L.Root) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Bool := ss.any (·.findExact r ρ e v)

def anyAbsExact (ss : List (RootSearch L)) (r : L.Root) (ρ : Env Γ) (e : Tm Γ a) : Bool := ss.any (·.absExact r ρ e)

theorem firstAt_sound {ss : List (RootSearch L)} {r : L.Root} {c : L.Cert} (h : firstAt ss r ρ e v = some c) :
    L.root c = r ∧ L.Adm c ρ e v :=
  have ⟨s, _, hf⟩ := List.exists_of_findSome?_eq_some h
  s.find_sound hf

theorem firstAt_exact {ss : List (RootSearch L)} {r : L.Root} (hx : anyExact ss r ρ e v = true) (h : firstAt ss r ρ e v = none)
    (c : L.Cert) (hc : L.root c = r) : ¬ L.Adm c ρ e v :=
  have ⟨s, hs, hx⟩ := List.any_eq_true.mp hx
  s.find_exact hx (List.findSome?_eq_none_iff.mp h s hs) c hc

/-- **The searches one after the other**, each over the whole table before the next is asked, so a later one takes nobody's turn.

The listing is made anew, with the first certificate of each root. **It is complete where each root is listed or known not to apply**: a
root that is listed needs no exact search. -/
def passes (name : String) (ss : List (RootSearch L)) : TableChecker L where
  check tbl ρ e v := ss.findSome? fun s => tbl.names.findSome? (s.find · ρ e v)
  sound h :=
    have ⟨s, _, h⟩ := List.exists_of_findSome?_eq_some h
    have ⟨_, hr, hf⟩ := List.exists_of_findSome?_eq_some h
    ⟨(s.find_sound hf).1 ▸ hr, (s.find_sound hf).2⟩
  exactAt tbl ρ e v := tbl.names.all (anyExact ss · ρ e v)
  exact_spec hx h c hc :=
    firstAt_exact (all_mem hx hc) (List.findSome?_eq_none_iff.mpr fun s hs =>
      List.findSome?_eq_none_iff.mp (List.findSome?_eq_none_iff.mp h s hs) _ hc) c rfl
  listAll tbl ρ e v := tbl.names.filterMap (firstAt ss · ρ e v)
  list_sound h :=
    have ⟨_, hr, hf⟩ := List.mem_filterMap.mp h
    ⟨(firstAt_sound hf).1 ▸ hr, (firstAt_sound hf).2⟩
  listExact tbl ρ e v := tbl.names.all fun r => (firstAt ss r ρ e v).isSome || anyExact ss r ρ e v
  list_exact {_ _ tbl ρ e v} hx {r} := by
    constructor
    · intro hm
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
      obtain ⟨r', hr', hf⟩ := List.mem_filterMap.mp hc
      exact ⟨(firstAt_sound hf).1 ▸ hr', c, rfl, (firstAt_sound hf).2⟩
    · rintro ⟨hr, c, hc, ha⟩
      cases hf : firstAt ss r ρ e v with
      | some c' => exact List.mem_map.mpr ⟨c', List.mem_filterMap.mpr ⟨r, hr, hf⟩, (firstAt_sound hf).1⟩
      | none =>
        have hx := all_mem hx hr
        rw [hf] at hx
        exact (firstAt_exact hx hf c hc ha).elim
  coherent h := List.filterMap_eq_nil_iff.mpr fun _ hr => List.findSome?_eq_none_iff.mpr fun s hs =>
    List.findSome?_eq_none_iff.mp (List.findSome?_eq_none_iff.mp h s hs) _ hr
  absent tbl ρ e := ss.findSome? fun s => tbl.names.findSome? (s.abs · ρ e)
  absent_sound h :=
    have ⟨s, _, h⟩ := List.exists_of_findSome?_eq_some h
    have ⟨_, hr, hf⟩ := List.exists_of_findSome?_eq_some h
    ⟨(s.abs_sound hf).1 ▸ hr, (s.abs_sound hf).2⟩
  absentExact tbl ρ e := tbl.names.all (anyAbsExact ss · ρ e)
  absent_exact hx h c hc :=
    have ⟨s, hs, hx⟩ := List.any_eq_true.mp (all_mem hx hc)
    s.abs_exact hx (List.findSome?_eq_none_iff.mp (List.findSome?_eq_none_iff.mp h s hs) _ hc) c rfl
  name := name
  gaps tbl ρ e v := some (tbl.names.filter (!anyExact ss · ρ e v))
  gaps_spec h := by cases h; exact ⟨fun _ hr => (List.mem_filter.mp hr).1, gaps_iff _⟩
  absGaps tbl ρ e := some (tbl.names.filter (!anyAbsExact ss · ρ e))
  absGaps_spec h := by cases h; exact ⟨fun _ hr => (List.mem_filter.mp hr).1, gaps_iff _⟩

section Passes

variable {n : String} {s : RootSearch L} {ss : List (RootSearch L)}

/-- **The first search's certificate stays**, whatever comes after it and in whatever order the table is. -/
theorem passes_keep {c : L.Cert} (h : (TableChecker.ofRootSearch s).check tbl ρ e v = some c) :
    (passes n (s :: ss)).check tbl ρ e v = some c := by
  show ((s :: ss).findSome? fun s => tbl.names.findSome? (s.find · ρ e v)) = _
  rw [List.findSome?_cons, show tbl.names.findSome? (s.find · ρ e v) = some c from h]

/-- The same for "no result". -/
theorem passes_absent_keep {c : L.Cert} (h : (TableChecker.ofRootSearch s).absent tbl ρ e = some c) :
    (passes n (s :: ss)).absent tbl ρ e = some c := by
  show ((s :: ss).findSome? fun s => tbl.names.findSome? (s.abs · ρ e)) = _
  rw [List.findSome?_cons, show tbl.names.findSome? (s.abs · ρ e) = some c from h]

/-- **What was listed is still listed, with the same certificate.** -/
theorem passes_list_keep {c : L.Cert} (h : c ∈ (TableChecker.ofRootSearch s).listAll tbl ρ e v) :
    c ∈ (passes n (s :: ss)).listAll tbl ρ e v := by
  have h : c ∈ s.list tbl.names ρ e v := h
  rw [s.list_eq] at h
  obtain ⟨r, hr, hf⟩ := List.mem_filterMap.mp h
  refine List.mem_filterMap.mpr ⟨r, hr, ?_⟩
  show (s :: ss).findSome? (·.find r ρ e v) = _
  rw [List.findSome?_cons, hf]

theorem anyExact_head {r : L.Root} (h : s.findExact r ρ e v = true) : anyExact (s :: ss) r ρ e v = true :=
  List.any_eq_true.mpr ⟨s, .head _, h⟩

/-- **No claim is lost over the same language**: that a miss is certain, -/
theorem passes_exact_mono (h : (TableChecker.ofRootSearch s).exactAt tbl ρ e v = true) : (passes n (s :: ss)).exactAt tbl ρ e v = true :=
  List.all_eq_true.mpr fun _ hr => anyExact_head (all_mem h hr)

/-- that a listing is complete, -/
theorem passes_listExact_mono (h : (TableChecker.ofRootSearch s).listExact tbl ρ e v = true) :
    (passes n (s :: ss)).listExact tbl ρ e v = true :=
  List.all_eq_true.mpr fun r hr => by
    show (_ || anyExact (s :: ss) r ρ e v) = true
    rw [anyExact_head (all_mem h hr), Bool.or_true]

/-- and that there is no certificate of "no result". -/
theorem passes_absentExact_mono (h : (TableChecker.ofRootSearch s).absentExact tbl ρ e = true) :
    (passes n (s :: ss)).absentExact tbl ρ e = true :=
  List.all_eq_true.mpr fun _ hr => List.any_eq_true.mpr ⟨s, .head _, all_mem h hr⟩

/-- **An exact miss stays one**, so leaving out the later searches there saves work and changes no reply. This is where one language is
needed: over a larger one the first premise is what fails. -/
theorem passes_exact_miss (hx : (TableChecker.ofRootSearch s).exactAt tbl ρ e v = true)
    (h : (TableChecker.ofRootSearch s).check tbl ρ e v = none) : (passes n (s :: ss)).check tbl ρ e v = none := by
  cases hc : (passes n (s :: ss)).check tbl ρ e v with
  | none => rfl
  | some c => exact ((TableChecker.ofRootSearch s).exact_spec hx h c ((passes n _).sound hc).1 ((passes n _).sound hc).2).elim

/-- A miss has a complete listing exactly where it is certain, so here the two flags agree. -/
theorem passes_miss_flags (h : (passes n ss).check tbl ρ e v = none) :
    (passes n ss).listExact tbl ρ e v = (passes n ss).exactAt tbl ρ e v := by
  refine Bool.eq_iff_iff.mpr ?_
  show (tbl.names.all fun r => (firstAt ss r ρ e v).isSome || anyExact ss r ρ e v) = true ↔ tbl.names.all (anyExact ss · ρ e v) = true
  rw [List.all_eq_true, List.all_eq_true]
  refine forall_congr' fun r => forall_congr' fun hr => ?_
  have hn : firstAt ss r ρ e v = none := List.findSome?_eq_none_iff.mpr fun s hs =>
    List.findSome?_eq_none_iff.mp (List.findSome?_eq_none_iff.mp h s hs) _ hr
  rw [hn]; rfl

end Passes

/-! ## Two whole checkers

A supplied checker needn't say anything by root, so its claims can only be used whole. -/

/-- **One checker and then another**, with every claim that either gives. The second adds to the listing only roots that the first left
out. -/
def join (ck ck' : TableChecker L) : TableChecker L where
  check tbl ρ e v := (ck.check tbl ρ e v).or (ck'.check tbl ρ e v)
  sound h := (Option.or_eq_some_iff.mp h).elim ck.sound fun h => ck'.sound h.2
  exactAt tbl ρ e v := ck.exactAt tbl ρ e v || ck'.exactAt tbl ρ e v
  exact_spec hx h :=
    have h := Option.or_eq_none_iff.mp h
    (Bool.or_eq_true_iff.mp hx).elim (ck.exact_spec · h.1) (ck'.exact_spec · h.2)
  listAll tbl ρ e v :=
    let l := ck.listAll tbl ρ e v
    l ++ (ck'.listAll tbl ρ e v).filter fun c => decide (L.root c ∉ l.map L.root)
  list_sound h := (List.mem_append.mp h).elim ck.list_sound fun h => ck'.list_sound (List.mem_filter.mp h).1
  listExact tbl ρ e v := ck.listExact tbl ρ e v || ck'.listExact tbl ρ e v ||
    ((ck.check tbl ρ e v).isNone && ck.exactAt tbl ρ e v) || ((ck'.check tbl ρ e v).isNone && ck'.exactAt tbl ρ e v)
  list_exact {_ _ tbl ρ e v} hx {r} := by
    constructor
    · intro hm
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
      have hs := (List.mem_append.mp hc).elim ck.list_sound fun h => ck'.list_sound (List.mem_filter.mp h).1
      exact ⟨hs.1, c, rfl, hs.2⟩
    · intro ha
      have left (h : r ∈ (ck.listAll tbl ρ e v).map L.root) : r ∈ (ck.listAll tbl ρ e v ++
          (ck'.listAll tbl ρ e v).filter fun c => decide (L.root c ∉ (ck.listAll tbl ρ e v).map L.root)).map L.root := by
        rw [List.map_append]; exact List.mem_append_left _ h
      rcases Bool.or_eq_true_iff.mp hx with hx | hx
      · rcases Bool.or_eq_true_iff.mp hx with hx | hx
        · rcases Bool.or_eq_true_iff.mp hx with hx | hx
          · exact left ((ck.list_exact hx).mpr ha)
          · by_cases hl : r ∈ (ck.listAll tbl ρ e v).map L.root
            · exact left hl
            · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ((ck'.list_exact hx).mpr ha)
              exact List.mem_map.mpr ⟨c, List.mem_append_right _ (List.mem_filter.mpr ⟨hc, decide_eq_true hl⟩), rfl⟩
        · have hx := Bool.and_eq_true_iff.mp hx
          obtain ⟨hr, c, rfl, ha⟩ := ha
          exact (ck.exact_spec hx.2 (Option.isNone_iff_eq_none.mp hx.1) c hr ha).elim
      · have hx := Bool.and_eq_true_iff.mp hx
        obtain ⟨hr, c, rfl, ha⟩ := ha
        exact (ck'.exact_spec hx.2 (Option.isNone_iff_eq_none.mp hx.1) c hr ha).elim
  coherent h := by
    have h := Option.or_eq_none_iff.mp h
    dsimp only
    rw [ck.coherent h.1, ck'.coherent h.2]; rfl
  absent tbl ρ e := (ck.absent tbl ρ e).or (ck'.absent tbl ρ e)
  absent_sound h := (Option.or_eq_some_iff.mp h).elim ck.absent_sound fun h => ck'.absent_sound h.2
  absentExact tbl ρ e := ck.absentExact tbl ρ e || ck'.absentExact tbl ρ e
  absent_exact hx h :=
    have h := Option.or_eq_none_iff.mp h
    (Bool.or_eq_true_iff.mp hx).elim (ck.absent_exact · h.1) (ck'.absent_exact · h.2)
  name := ck.name ++ ", then " ++ ck'.name

/-- **The first checker's certificate stays.** -/
theorem join_keep {ck ck' : TableChecker L} {c : L.Cert} (h : ck.check tbl ρ e v = some c) : (join ck ck').check tbl ρ e v = some c := by
  show (ck.check tbl ρ e v).or _ = _; rw [h]; rfl

/-- Its listing is the beginning of the new one. -/
theorem join_list_prefix {ck ck' : TableChecker L} : ck.listAll tbl ρ e v <+: (join ck ck').listAll tbl ρ e v := List.prefix_append _ _

/-! ## A larger language -/

/-- **One more kind of certificate**, under a root that the library has: about one value, never "no result". -/
structure Kind (L : RuleLib) where
  Cert : Type
  root : L.Root
  text : Cert → String
  Adm : {Γ : Ctx} → {a : Ty} → Cert → Env Γ → Tm Γ a → Val a → Prop
  excl : ∀ {Γ : Ctx} {a : Ty} {c : Cert} {ρ : Env Γ} {e : Tm Γ a} {v : Val a}, Adm c ρ e v → Total v → ¬ Derives ρ e v

/-- Whether a root is the kind's. -/
def Kind.under (K : Kind L) (r : L.Root) : Bool := decide (r = K.root)

theorem Kind.under_iff {K : Kind L} {r : L.Root} : K.under r = true ↔ r = K.root := decide_eq_true_iff

/-- The library with that kind. Its roots are the same, so every table is one of its tables. -/
def extend (L : RuleLib) (K : Kind L) : RuleLib where
  Root := L.Root
  Cert := L.Cert ⊕ K.Cert
  root := Sum.elim L.root fun _ => K.root
  roots := Sum.elim L.roots fun _ => [K.root]
  label := L.label
  text := Sum.elim L.text K.text
  scope := Sum.elim L.scope fun _ => .valueExcluded
  Adm
    | .inl c, ρ, e, v => L.Adm c ρ e v
    | .inr c, ρ, e, v => K.Adm c ρ e v
  excl {_ _ c _ _ _} h hv := by
    cases c with
    | inl c => exact L.excl h hv
    | inr c => exact K.excl h hv
  noResult {_ _ c _ _ _} hs h := by
    cases c with
    | inl c => exact L.noResult hs h
    | inr c => cases hs

/-- **A search for the kind**, with the test that there is none. The test isn't the search's silence. -/
structure KindSearch (K : Kind L) where
  find : {Γ : Ctx} → {a : Ty} → Env Γ → Tm Γ a → Val a → Option K.Cert
  find_sound : ∀ {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {c : K.Cert}, find ρ e v = some c → K.Adm c ρ e v
  none? : {Γ : Ctx} → {a : Ty} → Env Γ → Tm Γ a → Val a → Bool
  none?_spec : ∀ {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a}, none? ρ e v = true → ∀ c, ¬ K.Adm c ρ e v

variable {K : Kind L}

/-- **An old search in the larger language.** It finds what it found. For the kind's root it is exact only with the test too; for every
other root, and for "no result", as before. -/
def lift (s : RootSearch L) (k : KindSearch K) : RootSearch (extend L K) where
  name := s.name
  find r ρ e v := (s.find r ρ e v).map .inl
  find_sound h := by
    obtain ⟨c, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    exact s.find_sound hf
  findExact r ρ e v := s.findExact r ρ e v && (!K.under r || k.none? ρ e v)
  find_exact hx h c hc ha := by
    have hx := Bool.and_eq_true_iff.mp hx
    cases c with
    | inl c => exact s.find_exact hx.1 (Option.map_eq_none_iff.mp h) c hc ha
    | inr c =>
      rcases Bool.or_eq_true_iff.mp hx.2 with hr | hn
      · exact Bool.false_ne_true ((Bool.not_eq_true' _ ▸ hr : K.under _ = false).symm.trans (Kind.under_iff.mpr hc.symm))
      · exact k.none?_spec hn c ha
  abs r ρ e := (s.abs r ρ e).map .inl
  abs_sound h := by
    obtain ⟨c, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    exact s.abs_sound hf
  absExact := s.absExact
  abs_exact hx h c hc hs ha := by
    cases c with
    | inl c => exact s.abs_exact hx (Option.map_eq_none_iff.mp h) c hc hs ha
    | inr c => cases hs

/-- **The kind's search alone**: at its root it is exact for the whole language nowhere, since it doesn't look for the old kinds. -/
def onlyKind (name : String) (k : KindSearch K) : RootSearch (extend L K) where
  name := name
  find r ρ e v := if K.under r then (k.find ρ e v).map .inr else none
  find_sound h := by
    split at h
    · rename_i hr
      obtain ⟨c, hf, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨(Kind.under_iff.mp hr).symm, k.find_sound hf⟩
    · cases h
  findExact _ _ _ _ := false
  find_exact h := nomatch h
  abs _ _ _ := none
  abs_sound h := nomatch h
  absExact _ _ _ := false
  abs_exact h := nomatch h

theorem findSome?_map {α β γ : Type} (f : α → Option β) (g : β → γ) (l : List α) :
    l.findSome? (fun x => (f x).map g) = (l.findSome? f).map g := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.findSome?_cons, List.findSome?_cons, ih]; cases f x <;> rfl

/-- **The old table's answer in the larger language is the old answer.** -/
theorem lift_check (s : RootSearch L) (k : KindSearch K) : (TableChecker.ofRootSearch (lift s k)).check tbl ρ e v =
    ((TableChecker.ofRootSearch s).check tbl ρ e v).map .inl := findSome?_map _ _ _

/-- **So an old certificate stays first**, whatever is asked after the old table. -/
theorem lift_keep {n : String} {s : RootSearch L} {k : KindSearch K} {ss : List (RootSearch (extend L K))} {c : L.Cert}
    (h : (TableChecker.ofRootSearch s).check tbl ρ e v = some c) : (passes n (lift s k :: ss)).check tbl ρ e v = some (.inl c) :=
  passes_keep (by rw [lift_check, h]; rfl)

/-- **The replacement for the old claim**: the old condition, and where the table enables the kind's root, the test. -/
theorem lift_exact {n : String} {s : RootSearch L} {k : KindSearch K} {ss : List (RootSearch (extend L K))}
    (hx : (TableChecker.ofRootSearch s).exactAt tbl ρ e v = true) (hk : K.root ∈ tbl.names → k.none? ρ e v = true) :
    (passes n (lift s k :: ss)).exactAt tbl ρ e v = true :=
  passes_exact_mono (List.all_eq_true.mpr fun r hr => Bool.and_eq_true_iff.mpr ⟨all_mem hx hr, by
    cases h : K.under r with
    | true => exact hk (Kind.under_iff.mp h ▸ hr)
    | false => rfl⟩)

/-- "No result" keeps its claims with no new condition: the kind is about one value. -/
theorem lift_absentExact {n : String} {s : RootSearch L} {k : KindSearch K} {ss : List (RootSearch (extend L K))}
    (hx : (TableChecker.ofRootSearch s).absentExact tbl ρ e = true) : (passes n (lift s k :: ss)).absentExact tbl ρ e = true :=
  passes_absentExact_mono (s := lift s k) hx

/-- **No checker of the larger language can claim a miss where the kind has a certificate**, however it is made. -/
theorem no_exact_miss {ck : TableChecker (extend L K)} {c : K.Cert} (hr : K.root ∈ tbl.names) (hc : K.Adm c ρ e v)
    (h : ck.check tbl ρ e v = none) : ck.exactAt tbl ρ e v = false := by
  cases hx : ck.exactAt tbl ρ e v with
  | false => rfl
  | true => exact (ck.exact_spec hx h (.inr c) hr hc).elim

/-- **Nor call a listing complete that leaves the kind's root out.** -/
theorem no_exact_listing {ck : TableChecker (extend L K)} {c : K.Cert} (hr : K.root ∈ tbl.names) (hc : K.Adm c ρ e v)
    (h : K.root ∉ (ck.listAll tbl ρ e v).map (extend L K).root) : ck.listExact tbl ρ e v = false := by
  cases hx : ck.listExact tbl ρ e v with
  | false => rfl
  | true => exact (h ((ck.list_exact hx).mpr ⟨hr, .inr c, rfl, hc⟩)).elim

/-! ## The sum for a requested value -/

section Value
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.M15Sum
open Cleap.Bridge.ValRule (libXV)
open Cleap.Bridge.AbsCases (Proposer)

/-- **Step M15's certificate as a kind**, under `valueClash`. -/
def valueSum : Kind libXV where
  Cert := List Int
  root := .inr .valueClash
  text ls := s!"valueClash(multipliers {ls})"
  Adm ls ρ e v := valueSumOk ρ e v ls = true
  excl h hv := valueSumOk_excl h hv

/-- The command's library with it. -/
abbrev libS : RuleLib := extend libXV valueSum

instance : DecidableEq libS.Cert := inferInstanceAs (DecidableEq (libXV.Cert ⊕ List Int))
instance : DecidableEq libS.Root := inferInstanceAs (DecidableEq libXV.Root)

/-- **Where no sum is a certificate**: the equation isn't read, so the check refuses every list; or the library's search has numbers for
every row. -/
def noSums (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Bool := (valueCons ρ e v).isEmpty || noSum ρ e v

theorem noSums_spec (h : noSums ρ e v = true) (ls : List Int) : ¬ valueSumOk ρ e v ls = true := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · intro hs; unfold valueSumOk at hs; rw [h] at hs; cases hs
  · rw [noSum_exact h]; exact Bool.false_ne_true

/-- **It implies the old condition for `valueClash`**, so there the new one replaces it. -/
theorem noSums_settled (h : noSums ρ e v = true) : valueTreeSettled ρ e v = true := by
  unfold valueTreeSettled settled
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [h]; rfl
  · unfold noSum at h
    dsimp only at h
    split at h
    · rename_i x hx; rw [hx]; dsimp only; rw [h, Bool.or_true, Bool.or_true]
    · cases h

/-- The search with some proposers. **Its test doesn't ask them**: that they ended, or stopped, says nothing about other lists. -/
def valueSums (Ps : List Proposer) : KindSearch valueSum where
  find ρ e v := (find? ρ e v Ps).map (·.multipliers)
  find_sound h := by
    obtain ⟨c, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact c.ok
  none? := noSums
  none?_spec := noSums_spec

/-- **The table as it is, then more searches, then the value's sums.** `gs` are searches over the old language, such as step M14's sums of
guards. -/
def withSums (old : RootSearch libXV) (gs : List (RootSearch libXV)) (Ps : List Proposer) : TableChecker libS :=
  passes "the table, then sums" (lift old (valueSums Ps) :: gs.map (lift · (valueSums Ps)) ++ [onlyKind "sums for a value" (valueSums Ps)])

/-- **Every certificate of the table stays.** -/
theorem withSums_keep {old : RootSearch libXV} {gs : List (RootSearch libXV)} {Ps : List Proposer} {tbl : Table libXV.Root} {c : libXV.Cert}
    (h : (TableChecker.ofRootSearch old).check tbl ρ e v = some c) : (withSums old gs Ps).check tbl ρ e v = some (.inl c) := lift_keep h

/-- **When it can still say that no rule applies**: where the table could, and `valueClash` is off, or no sum exists by `noSums`. -/
theorem withSums_exact {old : RootSearch libXV} {gs : List (RootSearch libXV)} {Ps : List Proposer} {tbl : Table libXV.Root}
    (hx : (TableChecker.ofRootSearch old).exactAt tbl ρ e v = true)
    (hk : (.inr .valueClash : libXV.Root) ∈ tbl.names → noSums ρ e v = true) : (withSums old gs Ps).exactAt tbl ρ e v = true :=
  lift_exact hx hk

/-- **The sum put into the rule instead**: the rule's own search first, then the sum, in the rule's place in the table. For comparison. -/
def inRule (old : RootSearch libXV) (Ps : List Proposer) : TableChecker libS :=
  let k := valueSums Ps
  .ofRootSearch { lift old k with
    find := fun r ρ e v => firstAt [lift old k, onlyKind "" k] r ρ e v
    find_sound := firstAt_sound
    find_exact := fun hx h => firstAt_exact (anyExact_head hx) h
    requests := fun ρ e => ⟨fun r v => firstAt [lift old k, onlyKind "" k] r ρ e v⟩
    requests_eq := fun _ _ _ _ => rfl }

end Value

/-! ## Limits, beside the status -/

section Notes
open Cleap.Bridge.M14Find
open Cleap.Bridge.LeastPoint (valueSystem valueCons)
open Cleap.Bridge.M13Sum (rowsAt)

/-- **What a bounded search reports**: the guards' rows, or those of a requested value, and step M14's reply, which has the limit, the unknown
whose turn it was, what the next step needs, and what was used. -/
inductive Note where
  | guards (r : Reply)
  | value (r : Reply)
  deriving DecidableEq, Repr

/-- The notes on a request: each search asked by itself. -/
def notes (Q : Fallback) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : List Note :=
  let s := valueSystem ρ e v
  (diagnose Q ρ e).toList.map .guards ++
    if (valueCons ρ e v).isEmpty then [] else [.value (answer Q s.1 (rowsAt s.2 (List.replicate s.1 0)))]

def Note.text : Note → String
  | .guards r => s!"sums of guards: {r.text}"
  | .value r => s!"sums for the value: {r.text}"

/-- **A reply with notes.** The status is a field of its own, so nothing that reads it can depend on them. -/
structure Noted (S : Type) where
  status : S
  notes : List Note
  deriving DecidableEq, Repr

/-- The text: the status' own, then a line for each note. -/
def Noted.render {S : Type} (text : S → String) (n : Noted S) : String := n.notes.foldl (fun t x => t ++ "\nsearch: " ++ x.text) (text n.status)

/-- **Without notes the text is today's.** -/
theorem Noted.render_nil {S : Type} (text : S → String) (s : S) : (Noted.mk s []).render text = text s := rfl

end Notes

end Cleap.Bridge.M18Reply
