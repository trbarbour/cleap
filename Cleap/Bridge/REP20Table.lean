import Cleap.Bridge.REP20Index
library_module bridge

/-!
# Cleap.Bridge.REP20Table: which tables of places are right for a query (step REP20)

doc/TASK-LEAN-AFTER-526.md, REP20; doc/DESIGN.md D24, D33, Q22. The proofs in a bundle of four queries say nothing of
places, so a table from identities to places is supplied, and one can be wrong for one query and right for another.

* `Follows.table_iff`: a table shows the outcomes of the source **if and only if** it is right at every identity that
  the query asks for. `Origins` asks for more, since it doesn't look at the query.
* `Follows.table_ends_iff`: the finished runs alone decide the same. So a wrong place that shows at a wait shows at an
  end too, and the other way round.
* `sameIds_iff_agree`: when each identity has a place of its own, in one table for two sources, a query of the one is a
  query of the other if and only if the two agree in that test.
* `relabel ρ`: a source with its labels changed by `ρ`. The query is the same (`Follows.relabel_iff`), the table changes
  by `ρ` (`Origins.relabel`), and if `ρ` is injective, agreement is the same (`relabel_agree`).
-/

namespace Cleap.Trace.See

open KicsLean
open Cleap.Trace.Obs

/-! ## Right where it is asked -/

section Table

variable {α : Type} [Normalize α] {a : Ty} {o : Outputs α a} {t : α} {e : Tm [] a} {n : Nat}

/-- The query asks for the identity `i`, after some alternatives. -/
def Asks (o : Outputs α a) (t : α) (i : ID) : Prop := ∃ ks, see o (id : ID → ID) t ks [] = .need i

/-- Two views show one observation alike if and only if they agree at the identities in it. -/
theorem Seen.map_eq_iff {β γ : Type} {f g : β → γ} : ∀ {s : Seen β a}, Seen.map f s = Seen.map g s ↔
    match s with
    | .ok _ l _ => ∀ d ∈ l, f d.1 = g d.1
    | .need i => f i = g i
    | .stuck => True
  | .ok v l r => by
    constructor
    · intro h d hd
      exact congrArg Prod.fst (List.map_inj_left.mp (Seen.ok.inj h).2.1 d hd)
    · intro h
      show Seen.ok _ _ _ = Seen.ok _ _ _
      rw [List.map_inj_left.mpr fun d hd => congrArg (·, d.2) (h d hd)]
  | .need i => ⟨Seen.need.inj, congrArg Seen.need⟩
  | .stuck => ⟨fun _ => trivial, fun _ => rfl⟩

/-- An identity in the log of an ended run was asked for on the way. -/
theorem asked_in_log (hS : Plain o t) {v : Option (Val a)} {l : List (ID × Bool)} {r : List Bool} {x : ID × Bool} :
    ∀ {ks : List Bool} {d : Nat} {D : DecisionMap}, D ∈ levels t d → see o (id : ID → ID) t ks D = .ok v l r →
      x ∈ l → x ∈ logBy id D ∨ Asks o t x.1
  | ks, d, D, hD, h, hx => by
    rcases hS d D hD with ⟨w, y, hy, _⟩ | ⟨i, hi⟩
    · rw [see_value hy] at h
      obtain ⟨_, hl, _⟩ := Seen.ok.inj h
      exact .inl (hl ▸ hx)
    · cases ks with
      | nil => rw [see_nil hi] at h; cases h
      | cons k ks =>
        rw [see_cons hi] at h
        rcases asked_in_log hS (mem_child hD hi k) h hx with hx | hx
        · rw [logBy_cons] at hx
          rcases List.mem_append.mp hx with hx | hx
          · exact .inl hx
          · cases List.mem_singleton.mp hx
            obtain ⟨us, hu⟩ := see_reached (o := o) (P := (id : ID → ID)) hS d hD
            exact .inr ⟨us ++ [], (hu []).trans (see_nil hi)⟩
        · exact .inr hx

/-- And an identity that is asked for is in the log of some ended run. -/
theorem Asks.ends (hS : Plain o t) (hE : Finishes o t) {i : ID} (h : Asks o t i) :
    ∃ ks v l r, see o (id : ID → ID) t ks [] = .ok (some v) l r ∧ ∃ k, (i, k) ∈ l := by
  obtain ⟨ks, hk⟩ := h
  obtain ⟨d, E, j, hE', hj, rfl, _, hm⟩ := see_waits hS (root_mem t) hk
  obtain ⟨js, v, l, hl⟩ := hE d E hE'
  refine ⟨ks ++ js, v, l, [], (hm js).trans hl, ?_⟩
  cases js with
  | nil => rw [see_nil hj] at hl; cases hl
  | cons k js =>
    rw [see_cons hj] at hl
    obtain ⟨u, _, e, _⟩ := see_used hl
    exact ⟨k, by rw [e, logBy_cons]; exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)⟩

/-- What a source shows is what its own table makes of the identities. -/
theorem Follows.outcome_eq (h : Follows o t e n) (ks : List Bool) :
    seen (outcome (run e ks)) = Seen.map (placeOf e) (see o (id : ID → ID) t ks []) :=
  (Follows.see_run h (origins_placeOf e) ks).symm.trans (see_map (P := (id : ID → ID)) (placeOf e) ks [])

/-- **Exactly the right tables.** The query shows the outcomes of its source through `P` if and only if `P` has the
source's place for every identity that the query asks for. -/
theorem Follows.table_iff (h : Follows o t e n) {P : ID → Option Nat} :
    (∀ ks, see o P t ks [] = seen (outcome (run e ks))) ↔ ∀ i, Asks o t i → P i = placeOf e i := by
  have hs := fun ks => (see_map (o := o) (t := t) (P := (id : ID → ID)) P ks [])
  constructor
  · rintro hP i ⟨ks, hk⟩
    have := (hs ks).symm.trans ((hP ks).trans (Follows.outcome_eq h ks))
    rw [hk] at this
    exact Seen.need.inj this
  · intro hP ks
    refine (hs ks).trans (.trans ?_ (Follows.outcome_eq h ks).symm)
    refine Seen.map_eq_iff.mpr ?_
    split
    · rename_i v l r hk
      intro x hx
      rcases asked_in_log (Follows.plain h) (root_mem t) hk hx with hx | hx
      · exact (List.not_mem_nil hx).elim
      · exact hP _ hx
    · rename_i i hk; exact hP i ⟨ks, hk⟩
    · trivial

/-- **The finished runs decide it too.** So a table that is wrong at some wait is wrong at some end, and conversely. -/
theorem Follows.table_ends_iff (h : Follows o t e n) {P : ID → Option Nat} :
    (∀ ks v l r, see o (id : ID → ID) t ks [] = .ok v l r → see o P t ks [] = seen (outcome (run e ks))) ↔
      ∀ i, Asks o t i → P i = placeOf e i := by
  constructor
  · intro hP i hi
    obtain ⟨ks, v, l, r, hk, k, hm⟩ := Asks.ends (Follows.plain h) (Follows.finishes h) hi
    have := (see_map (o := o) (t := t) (P := (id : ID → ID)) P ks []).symm.trans
      ((hP ks _ _ _ hk).trans (Follows.outcome_eq h ks))
    rw [hk] at this
    exact Seen.map_eq_iff.mp this _ hm
  · exact fun hP ks _ _ _ _ => (Follows.table_iff h).mpr hP ks

/-! ### Identities and places -/

/-- Views that name places, each identity's own, show different identities differently. -/
theorem Seen.map_places {f g : ID → Option Nat} (hfg : ∀ {i j s}, f i = some s → g j = some s → i = j) :
    ∀ {x y : Seen ID a} {z : Out (Val a)}, seen z = Seen.map f x → seen z = Seen.map g y → x = y
  | .ok v l r, .ok v' l' r', .ok w m r'', h, h' => by
    obtain ⟨rfl, hl, rfl⟩ := Seen.ok.inj h
    obtain ⟨rfl, hl', rfl⟩ := Seen.ok.inj h'
    have key : ∀ {m : List Event} {l l' : List (ID × Bool)}, m.map eventView = l.map (fun d => (f d.1, d.2)) →
        m.map eventView = l'.map (fun d => (g d.1, d.2)) → l = l' := by
      intro m
      induction m with
      | nil => intro l l' h h'; rw [List.map_eq_nil_iff.mp h.symm, List.map_eq_nil_iff.mp h'.symm]
      | cons x m ih =>
        intro l l' h h'
        cases l with
        | nil => cases h
        | cons d l => cases l' with
          | nil => cases h'
          | cons d' l' =>
            obtain ⟨h₁, h₂⟩ := List.cons.inj h
            obtain ⟨h₁', h₂'⟩ := List.cons.inj h'
            obtain ⟨hf, ha⟩ := Prod.mk.inj h₁
            obtain ⟨hg, hb⟩ := Prod.mk.inj h₁'
            rw [ih h₂ h₂', show d = d' from Prod.ext (hfg hf.symm hg.symm) (ha.symm.trans hb)]
    rw [key hl hl']
  | .need i, .need j, .need s, h, h' => congrArg Seen.need (hfg (Seen.need.inj h).symm (Seen.need.inj h').symm)
  | .stuck, .stuck, _, _, _ => rfl
  | .ok _ _ _, .need _, .ok _ _ _, _, h' => nomatch h'
  | .ok _ _ _, .stuck, .ok _ _ _, _, h' => nomatch h'
  | .ok _ _ _, _, .need _, h, _ => nomatch h
  | .ok _ _ _, _, .stuck, h, _ => nomatch h
  | .need _, .ok _ _ _, .need _, _, h' => nomatch h'
  | .need _, .stuck, .need _, _, h' => nomatch h'
  | .need _, _, .ok _ _ _, h, _ => nomatch h
  | .need _, _, .stuck, h, _ => nomatch h
  | .stuck, .ok _ _ _, .stuck, _, h' => nomatch h'
  | .stuck, .need _, .stuck, _, h' => nomatch h'
  | .stuck, _, .ok _ _ _, h, _ => nomatch h
  | .stuck, _, .need _, h, _ => nomatch h

/-- **With one table for both sources, and a place for each identity, the index is agreement of the test.** One table
is enough for one direction (`Follows.both_agree`). Without distinct places the index refuses more. -/
theorem sameIds_iff_agree {e' : Tm [] a} {n' : Nat} {P : ID → Option Nat} (hP : Origins P e) (hP' : Origins P e')
    (hinj : ∀ {i j s}, P i = some s → P j = some s → i = j) : SameIds e n e' n' ↔ Agree e e' := by
  constructor
  · exact fun h => Follows.both_agree (follows_self e n) ((Follows.iff_ids (follows_self e n)).mpr h) hP hP'
  · intro h ks
    refine Seen.map_places (f := placeOf e) (g := placeOf e')
      (fun hi hj => hinj (hP _ _ hi) (hP' _ _ hj)) (Follows.outcome_eq (follows_self e n) ks) ?_
    rw [h ks]
    exact Follows.outcome_eq (follows_self e' n') ks

end Table

/-! ## A relabelled source -/

/-- The term with each label `i` replaced by `ρ i`. -/
def relabel (ρ : Nat → Nat) : {Γ : Ctx} → {a : Ty} → Tm Γ a → Tm Γ a
  | _, _, .lit b => .lit b
  | _, _, .choice i e₀ e₁ => .choice (ρ i) (relabel ρ e₀) (relabel ρ e₁)
  | _, _, .ite c e₀ e₁ => .ite (relabel ρ c) (relabel ρ e₀) (relabel ρ e₁)
  | _, _, .pair e₁ e₂ => .pair (relabel ρ e₁) (relabel ρ e₂)
  | _, _, .fst e => .fst (relabel ρ e)
  | _, _, .snd e => .snd (relabel ρ e)
  | _, _, .var x => .var x
  | _, _, .call x => .call x
  | _, _, .letS e e' => .letS (relabel ρ e) (relabel ρ e')
  | _, _, .letN e e' => .letN (relabel ρ e) (relabel ρ e')

section Relabel

variable (ρ : Nat → Nat)

theorem unlabel_relabel : ∀ {Γ : Ctx} {a : Ty} (e : Tm Γ a), unlabel (relabel ρ e) = unlabel e
  | _, _, .lit _ => rfl
  | _, _, .choice _ e₀ e₁ => by simp only [relabel, unlabel, unlabel_relabel e₀, unlabel_relabel e₁]
  | _, _, .ite c e₀ e₁ => by
    simp only [relabel, unlabel, unlabel_relabel c, unlabel_relabel e₀, unlabel_relabel e₁]
  | _, _, .pair e₁ e₂ => by simp only [relabel, unlabel, unlabel_relabel e₁, unlabel_relabel e₂]
  | _, _, .fst e => congrArg Tm.fst (unlabel_relabel e)
  | _, _, .snd e => congrArg Tm.snd (unlabel_relabel e)
  | _, _, .var _ => rfl
  | _, _, .call _ => rfl
  | _, _, .letS e e' => by simp only [relabel, unlabel, unlabel_relabel e, unlabel_relabel e']
  | _, _, .letN e e' => by simp only [relabel, unlabel, unlabel_relabel e, unlabel_relabel e']

theorem relabel_sites {Γ : Ctx} {a : Ty} (e : Tm Γ a) : (relabel ρ e).sites = e.sites :=
  (unlabel_sites _).symm.trans ((congrArg Tm.sites (unlabel_relabel ρ e)).trans (unlabel_sites e))

/-- **A query follows a term whatever its labels are changed to**, in one test or in all four. -/
theorem Follows.relabel_iff {α : Type} [Normalize α] {a : Ty} {o : Outputs α a} {t : α} {e : Tm [] a} {n : Nat} :
    Follows o t (relabel ρ e) n ↔ Follows o t e n := follows_labels (unlabel_relabel ρ e)

/-- The places of named code, relabelled. -/
def RowMap {Γ : Ctx} (π π' : Row PlaceName Γ) : Prop :=
  ∀ {a : Ty} (x : Var Γ (.code a)) (k : Nat) (rest : List Nat), π'.get x k rest = (Row.get π x k rest).map ρ

variable {ρ}

theorem RowMap.shared {Γ : Ctx} {π π' : Row PlaceName Γ} (h : RowMap ρ π π') {a : Ty} :
    RowMap ρ (.cons (b := .shared a) () π) (.cons (b := .shared a) () π')
  | _, .there x => h x

theorem RowMap.code {Γ : Ctx} {π π' : Row PlaceName Γ} (h : RowMap ρ π π') {a : Ty}
    {f f' : Nat → List Nat → Option Nat} (hf : ∀ k rest, f' k rest = (f k rest).map ρ) :
    RowMap ρ (.cons (b := .code a) f π) (.cons (b := .code a) f' π')
  | _, .here => hf
  | _, .there x => h x

/-- **The places of a relabelled term are the relabelled places.** -/
theorem place_relabel : ∀ {Γ : Ctx} {a : Ty} (e : Tm Γ a) {π π' : Row PlaceName Γ}, RowMap ρ π π' →
    ∀ (n k : Nat) (rest : List Nat), (relabel ρ e).place π' n k rest = (e.place π n k rest).map ρ
  | _, _, .lit _, _, _, _, _, _, _ => rfl
  | _, _, .choice _ e₀ e₁, π, π', h, n, k, rest => by
    simp only [relabel, Tm.place, relabel_sites]
    split
    · exact place_relabel e₀ h ..
    split
    · exact place_relabel e₁ h ..
    split
    · cases rest <;> rfl
    rfl
  | _, _, .ite c e₀ e₁, π, π', h, n, k, rest => by
    simp only [relabel, Tm.place, relabel_sites]
    split
    · exact place_relabel c h ..
    split
    · exact place_relabel e₀ h ..
    exact place_relabel e₁ h ..
  | _, _, .pair e₁ e₂, π, π', h, n, k, rest => by
    simp only [relabel, Tm.place, relabel_sites]
    split
    · exact place_relabel e₁ h ..
    exact place_relabel e₂ h ..
  | _, _, .fst e, _, _, h, n, k, rest => place_relabel e h n k rest
  | _, _, .snd e, _, _, h, n, k, rest => place_relabel e h n k rest
  | _, _, .var _, _, _, _, _, _, _ => rfl
  | _, _, .call x, π, π', h, n, k, rest => by
    simp only [relabel, Tm.place]
    split
    · cases rest with
      | nil => rfl
      | cons k rest => exact h x k rest
    rfl
  | _, _, .letS e e', π, π', h, n, k, rest => by
    simp only [relabel, Tm.place, relabel_sites]
    split
    · exact place_relabel e h ..
    exact place_relabel e' h.shared ..
  | _, _, .letN e e', π, π', h, n, k, rest => by
    simp only [relabel, Tm.place]
    exact place_relabel e' (h.code fun k rest => place_relabel e h 0 k rest) ..

theorem placeOf_relabel {a : Ty} (e : Tm [] a) (i : ID) : placeOf (relabel ρ e) i = (placeOf e i).map ρ := by
  match i with
  | .arg _ _ => rfl
  | .prog p =>
    unfold placeOf
    dsimp only
    split
    · rfl
    · exact place_relabel e (fun x => nomatch x) ..

/-- **A consistent relabelling**: the table goes with the source. -/
theorem Origins.relabel {a : Ty} {P : ID → Option Nat} {e : Tm [] a} (h : Origins P e) :
    Origins (fun i => (P i).map ρ) (relabel ρ e) := fun i site hi => by
  rw [placeOf_relabel] at hi
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hi
  show (P i).map ρ = _
  rw [h i s hs]
  rfl

theorem Seen.map_inj {β γ : Type} {a : Ty} {f : β → γ} (hf : ∀ {x y}, f x = f y → x = y) :
    ∀ {s s' : Seen β a}, Seen.map f s = Seen.map f s' → s = s'
  | .ok _ _ _, .ok _ _ _, h => by
    obtain ⟨rfl, hl, rfl⟩ := Seen.ok.inj h
    have : ∀ {l l' : List (β × Bool)}, l.map (fun d => (f d.1, d.2)) = l'.map (fun d => (f d.1, d.2)) → l = l' := by
      intro l
      induction l with
      | nil => intro l' h; cases l' with
        | nil => rfl
        | cons => cases h
      | cons x l ih => intro l' h; cases l' with
        | nil => cases h
        | cons y l' =>
          obtain ⟨h₁, h₂⟩ := List.cons.inj h
          rw [ih h₂, show x = y from Prod.ext (hf (congrArg Prod.fst h₁)) (congrArg (fun p : γ × Bool => p.2) h₁)]
    rw [this hl]
  | .need _, .need _, h => congrArg Seen.need (hf (Seen.need.inj h))
  | .stuck, .stuck, _ => rfl
  | .ok _ _ _, .need _, h => nomatch h
  | .ok _ _ _, .stuck, h => nomatch h
  | .need _, .ok _ _ _, h => nomatch h
  | .need _, .stuck, h => nomatch h
  | .stuck, .ok _ _ _, h => nomatch h
  | .stuck, .need _, h => nomatch h

/-- The outcomes of a relabelled source are the relabelled outcomes. -/
theorem outcome_relabel {a : Ty} (e : Tm [] a) (ks : List Bool) :
    seen (outcome (run (relabel ρ e) ks)) = Seen.map (Option.map ρ) (seen (outcome (run e ks))) := by
  rw [Follows.outcome_eq (n := 0) ((Follows.relabel_iff ρ).mpr (follows_self e 0)),
    Follows.outcome_eq (follows_self e 0),
    ← see_map (P := (id : ID → ID)) (placeOf (relabel ρ e)), ← see_map (P := (id : ID → ID)) (placeOf e)]
  refine .trans ?_ (see_map (P := placeOf e) (Option.map ρ) ks [])
  exact congrArg (fun P => see (refOutputs a) P (target e 0) ks []) (funext fun i => placeOf_relabel e i)

/-- **Both sources relabelled alike agree as before**, if no two labels become one. -/
theorem relabel_agree (hρ : ∀ {i j}, ρ i = ρ j → i = j) {a : Ty} {e e' : Tm [] a} :
    Agree (relabel ρ e) (relabel ρ e') ↔ Agree e e' :=
  forall_congr' fun ks => by
    constructor
    · intro h
      have h := congrArg seen h
      rw [outcome_relabel, outcome_relabel] at h
      refine seen_inj (Seen.map_inj (fun {x y} hxy => ?_) h)
      cases x <;> cases y <;> first
        | rfl
        | cases hxy
        | exact congrArg some (hρ (Option.some.inj hxy))
    · intro h
      exact seen_inj (by rw [outcome_relabel, outcome_relabel, h])

/-- Without that, one direction is left. -/
theorem relabel_agree_of {a : Ty} {e e' : Tm [] a} (h : Agree e e') : Agree (relabel ρ e) (relabel ρ e') :=
  fun ks => seen_inj (by rw [outcome_relabel, outcome_relabel, h ks])

end Relabel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.See.Follows.table_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Follows.table_iff
/-- info: 'Cleap.Trace.See.Follows.table_ends_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Follows.table_ends_iff
/-- info: 'Cleap.Trace.See.sameIds_iff_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sameIds_iff_agree
/-- info: 'Cleap.Trace.See.relabel_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms relabel_agree

end Cleap.Trace.See
