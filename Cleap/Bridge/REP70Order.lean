import Cleap.Bridge.REP60Alone
import Cleap.Bridge.REP60Envs
import Cleap.Bridge.REP70Count

/-!
# Cleap.Bridge.REP70Order: one order of all fields is enough (step REP70)

doc/TASK-LEAN-AFTER-811.md; doc/DESIGN.md D24, D33, Q22. Two programs have environments of their own, of any type, and
a piece that gives a bit. Say no test tells apart the environments alone when all fields are asked for in one order `g`,
nor the two programs when all fields are asked for in another order `g'`, and then the result.

* **`order_from_result`**: then no test tells the environments apart in the order `g'` either.

The reason is a count. After all fields the piece knows nothing of the environment but the values. If the fields ended
later in one program, for some values, then the piece would have fewer runs left there. But the whole runs with these
values are equally many, and so are the runs of the fields: their number doesn't depend on the order.
-/

namespace Cleap.Trace.Obs.Uses

open KicsLean
open FieldsEnv (Reading Within Pace Stage ends field res)
open PairEnv (Two)

/-! ## The first part of a list of demands -/

section Parts

variable {a a' : Ty} {x : L a} {x' : L a'} {P P' : ID → Option Nat}

theorem demands_length : ∀ {g : List (Leaf a)} {D D' : DecisionMap} {ks r vs : List Bool},
    demands g x D ks = .ok vs D' r → vs.length = g.length
  | [], _, _, _, _, _, h => by cases h; rfl
  | l :: g, D, D', ks, r, vs, h => by
    change (demand l x D ks).bind _ = _ at h
    cases hr : demand l x D ks with
    | need i => rw [hr] at h; cases h
    | bad => rw [hr] at h; cases h
    | ok v D₁ r₁ =>
      rw [hr] at h
      change (demands g x D₁ r₁).bind _ = _ at h
      cases hr' : demands g x D₁ r₁ with
      | need i => rw [hr'] at h; cases h
      | bad => rw [hr'] at h; cases h
      | ok ws D₂ r₂ => rw [hr'] at h; cases h; exact congrArg (· + 1) (demands_length hr')

/-- Alternatives that are left over stay. -/
theorem demands_more {g : List (Leaf a)} {D D' : DecisionMap} {u vs : List Bool} (h : demands g x D u = .ok vs D' [])
    (r : List Bool) : demands g x D (u ++ r) = .ok vs D' r := by
  obtain ⟨⟨u', hu, m⟩, _, _⟩ := demands_ends g _ h
  rw [List.append_nil] at hu
  subst hu
  exact m r

/-- **If the first demands end at the same time, they are alike when the whole is.** -/
theorem first_part {g t : List (Leaf a)} {g' t' : List (Leaf a')} (hg : g.length = g'.length)
    (hb : ∀ s ks, demands s x [] ks ≠ .bad) (hb' : ∀ s ks, demands s x' [] ks ≠ .bad)
    (hm : ∀ {D u vs}, demands g x [] u = .ok vs D [] → ∃ w zs E, demands t x D w = .ok zs E [])
    (whole : ∀ ks, LikeLog P P' (demands (g ++ t) x [] ks) (demands (g' ++ t') x' [] ks))
    (l₁ : ∀ {u vs D i}, demands g x [] u = .ok vs D [] → demands g' x' [] u ≠ .need i)
    (l₂ : ∀ {u vs D i}, demands g' x' [] u = .ok vs D [] → demands g x [] u ≠ .need i) (ks : List Bool) :
    LikeLog P P' (demands g x [] ks) (demands g' x' [] ks) := by
  have at_ : ∀ {b : Ty} {z : L b} {s : List (Leaf b)} {ks r vs D}, demands s z [] ks = .ok vs D r →
      ∃ u, ks = u ++ r ∧ demands s z [] u = .ok vs D [] := fun h => by
    obtain ⟨⟨u, hu, m⟩, _, _⟩ := demands_ends _ _ h
    exact ⟨u, hu, by have := m []; rwa [List.append_nil] at this⟩
  have front : ∀ {b : Ty} {z : L b} {s : List (Leaf b)} {u r vs D}, (∀ ks, demands s z [] ks ≠ .bad) → r ≠ [] →
      demands s z [] (u ++ r) = .ok vs D [] → ∃ i, demands s z [] u = .need i := fun {b z s u r vs D} hb hr h => by
    cases hu : demands s z [] u with
    | need i => exact ⟨i, rfl⟩
    | bad => exact (hb u hu).elim
    | ok ws E q =>
      obtain ⟨u', rfl, h'⟩ := at_ hu
      have := demands_more h' (q ++ r)
      rw [← List.append_assoc, h] at this
      exact (hr (List.append_eq_nil_iff.mp (Walk.ok.inj this).2.2.symm).2).elim
  have w := whole ks
  rw [FieldsEnv.demands_append, FieldsEnv.demands_append] at w
  cases hF : demands g x [] ks with
  | bad => exact (hb _ _ hF).elim
  | need i =>
    cases hG : demands g' x' [] ks with
    | bad => exact (hb' _ _ hG).elim
    | need j => rw [hF, hG] at w; exact w
    | ok vs E r =>
      obtain ⟨u, rfl, hu⟩ := at_ hG
      cases hu' : demands g x [] u with
      | need j => exact (l₂ hu hu').elim
      | bad => exact (hb _ _ hu').elim
      | ok ws D q =>
        obtain ⟨u', rfl, h'⟩ := at_ hu'
        rw [List.append_assoc, demands_more h'] at hF
        cases hF
  | ok vs D r =>
    obtain ⟨u, rfl, hu⟩ := at_ hF
    cases hG : demands g' x' [] (u ++ r) with
    | bad => exact (hb' _ _ hG).elim
    | need j =>
      cases hu' : demands g' x' [] u with
      | need j => exact (l₁ hu hu').elim
      | bad => exact (hb' _ _ hu').elim
      | ok ws E q =>
        obtain ⟨u', rfl, h'⟩ := at_ hu'
        rw [List.append_assoc, demands_more h'] at hG
        cases hG
    | ok ws E r' =>
      obtain ⟨u', e₀, hu'⟩ := at_ hG
      rcases Reruns.fronts e₀ with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨i, hi⟩ := front (hb' _) hq hu'
        exact (l₁ hu hi).elim
      · obtain ⟨i, hi⟩ := front (hb _) hq hu
        exact (l₂ hu' hi).elim
      · -- Both end here. A whole run shows the values and the events.
        obtain ⟨q, zs, F, hq⟩ := hm hu
        have a := whole (u ++ q)
        rw [FieldsEnv.demands_append, FieldsEnv.demands_append, demands_more hu, demands_more hu'] at a
        change LikeLog _ _ ((demands t x D q).bind _) ((demands t' x' E q).bind _) at a
        rw [hq] at a
        cases hq' : demands t' x' E q with
        | need j => rw [hq'] at a; exact a.elim
        | bad => rw [hq'] at a; exact a.elim
        | ok zs' G s =>
          rw [hq'] at a
          obtain ⟨rfl, hv, hl⟩ := a
          refine ⟨rfl, (List.append_inj hv (by rw [demands_length hu, demands_length hu', hg])).1, ?_⟩
          obtain ⟨n, rfl⟩ := (demands_adds t x).more hq
          obtain ⟨n', rfl⟩ := (demands_adds t' x').more hq'
          rw [List.map_append, List.map_append] at hl
          refine (List.append_inj' hl ?_).2
          rw [List.length_map, List.length_map, Reruns.sized (FieldsEnv.demands_reading ..) (hb _) hu,
            Reruns.sized (FieldsEnv.demands_reading ..) (hb' _) hu']

/-- The value of `l`, among the values `ws` of the bits `g`. -/
def valueIn [DecidableEq (Leaf a)] : List (Leaf a) → List Bool → Leaf a → Bool
  | m :: g, v :: ws, l => if l = m then v else valueIn g ws l
  | _, _, _ => false

/-- What `x` says of a bit in this map. -/
def valueAt (x : L a) (D : DecisionMap) (l : Leaf a) : Bool := match demand l x D [] with
  | .ok v _ _ => v
  | _ => false

theorem valueIn_map {ν : Leaf a → Bool} : ∀ {g : List (Leaf a)} {l : Leaf a}, l ∈ g → valueIn g (g.map ν) l = ν l
  | m :: g, l, h => by
    show (if l = m then ν m else valueIn g (g.map ν) l) = ν l
    by_cases e : l = m
    · rw [ite_eq_left e, e]
    · exact (ite_eq_right e).trans (valueIn_map ((List.mem_cons.mp h).resolve_left e))

/-- Bits that are known. -/
theorem known_values {D : DecisionMap} : ∀ {g : List (Leaf a)} {vs : List Bool},
    (∀ ks, demands g x D ks = .ok vs D ks) → vs = g.map (valueAt x D)
  | g, vs, h => by
    obtain ⟨ws, hw⟩ : ∃ ws, (∀ r, demands g x D r = .ok ws D r) ∧ ws = g.map (valueAt x D) := by
      have known := fun l hl => FieldsEnv.settled_of_ok (h []) l hl
      clear h
      induction g with
      | nil => exact ⟨[], fun _ => rfl, rfl⟩
      | cons l g ih =>
        obtain ⟨v, hv⟩ := known l List.mem_cons_self
        obtain ⟨ws, h₁, h₂⟩ := ih fun m hm => known m (List.mem_cons_of_mem _ hm)
        have hv := hv D (Ext.refl D)
        refine ⟨v :: ws, fun r => ?_, ?_⟩
        · show (demand l x D r).bind _ = _
          rw [hv]
          show (demands g x D r).bind _ = _
          rw [h₁]
          rfl
        · have : valueAt x D l = v := by unfold valueAt; rw [hv]
          rw [List.map_cons, this, h₂]
    rw [← hw.2]
    exact (Walk.ok.inj ((h []).symm.trans (hw.1 []))).1

/-- **The number of runs with given values doesn't depend on the order of the bits.** -/
theorem ends_order {g t : List (Leaf a)} (hgt : ∀ l ∈ g, l ∈ t) (htg : ∀ l ∈ t, l ∈ g) {n : Nat}
    (hg : Within (demands g x) n []) (ht : Within (demands t x) n []) (vs : List Bool) :
    ends (fun z => decide (z = vs)) (demands t x) n [] =
      ends (fun ws => decide (t.map (valueIn g ws) = vs)) (demands g x) n [] := by
  have known : ∀ {g t : List (Leaf a)}, (∀ l ∈ t, l ∈ g) →
      ∀ E, FieldsEnv.Done (demands g x) E → FieldsEnv.Done (demands t x) E :=
    fun h _ ⟨_, hd⟩ => FieldsEnv.demands_known fun l hl => FieldsEnv.settled_of_ok (hd []) l (h l hl)
  refine FieldsEnv.ends_same (FieldsEnv.demands_reading ..) (FieldsEnv.demands_reading ..)
    (fun _ _ h => nomatch h) ht hg (fun E _ _ => known htg E) (fun E y y' _ _ hy hy' => ?_) fun E _ _ => known hgt E
  have e : t.map (valueIn g y') = y := by
    rw [known_values hy, known_values hy']
    exact List.map_congr_left fun l hl => valueIn_map (htg l hl)
  rw [e]

end Parts

/-! ## The fields, and then the result -/

section Env

variable {c : Ty} (d : Tm [] c) (e : Tm [.shared c] .bit)

theorem both_bad (D : DecisionMap) (hD : TwoMap D) (g : List (Leaf (.pair c .bit))) (ks : List Bool) :
    demands g (FieldsEnv.both d e) D ks ≠ .bad :=
  ((copy_local (pack d e) 0 [] hD fun _ _ => rfl).demands g (PairEnv.beside_refl ..) ks).left

variable {d}

/-- What demands of the environment decide. -/
theorem env_new {g : List (Leaf c)} {u r vs : List Bool} {E : DecisionMap}
    (h : demands g (envOf d) [] u = .ok vs E r) : TwoMap E ∧ ∀ x ∈ E, OfEnv d x.1 := by
  have := PairEnv.root_run d g u
  change Like _ _ (demands g (envOf d) [] u) (demands g (envOf d) [] u) at this
  rw [h] at this
  obtain ⟨_, _, n, hn, _, hT, hR⟩ := this
  rw [List.append_nil] at hn
  exact hn ▸ ⟨hT, hR⟩

/-- Two runs with the same values: each bit is known after both, with one value. -/
theorem settled_same {a : Ty} {x : L a} : ∀ {g : List (Leaf a)} {D D' E E' : DecisionMap} {ks r js s vs : List Bool},
    demands g x D ks = .ok vs D' r → demands g x E js = .ok vs E' s →
    ∀ l ∈ g, ∃ v, FieldsEnv.Settled x l v D' ∧ FieldsEnv.Settled x l v E'
  | [], _, _, _, _, _, _, _, _, _, _, _, _, hl => (List.not_mem_nil hl).elim
  | m :: g, D, D', E, E', ks, r, js, s, vs, h, h', l, hl => by
    have split : ∀ {D D' : DecisionMap} {ks r : List Bool}, demands (m :: g) x D ks = .ok vs D' r → ∃ v ws D₁ r₁,
        vs = v :: ws ∧ demand m x D ks = .ok v D₁ r₁ ∧ demands g x D₁ r₁ = .ok ws D' r := by
      intro D D' ks r h
      change (demand m x D ks).bind _ = _ at h
      cases hr : demand m x D ks with
      | need i => rw [hr] at h; cases h
      | bad => rw [hr] at h; cases h
      | ok v D₁ r₁ =>
        rw [hr] at h
        change (demands g x D₁ r₁).bind _ = _ at h
        cases hr' : demands g x D₁ r₁ with
        | need i => rw [hr'] at h; cases h
        | bad => rw [hr'] at h; cases h
        | ok ws D₂ r₂ => rw [hr'] at h; cases h; exact ⟨v, ws, D₁, r₁, rfl, rfl, hr'⟩
    obtain ⟨v, ws, D₁, r₁, rfl, h₁, h₂⟩ := split h
    obtain ⟨v', ws', E₁, s₁, e, h₁', h₂'⟩ := split h'
    cases e
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨v, .mono (demand_ends _ x h₁).settled (demands_ends g x h₂).ext,
        .mono (demand_ends _ x h₁').settled (demands_ends g x h₂').ext⟩
    · exact settled_same h₂ h₂' l hl

theorem known_same {a : Ty} {x : L a} {D E : DecisionMap} : ∀ {t : List (Leaf a)},
    (∀ l ∈ t, ∃ v, FieldsEnv.Settled x l v D ∧ FieldsEnv.Settled x l v E) →
    ∃ vs, ∀ r, demands t x D r = .ok vs D r ∧ demands t x E r = .ok vs E r
  | [], _ => ⟨[], fun _ => ⟨rfl, rfl⟩⟩
  | l :: t, h => by
    obtain ⟨v, h₁, h₂⟩ := h l List.mem_cons_self
    obtain ⟨vs, hvs⟩ := known_same fun m hm => h m (List.mem_cons_of_mem _ hm)
    refine ⟨v :: vs, fun r => ⟨?_, ?_⟩⟩
    · show (demand l x D r).bind _ = _
      rw [h₁ D (Ext.refl D)]
      show (demands t x D r).bind _ = _
      rw [(hvs r).1]
      rfl
    · show (demand l x E r).bind _ = _
      rw [h₂ E (Ext.refl E)]
      show (demands t x E r).bind _ = _
      rw [(hvs r).2]
      rfl

/-- **A run of the piece in two maps in which all fields are known with the same values**, and that say the same of all
other choices. -/
theorem piece_same {D E : DecisionMap} (hD : TwoMap D)
    (h : ∀ l : Leaf c, ∃ v, FieldsEnv.Settled (envOf d) l v D ∧ FieldsEnv.Settled (envOf d) l v E)
    (hl : ∀ i, ¬ OfEnv d i → D.lookup i = E.lookup i) (ks : List Bool) :
    Like (· = ·) (fun v _ v' _ => v = v') (demand .bit (FieldsEnv.piece d e) D ks)
      (demand .bit (FieldsEnv.piece d e) E ks) := by
  let I : DecisionMap → DecisionMap → Prop := fun F G => TwoMap F ∧ Ext D F ∧ Ext E G ∧
    ∀ i, ¬ OfEnv d i → F.lookup i = G.lookup i
  have own : ∀ i, ¬ OfEnv d i → Free (· = ·) I i := fun i hi => by
    refine ⟨rfl, fun h => h.2.2.2 i hi, fun h hd => two_look h.1 hd, ?_⟩
    rintro F G ⟨T, x₁, x₂, s⟩ hF k
    have hG := (s i hi).symm.trans hF
    exact ⟨T.cons i k, x₁.trans (Ext.cons hF _), x₂.trans (Ext.cons hG _), fun j hj =>
      LookOn.cons (R := fun j => ¬ OfEnv d j) s (i, dec k) j hj⟩
  have env : SimVal (· = ·) I c (envOf d) (envOf d) := fun l F G hI r => by
    obtain ⟨v, h₁, h₂⟩ := h l
    rw [h₁ F hI.2.1, h₂ G hI.2.2.1]
    exact ⟨rfl, rfl, hI⟩
  have hF : Fits (Free (· = ·) I) e (.cons (b := .shared c) () .nil) [] (0 + d.sites) := by
    refine fits_of_placed (κ := Unit) (P := fun _ => FieldsEnv.pieceOnly d e)
      (π := fun _ => .cons (b := .shared c) () .nil) (fun i site hi => own i ?_) e (fun _ k hk hk' q => ?_)
      (.shared .nil)
    · rintro ⟨q, k, rfl, _, hk⟩
      have hi := hi ()
      rw [FieldsEnv.pieceOnly_prog, ite_eq_left hk] at hi
      cases hi
    · have hk := Nat.not_lt.mpr hk
      exact ((FieldsEnv.pieceOnly_prog e q k).trans (ite_eq_right hk)).trans (place_body d e .nil _ hk)
  exact (tr_sim 0 e hF (.shared env .nil) .bit D E ⟨hD, Ext.refl D, Ext.refl E, hl⟩ ks).imp fun _ _ _ _ h => h.1

/-- **All fields and then the result**, as two readings: the second depends on the values of the fields alone. -/
theorem stage {g : List (Leaf c)} (hg : ∀ l, l ∈ g) {n : Nat}
    (hw : Within (demands (g.map field) (FieldsEnv.both d e)) n []) :
    Stage (demands (g.map field) (FieldsEnv.both d e)) (demands [res] (FieldsEnv.both d e)) n where
  first := FieldsEnv.demands_reading ..
  second := FieldsEnv.demands_reading ..
  bound := hw
  whole ks h := by
    have a := both_bad d e [] Reruns.two_nil (g.map field ++ [res]) ks
    rw [FieldsEnv.demands_append] at a
    unfold FieldsEnv.thenRun at h
    cases hr : demands (g.map field) (FieldsEnv.both d e) [] ks with
    | need i => rw [hr] at h; cases h
    | bad => rw [hr] at a; exact a rfl
    | ok vs D r =>
      rw [hr] at h a
      change (demands [res] (FieldsEnv.both d e) D r).bind _ = _ at h
      change (demands [res] (FieldsEnv.both d e) D r).bind _ ≠ _ at a
      cases hr' : demands [res] (FieldsEnv.both d e) D r with
      | need i => rw [hr'] at h; cases h
      | bad => rw [hr'] at a; exact a rfl
      | ok ws E s => rw [hr'] at h; cases h
  after h := by
    rw [FieldsEnv.both_env] at h
    exact FieldsEnv.demands_within _ _ (both_bad d e _ (env_new h).1 _)
  only := fun {u u' y E E'} h h' ks => by
    rw [FieldsEnv.both_env] at h h'
    obtain ⟨TE, RE⟩ := env_new h
    obtain ⟨TE', RE'⟩ := env_new h'
    have off : ∀ {E : DecisionMap}, (∀ x ∈ E, OfEnv d x.1) → ∀ i, ¬ OfEnv d i → E.lookup i = none := fun R i hi => by
      have := LookOn.outside (R := fun j => ¬ OfEnv d j) (D := []) (fun x hx hu => hu (R x hx)) i hi
      rwa [List.append_nil] at this
    have a := piece_same e TE (fun l => settled_same h h' l (hg l))
      (fun i hi => (off RE i hi).trans (off RE' i hi).symm) ks
    show Like _ _ ((demand .bit (FieldsEnv.piece d e) E ks).bind _) ((demand .bit (FieldsEnv.piece d e) E' ks).bind _)
    revert a
    cases demand .bit (FieldsEnv.piece d e) E ks <;> cases demand .bit (FieldsEnv.piece d e) E' ks <;> intro a <;>
      first | exact a.elim | trivial | exact ⟨a.1, trivial⟩

/-- **One order of all fields is enough.** If the environments agree when all fields are asked for in the order `g`, and
the programs agree when all fields are asked for in the order `g'` and then the result, then the environments agree in
the order `g'` too. -/
theorem order_from_result {d d' : Tm [] c} {e e' : Tm [.shared c] .bit} {P P' : ID → Option Nat} {g g' : List (Leaf c)}
    (hg : ∀ l, l ∈ g) (hg' : ∀ l, l ∈ g')
    (h : ∀ ks, LikeLog P P' (demands g (envOf d) [] ks) (demands g (envOf d') [] ks))
    (h' : ∀ ks, LikeLog P P' (demands (g'.map field ++ [res]) (FieldsEnv.both d e) [] ks)
      (demands (g'.map field ++ [res]) (FieldsEnv.both d' e') [] ks)) (ks : List Bool) :
    LikeLog P P' (demands g' (envOf d) [] ks) (demands g' (envOf d') [] ks) := by
  have ne : TwoMap [] := Reruns.two_nil
  have all : ∀ {g t : List (Leaf c)}, (∀ l, l ∈ t) → ∀ l ∈ g.map field, l ∈ t.map field := fun ht l hl => by
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hl
    exact List.mem_map.mpr ⟨m, ht m, rfl⟩
  -- One number of choices for all the readings.
  have bound : ∀ (b : Tm [] c) (k : Tm [.shared c] .bit) (g : List (Leaf c)), ∃ n,
      Within (demands (g.map field) (FieldsEnv.both b k)) n [] := fun b k g =>
    FieldsEnv.demands_within _ _ (both_bad b k [] ne _)
  obtain ⟨n₁, w₁⟩ := bound d e g
  obtain ⟨n₂, w₂⟩ := bound d' e' g
  obtain ⟨n₃, w₃⟩ := bound d e g'
  obtain ⟨n₄, w₄⟩ := bound d' e' g'
  let n := n₁ + n₂ + n₃ + n₄
  have w₁ : Within _ n [] := w₁.le (by omega)
  have w₂ : Within _ n [] := w₂.le (by omega)
  have w₃ : Within _ n [] := w₃.le (by omega)
  have w₄ : Within _ n [] := w₄.le (by omega)
  have same : ∀ vs, ends (fun z => decide (z = vs)) (demands (g'.map field) (FieldsEnv.both d e)) n [] =
      ends (fun z => decide (z = vs)) (demands (g'.map field) (FieldsEnv.both d' e')) n [] := fun vs => by
    rw [ends_order (all hg') (all hg) w₁ w₃, ends_order (all hg') (all hg) w₂ w₄]
    refine FieldsEnv.ends_like (FieldsEnv.demands_reading ..) (FieldsEnv.demands_reading ..) _ fun ks => ?_
    have := h ks
    rw [FieldsEnv.both_env, FieldsEnv.both_env]
    revert this
    change LikeLog _ _ (demands g (copy d 0 []) [] ks) (demands g (copy d' 0 []) [] ks) → _
    cases demands g (copy d 0 []) [] ks <;> cases demands g (copy d' 0 []) [] ks <;> intro a <;>
      first | exact a.elim | trivial | exact ⟨a.1, by rw [a.2.1]⟩
  have whole : ∀ ks, Like (fun _ _ => True) (fun y _ y' _ => y = y')
      (FieldsEnv.thenRun (demands (g'.map field) (FieldsEnv.both d e)) (demands [res] (FieldsEnv.both d e)) [] ks)
      (FieldsEnv.thenRun (demands (g'.map field) (FieldsEnv.both d' e')) (demands [res] (FieldsEnv.both d' e')) []
        ks) :=
      fun ks => by
    have a := h' ks
    rw [FieldsEnv.demands_append, FieldsEnv.demands_append] at a
    unfold FieldsEnv.thenRun
    cases hr : demands (g'.map field) (FieldsEnv.both d e) [] ks with
    | bad => rw [hr] at a; exact a.elim
    | need i =>
      rw [hr] at a
      cases hr' : demands (g'.map field) (FieldsEnv.both d' e') [] ks with
      | bad => rw [hr'] at a; exact a.elim
      | need j => trivial
      | ok vs' E r' =>
        rw [hr'] at a
        change Like _ _ _ ((demands [res] (FieldsEnv.both d' e') E r').bind _) at a
        change Like _ _ _ ((demands [res] (FieldsEnv.both d' e') E r').bind _)
        revert a
        cases demands [res] (FieldsEnv.both d' e') E r' <;> intro a <;> first | exact a.elim | trivial
    | ok vs D r =>
      rw [hr] at a
      cases hr' : demands (g'.map field) (FieldsEnv.both d' e') [] ks with
      | bad => rw [hr'] at a; exact a.right.elim rfl
      | need i =>
        rw [hr'] at a
        change Like _ _ ((demands [res] (FieldsEnv.both d e) D r).bind _) _ at a
        change Like _ _ ((demands [res] (FieldsEnv.both d e) D r).bind _) _
        revert a
        cases demands [res] (FieldsEnv.both d e) D r <;> intro a <;> first | exact a.elim | trivial
      | ok vs' E r' =>
        rw [hr'] at a
        change LikeLog _ _ ((demands [res] (FieldsEnv.both d e) D r).bind _)
          ((demands [res] (FieldsEnv.both d' e') E r').bind _) at a
        change Like _ _ ((demands [res] (FieldsEnv.both d e) D r).bind _)
          ((demands [res] (FieldsEnv.both d' e') E r').bind _)
        have hv : vs.length = vs'.length := (demands_length hr).trans (demands_length hr').symm
        revert a
        cases demands [res] (FieldsEnv.both d e) D r <;> cases demands [res] (FieldsEnv.both d' e') E r' <;>
          intro a <;> first | exact a.elim | trivial | exact ⟨a.1, (List.append_inj a.2.1 hv).1⟩
  have late : ∀ {u vs D i}, demands (g'.map field) (FieldsEnv.both d e) [] u = .ok vs D [] →
      demands (g'.map field) (FieldsEnv.both d' e') [] u ≠ .need i :=
    fun hu hi => FieldsEnv.not_late (stage e hg' w₃) (stage e' hg' w₄) same whole hu hi
  have late' : ∀ {u vs D i}, demands (g'.map field) (FieldsEnv.both d' e') [] u = .ok vs D [] →
      demands (g'.map field) (FieldsEnv.both d e) [] u ≠ .need i :=
    fun hu hi => FieldsEnv.not_late (stage e' hg' w₄) (stage e hg' w₃) (fun vs => (same vs).symm)
      (fun ks => (whole ks).symm.imp fun _ _ _ _ h => h.symm) hu hi
  have := first_part rfl (fun s => both_bad d e [] ne s) (fun s => both_bad d' e' [] ne s) (fun {D u vs} hu => by
    rw [FieldsEnv.both_env] at hu
    obtain ⟨M, w⟩ := FieldsEnv.demands_within [res] (FieldsEnv.both d e) (both_bad d e D (env_new hu).1 [res])
    exact w.run (FieldsEnv.demands_reading ..)) h' late late' ks
  rwa [FieldsEnv.both_env, FieldsEnv.both_env] at this

end Env

end Cleap.Trace.Obs.Uses
