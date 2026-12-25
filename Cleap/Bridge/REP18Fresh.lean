import Cleap.Bridge.REP18Pack
library_module bridge

/-!
# Cleap.Bridge.REP18Fresh: a coin of its own in place of an environment (step REP18)

doc/TASK-LEAN-PARALLEL-501.md; doc/DESIGN.md D24, D33, Q22. A piece `e` has one free shared bit `x`. Its translation
is compared here with itself, with two things in the place of `x`: the translation `X` of a closed environment, and a
**coin of its own**, a choice between `false` and `true` whose number `σ` nothing else has.

* `Exp D D★`: the two maps say the same of the piece's choices, and if the coin is decided in `D★`, then `X` is known
  in `D`, with the same value.
* `Step`: one step of a reading. Both have the same result; or both wait at a choice of the piece; or the coin is
  open, and the other reading asks `X` first. `Sub`: every demand of a bit takes such steps.
* **`tr_sub`**, by induction on the piece: the two translations are in this relation. A demand of the piece meets `x`
  where the other meets the coin, so the tree of the piece **with the coin in it** says when `x` is asked for, and what
  happens for each value.
* **`transfer`**: so if two pieces are related with the coin, they are related in every environment.
-/

namespace Cleap.Trace.Obs

open KicsLean

/-! ## Values without errors -/

/-- No demand of a bit is an error, and maps keep to two alternatives. -/
def Sound {a : Ty} (x : L a) : Prop := SimVal (fun _ _ => True) (fun D E => D = E ∧ TwoMap D) a x x

theorem Sound.free (i : ID) : Free (fun _ _ => True) (fun D E => D = E ∧ TwoMap D) i :=
  ⟨trivial, fun h => by rw [h.1], fun h hd => two_look h.2 hd, fun h _ k => ⟨by rw [h.1], h.2.cons i k⟩⟩

theorem Sound.ne {a : Ty} {x : L a} (h : Sound x) (l : Leaf a) {D : DecisionMap} (hD : TwoMap D) (ks : List Bool) :
    demand l x D ks ≠ .bad := (h l D D ⟨rfl, hD⟩ ks).left

theorem Sound.two {a : Ty} {x : L a} (h : Sound x) {l : Leaf a} {D D' : DecisionMap} (hD : TwoMap D)
    {ks ks' : List Bool} {v : Bool} (hr : demand l x D ks = .ok v D' ks') : TwoMap D' := by
  have := h l D D ⟨rfl, hD⟩ ks
  rw [hr] at this
  exact this.2.2.2

section Sub

/- `J i j`: the choice `i` of the piece is `j` in the other translation. `St`: the coins. -/
variable (J : ID → ID → Prop) (St : ID → Prop) (X : L .bit)

/-- **The two maps**: with the environment's translation `X`, and with coins of their own. -/
structure Exp (D D' : DecisionMap) : Prop where
  two : TwoMap D
  two' : TwoMap D'
  look : ∀ i j, J i j → D.lookup i = D'.lookup j
  known : ∀ j v, St j → D'.lookup j = some (dec v) → ∀ ks, demand .bit X D ks = .ok v D ks

/-- One reading of a bit: the result, whatever is decided later. -/
def Fixed (o : DecisionMap → List Bool → Walk Bool) (v : Bool) (D : DecisionMap) : Prop :=
  ∀ E, Ext D E → TwoMap E → ∀ ks, o E ks = .ok v E ks

/-- A reading that waits for the choice `i`, and takes the next alternative for it. -/
structure Waits (o : DecisionMap → List Bool → Walk Bool) (i : ID) (D : DecisionMap) : Prop where
  lone : D.lookup i = none
  stop : o D [] = .need i
  go : ∀ k ks, o D (k :: ks) = o ((i, dec k) :: D) ks

/-- **One step of two readings**, at two maps. -/
inductive Step (σ : ID) (o o' : DecisionMap → List Bool → Walk Bool) (D D' : DecisionMap) : Prop
  | done (v : Bool) (h : Fixed o v D) (h' : Fixed o' v D')
  | own (i j : ID) (hJ : J i j) (h : Waits o i D) (h' : Waits o' j D')
  | ask (h : ∀ ks, o D ks = (demand .bit X D ks).bind fun _ D ks => o D ks) (h' : Waits o' σ D')

/-- **Two values of which every demand takes such steps.** The coin is `σ`. -/
structure Sub (σ : ID) (a : Ty) (x x' : L a) : Prop where
  sound : Sound x
  sound' : Sound x'
  step : ∀ (l : Leaf a) (D D' : DecisionMap), Exp J St X D D' → Step J X σ (demand l x) (demand l x') D D'

variable {J St X} {σ : ID} {a : Ty}

theorem Fixed.congr {o o₁ : DecisionMap → List Bool → Walk Bool} {v : Bool} {D : DecisionMap} (h : Fixed o v D)
    (he : ∀ E, Ext D E → TwoMap E → ∀ ks, o₁ E ks = o E ks) : Fixed o₁ v D :=
  fun E hE hT ks => (he E hE hT ks).trans (h E hE hT ks)

theorem Waits.congr {o o₁ : DecisionMap → List Bool → Walk Bool} {i : ID} {D : DecisionMap} (h : Waits o i D)
    (hD : TwoMap D) (he : ∀ E, Ext D E → TwoMap E → ∀ ks, o₁ E ks = o E ks) : Waits o₁ i D :=
  ⟨h.lone, (he D (Ext.refl D) hD _).trans h.stop, fun k ks => (he D (Ext.refl D) hD _).trans ((h.go k ks).trans
    (he _ (Ext.cons h.lone _) (hD.cons i k) _).symm)⟩

/-- What follows an environment's reading may use that the map has grown. -/
theorem bind_ext {β : Type} {x : L a} (hx : Sound x) {l : Leaf a} {D : DecisionMap} (hD : TwoMap D) {ks : List Bool}
    {f g : Bool → DecisionMap → List Bool → Walk β} (h : ∀ v E ks, Ext D E → TwoMap E → f v E ks = g v E ks) :
    (demand l x D ks).bind f = (demand l x D ks).bind g := by
  cases hr : demand l x D ks with
  | ok v E r => exact h v E r (demand_ends l x hr).ext (hx.two hD hr)
  | need i => rfl
  | bad => rfl

theorem Step.congr (hX : Sound (a := .bit) X) {o o' o₁ o₁' : DecisionMap → List Bool → Walk Bool} {D D' : DecisionMap}
    (hD : TwoMap D) (hD' : TwoMap D') (h : Step J X σ o o' D D')
    (he : ∀ E, Ext D E → TwoMap E → ∀ ks, o₁ E ks = o E ks)
    (he' : ∀ E, Ext D' E → TwoMap E → ∀ ks, o₁' E ks = o' E ks) : Step J X σ o₁ o₁' D D' := by
  cases h with
  | done v h h' => exact .done v (h.congr he) (h'.congr he')
  | own i j hJ h h' => exact .own i j hJ (h.congr hD he) (h'.congr hD' he')
  | ask h h' =>
    refine .ask (fun ks => ?_) (h'.congr hD' he')
    refine (he D (Ext.refl D) hD ks).trans ((h ks).trans ?_)
    exact (bind_ext hX hD fun _ E ks hE hT => he E hE hT ks).symm

/-- One reading after another. -/
theorem Step.bind (hX : Sound (a := .bit) X) {o o' : DecisionMap → List Bool → Walk Bool} {D D' : DecisionMap}
    {f f' : Bool → DecisionMap → List Bool → Walk Bool}
    (hD : TwoMap D) (hD' : TwoMap D') (h : Step J X σ o o' D D') (hf : ∀ v, Step J X σ (f v) (f' v) D D') :
    Step J X σ (fun D ks => (o D ks).bind f) (fun D ks => (o' D ks).bind f') D D' := by
  cases h with
  | done v h h' =>
    exact (hf v).congr hX hD hD' (fun E hE hT ks => by rw [h E hE hT ks]; rfl)
      (fun E hE hT ks => by rw [h' E hE hT ks]; rfl)
  | own i j hJ h h' =>
    exact .own i j hJ ⟨h.lone, by rw [h.stop]; rfl, fun k ks => by rw [h.go]⟩
      ⟨h'.lone, by rw [h'.stop]; rfl, fun k ks => by rw [h'.go]⟩
  | ask h h' =>
    exact .ask (fun ks => by rw [h ks, Walk.bind_assoc]) ⟨h'.lone, by rw [h'.stop]; rfl, fun k ks => by rw [h'.go]⟩

theorem atChoice_dec {β : Type} {i : ID} {D : DecisionMap} {k : Bool} (h : D.lookup i = some (dec k))
    (go : Nat → DecisionMap → List Bool → Walk β) (ks : List Bool) : atChoice i [0, 0] D ks go = go (altIx k) D ks := by
  unfold atChoice
  rw [h]
  dsimp only
  rw [pick_dec]

theorem atChoice_waits {i : ID} {D : DecisionMap} (h : D.lookup i = none)
    (go : Nat → DecisionMap → List Bool → Walk Bool) : Waits (fun D ks => atChoice i [0, 0] D ks go) i D := by
  refine ⟨h, by unfold atChoice; rw [h]; rfl, fun k ks => ?_⟩
  show atChoice i [0, 0] D (k :: ks) go = _
  rw [atChoice_dec (Grows.lookup_cons_self ..)]
  unfold atChoice
  rw [h]
  rfl

theorem Sub.lit (b : Bool) : Sub J St X σ .bit (kics.lit b) (kics.lit b) := by
  have hs : Sound (a := .bit) (kics.lit b) := by
    cases b <;> exact fun | .bit, _, _, hI, _ => ⟨rfl, rfl, hI⟩
  refine ⟨hs, hs, fun | .bit, D, D', _ => .done b ?_ ?_⟩ <;> cases b <;> exact fun _ _ _ _ => rfl

theorem Sub.choice (hX : Sound (a := .bit) X) {i j : ID} (hJ : J i j) {x₀ x₁ y₀ y₁ : Unit → L a}
    (h₀ : Sub J St X σ a (x₀ ()) (y₀ ())) (h₁ : Sub J St X σ a (x₁ ()) (y₁ ())) :
    Sub J St X σ a (choice2 i x₀ x₁) (choice2 j y₀ y₁) := by
  refine ⟨.choice (Sound.free i) h₀.sound h₁.sound, .choice (Sound.free j) h₀.sound' h₁.sound', fun l D D' hE => ?_⟩
  have e : ∀ (i : ID) (x₀ x₁ : Unit → L a) (D : DecisionMap) ks, demand l (choice2 i x₀ x₁) D ks =
      atChoice i [0, 0] D ks fun k => demand l (match k with | 0 => x₀ () | 1 => x₁ () | _ => NonDet.fail) :=
    fun _ _ _ _ _ => demand_choice ..
  have hl := hE.look i j hJ
  cases hd : D.lookup i with
  | none =>
    refine (Step.own i j hJ (atChoice_waits hd _) (atChoice_waits (hl ▸ hd) _)).congr hX hE.two hE.two'
      (fun E _ _ ks => e i x₀ x₁ E ks) (fun E _ _ ks => e j y₀ y₁ E ks)
  | some d =>
    obtain ⟨k, rfl⟩ := two_look hE.two hd
    have h : Step J X σ (demand l (if k then x₁ () else x₀ ())) (demand l (if k then y₁ () else y₀ ())) D D' := by
      cases k
      · exact h₀.step l D D' hE
      · exact h₁.step l D D' hE
    refine h.congr hX hE.two hE.two' (fun E hx _ ks => ?_) (fun E hx _ ks => ?_)
    · rw [e, atChoice_dec (hx _ _ hd)]; cases k <;> rfl
    · rw [e, atChoice_dec (hx _ _ (hl ▸ hd))]; cases k <;> rfl

theorem Sub.ite (hX : Sound (a := .bit) X) (n : Nat) {c c' : L .bit} {x₀ x₁ y₀ y₁ : Unit → L a}
    (hc : Sub J St X σ .bit c c') (h₀ : Sub J St X σ a (x₀ ()) (y₀ ())) (h₁ : Sub J St X σ a (x₁ ()) (y₁ ())) :
    Sub J St X σ a (iteL n x₀ x₁ c) (iteL n y₀ y₁ c') := by
  refine ⟨.ite n hc.sound h₀.sound h₁.sound, .ite n hc.sound' h₀.sound' h₁.sound', fun l D D' hE => ?_⟩
  refine (Step.bind hX hE.two hE.two' (hc.step .bit D D' hE)
    (f := fun | false => demand l (x₀ ()) | true => demand l (x₁ ()))
    (f' := fun | false => demand l (y₀ ()) | true => demand l (y₁ ())) ?_).congr hX hE.two hE.two'
    (fun E _ hT ks => demand_ite l n x₀ x₁ c E ks (hc.sound.ne .bit hT ks))
    (fun E _ hT ks => demand_ite l n y₀ y₁ c' E ks (hc.sound'.ne .bit hT ks))
  rintro (_ | _)
  · exact h₀.step l D D' hE
  · exact h₁.step l D D' hE

theorem Sub.pair {b : Ty} {x x' : L a} {y y' : L b} (hx : Sub J St X σ a x x') (hy : Sub J St X σ b y y') :
    Sub J St X σ (.pair a b) (Pair.L.mk x y) (Pair.L.mk x' y') :=
  ⟨.pair hx.sound hy.sound, .pair hx.sound' hy.sound', fun
    | .fst l, D, D', hE => hx.step l D D' hE
    | .snd l, D, D', hE => hy.step l D D' hE⟩

theorem Sub.fst (hX : Sound (a := .bit) X) {b : Ty} (n : Nat) {x x' : L (.pair a b)}
    (h : Sub J St X σ (.pair a b) x x') :
    Sub J St X σ a (fst.L n (show Pair.L (L a) (L b) from x)) (fst.L n (show Pair.L (L a) (L b) from x')) :=
  ⟨SimVal.fst n h.sound, SimVal.fst n h.sound', fun l D D' hE => (h.step (.fst l) D D' hE).congr hX hE.two hE.two'
    (fun E _ hT ks => demand_fst l n x E ks (h.sound.ne (.fst l) hT ks))
    (fun E _ hT ks => demand_fst l n x' E ks (h.sound'.ne (.fst l) hT ks))⟩

theorem Sub.snd (hX : Sound (a := .bit) X) {b : Ty} (n : Nat) {x x' : L (.pair a b)}
    (h : Sub J St X σ (.pair a b) x x') :
    Sub J St X σ b (sndL n (show Pair.L (L a) (L b) from x)) (sndL n (show Pair.L (L a) (L b) from x')) :=
  ⟨SimVal.snd n h.sound, SimVal.snd n h.sound', fun l D D' hE => (h.step (.snd l) D D' hE).congr hX hE.two hE.two'
    (fun E _ hT ks => demand_snd l n x E ks (h.sound.ne (.snd l) hT ks))
    (fun E _ hT ks => demand_snd l n x' E ks (h.sound'.ne (.snd l) hT ks))⟩

/-- **The environment against the coin.** -/
theorem Sub.coin (hX : Sound (a := .bit) X) (hσ : St σ) :
    Sub J St X σ .bit X (choice2 σ (fun _ => kics.lit false) (fun _ => kics.lit true)) := by
  have hl := fun b => (Sub.lit (J := J) (St := St) (X := X) (σ := σ) b).sound
  refine ⟨hX, SimVal.choice (x₀ := fun _ => kics.lit false) (x₁ := fun _ => kics.lit true)
    (y₀ := fun _ => kics.lit false) (y₁ := fun _ => kics.lit true) (Sound.free σ) (hl false) (hl true),
    fun | .bit, D, D', hE => ?_⟩
  have e : ∀ (D : DecisionMap) ks, demand .bit (choice2 σ (fun _ => kics.lit false) (fun _ => kics.lit true)) D ks =
      atChoice σ [0, 0] D ks fun k => demand .bit (match k with
        | 0 => (kics.lit false : L .bit) | 1 => kics.lit true | _ => NonDet.fail) := fun _ _ => demand_choice ..
  cases hd : D'.lookup σ with
  | none =>
    refine .ask (fun ks => ?_) ((atChoice_waits hd _).congr hE.two' fun E _ _ ks => e E ks)
    cases hr : demand .bit X D ks with
    | ok v E r => exact ((demand_ends .bit X hr).settled E (Ext.refl E) r).symm
    | need i => rfl
    | bad => rfl
  | some d =>
    obtain ⟨k, rfl⟩ := two_look hE.two' hd
    refine .done k (fun E hx _ ks => ?_) (fun E hx _ ks => ?_)
    · exact (demand_ends .bit X (hE.known σ k hσ hd [])).settled E hx ks
    · rw [e, atChoice_dec (hx _ _ hd)]; cases k <;> rfl

/-! ## The piece -/

variable (J St X σ)

/-- The choices numbered from `n` on at the supply `s` are those numbered from `n'` on at `s'`. -/
def At (s : Supply) (n : Nat) (s' : Supply) (n' : Nat) : Prop :=
  ∀ (q : List Nat) (k : Nat), J (.prog (q ++ (n + k) :: s)) (.prog (q ++ (n' + k) :: s'))

/-- Two rows of names whose entries are related. -/
inductive SubNames : {Γ : Ctx} → Row kics.Name Γ → Row kics.Name Γ → Prop
  | nil : SubNames .nil .nil
  | shared {Γ : Ctx} {a : Ty} {τ τ' : Row kics.Name Γ} {x x' : L a} (hx : Sub J St X σ a x x') (h : SubNames τ τ') :
      SubNames (.cons (b := .shared a) x τ) (.cons (b := .shared a) x' τ')
  | code {Γ : Ctx} {a : Ty} {τ τ' : Row kics.Name Γ} {f f' : Supply → L a}
      (hf : ∀ s s', At J s 0 s' 0 → Sub J St X σ a (f s) (f' s')) (h : SubNames τ τ') :
      SubNames (.cons (b := .code a) f τ) (.cons (b := .code a) f' τ')

variable {J St X σ}

theorem At.add {s s' : Supply} {n n' : Nat} (h : At J s n s' n') (m : Nat) : At J s (n + m) s' (n' + m) := fun q k => by
  rw [Nat.add_assoc, Nat.add_assoc]
  exact h q (m + k)

theorem At.call {s s' : Supply} {n n' : Nat} (h : At J s n s' n') : At J (n :: s) 0 (n' :: s') 0 := fun q k => by
  have := h (q ++ [0 + k]) 0
  rw [List.append_assoc, List.append_assoc] at this
  exact this

theorem SubNames.get_shared {Γ : Ctx} {τ τ' : Row kics.Name Γ} (h : SubNames J St X σ τ τ') (x : Var Γ (.shared a)) :
    Sub J St X σ a (τ.get x) (τ'.get x) := by
  induction h with
  | nil => cases x
  | shared hx _ ih => cases x with
    | here => exact hx
    | there x => exact ih x
  | code _ _ ih => cases x with
    | there x => exact ih x

theorem SubNames.get_code {Γ : Ctx} {τ τ' : Row kics.Name Γ} (h : SubNames J St X σ τ τ') (x : Var Γ (.code a))
    {s s' : Supply} (hs : At J s 0 s' 0) : Sub J St X σ a (τ.get x s) (τ'.get x s') := by
  induction h with
  | nil => cases x
  | code hf _ ih => cases x with
    | here => exact hf s s' hs
    | there x => exact ih x
  | shared _ _ ih => cases x with
    | there x => exact ih x

/-- **The piece in its environment, and with the coin.** -/
theorem tr_sub (hX : Sound (a := .bit) X) (lvl : Nat) : ∀ {Γ : Ctx} {a : Ty} (t : Tm Γ a) {τ τ' : Row kics.Name Γ}
    {s s' : Supply} {n n' : Nat}, At J s n s' n' → SubNames J St X σ τ τ' →
    Sub J St X σ a (tr kics lvl t τ s n) (tr kics lvl t τ' s' n')
  | _, _, .lit b, _, _, _, _, _, _, _, _ => .lit b
  | _, _, .choice _ e₀ e₁, τ, τ', s, s', n, n', hA, h =>
    Sub.choice hX (x₀ := fun _ => tr kics lvl e₀ τ s n) (x₁ := fun _ => tr kics lvl e₁ τ s (n + e₀.sites))
      (y₀ := fun _ => tr kics lvl e₀ τ' s' n') (y₁ := fun _ => tr kics lvl e₁ τ' s' (n' + e₀.sites))
      ((hA.add e₀.sites).add e₁.sites [] 0) (tr_sub hX lvl e₀ hA h) (tr_sub hX lvl e₁ (hA.add _) h)
  | _, _, .ite c e₀ e₁, _, _, _, _, _, _, hA, h =>
    .ite hX lvl (tr_sub hX lvl c hA h) (tr_sub hX lvl e₀ (hA.add _) h) (tr_sub hX lvl e₁ ((hA.add _).add _) h)
  | _, _, .pair e₁ e₂, _, _, _, _, _, _, hA, h => .pair (tr_sub hX lvl e₁ hA h) (tr_sub hX lvl e₂ (hA.add _) h)
  | _, _, .fst e, _, _, _, _, _, _, hA, h => (tr_sub hX lvl e hA h).fst hX lvl
  | _, _, .snd e, _, _, _, _, _, _, hA, h => (tr_sub hX lvl e hA h).snd hX lvl
  | _, _, .var x, _, _, _, _, _, _, _, h => h.get_shared x
  | _, _, .call x, _, _, _, _, _, _, hA, h => h.get_code x hA.call
  | _, _, .letS e e', _, _, _, _, _, _, hA, h => tr_sub hX lvl e' (hA.add _) (.shared (tr_sub hX lvl e hA h) h)
  | _, _, .letN e e', _, _, _, _, _, _, hA, h =>
    tr_sub hX lvl e' hA (.code (fun _ _ hs => tr_sub hX lvl e hs h) h)

end Sub

end Cleap.Trace.Obs
