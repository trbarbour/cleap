import Cleap.Bridge.GraphPair
import Cleap.Bridge.PeanoBridge

/-!
# Cleap.Bridge.Binder: one representation of a public binder (step G6.1, G6.2)

doc/TASK-G6.md U1–U3, D1, D2; Fable's G6 plan. The graph commands had two routes: several named
number inputs (`NumSel`) and one leading public pair (`pairAt`). Each read its public environment
off a valuation, proved that agreeing valuations read the same one, and built a valuation of the
domain for every total input. This module states those obligations once, as the laws of a typed
binder, proves the user's statements from them for any selection of binders, and gives the number
and the pair as instances.

* **D1, the binder** (`Binder t`, U1): an interface footprint `foot` (the roots agreement is asked
  on), a decoder `dec` that respects agreement on it (`dec_agree`), a realiser `set` that puts a
  value on the footprint of a root assignment (`set`), keeps the typing (`set_typed`), is read back
  by the decoder at every total value (`dec_set`), and touches nothing off the footprint (`frame`).
  The domain membership the realiser gives is not a law: it follows for every binder from the root
  typing (`Binders.dom_setAll`), with `PairEnvKit.base` as the base assignment, so no `NatOnly`
  context is needed.
* **Selections** (`Binders s`): a binder for each pick of a selection `Sel` (U2: `Sel`, `OpenAt`,
  `Fixed` stay; names and allocation roots stay beside it). Indexing by the selection keeps the
  number route's `NumSel.sel ns` definitionally the selection of its binders.
* **Composition**: pairwise disjoint footprints (`Binders.Disjoint`), and nothing else
  (`Binders.dec_setAll`).
* **D2** (`soundAt_binders`, `coversAt_binders`): the user's soundness and coverage over any
  representation, from the laws; G3's `soundAtN`/`coversAtN` and G4's pair statements are
  corollaries (`soundAtN`, `coversAtN` below; `coversAt_pair`).
-/

namespace Cleap.Bridge.Graph

open KicsLean (Valuation GTerm TypingCtx ID)
open KicsLean.NegProjection (Interface)
open KicsLean.Graph (Query GraphSound GraphCovers)
open Cleap.Source (Val Derives Total Tm Env Ctx Ty)
open Cleap.Bridge.PairEnvKit (RootsTyped base rootsTyped_base)
open KicsLean (TermTyping BranchTerm)
open Cleap.Std (gn)
open Cleap.Bridge.PVal (pval gval)
open Cleap.Bridge.PairComplete (NatOnly envOf)

/-! ## Root assignments read through `ofRoots` -/

theorem ofRoots_congr {R : List (List Nat)} {f g : List Nat → GTerm}
    (h : ∀ q ∈ R, f q = g q) : (Interface.mk R).Agree (Valuation.ofRoots f) (Valuation.ofRoots g) := by
  intro i hi
  rw [rootOf_eq] at hi
  induction i with
  | prog p => exact h p hi
  | arg t i ih =>
    show ((Valuation.ofRoots f i).args[t]?).getD _ = ((Valuation.ofRoots g i).args[t]?).getD _
    rw [ih hi]

theorem Interface.agree_mono {R R' : List (List Nat)} (hR : ∀ q ∈ R, q ∈ R') {σ τ : Valuation}
    (h : (Interface.mk R').Agree σ τ) : (Interface.mk R).Agree σ τ :=
  fun i hi => h i (hR _ hi)

theorem ofRoots_prog (f : List Nat → GTerm) (p : List Nat) : Valuation.ofRoots f (.prog p) = f p :=
  rfl

/-! ## D1: the laws of a typed binder (U1) -/

/-- **A typed public binder of type `t`** (D1, U1). -/
structure Binder (t : Ty) where
  /-- The interface footprint: the roots agreement is asked on. -/
  foot : List (List Nat)
  /-- What the typing context must say of the footprint for the realiser to keep the typing. -/
  Typed : TypingCtx → Prop
  /-- The decoder: the public value a valuation gives the binder. -/
  dec : Valuation → Val t
  /-- The decoder respects agreement on the footprint. -/
  dec_agree : ∀ σ τ, (Interface.mk foot).Agree σ τ → dec σ = dec τ
  /-- The realiser: a root assignment with the value put on the footprint. -/
  set : (List Nat → GTerm) → Val t → List Nat → GTerm
  /-- The realiser keeps the root typing. -/
  set_typed : ∀ {S : TypingCtx} {f : List Nat → GTerm} (u : Val t), Typed S → RootsTyped S f →
    RootsTyped S (set f u)
  /-- The decoding law: every total value is read back. -/
  dec_set : ∀ (f : List Nat → GTerm) (u : Val t), Total u → dec (Valuation.ofRoots (set f u)) = u
  /-- The frame law: nothing off the footprint changes. -/
  frame : ∀ (f : List Nat → GTerm) (u : Val t) (q : List Nat), q ∉ foot → set f u q = f q

/-- **A binder for each pick of a selection.** -/
def Binders : Sel → Type
  | [] => Unit
  | p :: s => Binder p.ty × Binders s

/-- Each public value of a selection's environment is total. -/
def PEnvTotal : (s : Sel) → Sel.PEnv s → Prop
  | [], _ => True
  | _ :: s, (u, us) => Total u ∧ PEnvTotal s us

namespace Binders

/-- The footprints, in source order. -/
def foot : (s : Sel) → Binders s → List (List Nat)
  | [], _ => []
  | _ :: s, (b, bs) => b.foot ++ foot s bs

/-- The interface of a selection of binders: its footprints. -/
def iface (s : Sel) (bs : Binders s) : Interface := ⟨foot s bs⟩

/-- The public environment a valuation gives. -/
def dec : (s : Sel) → Binders s → Valuation → Sel.PEnv s
  | [], _, _ => ()
  | _ :: s, (b, bs), σ => (b.dec σ, dec s bs σ)

/-- Every public value put on its footprint (the first binder last). -/
def setAll (f : List Nat → GTerm) : (s : Sel) → Binders s → Sel.PEnv s → List Nat → GTerm
  | [], _, _ => f
  | _ :: s, (b, bs), (u, us) => b.set (setAll f s bs us) u

/-- Each binder's typing condition. -/
def Typed (S : TypingCtx) : (s : Sel) → Binders s → Prop
  | [], _ => True
  | _ :: s, (b, bs) => b.Typed S ∧ Typed S s bs

/-- **The composition condition**: pairwise disjoint footprints. -/
def Disjoint : (s : Sel) → Binders s → Prop
  | [], _ => True
  | _ :: s, (b, bs) => (∀ q ∈ b.foot, q ∉ foot s bs) ∧ Disjoint s bs

theorem dec_agree : ∀ (s : Sel) (bs : Binders s) {σ τ : Valuation},
    (iface s bs).Agree σ τ → dec s bs σ = dec s bs τ
  | [], _, _, _, _ => rfl
  | _ :: s, (b, bs), σ, τ, h => by
    show (b.dec σ, dec s bs σ) = (b.dec τ, dec s bs τ)
    rw [b.dec_agree σ τ (Interface.agree_mono (fun q hq => List.mem_append_left _ hq) h),
      dec_agree s bs (Interface.agree_mono (fun q hq => List.mem_append_right _ hq) h)]

theorem setAll_frame (f : List Nat → GTerm) : ∀ (s : Sel) (bs : Binders s) (us : Sel.PEnv s)
    (q : List Nat), q ∉ foot s bs → setAll f s bs us q = f q
  | [], _, _, _, _ => rfl
  | _ :: s, (b, bs), (u, us), q, hq => by
    show b.set (setAll f s bs us) u q = f q
    rw [b.frame _ u q (fun h => hq (List.mem_append_left _ h)),
      setAll_frame f s bs us q (fun h => hq (List.mem_append_right _ h))]

theorem setAll_typed {S : TypingCtx} {f : List Nat → GTerm} (hf : RootsTyped S f) :
    ∀ (s : Sel) (bs : Binders s) (us : Sel.PEnv s), Typed S s bs → RootsTyped S (setAll f s bs us)
  | [], _, _, _ => hf
  | _ :: s, (b, bs), (u, us), ⟨hb, hs⟩ => b.set_typed u hb (setAll_typed hf s bs us hs)

/-- **Composition** (U1): with disjoint footprints, every total public environment is read back. -/
theorem dec_setAll (f : List Nat → GTerm) : ∀ (s : Sel) (bs : Binders s) (us : Sel.PEnv s),
    Disjoint s bs → PEnvTotal s us → dec s bs (Valuation.ofRoots (setAll f s bs us)) = us
  | [], _, _, _, _ => rfl
  | _ :: s, (b, bs), (u, us), ⟨hd, hds⟩, ⟨hu, hus⟩ => by
    show (b.dec (Valuation.ofRoots (b.set (setAll f s bs us) u)),
      dec s bs (Valuation.ofRoots (b.set (setAll f s bs us) u))) = (u, us)
    rw [b.dec_set _ u hu, dec_agree s bs (ofRoots_congr fun q hq =>
      b.frame _ u q (fun h => hd q h hq)), dec_setAll f s bs us hds hus]

/-- **The domain membership the realiser gives**: from the base assignment, for every binder. -/
theorem dom_setAll {S : TypingCtx} (X : Interface) (s : Sel) (bs : Binders s) (us : Sel.PEnv s)
    (ht : Typed S s bs) : Dom S X (Valuation.ofRoots (setAll (base S) s bs us)) :=
  ⟨Cleap.Bridge.PairEnvKit.ok_ofRoots (setAll_typed (rootsTyped_base S) s bs us ht),
    canonOn_ofRoots X _⟩

end Binders

/-! ## D2: the user's statements from the laws, over any representation -/

section D2

variable {c : Ty}

/-- **D2, soundness**: wherever the binders decode to `u`, a represented value is in the user's
graph at `u`. -/
theorem soundAt_binders {s : Sel} {X : Interface} {env : Nat → Valuation → Env (Sel.ctx s [])}
    (hX : EnvReads X env) {Q : Tm (Sel.ctx s []) c} (bs : Binders s)
    (henv : ∀ σ, env 0 σ = Sel.extend s (Binders.dec s bs σ) .nil)
    {Rep : Valuation → Val c → Prop} (h : GraphSound (envQuery X env hX Q) Rep) :
    ∀ u σ v, Binders.dec s bs σ = u → Rep σ v → selGraph s Q u v :=
  soundAt_env hX henv h

/-- **D2, coverage**: for binders whose footprints are in the interface, typed and disjoint, every
value of the user's graph at a total input is represented at a valuation of the domain that agrees
on the footprints with the realisation of the input (so decodes to it, `coversAt_binders_dec`). -/
theorem coversAt_binders {S : TypingCtx} {s : Sel} {X : Interface}
    {env : Nat → Valuation → Env (Sel.ctx s [])} (hX : EnvReads X env) {Q : Tm (Sel.ctx s []) c}
    (bs : Binders s) (henv : ∀ σ, env 0 σ = Sel.extend s (Binders.dec s bs σ) .nil)
    (hfoot : ∀ q ∈ Binders.foot s bs, q ∈ X.roots) (ht : Binders.Typed S s bs)
    (hd : Binders.Disjoint s bs) {Rep : Valuation → Val c → Prop}
    (h : GraphCovers (Dom S X) (envQuery X env hX Q) Rep) {us : Sel.PEnv s}
    (hu : PEnvTotal s us) :
    ∀ v, selGraph s Q us v → ∃ σ, Dom S X σ ∧
      (Binders.iface s bs).Agree (Valuation.ofRoots (Binders.setAll (base S) s bs us)) σ ∧
      Rep σ v := by
  intro v ⟨hv, hdv⟩
  let σ₀ := Valuation.ofRoots (Binders.setAll (base S) s bs us)
  have hD : Dom S X σ₀ := Binders.dom_setAll X s bs us ht
  have hg : envGraph env Q σ₀ v := by
    refine ⟨hv, ?_⟩
    rw [henv σ₀, Binders.dec_setAll _ s bs us hd hu]
    exact hdv
  obtain ⟨σ, hσ, hag, hr⟩ := h σ₀ (KicsLean.NegProjection.public_of_mem X hD) v hg
  exact ⟨σ, hσ, Interface.agree_mono hfoot hag, hr⟩

/-- D2, coverage, with the input read back: the valuation decodes to the input. -/
theorem coversAt_binders_dec {S : TypingCtx} {s : Sel} {X : Interface}
    {env : Nat → Valuation → Env (Sel.ctx s [])} (hX : EnvReads X env) {Q : Tm (Sel.ctx s []) c}
    (bs : Binders s) (henv : ∀ σ, env 0 σ = Sel.extend s (Binders.dec s bs σ) .nil)
    (hfoot : ∀ q ∈ Binders.foot s bs, q ∈ X.roots) (ht : Binders.Typed S s bs)
    (hd : Binders.Disjoint s bs) {Rep : Valuation → Val c → Prop}
    (h : GraphCovers (Dom S X) (envQuery X env hX Q) Rep) {us : Sel.PEnv s}
    (hu : PEnvTotal s us) :
    ∀ v, selGraph s Q us v → ∃ σ, Dom S X σ ∧ Binders.dec s bs σ = us ∧ Rep σ v := by
  intro v hg
  obtain ⟨σ, hσ, hag, hr⟩ := coversAt_binders hX bs henv hfoot ht hd h hu v hg
  exact ⟨σ, hσ, (Binders.dec_agree s bs hag).symm.trans (Binders.dec_setAll _ s bs us hd hu), hr⟩

end D2

/-! ## B10 of step R2: the converse decoding law, a capability -/

/-- **The converse decoding law** (step R2, B10 of doc/TASK-R2.md): every admissible valuation, in a
typing context where the binder is typed, decodes to a total value. With `Binder.dec_set` it gives
`Total u ↔ ∃ σ, Dom … σ ∧ dec σ = u` (`NegQuery.total_iff`). A capability, not a law: a binder that
has it says so. -/
structure Binder.Exhaustive {t : Ty} (b : Binder t) : Prop where
  dec_total : ∀ {S : TypingCtx} {σ : Valuation}, b.Typed S → KicsLean.Admissible S σ →
    Total (b.dec σ)

/-! ## The number binder (U3) -/

/-- **The number binder at a root** `p`: footprint `[p]`, decoded by the root's numeral, realised by
the numeral of a value's successor count. -/
def numB (p : List Nat) : Binder .nat where
  foot := [p]
  Typed S := S p = some (.data .nat)
  dec σ := gval (σ (.prog p))
  dec_agree σ τ h := by
    show gval (σ (.prog p)) = gval (τ (.prog p))
    rw [h (.prog p) (by rw [rootOf_eq]; exact List.mem_singleton_self p)]
  set f u := Cleap.Bridge.PairEnvKit.upd f p (gn (PairComplete.totN u))
  set_typed u hp hf := Cleap.Bridge.PairEnvKit.rootsTyped_upd hf hp (AtomPaired.matchesTypeCode_gn _)
  dec_set f u hu := by
    show gval (Cleap.Bridge.PairEnvKit.upd f p (gn (PairComplete.totN u)) p) = u
    unfold Cleap.Bridge.PairEnvKit.upd
    rw [if_pos rfl]
    exact (hu.le_eq (PairComplete.le_totN u)).symm
  frame f u q hq := by
    show (if q = p then _ else f q) = f q
    rw [if_neg (fun e => hq (by rw [e]; exact List.mem_singleton_self p))]

/-- The binders of a number selection. -/
def NumSel.binders : (ns : NumSel) → Binders (NumSel.sel ns)
  | [] => ()
  | n :: ns => (numB n.root, NumSel.binders ns)

theorem NumSel.dec_binders (σ : Valuation) : ∀ ns : NumSel,
    Binders.dec (NumSel.sel ns) (NumSel.binders ns) σ = NumSel.decode ns σ
  | [] => rfl
  | n :: ns => by
    exact Prod.ext rfl (NumSel.dec_binders σ ns)

theorem NumSel.foot_binders : ∀ ns : NumSel,
    Binders.foot (NumSel.sel ns) (NumSel.binders ns) = NumSel.roots ns
  | [] => rfl
  | n :: ns => congrArg (n.root :: ·) (NumSel.foot_binders ns)

theorem NumSel.typed_binders {S : TypingCtx} : ∀ {ns : NumSel},
    (∀ p ∈ NumSel.roots ns, S p = some (.data .nat)) →
      Binders.Typed S (NumSel.sel ns) (NumSel.binders ns)
  | [], _ => trivial
  | n :: _, hp => ⟨hp n.root (List.mem_cons_self ..),
      NumSel.typed_binders fun p hq => hp p (List.mem_cons_of_mem _ hq)⟩

theorem NumSel.disjoint_binders : ∀ {ns : NumSel}, (NumSel.roots ns).Nodup →
    Binders.Disjoint (NumSel.sel ns) (NumSel.binders ns)
  | [], _ => trivial
  | n :: ns, hnd => by
    have hnd' := List.nodup_cons.mp hnd
    refine ⟨fun q hq hm => ?_, NumSel.disjoint_binders hnd'.2⟩
    change q ∈ Binders.foot (NumSel.sel ns) (NumSel.binders ns) at hm
    change q ∈ [n.root] at hq
    rw [List.mem_singleton.mp hq, NumSel.foot_binders] at hm
    exact hnd'.1 hm

theorem NumSel.total_vals : ∀ (ns : NumSel) (xs : NumSel.Nats ns),
    PEnvTotal (NumSel.sel ns) (NumSel.vals ns xs)
  | [], _ => trivial
  | _ :: ns, (x, xs) => ⟨Total.ofNat x, NumSel.total_vals ns xs⟩

/-- The environment of a number selection reads only its roots, at every fuel. -/
theorem NumSel.envReads (ns : NumSel) :
    EnvReads (ifaceN ns) (fun _ σ => envOf σ (NumSel.holes ns .nil)) :=
  fun _ _ _ _ hag => NumSel.envOf_holes_congr ns .nil (fun _ hp => hag _ (mem_ifaceN hp)) rfl

/-- **G3's query is an environment query** (D2, Fable's plan): by `rfl`. -/
theorem queryN_eq_envQuery (ns : NumSel) (Q : Tm (Sel.ctx (NumSel.sel ns) []) .nat) :
    queryN ns Q = envQuery (ifaceN ns) (fun _ σ => envOf σ (NumSel.holes ns .nil))
      (NumSel.envReads ns) Q := rfl

theorem NumSel.env_binders (ns : NumSel) (σ : Valuation) :
    envOf σ (NumSel.holes ns .nil) =
      Sel.extend (NumSel.sel ns) (Binders.dec (NumSel.sel ns) (NumSel.binders ns) σ) .nil := by
  rw [NumSel.dec_binders, NumSel.envOf_holes]; rfl

theorem Val.ofNat_injective : ∀ {m n : Nat}, Val.ofNat m = Val.ofNat n → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | _ + 1, _ + 1, h => congrArg (· + 1) (Val.ofNat_injective (Val.succ.inj h))

/-- At an admissible valuation, a number root that decodes to an input numeral is that numeral. -/
theorem NumSel.rootsAre_of_decodes {S : TypingCtx} {σ : Valuation} (hA : KicsLean.Admissible S σ) :
    ∀ {ns : NumSel} {xs : NumSel.Nats ns}, (∀ p ∈ NumSel.roots ns, S p = some (.data .nat)) →
      NumSel.decode ns σ = NumSel.vals ns xs → NumSel.RootsAre ns σ xs
  | [], _, _, _ => trivial
  | n :: _, (x, _), hp, h => by
    have h1 : pval σ (.hole (.prog n.root)) = Val.ofNat x := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    obtain ⟨m, hm⟩ := numeral_of_admissible (hp n.root (List.mem_cons_self ..)) hA
    refine ⟨?_, NumSel.rootsAre_of_decodes hA (fun p hq => hp p (List.mem_cons_of_mem _ hq)) h2⟩
    have h3 : gval (σ (.prog n.root)) = Val.ofNat x := h1
    rw [hm, gval_numeral] at h3
    rw [hm, Val.ofNat_injective h3]

/-- **A5 (step R3, Q10): the converse decoding law for the number binder**: at an admissible
valuation where the root is a number, the root holds a numeral, which decodes to a total value. -/
theorem numB_exhaustive (p : List Nat) : (numB p).Exhaustive where
  dec_total {S σ} hT hA := by
    obtain ⟨m, hm⟩ := numeral_of_admissible hT hA
    show Total (gval (σ (.prog p)))
    rw [hm, gval_numeral]
    exact Total.ofNat m

/-- **A5, lifted to a typed selection**, beside the realisation direction (`NumSel.total_vals`): at
an admissible valuation where every root of the selection is a number, the selection decodes to
total values. -/
theorem NumSel.decode_total {S : TypingCtx} {σ : Valuation} (hA : KicsLean.Admissible S σ) :
    ∀ {ns : NumSel}, (∀ p ∈ NumSel.roots ns, S p = some (.data .nat)) →
      PEnvTotal (NumSel.sel ns) (Binders.dec (NumSel.sel ns) (NumSel.binders ns) σ)
  | [], _ => trivial
  | n :: _, hp => ⟨(numB_exhaustive n.root).dec_total (hp n.root (List.mem_cons_self ..)) hA,
      NumSel.decode_total hA (fun p hq => hp p (List.mem_cons_of_mem _ hq))⟩

section UserN

variable {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
  [KicsLean.Simulates α β] [TermTyping α β] [KicsLean.BranchTerm α β]

/-- **A2, the user's soundness at several inputs** (G3), a corollary of D2: every value a candidate
represents at a valuation whose public roots decode to the input numerals `xs` is in the user's
graph there. -/
theorem soundAtN {S : TypingCtx} {ns : NumSel} {Q : Tm (Sel.ctx (NumSel.sel ns) []) .nat}
    {P : KicsLean.Program α} {view : Valuation → β → Option (Val .nat)}
    (h : GraphSound (queryN ns Q) (CandRep S P view)) {xs : NumSel.Nats ns} {σ : Valuation}
    {v : Val .nat} (hx : NumSel.DecodesTo ns σ xs) (hr : CandRep S P view σ v) :
    selGraph (NumSel.sel ns) Q (NumSel.vals ns xs) v :=
  soundAt_binders (NumSel.envReads ns) (NumSel.binders ns) (NumSel.env_binders ns) h _ σ v
    ((NumSel.dec_binders σ ns).trans (NumSel.decode_eq hx)) hr

/-- **A2, the user's coverage at several inputs** (G3), a corollary of D2: every value of the user's
graph at the input numerals `xs` is represented late at a valuation of the domain whose public roots
are those numerals. Since G6 the realisation starts from `PairEnvKit.base`, so no `NatOnly` premise
is needed; step E10.6 (doc/TASK-E10.md A10) removed the unused argument, with the generator's call
(`Cleap.Bridge.GraphGen`). No client used the old statement, so no corollary keeps it. -/
theorem coversAtN {S : TypingCtx} {ns : NumSel} {Q : Tm (Sel.ctx (NumSel.sel ns) []) .nat}
    {sch : KicsLean.ISchedule} {P : KicsLean.Program α} {view : Valuation → β → Option (Val .nat)}
    (hnd : (NumSel.roots ns).Nodup)
    (hp : ∀ p ∈ NumSel.roots ns, S p = some (.data .nat))
    (h : GraphCovers (Dom S (ifaceN ns)) (queryN ns Q) (LateRep S sch P view))
    (xs : NumSel.Nats ns) {v : Val .nat} (hg : selGraph (NumSel.sel ns) Q (NumSel.vals ns xs) v) :
    ∃ σ, Dom S (ifaceN ns) σ ∧ NumSel.RootsAre ns σ xs ∧ LateRep S sch P view σ v := by
  obtain ⟨σ, hσ, hdec, hr⟩ := coversAt_binders_dec (NumSel.envReads ns) (NumSel.binders ns)
    (NumSel.env_binders ns) (fun q hq => by rw [NumSel.foot_binders] at hq; exact hq)
    (NumSel.typed_binders hp) (NumSel.disjoint_binders hnd) h (NumSel.total_vals ns xs) v hg
  rw [NumSel.dec_binders] at hdec
  exact ⟨σ, hσ, NumSel.rootsAre_of_decodes hσ.1 hp hdec, hr⟩

end UserN

/-! ## The pair binder (U3) -/

section Hole

open Cleap.Bridge.PairEnvKit (HoleScalar)

variable (α : Type) {β : Type} [KicsLean.Semantics α β] {a : Ty} [Faithful β a] [HoleScalar α β a]

/-- **The binder of a hole at a root** `p` (U3): footprint `[p]`, decoded by the meaning of the
hole there (`PairEnv.valOf`), realised by the ground term of the value above (`HoleScalar.top`). One
instance for every type whose holes realise every value: a pair of numbers (`pairB`), a number read
by its hole (`Cleap/Bridge/G6Mixed.lean`). -/
def holeB (p : List Nat) : Binder a where
  foot := [p]
  Typed S := S p = some (.data (HoleScalar.code α))
  dec σ := Cleap.Bridge.PairEnv.valOf σ (HoleScalar.hole (α := α) (.prog p))
  dec_agree σ τ h := by
    show Cleap.Bridge.PairEnv.valOf σ _ = Cleap.Bridge.PairEnv.valOf τ _
    unfold Cleap.Bridge.PairEnv.valOf
    rw [HoleScalar.sem_hole (α := α) σ τ (.prog p)
      (h (.prog p) (by rw [rootOf_eq]; exact List.mem_singleton_self p))]
  set f u := Cleap.Bridge.PairEnvKit.upd f p (HoleScalar.gr (α := α) (HoleScalar.top α u))
  set_typed u hp hf := Cleap.Bridge.PairEnvKit.rootsTyped_upd hf hp (HoleScalar.gr_matches _)
  dec_set f u hu := by
    have hv : Valuation.ofRoots (Cleap.Bridge.PairEnvKit.upd f p
        (HoleScalar.gr (α := α) (HoleScalar.top α u))) (.prog p) =
        HoleScalar.gr (α := α) (HoleScalar.top α u) := by
      show Cleap.Bridge.PairEnvKit.upd f p _ p = _
      unfold Cleap.Bridge.PairEnvKit.upd; rw [if_pos rfl]
    exact (Cleap.Bridge.PairEnvKit.valOf_hole (α := α) hv).trans
      (hu.le_eq (HoleScalar.le_top (α := α) u)).symm
  frame f u q hq := by
    show (if q = p then _ else f q) = f q
    rw [if_neg (fun e => hq (by rw [e]; exact List.mem_singleton_self p))]

/-- **B10 of step R2 for a hole binder**: at an admissible valuation where the root is typed, the
root holds the ground term of a value (`HoleScalar.gr_onto`), and the hole decodes to its encoding,
which is total. -/
theorem holeB_exhaustive (p : List Nat) : (holeB α (a := a) p).Exhaustive where
  dec_total {S σ} hT hA := by
    have hc : KicsLean.typeCodeOf S (.prog p) = some (HoleScalar.code α) := by
      show (match S p with | some (.data s) => some s | _ => none) = _
      rw [show S p = some (.data (HoleScalar.code α)) from hT]
    obtain ⟨u, hu⟩ := HoleScalar.gr_onto (α := α) _ (hA.2 _ _ hc)
    show Total (Cleap.Bridge.PairEnv.valOf σ (HoleScalar.hole (α := α) (.prog p)))
    rw [Cleap.Bridge.PairEnvKit.valOf_hole (α := α) hu]
    exact Faithful.total u

end Hole

/-! ## A1 of step R4 (S4): the hole binder and the number binder agree on the domain

Step M1's record read its one public number through the hole binder `holeB N.L`; since step R4.2 the
selection route reads it through `numB`. The two decoders differ off the domain (a malformed root:
`valOf` gives `⊥`, `gval` a successor of `⊥`), and they agree on typed admissible valuations, which is
all a reply reads. -/

theorem num_eq_gn : ∀ k, KicsLean.num k = gn k
  | 0 => rfl
  | k + 1 => by simp only [KicsLean.num, gn, num_eq_gn k]

/-- **A1 (i)**: at a typed admissible valuation the two decoders agree. -/
theorem holeB_numB_dec {S : TypingCtx} {p : List Nat} (hp : S p = some (.data .nat))
    {σ : Valuation} (hA : KicsLean.Admissible S σ) :
    (holeB Cleap.Std.N.L (a := .nat) p).dec σ = (numB p).dec σ := by
  obtain ⟨m, hm⟩ := numeral_of_admissible hp hA
  show Cleap.Bridge.PairEnv.valOf σ _ = gval (σ (.prog p))
  have hg : σ (.prog p) = Cleap.Bridge.PairEnvKit.HoleScalar.gr (α := Cleap.Std.N.L)
      (Cleap.Std.N.L.ofVal m) := by
    rw [hm]
    show gn m = KicsLean.num (Cleap.Std.N.L.toVal (Cleap.Std.N.L.ofVal m))
    rw [Cleap.Std.N.L.toVal_ofVal, num_eq_gn]
  rw [Cleap.Bridge.PairEnvKit.valOf_hole (α := Cleap.Std.N.L) hg, hm, gval_numeral,
    Cleap.Bridge.PairRoute.enc_ofVal]

/-- **A1 (ii)**: both read every total input back (their decoding laws). -/
theorem holeB_numB_readBack {p : List Nat} (f : List Nat → GTerm) {u : Val .nat} (hu : Total u) :
    (holeB Cleap.Std.N.L (a := .nat) p).dec (Valuation.ofRoots ((holeB Cleap.Std.N.L p).set f u)) = u ∧
      (numB p).dec (Valuation.ofRoots ((numB p).set f u)) = u :=
  ⟨(holeB Cleap.Std.N.L p).dec_set f u hu, (numB p).dec_set f u hu⟩

theorem num_toVal_peN : ∀ k, KicsLean.num (Cleap.Std.N.L.toVal (Cleap.Bridge.PairEnvKit.peN k)) = gn k
  | 0 => rfl
  | k + 1 => by
    show KicsLean.num (Cleap.Std.N.L.toVal (Cleap.Bridge.PairEnvKit.peN k) + 1) = gn (k + 1)
    simp only [KicsLean.num, gn, num_toVal_peN k]

/-- **A1 (iii)**: the two realisers put the same ground term on the root, so the two canonical
valuations agree on the public interface (and everywhere else). -/
theorem holeB_numB_set {p : List Nat} (f : List Nat → GTerm) (u : Val .nat) :
    (holeB Cleap.Std.N.L (a := .nat) p).set f u = (numB p).set f u := by
  show Cleap.Bridge.PairEnvKit.upd f p _ = Cleap.Bridge.PairEnvKit.upd f p _
  congr 1
  exact num_toVal_peN _

/-- **The pair binder at a root** `p`: the hole binder of the pair of numbers. Its decoder is `pairAt`
(by `rfl`), the pair the program reads at `p`. -/
def pairB (p : List Nat) : Binder (.pair .nat .nat) := holeB (Prod.L Cleap.Std.N.L Cleap.Std.N.L) p

theorem pairB_dec (p : List Nat) (σ : Valuation) : (pairB p).dec σ = pairAt σ p := rfl

/-- **B10 for the pair binder** (step R2, C3): every admissible valuation where the pair root is
typed decodes to a total pair. -/
theorem pairB_exhaustive (p : List Nat) : (pairB p).Exhaustive :=
  holeB_exhaustive (Prod.L Cleap.Std.N.L Cleap.Std.N.L) p

/-- The binders of the one public pair. -/
def pairBinders (p : List Nat) : Binders [⟨0, .pair .nat .nat⟩] := (pairB p, ())

section UserPair

variable {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
  [KicsLean.Simulates α β] [TermTyping α β] [BranchTerm α β] {c : Ty} [Faithful β c]

/-- **G4's coverage at the public pair** (M3), a corollary of D2: every value of the user's graph at
a total pair is represented late at a valuation of the domain whose pair is the input. -/
theorem coversAt_pair {S : TypingCtx} {p : List Nat}
    {env : Nat → Valuation → Env [.pair .nat .nat]} (hX : EnvReads (iface p) env)
    {Q : Tm [.pair .nat .nat] c} (henv : ∀ σ, env 0 σ = .cons (pairAt σ p) .nil)
    (hp : S p = some (.data (.prod .nat .nat))) {sch : KicsLean.ISchedule} {P : KicsLean.Program α}
    (h : GraphCovers (Dom S (iface p)) (envQuery (iface p) env hX Q) (LateRep S sch P scalarView))
    {u : Val (.pair .nat .nat)} (hu : Total u) :
    ∀ v, selGraph [⟨0, .pair .nat .nat⟩] Q (u, ()) v →
      ∃ σ, Dom S (iface p) σ ∧ pairAt σ p = u ∧ LateRep S sch P scalarView σ v := by
  intro v hg
  obtain ⟨σ, hσ, hdec, hr⟩ := coversAt_binders_dec (s := [⟨0, .pair .nat .nat⟩]) hX (pairBinders p)
    (by intro σ; rw [henv σ]; rfl) (fun q hq => by
      change q ∈ [p] ++ [] at hq; rw [List.append_nil] at hq; exact hq)
    (show (pairB p).Typed S ∧ True from ⟨hp, trivial⟩)
    (show (∀ q ∈ (pairB p).foot, q ∉ ([] : List (List Nat))) ∧ True from
      ⟨fun _ _ h => (nomatch h), trivial⟩) h (us := (u, ())) (show Total u ∧ True from ⟨hu, trivial⟩) v hg
  exact ⟨σ, hσ, congrArg Prod.fst hdec, hr⟩

end UserPair

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.Graph.Binders.dec_setAll' does not depend on any axioms
-/
#guard_msgs in
#print axioms Binders.dec_setAll
/--
info: 'Cleap.Bridge.Graph.coversAt_binders' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms coversAt_binders
/--
info: 'Cleap.Bridge.Graph.coversAt_binders_dec' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms coversAt_binders_dec
/--
info: 'Cleap.Bridge.Graph.soundAtN' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms soundAtN
/--
info: 'Cleap.Bridge.Graph.coversAtN' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms coversAtN
/--
info: 'Cleap.Bridge.Graph.coversAt_pair' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms coversAt_pair

end Cleap.Bridge.Graph
