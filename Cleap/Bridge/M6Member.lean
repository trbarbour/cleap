import Cleap.Bridge.ValRule
import Cleap.Bridge.WitnessLaw
import Cleap.Bridge.M50Core

/-!
# Cleap.Bridge.M6Member: a requested value answered with a member or an exclusion (step M6)

doc/TASK-M6.md X1 to X4. The calculation that finds no cover of a value's preimages (step M5) has found
a preimage. This module returns it.

* `reachOk` (X2): the check. At proposed private unknowns every leading guard is evaluated, and the
  result; `reachOk_sound` is a derivation. No fact about the proposal is a premise.
* `propose`, `candidate?`: the proposal. For two private numbers, the fibre's start or the largest lower
  bound, whichever is larger; for one, the one preimage the value reader gives; for none, nothing to
  propose.
* `member?` (H1): the proposal, checked. `member?_complete`: for two private numbers, where every guard
  is read and no cover is found, there is a member; `member?_complete_one`, `member?_complete_none`:
  for one and for none, where the value is a result.
* `answer` (X1): the four answers as data, for two private numbers. `answer_exact` (H2): in scope, a
  member exactly when there is no cover and the value is not below every result.
* `unread?` (X3): why a value has no answer.
* `source`: the finder as a `MemberSource`, what the generated `q.reply` passes.
-/

namespace Cleap.Bridge.ValueAnswer

open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives Le Rel linVal)
open Cleap.Bridge.AbsRules (Atom leadAtoms leadAtoms_holds bounds)
open Cleap.Bridge.NEG3Complement (Lin)
open Cleap.Bridge.NegTable (Reaches Member MemberSource Inp)
open Cleap.Bridge.SumFibre
open Cleap.Bridge.WitnessLaw (sumVal sumVal_derives isSum)
open Cleap.Bridge.ValRule (pre? pre?_sound Pre fixedAt?)
open Cleap.Bridge.LeastPoint (leastAt? leastOf valuePoint?)

/-! ## The check (X2) -/

/-- An atom evaluated: false where an operand is not a number. -/
def atomTrue {Δ : Ctx} (σ : Env Δ) (g : Atom Δ) : Bool :=
  match linVal σ g.ts with
  | some s => g.rel.test (s + g.k)
  | none => false

theorem atomTrue_iff {Δ : Ctx} {σ : Env Δ} {g : Atom Δ} : atomTrue σ g = true ↔ g.Holds σ := by
  unfold atomTrue Atom.Holds Atom.tm
  rw [Derives.atom_one_iff]
  cases linVal σ g.ts <;> simp

/-- **A guard chain checked at an environment**: every leading atom holds, and the rest is a sum that
evaluates to the value. -/
def bodyOk {Δ : Ctx} {c : Ty} (σ : Env Δ) (e : Tm Δ c) (v : Val c) : Bool :=
  (leadAtoms e).all (atomTrue σ) && decide (sumVal σ (afterLead e) = some v)

theorem bodyOk_sound {Δ : Ctx} {c : Ty} {σ : Env Δ} {e : Tm Δ c} {v : Val c}
    (h : bodyOk σ e v = true) : Derives σ e v := by
  simp only [bodyOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact derives_of_lead (fun g hg => atomTrue_iff.mp (h.1 g hg)) (sumVal_derives h.2).2

/-- A sum evaluates to every total value it derives. -/
theorem sumVal_complete {Δ : Ctx} {c : Ty} {σ : Env Δ} {t : Tm Δ c} {v : Val c} (ht : isSum t = true)
    (hv : Total v) (hd : Derives σ t v) : sumVal σ t = some v := by
  cases c with
  | nat =>
    obtain ⟨d, h⟩ := Option.isSome_iff_exists.mp ht
    obtain ⟨s, n, h1, h2, h3⟩ := sumView?_sound t v d h hv hd
    simp only [sumVal, h, h1, Option.map_some, ← h3, Int.toNat_natCast, PairSound.eq_ofNat_of_num? h2]
  | _ => cases ht

theorem bodyOk_complete {Δ : Ctx} {c : Ty} {σ : Env Δ} {e : Tm Δ c} {v : Val c}
    (ht : isSum (afterLead e) = true) (hv : Total v) (hd : Derives σ e v) : bodyOk σ e v = true := by
  simp only [bodyOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun g hg => atomTrue_iff.mpr (leadAtoms_holds hv hd g hg),
    sumVal_complete ht hv (afterLead_derives hv hd)⟩

/-- **The check of a member** (X2): the unknowns bound, outermost first, then the guard chain. -/
def reachOk : (us : List Nat) → {Γ : Ctx} → {c : Ty} → Env Γ → Tm Γ c → Val c → Bool
  | [], _, _, ρ, e, v => bodyOk ρ e v
  | u :: us, _, _, ρ, .let_ (a := .nat) .free body, v => reachOk us (.cons (.ofNat u) ρ) body v
  | _ :: _, _, _, _, _, _ => false

/-- **H1, soundness**: what checks reaches the value, with no condition on the guards or on where the
unknowns came from. -/
theorem reachOk_sound {us : List Nat} {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c} :
    reachOk us ρ e v = true → Reaches us ρ e v := by
  fun_induction reachOk us ρ e v with
  | case1 => exact bodyOk_sound
  | case2 _ _ _ _ _ ih => exact ih
  | case3 => exact fun h => nomatch h

/-! ### The same check in binary (step M50A)

`reachOk` binds each number as a source value, whose successors the kernel counts at every size. `reachBin` compares numbers, and says the same. -/

open Cleap.Bridge.M50Numbers

theorem atomTrue_numbers {Γ : Ctx} {ρ : Env Γ} {ns : Nums Γ} (h : Reads ρ ns) : atomTrue ρ = atomHolds ns :=
  funext fun g => by
    unfold atomTrue atomHolds
    rw [linVal_eq h]
    cases linNum ns g.ts <;> rfl

/-- **The check of a member, in binary** where the result is a number. -/
def reachBin (us : List Nat) {Γ : Ctx} (ρ : Env Γ) : {c : Ty} → Tm Γ c → Val c → Bool
  | .nat, e, v => match numberAt? us (read ρ) e with
    | some m => decide (v.num? = some m)
    | none => false
  | _, e, v => reachOk us ρ e v

theorem reachOk_numbers : ∀ {us : List Nat} {Γ : Ctx} {ρ : Env Γ} {ns : Nums Γ} {e : Tm Γ .nat} {v : Val .nat}, Reads ρ ns →
    reachOk us ρ e v = match numberAt? us ns e with
      | some m => decide (v.num? = some m)
      | none => false := by
  intro us Γ ρ ns e v h
  fun_induction numberAt? us ns e with
  | case1 _ _ hg =>
    rw [reachOk, bodyOk, atomTrue_numbers h, hg, Bool.true_and, sumVal_eq h]
    cases sumNum _ _ with
    | none => rfl
    | some m => exact decide_eq_decide.mpr ((Option.some.injEq _ _).to_iff.trans ofNat_eq_iff)
  | case2 _ _ hg => rw [reachOk, bodyOk, atomTrue_numbers h, Bool.eq_false_iff.mpr hg, Bool.false_and]
  | case3 u _ _ _ ih => rw [reachOk]; exact ih (h.number u)
  | case4 _ _ _ _ hne =>
    rw [reachOk]
    exact hne

/-- **It accepts what `reachOk` accepts**, for every term, value and list of numbers. -/
theorem reachBin_eq {us : List Nat} {Γ : Ctx} {ρ : Env Γ} {c : Ty} {e : Tm Γ c} {v : Val c} : reachBin us ρ e v = reachOk us ρ e v := by
  cases c with
  | nat => exact (reachOk_numbers (reads_read ρ)).symm
  | _ => rfl

theorem reachBin_sound {us : List Nat} {Γ : Ctx} {ρ : Env Γ} {c : Ty} {e : Tm Γ c} {v : Val c} (h : reachBin us ρ e v = true) :
    Reaches us ρ e v := reachOk_sound (reachBin_eq ▸ h)

/-! ## The proposal -/

/-- **The parameter proposed**: the larger of the fibre's start and the largest lower bound. -/
def propose {Γ : Ctx} (F : Fibre) (ρ : Env Γ) (n : Nat) (gs : List (Option Along)) : Int :=
  match best? ρ n (Along.lower ρ n) 1 1 gs with
  | some l => max (F.lo.eval ρ n) (l.2.eval ρ n)
  | none => F.lo.eval ρ n

/-- **Where no cover is found, the parameter proposed is in the fibre, and every guard read holds
there.** -/
theorem propose_ok {Γ : Ctx} {ρ : Env Γ} {n : Nat} {F : Fibre} {gs : List (Option Along)}
    (hne : F.lo.eval ρ n ≤ F.hi.eval ρ n) (h : coverAt? F ρ n gs = none) :
    F.Mem ρ n (propose F ρ n gs) ∧ ∀ g : Along, some g ∈ gs → g.at ρ n (propose F ρ n gs) = true := by
  simp only [coverAt?] at h
  split at h
  · cases h
  · rename_i hf
    split at h
    · cases h
    · cases h
    · rename_i hnl hnu
      have hU : ∀ u, best? ρ n (Along.upper ρ n) (-1) 1 gs = some u →
          F.lo.eval ρ n ≤ u.2.eval ρ n := by
        intro u hu; rw [hu] at hnu; simpa [Option.filter] using hnu
      have hL : ∀ l, best? ρ n (Along.lower ρ n) 1 1 gs = some l →
          l.2.eval ρ n ≤ F.hi.eval ρ n := by
        intro l hl; rw [hl] at hnl; simpa [Option.filter] using hnl
      have hLU : ∀ l u, best? ρ n (Along.lower ρ n) 1 1 gs = some l →
          best? ρ n (Along.upper ρ n) (-1) 1 gs = some u → l.2.eval ρ n ≤ u.2.eval ρ n := by
        intro l u hl hu; rw [hl, hu] at h; dsimp only at h
        split at h
        · cases h
        · omega
      have hlow : ∀ l, best? ρ n (Along.lower ρ n) 1 1 gs = some l →
          l.2.eval ρ n ≤ propose F ρ n gs := by
        intro l hl; simp only [propose, hl]; omega
      have hge : F.lo.eval ρ n ≤ propose F ρ n gs := by
        simp only [propose]; split <;> omega
      have hle : ∀ x, F.lo.eval ρ n ≤ x → (∀ l, best? ρ n (Along.lower ρ n) 1 1 gs = some l →
          l.2.eval ρ n ≤ x) → propose F ρ n gs ≤ x := by
        intro x h1 h2; simp only [propose]; split
        · rename_i l hl; have := h2 l hl; omega
        · exact h1
      refine ⟨⟨hge, hle _ hne hL⟩, fun g hg => ?_⟩
      cases hat : g.at ρ n (propose F ρ n gs) with
      | true => rfl
      | false =>
        rcases Along.fails_why hat with h' | ⟨L, hL', hlt⟩ | ⟨U, hU', hlt⟩
        · rw [flat?_none hf g hg] at h'; cases h'
        · obtain ⟨b, hb, hb'⟩ := best?_tight (ρ := ρ) (n := n) (s := 1) (i := 1) hg hL'
          have := hlow b hb; omega
        · obtain ⟨b, hb, hb'⟩ := best?_tight (ρ := ρ) (n := n) (s := -1) (i := 1) hg hU'
          have := hle _ (hU b hb) (fun l hl => hLU l b hl hb); omega

/-- The least numbers for the guards, with the value's number in place where the result reads one private unknown
(step M7.1); where those fail, the numbers that share out what a guard lacks (step M9.3). -/
def leastOrShared? {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) (v : Val c) : Option (List Nat) :=
  match (leastAt? ρ e v).or (leastOf ρ e) with
  | some us => if reachBin us ρ e v then some us else some ((valuePoint? ρ e v).getD us)
  | none => none

/-- **The private unknowns proposed** for a value, outermost binder first. Two private numbers: the
fibre's map at `propose`, or, where the result reads one of them, its number and the least other one
(step M7.1; `leastOrShared?`). One: the one preimage; or, where the result doesn't read the unknown, the
lower endpoint of its guards. Elsewhere, the least numbers for the guards (step M7.3): right where the
result is a constant, and refused by the check otherwise. None: no unknown. -/
def candidate? {Γ : Ctx} {c : Ty} (ρ : Env Γ) : Tm Γ c → Val c → Option (List Nat)
  | .let_ (a := .nat) .free (.let_ (a := .nat) .free body), v =>
    match fibre? ρ body v with
    | .line F =>
      some ((F.unknowns ρ (numOf v) (propose F ρ (numOf v) (alongs F ρ body))).map Int.toNat)
    | .empty _ => none
    | .unreadable => leastOrShared? ρ (.let_ .free (.let_ .free body)) v
  | .let_ (a := .nat) .free body, v =>
    match pre? ρ body v with
    | some (.point u) => u.num?.map fun n => [n]
    | some .any => (bounds ρ (leadAtoms body)).map fun bs => [(Lin.meetAll bs).lo]
    | some .outside => none
    | none => leastOf ρ (.let_ .free body)
  | _, _ => some []

/-- **A proposal checked** (X2): a member, or nothing. The proposal is an argument, so a wrong one can
only lose the answer. -/
def memberFrom {Γ : Ctx} {c : Ty} (p : Option (List Nat)) (ρ : Env Γ) (e : Tm Γ c) (v : Val c) :
    Option (Member ρ e v) :=
  match p with
  | some us => if h : reachBin us ρ e v = true then some { unknowns := us, reach := reachBin_sound h } else none
  | none => none

/-- **A member of a value's preimages**, proposed and checked. -/
def member? {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) (v : Val c) : Option (Member ρ e v) :=
  memberFrom (candidate? ρ e v) ρ e v

theorem memberFrom_some {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c} {us : List Nat}
    (h : reachOk us ρ e v = true) : memberFrom (some us) ρ e v = some { unknowns := us, reach := reachOk_sound h } :=
  dite_eq_left (reachBin_eq.trans h)

/-- **H1, soundness**: a member is a derivation of the value. -/
theorem member?_sound {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c} {m : Member ρ e v}
    (_ : member? ρ e v = some m) : Derives ρ e v := m.reach.derives

/-- The result of a body with a fibre is a sum of numbers. -/
theorem isSum_of_fibre {Γ : Ctx} {c : Ty} {ρ : Env Γ} {body : Tm (Two Γ) c} {v : Val c}
    (h : fibre? ρ body v ≠ .unreadable) : isSum (afterLead body) = true := by
  have hn := fibre?_num h
  obtain ⟨d, s, hd, -⟩ := fibre?_view hn h
  cases c with
  | nat => exact Option.isSome_iff_exists.mpr ⟨d, hd⟩
  | _ => cases v <;> cases hn

/-- **H1, completeness**, for two private numbers: a total value with a fibre, every guard read, and no
cover, so a member is found. No double negation and no choice. -/
theorem member?_complete {Γ : Ctx} {c : Ty} {ρ : Env Γ} {body : Tm (Two Γ) c} {v : Val c} {F : Fibre}
    (hv : Total v) (hF : fibre? ρ body v = .line F) (hs : ∀ g ∈ leadAtoms body, inScope F ρ g = true)
    (h : cover? ρ (.let_ .free (.let_ .free body)) v = none) :
    ∃ m, member? ρ (.let_ .free (.let_ .free body)) v = some m := by
  have hu : fibre? ρ body v ≠ .unreadable := by rw [hF]; exact nofun
  have hn := fibre?_num hu
  have h : coverAt? F ρ (numOf v) (alongs F ρ body) = none := by
    have h' : (match fibre? ρ body v with
      | .line F => coverAt? F ρ (numOf v) (alongs F ρ body) | _ => none) = none := h
    simpa only [hF] using h'
  obtain ⟨hm, hg⟩ := propose_ok (fibre?_nonempty hF) h
  obtain ⟨a, b, hab, hd⟩ := fibre?_reconstructs hn hF hm
  have hc : candidate? ρ (.let_ .free (.let_ .free body)) v = some [a, b] := by
    show (match fibre? ρ body v with
      | .line F => some ((F.unknowns ρ (numOf v) (propose F ρ (numOf v) (alongs F ρ body))).map Int.toNat)
      | .empty _ => none
      | .unreadable => leastOrShared? ρ (.let_ .free (.let_ .free body)) v) = _
    simp only [hF, hab, List.map_cons, List.map_nil, Int.toNat_natCast]
  have hok : reachOk [a, b] ρ (.let_ .free (.let_ .free body)) v = true := by
    show bodyOk (two ρ (.ofNat a) (.ofNat b)) body v = true
    refine bodyOk_complete (isSum_of_fibre hu) hv (derives_of_lead (fun g hg' => ?_) hd)
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (hs g hg')
    exact (along_holds hl hab).mpr (hg l (List.mem_map.mpr ⟨g, hg', hl⟩))
  exact ⟨_, by unfold member?; rw [hc]; exact memberFrom_some hok⟩

/-- **H1, completeness, for one private number** whose one preimage the value reader gives: where the
value is a result, a member is found. -/
theorem member?_complete_one {Γ : Ctx} {c : Ty} {ρ : Env Γ} {body : Tm (.nat :: Γ) c} {v : Val c}
    {n : Nat} (hp : pre? ρ body v = some (.point (.ofNat n))) (ht : isSum (afterLead body) = true) (hv : Total v)
    (hd : Derives ρ (.let_ .free body) v) : ∃ m, member? ρ (.let_ .free body) v = some m := by
  obtain ⟨u, -, hd⟩ := Derives.let_iff.mp hd
  have hu : u = .ofNat n := pre?_sound body hp hv hd
  subst hu
  have hc : candidate? ρ (.let_ .free body) v = some [n] := by
    unfold candidate?
    split
    · -- A second private binder: the value reader reads nothing, against `hp`.
      rename_i heq _
      cases heq
      unfold pre? at hp
      rw [Cleap.Bridge.ValRule.imgU?_let] at hp
      cases hp
    · rename_i heq _
      cases heq
      simp only [hp, PairSound.num?_ofNat, Option.map_some]
    · rename_i hno _
      exact (hno _ rfl).elim
  have hok : reachOk [n] ρ (.let_ .free body) v = true := bodyOk_complete ht hv hd
  exact ⟨_, by unfold member?; rw [hc]; exact memberFrom_some hok⟩

/-- **H1, completeness, with no private unknown**: where the value is a result, that is found. -/
theorem member?_complete_none {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c}
    (hc : candidate? ρ e v = some []) (ht : isSum (afterLead e) = true) (hv : Total v)
    (hd : Derives ρ e v) : ∃ m, member? ρ e v = some m :=
  ⟨_, by unfold member?; rw [hc]; exact memberFrom_some (us := []) (bodyOk_complete ht hv hd)⟩

/-- **The finder as a source of members**, for a body without choices (`LineMember.source` is what the
generated `q.reply` passes, step M7.3). -/
def source {Γ : Ctx} {c : Ty} (body : Tm Γ c) : MemberSource body :=
  fun input v => member? (Inp.env input) body v

/-! ## The four answers, for two private numbers (X1, H2) -/

/-- **Why a value has no answer** (X3): it is not a number; the result is not read; or a guard, by its
number from 1, has an operand that is not a number. -/
inductive Unread where
  | value
  | result
  | guard (g : Nat)
  deriving DecidableEq, Repr

/-- **The answer to a value request** (X1): a member with its unknowns, outermost binder first; a cover;
no preimage, since every result is at least `least`; or unknown, with the reason. -/
inductive Answer where
  | member (unknowns : List Nat)
  | cover (pieces : List Piece)
  | noPreimage (least : Nat)
  | unknown (why : Unread)
  deriving DecidableEq, Repr

/-- The number, from `i`, of the first entry that `p` refuses. -/
def firstNot? {α : Type} (p : α → Bool) : List α → Nat → Option Nat
  | [], _ => none
  | x :: xs, i => if p x then firstNot? p xs (i + 1) else some i

theorem firstNot?_none {α : Type} {p : α → Bool} :
    ∀ {xs : List α} {i : Nat}, firstNot? p xs i = none ↔ ∀ x ∈ xs, p x = true
  | [], _ => ⟨fun _ _ h => (nomatch h), fun _ => rfl⟩
  | x :: xs, i => by
    unfold firstNot?
    split
    · rename_i h
      rw [firstNot?_none, List.forall_mem_cons]
      exact ⟨fun h' => And.intro h h', And.right⟩
    · rename_i h
      exact ⟨(fun h' => nomatch h'), fun h' => absurd (h' x (.head _)) h⟩

/-- Whether a query with two private numbers is in scope at a value (X3): the value is a number, the
result is read, and so is every guard. `none` in scope; else the hypothesis that fails. -/
def unreadTwo? {Γ : Ctx} {c : Ty} (ρ : Env Γ) (body : Tm (Two Γ) c) (v : Val c) : Option Unread :=
  match fibre? ρ body v with
  | .unreadable => some (if v.num?.isNone then .value else .result)
  | .empty _ => none
  | .line F => (firstNot? (inScope F ρ) (leadAtoms body) 1).map .guard

/-- **The decision** (X1), for the body under two private numbers: the reader's answer, then the member,
then the cover. -/
def answer {Γ : Ctx} {c : Ty} (ρ : Env Γ) (body : Tm (Two Γ) c) (v : Val c) : Answer :=
  match fibre? ρ body v with
  | .empty m => .noPreimage m
  | _ =>
    match member? ρ (.let_ .free (.let_ .free body)) v, cover? ρ (.let_ .free (.let_ .free body)) v with
    | some m, _ => .member m.unknowns
    | none, some ps => .cover ps
    | none, none => .unknown ((unreadTwo? ρ body v).getD .result)

/-- **What an answer says**: a member reaches the value; a cover checks, and a cover or no preimage
excludes the value; `unknown` says nothing of it. -/
def Answer.Says {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) (v : Val c) : Answer → Prop
  | .member us => Reaches us ρ e v
  | .cover ps => coverOk ρ e v ps = true ∧ ¬ Derives ρ e v
  | .noPreimage m => numOf v < m ∧ ¬ Derives ρ e v
  | .unknown _ => True

/-- **An answer is sound**. -/
theorem answer_sound {Γ : Ctx} {c : Ty} {ρ : Env Γ} {body : Tm (Two Γ) c} {v : Val c} (hv : Total v) :
    (answer ρ body v).Says ρ (.let_ .free (.let_ .free body)) v := by
  have rest : (match member? ρ (.let_ .free (.let_ .free body)) v,
        cover? ρ (.let_ .free (.let_ .free body)) v with
      | some m, _ => Answer.member m.unknowns
      | none, some ps => .cover ps
      | none, none => .unknown ((unreadTwo? ρ body v).getD .result)).Says ρ
        (.let_ .free (.let_ .free body)) v := by
    split
    · rename_i m _; exact m.reach
    · rename_i ps _ hc; exact ⟨cover?_ok hc, coverOk_excl (cover?_ok hc) hv⟩
    · trivial
  unfold answer
  cases hF : fibre? ρ body v with
  | empty m => exact readTwo_empty (ρ := ρ) (e := .let_ .free (.let_ .free body)) hF hv
  | unreadable => exact rest
  | line F => exact rest

/-- **H2, in scope there is an answer**: where the value is a number, the result is read and every guard
is read, the answer is not `unknown`. -/
theorem answer_known {Γ : Ctx} {c : Ty} {ρ : Env Γ} {body : Tm (Two Γ) c} {v : Val c} (hv : Total v)
    (hs : unreadTwo? ρ body v = none) : ∀ why, answer ρ body v ≠ .unknown why := by
  intro why
  unfold unreadTwo? at hs
  unfold answer
  cases hF : fibre? ρ body v with
  | unreadable => rw [hF] at hs; cases hs
  | empty m => exact nofun
  | line F =>
    rw [hF] at hs
    have hs := firstNot?_none.mp (Option.map_eq_none_iff.mp hs)
    dsimp only
    split
    · exact nofun
    · exact nofun
    · rename_i hm hc
      obtain ⟨m, h⟩ := member?_complete hv hF hs hc
      rw [h] at hm; cases hm

/-- **H2, exactly one**: in scope, the answer is a member exactly when the value is a result, and a cover
or no preimage exactly when it is not. -/
theorem answer_exact {Γ : Ctx} {c : Ty} {ρ : Env Γ} {body : Tm (Two Γ) c} {v : Val c} (hv : Total v)
    (hs : unreadTwo? ρ body v = none) :
    ((∃ us, answer ρ body v = .member us) ∧ Derives ρ (.let_ .free (.let_ .free body)) v) ∨
      (((∃ ps, answer ρ body v = .cover ps) ∨ ∃ m, answer ρ body v = .noPreimage m) ∧
        ¬ Derives ρ (.let_ .free (.let_ .free body)) v) := by
  have h1 := answer_sound (ρ := ρ) (body := body) hv
  have h2 := answer_known hv hs
  cases ha : answer ρ body v with
  | member us => rw [ha] at h1; exact .inl ⟨⟨us, rfl⟩, h1.derives⟩
  | cover ps => rw [ha] at h1; exact .inr ⟨.inl ⟨ps, rfl⟩, h1.2⟩
  | noPreimage m => rw [ha] at h1; exact .inr ⟨.inr ⟨m, rfl⟩, h1.2⟩
  | unknown why => exact absurd ha (h2 why)

/-! ## Why there is no answer, for any body (X3) -/

/-- **Why a value has no answer**, for a body with any number of private unknowns: the first hypothesis
that fails, or `none` where all hold. -/
def unread? {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) (v : Val c) : Option Unread :=
  if v.num?.isNone then some .value else
  match e with
  | .let_ (a := .nat) .free (.let_ (a := .nat) .free body) =>
    match fixedAt? ρ (.let_ .free (.let_ .free body)) v with
    | .unreadable => unreadTwo? ρ body v
    | _ => none
  | .let_ (a := .nat) .free body =>
    match pre? ρ body v with
    | none => some .result
    | some _ => (firstNot? (fun g => (linVal (.cons (.ofNat 0) ρ) g.ts).isSome) (leadAtoms body) 1).map .guard
  | e =>
    if isSum (afterLead e) then
      (firstNot? (fun g => (linVal ρ g.ts).isSome) (leadAtoms e) 1).map .guard
    else some .result

open Cleap.Bridge.NegTable (OutcomeG Explained Request NegQuery Table RuleLib TableChecker) in
/-- Why a value request has no answer, from its request (what `#logic_neg_show` reads beside an
unanswered reply). -/
def outcomeUnread {Γ : Ctx} {a : Ty} {L : RuleLib} {ck : TableChecker L} {q : NegQuery Γ a}
    {tbl : Table L.Root} {req : Request q.body}
    (_ : OutcomeG q req.input (Explained ck q tbl req)) : Option Unread :=
  unread? (Inp.env req.input) q.body req.v

/-- The text of a missing answer. -/
def Unread.render : Unread → String
  | .value => "undecided: the requested value is not a number, so its preimages are not read"
  | .result => "undecided: the result is not read (a sum of numbers that reads one private unknown, or each of two once)"
  | .guard g => s!"undecided: guard {g} has an operand that is not a number at this input"

end Cleap.Bridge.ValueAnswer
