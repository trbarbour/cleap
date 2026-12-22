# Task brief: step M6 (acceptance test: a request for a value answered either way)

22 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-I10-V21-A6-G11-M5-P20-E14.md` (section 5, M5), and `doc/DESIGN.md` D41, D43

**Near the root:** none expected. `Cleap/Bridge/M5Fibre.lean`, `ValRule.lean`, `NegTable.lean`, `NegTableGen.lean`. If `Keys`, `Connect`, `Lift` or `Capability` must change, stop and report.

## Goal and scope

For `sum2` at 2, a request for 3 gets a certified exclusion and a request for 5 gets "no rule applies", though 5 is 2 + 3. The calculation that finds no cover has found the member. This step returns it.

Parts, in stop order:

- **M6.1** A member for a requested value, through public commands.
- **M6.2** A guard that relates the two unknowns.
- **M6.3** Every integer coefficient along the line.
- **M6.4** Replies: the display's depth, and the wording.
- **M6.5** A maximum, as a list of lines.

You may edit the modules above, `WitnessLaw.lean` (wording), and new `Cleap/Bridge/M6*.lean`. `doc/TASK-G12.md` owns choices.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Run in Lean 4.25.0 against `main` at `0ed84b2` (the code is in the appendix):

- **`member?` proposes one parameter and checks it**: the larger of the fibre's start and the tightest lower bound; the unknowns from the fibre's map; then every guard evaluated there. `member?_sound`: what it returns derives the value, **with no condition on the guards**. `member?_complete`: where every guard is in scope and `cover?` finds nothing, it returns a member. Neither needs excluded middle or a double negation.
- For `sum2` at 2: 0 to 3 excluded; 4, 5, 6 given as (2, 2), (2, 3), (2, 4).
- With `a + b ≤ h` added: 5 is (2, 3) at `h = 5` and excluded at `h = 4` by that guard alone; 4 at `h = 4`, the only point, is (2, 2).
- With `a ≤ b` (coefficient 2 along the line), which `cover?` doesn't read: 4, 5, 6 still get members, since the check doesn't need the guard to be in scope; 2 and 3 stay unknown. With `b ≤ a` and no lower bound, 1 to 4 stay unknown although each has a member.
- **The restriction to −1, 0, 1 isn't needed.** With bounds divided and rounded towards the interval, the proposal and the emptiness test agreed with enumeration on 200,000 random cases (intervals to 12, up to four guards, coefficients −4 to 4, inequalities and equations). That is a test by a script, not a proof.
- **The depth failure (M5's F7) is the display's.** `freeN` alone, with four guards, is enough to cause it, and three guards aren't. `decide +kernel` settles the same reply. `#logic_neg_show` fails at Lean's default recursion depth of 512 and succeeds at 1024, in the same time. With `fibreCover` listed before `freeN`, an exclusion prints and a non-excluded value fails, because only then is `freeN` reached.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| X1 | The answer | Data, in four cases: a member with its unknowns; a cover; no preimage (below every result); unknown, with a reason. The order of a value request: the fibre's decision first, then the other rules. |
| X2 | Soundness by checking | The member is checked at the proposed parameter by evaluating each guard and the result. No theorem about the proposal is a premise of soundness. A guard whose operand can't be read makes the check fail, and the answer unknown. |
| X3 | Completeness | Stated with its hypotheses (total value, a line read, every guard in scope). The report lists which hypothesis failed when the answer is unknown. |
| X4 | Coefficients | `Along.lower` and `Along.upper` generalised with division rounded towards the interval, on evaluated ends; a symbolic end is kept where the coefficient is −1 or 1. An equation with no integer solution is covered by two pieces of one guard. `inScope` then asks only that the operands are numbers. |
| X5 | The witness's provenance | Selected by the evidence that made it: "generated from the lower endpoints of the private intervals" for the law of two unknowns; "5, with a = 2 and b = 3" for a requested value. Never by counting binders. |
| X6 | Display | The command sets the recursion depth for its own evaluation, and says so in its documentation. The two tables of `M5Tests` become one. No limit is raised for clients. |
| X7 | Maximum | A result `max a b` read as a finite list of lines, here two that share a point. To exclude, each line has its cover; to include, one member of one line. The checker computes the lines from the term, so that a certificate can't omit one. "No lines" is proved empty; "unreadable" is another answer. If the source has no form of maximum that the graph reads (REPORT-M4, X10), say which is nearest and stop there with the theorem on lines. |
| X8 | Choice | Not here. The lines of a choice carry its path and its decision's identity; joining the alternatives of two reads independently would admit the mixed pairs of step G10. |

## Theorems

| # | Statement |
| --- | --- |
| H1 | `member?_sound`, `member?_complete`, for the generalised bounds. |
| H2 | For every value of a query in scope: exactly one of a member and a cover (or no preimage). |
| H3 | At most two pieces, for the generalised bounds. |
| H4 | X7: a value is excluded exactly when every line is. |

## Tests

| Id | Test |
| --- | --- |
| T1 | `sum2` at 2: 0 to 7, each answered, by public commands. |
| T2 | The coupled guard: the three cases above. |
| T3 | `a ≤ b` and `b ≤ a`, each value from 0 to 7; a guard `2a + 3b = 12`; an equation with no solution on the line. |
| T4 | A mutant proposal (one above the bound): the check refuses it and nothing wrong is returned. |
| T5 | X6: the four-guard query with one table, a member and an exclusion. |
| T6 | M2 to M5's replies as data: a value that was unanswered and is a result now has its member; no other status changes. |
| T7 | X7, if served: below, at the shared point and above; a certificate with one line left out is refused. |

## Acceptance criteria

1. No value request on a query in scope is unanswered.
2. Axioms: `propext`, `Quot.sound`. No `sorry`; `partial def` in metaprogram code only.

## Out of scope

Choices. Three unknowns. A result with coefficients other than one. Witnesses for a request without a value under a coupled guard, unless it falls out.

## What to report back

`doc/reports/REPORT-M6.md`, and the entry `doc/trace/M6.md`: which hypothesis of X3 fails most often in the tree's tests; what X7 needs from the source.

## Appendix: the decision, compiled

Lean 4.25.0 against `Cleap.Bridge.M5Fibre` at `0ed84b2`; `member?_sound` and `member?_complete` depend on `propext` and `Quot.sound`. Use it or replace it.

```lean
/-- The parameter proposed: the larger of the fibre's start and the tightest lower bound. -/
def propose {Γ : Ctx} (F : Fibre) (ρ : Env Γ) (n : Nat) (gs : List (Option Along)) : Int :=
  match best? ρ n Along.lower 1 1 gs with
  | some l => max (F.lo.eval ρ n) (l.2.eval ρ n)
  | none => F.lo.eval ρ n

/-- Every guard was read and holds at the parameter. -/
def allAt {Γ : Ctx} (ρ : Env Γ) (n : Nat) (t : Int) (gs : List (Option Along)) : Bool :=
  gs.all fun g => (g.map (·.at ρ n t)).getD false

/-- **A member, proposed and checked**: the assignments, as data. -/
def member? {Γ : Ctx} {c : Ty} (ρ : Env Γ) (body : Tm (Two Γ) c) (v : Val c) : Option (Nat × Nat) :=
  match fibre? ρ body v with
  | .line F =>
    let n := numOf v
    let gs := alongs F ρ body
    let t := propose F ρ n gs
    if F.lo.eval ρ n ≤ t ∧ t ≤ F.hi.eval ρ n ∧ allAt ρ n t gs = true then
      match F.unknowns ρ n t with
      | [a, b] => some (a.toNat, b.toNat)
      | _ => none
    else none
  | _ => none

/-- **Soundness, with no condition on the guards**: what is found is a preimage. -/
theorem member?_sound {Γ : Ctx} {c : Ty} {ρ : Env Γ} {body : Tm (Two Γ) c} {v : Val c} {a b : Nat}
    (h : member? ρ body v = some (a, b)) : Derives (two ρ (.ofNat a) (.ofNat b)) body v := by
  unfold member? at h
  split at h
  · rename_i F hF
    have hn := fibre?_num (v := v) (ρ := ρ) (body := body) (by rw [hF]; exact nofun)
    dsimp only at h
    split at h
    · rename_i hc
      obtain ⟨h1, h2, h3⟩ := hc
      obtain ⟨a', b', hu, hd⟩ := fibre?_reconstructs hn hF ⟨h1, h2⟩
      rw [hu] at h
      cases h
      refine derives_of_lead (fun g hg => ?_) hd
      have h4 := List.all_eq_true.mp h3 _ (List.mem_map.mpr ⟨g, hg, rfl⟩)
      cases hal : along F ρ g with
      | none => rw [hal] at h4; cases h4
      | some l => rw [hal] at h4; exact (along_holds hal hu).mpr h4
    · cases h
  · cases h

theorem propose_ok {Γ : Ctx} {ρ : Env Γ} {n : Nat} {F : Fibre} {gs : List (Option Along)}
    (hne : F.lo.eval ρ n ≤ F.hi.eval ρ n) (h : coverAt? F ρ n gs = none) :
    F.Mem ρ n (propose F ρ n gs) ∧ ∀ g : Along, some g ∈ gs → (g.c = 0 ∨ g.c = 1 ∨ g.c = -1) →
      g.at ρ n (propose F ρ n gs) = true := by
  simp only [coverAt?] at h
  split at h
  · cases h
  · rename_i hf
    split at h
    · cases h
    · cases h
    · rename_i hnl hnu
      have hU : ∀ u, best? ρ n Along.upper (-1) 1 gs = some u → F.lo.eval ρ n ≤ u.2.eval ρ n := by
        intro u hu; rw [hu] at hnu; simpa [Option.filter] using hnu
      have hL : ∀ l, best? ρ n Along.lower 1 1 gs = some l → l.2.eval ρ n ≤ F.hi.eval ρ n := by
        intro l hl; rw [hl] at hnl; simpa [Option.filter] using hnl
      have hLU : ∀ l u, best? ρ n Along.lower 1 1 gs = some l → best? ρ n Along.upper (-1) 1 gs = some u →
          l.2.eval ρ n ≤ u.2.eval ρ n := by
        intro l u hl hu; rw [hl, hu] at h; dsimp only at h
        split at h
        · cases h
        · omega
      have hlow : ∀ l, best? ρ n Along.lower 1 1 gs = some l → l.2.eval ρ n ≤ propose F ρ n gs := by
        intro l hl; simp only [propose, hl]; omega
      have hge : F.lo.eval ρ n ≤ propose F ρ n gs := by
        simp only [propose]; split <;> omega
      have hle : ∀ x, F.lo.eval ρ n ≤ x → (∀ l, best? ρ n Along.lower 1 1 gs = some l → l.2.eval ρ n ≤ x) →
          propose F ρ n gs ≤ x := by
        intro x h1 h2; simp only [propose]; split
        · rename_i l hl; have := h2 l hl; omega
        · exact h1
      refine ⟨⟨hge, hle _ hne hL⟩, fun g hg hc => ?_⟩
      cases hat : g.at ρ n (propose F ρ n gs) with
      | true => rfl
      | false =>
        rcases Along.fails_why hc hat with h' | ⟨L, hL', hlt⟩ | ⟨U, hU', hlt⟩
        · rw [flat?_none hf g hg] at h'; cases h'
        · obtain ⟨b, hb, hb'⟩ := best?_tight (ρ := ρ) (n := n) (s := 1) (i := 1) hg hL'
          have := hlow b hb; omega
        · obtain ⟨b, hb, hb'⟩ := best?_tight (ρ := ρ) (n := n) (s := -1) (i := 1) hg hU'
          have := hle _ (hU b hb) (fun l hl => hLU l b hl hb); omega

/-- **Completeness in scope**: no cover, so a member is found. No double negation, no choice. -/
theorem member?_complete {Γ : Ctx} {c : Ty} {ρ : Env Γ} {body : Tm (Two Γ) c} {v : Val c} {F : Fibre}
    (hF : fibre? ρ body v = .line F) (hs : ∀ g ∈ leadAtoms body, inScope F ρ g = true)
    (h : cover? ρ (.let_ .free (.let_ .free body)) v = none) : ∃ p, member? ρ body v = some p := by
  have hn := fibre?_num (v := v) (ρ := ρ) (body := body) (by rw [hF]; exact nofun)
  have h : coverAt? F ρ (numOf v) (alongs F ρ body) = none := by
    have h' : (match fibre? ρ body v with
      | .line F => coverAt? F ρ (numOf v) (alongs F ρ body) | _ => none) = none := h
    simpa only [hF] using h'
  obtain ⟨hm, hg⟩ := propose_ok (fibre?_nonempty hF) h
  obtain ⟨a, b, hu, -⟩ := fibre?_reconstructs hn hF hm
  have hall : allAt ρ (numOf v) (propose F ρ (numOf v) (alongs F ρ body)) (alongs F ρ body) = true := by
    refine List.all_eq_true.mpr fun o ho => ?_
    obtain ⟨g, hg', rfl⟩ := List.mem_map.mp ho
    have h2 := hs g hg'
    unfold inScope at h2
    cases hal : along F ρ g with
    | none => rw [hal] at h2; cases h2
    | some l =>
      rw [hal] at h2
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
      exact hg l (List.mem_map.mpr ⟨g, hg', hal⟩) (by rcases h2 with (h | h) | h <;> simp [h])
  refine ⟨(a, b), ?_⟩
  unfold member?
  simp only [hF]
  rw [if_pos ⟨hm.1, hm.2, hall⟩, hu]
  rfl
```
