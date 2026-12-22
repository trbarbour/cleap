import Cleap.Bridge.M7Max
import Cleap.Bridge.M7Tests

/-!
# Cleap.Bridge.M7MaxTests: each alternative with its own guards, and a maximum (steps M7.3, M7.4)

doc/TASK-M7.md T5 to T7. The clients are the queries of `M7Max`; the theorems are in `M7Alts`, `ValRule`
and `M7Member`.

* **T5.** The maximum: a member from each side, and an exclusion by one certificate for each side.
* **T6.** Mutants of the query, which answer wrongly for a maximum; and mutant certificates, which are refused.
* **T7.** A shared choice read twice, and two independent choices.
* **H3, H4** at the clients.
-/

open Cleap.Source (Val Total Derives Tm Env Ctx Ty)
open Cleap.Bridge.NegTable
open Cleap.Bridge.Graph (selGraph)
open Cleap.Bridge.Alts
open Cleap.Bridge.LineMember
open Cleap.Bridge.M7Max
open Cleap.Bridge.M7Tests (Said said saidAny ask)
open Cleap.Bridge.ValRule (ValCert LineCert linesOk linesCert?)

namespace Cleap.Bridge.M7MaxTests

/-! ## T5: the maximum -/

/-- **T5**: at `p = 9`, `q = 3` the value 5 comes from the left side, with `a = 5`; at `p = 3`, `q = 9` from
the right, with `b = 5`; at `p = q = 3` it is excluded. -/
theorem t5 :
    said (maxF.reply (ask (maxF.input 9 3) 5) runM).outcome.status = .is [5, 0] ∧
    outcomePath (maxF.reply (ask (maxF.input 9 3) 5) runM).outcome = some (1, 2, [false]) ∧
    said (maxF.reply (ask (maxF.input 3 9) 5) runM).outcome.status = .is [0, 5] ∧
    outcomePath (maxF.reply (ask (maxF.input 3 9) 5) runM).outcome = some (2, 2, [true]) ∧
    said (maxF.reply (ask (maxF.input 3 3) 5) runM).outcome.status = .not := by
  decide +kernel

/-- The certificate of the exclusion: one for each side. -/
theorem t5_cert :
    linesCert? (Inp.env (maxF.input 3 3)) (.ofNat 5) (lines maxF.negQuery.body) =
      some [.valueClash 1 [5, 0], .valueClash 2 [0, 5]] := by
  decide +kernel

/-- What it proves, in full. -/
theorem t5_excl : ¬ Derives (Inp.env (maxF.input 3 3)) maxF.negQuery.body (.ofNat 5) :=
  ValRule.linesOk_excl (cs := [.valueClash 1 [5, 0], .valueClash 2 [0, 5]]) (by decide +kernel) (Total.ofNat 5)

/-- **Every value at a small input is decided**, as a maximum of `a ≤ 2` and `b ≤ 3`: 0 to 3 are results. -/
theorem t5_all :
    (List.range 6).map (fun v => said (maxF.reply (ask (maxF.input 2 3) v) runM).outcome.status) =
      [.is [0, 0], .is [1, 0], .is [2, 0], .is [0, 3], .not, .not] := by
  decide +kernel

/-- Any result: the least numbers of the first side whose guards can be met. -/
theorem t5_any : saidAny Val.num? (maxF.replyAny (Request.any (maxF.input 3 3)) runM).outcome.status =
    .has (some 0) [0, 0] := by
  decide +kernel

/-- **A maximum of three**: a member from each side, and an exclusion by three certificates. -/
theorem t5_three :
    [max3.input 9 3 3, max3.input 3 9 3, max3.input 3 3 9, max3.input 3 3 3].map (fun i =>
        said (max3.reply (ask i 5) run3).outcome.status) = [.is [5, 0, 0], .is [0, 5, 0], .is [0, 0, 5], .not] ∧
    (linesCert? (Inp.env (max3.input 3 3 3)) (.ofNat 5) (lines max3.negQuery.body)).map List.length = some 3 := by
  decide +kernel

/-! ## M7.4: the maximum, its graph and its replies -/

/-- The generated statement of the graph: the numbers a user reads, each side with its own guard. -/
example : type_of% @maxF.graph_iff = ∀ (p q v : Nat),
    selGraph maxF.sel maxF.body (Val.ofNat p, Val.ofNat q, ()) (Val.ofNat v) ↔
      ∃ a : Nat, ∃ b : Nat, a ≤ p ∧ b ≤ q ∧ ((b ≤ a ∧ v = a) ∨ (a ≤ b ∧ v = b)) := rfl

/-- **It is the maximum** of any `a ≤ p` and `b ≤ q`; so the results are the numbers up to `max p q`. -/
theorem max_iff (p q v : Nat) :
    (selGraph maxF.sel maxF.body (Val.ofNat p, Val.ofNat q, ()) (Val.ofNat v) ↔
      ∃ a b, a ≤ p ∧ b ≤ q ∧ v = max a b) ∧
    (selGraph maxF.sel maxF.body (Val.ofNat p, Val.ofNat q, ()) (Val.ofNat v) ↔ v ≤ max p q) := by
  have h1 : selGraph maxF.sel maxF.body (Val.ofNat p, Val.ofNat q, ()) (Val.ofNat v) ↔
      ∃ a b, a ≤ p ∧ b ≤ q ∧ v = max a b := by
    rw [maxF.graph_iff]
    constructor
    · rintro ⟨a, b, ha, hb, h | h⟩
      · exact ⟨a, b, ha, hb, by rw [h.2, Nat.max_eq_left h.1]⟩
      · exact ⟨a, b, ha, hb, by rw [h.2, Nat.max_eq_right h.1]⟩
    · rintro ⟨a, b, ha, hb, rfl⟩
      rcases Nat.le_total b a with h | h
      · exact ⟨a, b, ha, hb, .inl ⟨h, Nat.max_eq_left h⟩⟩
      · exact ⟨a, b, ha, hb, .inr ⟨h, Nat.max_eq_right h⟩⟩
  refine ⟨h1, h1.trans ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact Nat.max_le.mpr ⟨Nat.le_trans ha (Nat.le_max_left p q), Nat.le_trans hb (Nat.le_max_right p q)⟩
  · rcases Nat.le_total q p with hq | hq
    · rw [Nat.max_eq_left hq] at h; exact ⟨v, 0, h, Nat.zero_le _, (Nat.max_eq_left (Nat.zero_le _)).symm⟩
    · rw [Nat.max_eq_right hq] at h; exact ⟨0, v, Nat.zero_le _, h, (Nat.max_eq_right (Nat.zero_le _)).symm⟩

/-- **The replies speak of that graph**: the exclusion at `p = q = 3` is a non-member of it, and a member's
unknowns put the value in it, by the replies' own evidence and not by the graph's statement. -/
theorem replies_graph :
    ¬ selGraph maxF.sel maxF.body (Val.ofNat 3, Val.ofNat 3, ()) (Val.ofNat 5) ∧
    selGraph maxF.sel maxF.body (Val.ofNat 3, Val.ofNat 9, ()) (Val.ofNat 5) := by
  refine ⟨fun h => t5_excl h.2, Total.ofNat 5, ?_⟩
  have hm : (source maxF.negQuery.body (maxF.input 3 9) (.ofNat 5)).isSome = true := by decide +kernel
  obtain ⟨m, -⟩ := Option.isSome_iff_exists.mp hm
  exact m.reach.derives

/-! ## T6: mutants -/

/-- **T6, the guards of the two sides exchanged**: a minimum. The request for 5 at `p = 3`, `q = 9`, which a
maximum has, is answered "not a result": a wrong answer for a maximum. -/
theorem t6_exchanged :
    said (exchanged.reply (ask (exchanged.input 3 9) 5) runX).outcome.status = .not ∧
    said (exchanged.reply (ask (exchanged.input 9 9) 5) runX).outcome.status = .is [5, 5] := by
  decide +kernel

/-- **T6, one list of guards for both sides**: only `a = b` is left, so the same request is answered wrongly
again. -/
theorem t6_oneList :
    said (oneList.reply (ask (oneList.input 3 9) 5) runO).outcome.status = .not ∧
    said (oneList.reply (ask (oneList.input 9 9) 5) runO).outcome.status = .is [5, 5] := by
  decide +kernel

/-- **T6, an alternative left out**: a certificate with one line too few is refused, and so are one too many,
the two exchanged, and either of them given for both. At `p = 3`, `q = 9`, where 5 is a result, the
certificate of the left side alone still checks for that side, and no list for both sides is accepted. -/
theorem t6_certs :
    let l : LineCert := .valueClash 1 [5, 0]
    let r : LineCert := .valueClash 2 [0, 5]
    let ok (q : Nat) (cs : List LineCert) :=
      (ValCert.alternatives cs).decide (Inp.env (maxF.input 3 q)) maxF.negQuery.body (.ofNat 5)
    ok 3 [l, r] = true ∧ [[], [l], [r], [l, r, r], [r, l], [l, l], [r, r]].map (ok 3) = List.replicate 7 false ∧
      linesOk (Inp.env (maxF.input 3 9)) (.ofNat 5) ((lines maxF.negQuery.body).take 1) [l] = true ∧
      ok 9 [l, r] = false := by
  decide +kernel

/-- No certificate for all the sides exists where the value is a result, of any length. -/
theorem t6_none (cs : List LineCert) :
    (ValCert.alternatives cs).decide (Inp.env (maxF.input 3 9)) maxF.negQuery.body (.ofNat 5) = false := by
  cases h : (ValCert.alternatives cs).decide (Inp.env (maxF.input 3 9)) maxF.negQuery.body (.ofNat 5) with
  | false => rfl
  | true =>
    have hm : (source maxF.negQuery.body (maxF.input 3 9) (.ofNat 5)).isSome = true := by decide +kernel
    obtain ⟨m, -⟩ := Option.isSome_iff_exists.mp hm
    exact absurd m.reach.derives (ValRule.linesOk_excl h (Total.ofNat 5))

/-! ## T7: one choice read twice, and two choices -/

/-- The paths: a shared choice is decided once. -/
theorem t7_paths :
    (alts once.negQuery.body).map (·.1) = [[false], [true]] ∧
    (alts twiceChosen.negQuery.body).map (·.1) = [[false, false], [false, true], [true, false], [true, true]] := by
  decide +kernel

/-- **T7**: with `lo = 1`, one choice read twice has 2 and 4, never the mixed 3; two choices have 3 too. -/
theorem t7 :
    (List.range 6).map (fun v => said (once.reply (ask (once.input 1) v) runS).outcome.status) =
      [.not, .not, .is [], .not, .is [], .not] ∧
    (List.range 6).map (fun v => said (twiceChosen.reply (ask (twiceChosen.input 1) v) runT).outcome.status) =
      [.not, .not, .is [], .is [], .is [], .not] ∧
    outcomePath (twiceChosen.reply (ask (twiceChosen.input 1) 3) runT).outcome = some (2, 4, [false, true]) := by
  decide +kernel

/-! ## H3 and H4 at the clients -/

/-- **H3**: a result of the maximum is a result of one of its two sides, each with its own guards. -/
example (ρ : Env _) (v : Val .nat) : Derives ρ maxF.negQuery.body v ↔
    ∃ p ∈ alts maxF.negQuery.body, Derives ρ p.2 v := alts_iff _

/-- **H4**: at `p = q = 3`, 5 is excluded exactly because each side's line has a certificate. -/
example : ∀ p ∈ lines maxF.negQuery.body, ∃ c : LineCert,
    c.cert.leaf (Inp.env (maxF.input 3 3)) p.2 (.ofNat 5) = true := fun p hp => by
  have h : linesOk (Inp.env (maxF.input 3 3)) (.ofNat 5) (lines maxF.negQuery.body)
      [.valueClash 1 [5, 0], .valueClash 2 [0, 5]] = true := by decide +kernel
  obtain ⟨c, -, hc⟩ := ValRule.linesOk_mem h p hp
  exact ⟨c, hc⟩

/-! ## The replies -/

/--
info: has a result: 5, with a = 5 and b = 0 (checked: every guard holds there, and the result is the requested value)
the result is alternative 1 of 2 (left)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show maxF.reply (Request.value (maxF.input 9 3) (.ofNat 5)) runM

/--
info: has a result: 5, with a = 0 and b = 5 (checked: every guard holds there, and the result is the requested value)
the result is alternative 2 of 2 (right)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show maxF.reply (Request.value (maxF.input 3 9) (.ofNat 5)) runM

/--
info: certified: this value is excluded, by the rule alternatives (tree alternatives(valueClash(guard 1, private numbers at least 5, 0), valueClash(guard 2, private numbers at least 0, 5)); witnessed at the canonical valuation of the input)
reason: each of the 2 alternatives excludes it:
  alternative 1 (left): the value fixes one private unknown, and with it guard 1 fails at a = 5 and b = 0 and above, where the other guards allow nothing smaller
  alternative 2 (right): the value fixes one private unknown, and with it guard 2 fails at a = 0 and b = 5 and above, where the other guards allow nothing smaller
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show maxF.reply (Request.value (maxF.input 3 3) (.ofNat 5)) runM

/--
info: has a result: 0, with a = 0 and b = 0 (a witness generated from the least numbers that satisfy the guards; checked: a total value derived at the input)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show maxF.replyAny (Request.any (maxF.input 3 3)) runM

/--
info: certified: this value is excluded, by the rule alternatives (tree alternatives(valueClash(guard 1, private numbers at least 5, 0), valueClash(guard 1, private numbers at least 5, 5)); witnessed at the canonical valuation of the input)
reason: each of the 2 alternatives excludes it:
  alternative 1 (left): the value fixes one private unknown, and with it guard 1 fails at a = 5 and b = 0 and above, where the other guards allow nothing smaller
  alternative 2 (right): the value fixes one private unknown, and with it guard 1 fails at a = 5 and b = 5 and above, where the other guards allow nothing smaller
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show exchanged.reply (Request.value (exchanged.input 3 9) (.ofNat 5)) runX

/--
info: certified: this value is excluded, by the rule alternatives (tree alternatives(outsideImage, outsideImage); witnessed at the canonical valuation of the input)
reason: each of the 2 alternatives excludes it:
  alternative 1 (left): no preimage: the one result at this input is 2
  alternative 2 (right): no preimage: the one result at this input is 4
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show once.reply (Request.value (once.input 1) (.ofNat 3)) runS

/--
info: has a result: 3 (checked: every guard holds there, and the result is the requested value)
the result is alternative 2 of 4 (left, right)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show twiceChosen.reply (Request.value (twiceChosen.input 1) (.ofNat 3)) runT


/-! ## Axioms -/

/--
info: 'Cleap.Bridge.Alts.alts_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms alts_iff
/--
info: 'Cleap.Bridge.Alts.lines_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms lines_iff
/--
info: 'Cleap.Bridge.Alts.elim_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms elim_iff
/--
info: 'Cleap.Bridge.LineMember.reaches_of_line' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms reaches_of_line
/--
info: 'Cleap.Bridge.LineMember.lines_decided' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms lines_decided
/--
info: 'Cleap.Bridge.LineMember.anySource_complete' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms anySource_complete
/--
info: 'Cleap.Bridge.ValRule.linesOk_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ValRule.linesOk_excl
/--
info: 'Cleap.Bridge.ValRule.linesOk_length' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ValRule.linesOk_length
/--
info: 'Cleap.Bridge.ValRule.lines_excluded_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ValRule.lines_excluded_iff
/--
info: 'Cleap.Bridge.ValRule.constOut?_out' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ValRule.constOut?_out
/--
info: 'Cleap.Bridge.M7MaxTests.t5' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms t5
/--
info: 'Cleap.Bridge.M7MaxTests.t5_cert' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms t5_cert
/--
info: 'Cleap.Bridge.M7MaxTests.t5_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms t5_excl
/--
info: 'Cleap.Bridge.M7MaxTests.t5_three' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms t5_three
/--
info: 'Cleap.Bridge.M7MaxTests.max_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms max_iff
/--
info: 'Cleap.Bridge.M7MaxTests.replies_graph' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms replies_graph
/--
info: 'Cleap.Bridge.M7MaxTests.t6_exchanged' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms t6_exchanged
/--
info: 'Cleap.Bridge.M7MaxTests.t6_oneList' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms t6_oneList
/--
info: 'Cleap.Bridge.M7MaxTests.t6_certs' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms t6_certs
/--
info: 'Cleap.Bridge.M7MaxTests.t6_none' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms t6_none
/--
info: 'Cleap.Bridge.M7MaxTests.t7' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms t7

end Cleap.Bridge.M7MaxTests
