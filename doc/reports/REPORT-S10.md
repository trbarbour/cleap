# Report: step S10 (legality per reference, stated through the preparation of a post)

19 December 2026 · brief: `doc/TASK-S10.md` · design: `doc/DESIGN.md` D36, D41, L17, L19, Q27 · code: `KicsLean/Legal.lean` (the rule, the fold, the class), `KicsLean/Derive.lean` (the bridge's proof), `Cleap/Meta/Legal.lean` (the walk's lemmas), `Cleap/Meta/Connect.lean` (the emitted `T.L.Legal`) · tests: `Cleap/Bridge/S10Tests.lean`, `Cleap/Bridge/S10Surface.lean` (new), `Cleap/Tests/S5Legal.lean` (one proof) · trace: `doc/TRACE.md` §91

**Status: complete, S10.1 to S10.4, with Z5 in the fallback form of I7.** Every theorem of the brief (Z1 to Z6) is proved or pinned and every test (I1 to I7) passes. `preparePost`, the search and every statement of `Cleap/Bridge/Statement.lean` are unchanged (no diff in `KicsLean/Prepare.lean`, `KicsLean/BranchSearch.lean` or `Statement.lean`). `RefsLegal` is unchanged too: since step S9 it already says "prepared, not refused".

- Fable was consulted once, on four points before the tests were written (the X8 finding, Z5's form, where the rule lives, the class). Its rulings are followed below; it found nothing to escalate. It flagged three items for Tim, marked **[Tim]** in section 2.
- New theorems depend on at most `propext` and `Quot.sound`; the axioms are pinned. Three pins moved, listed under I5.

> **One rule per reference, and the fold needed no new invariant.** The fold's invariant is "the current map is valid and contains the map we started from". With that, a reference in scope is reachable in every map the fold reaches (`Reach.extends`), so its walk leaves the map alone, and a reference on a path of single-constructor parents opens what it needs (`prepareID_ok_of_solePath`). The two halves never interfere, so a mixed atom needs no case of its own.

## 1. Criteria and theorems

| Item | Status | Evidence |
| --- | --- | --- |
| Z1: the table, pinned | Done | `S10Tests.z1` (`decide`): both references numbers; `refsOK` refuses; `solePathB` on every reference refuses; per reference `n.0` no, `p.0` yes; `preparePost` admits in either order and the map grows by one; with `n` undecided, refused (dead field); `atomCheck` admits in either order at the decided scope and names `n.0` in the empty scope. `z1_prepare`: the same through Z2 |
| Z2 (S10.1): X1 gives non-refusal and reachability | Done | `AtomLegal.prepare` (`KicsLean/Legal.lean`): on a valid branch whose map decides the scope, `preparePost` returns `.ok D'` and `refsOK S D'`; the fold `prepareRefs_ok_of_just` |
| Z3 (S10.2): the restated class; instances; the old statement as a corollary | Done | `LegalProbe` (conclusion: `∃ D', preparePost S b.map a = .ok D' ∧ a.refsOK S D' = true`, premise `b.Valid S` added); instances for `N.L`, `Bool.L`, and every generated type by `LegalProbe.ofRef` (unchanged text in `Connect.lean`); corollaries `AtomRefs.prepare` (all in scope: the result is the map and `refsOK` holds there) and `prepared_eq_of_refsOK` (where `refsOK` holds at the map, the result is the map) |
| Z4 (S10.2): derivation and run theorems with the restated premise | Done | `LegalS.refsLegal` re-proved through `DInv.valid`; its statement is unchanged, and so is every theorem that uses it (12 modules, below). It now depends on no axiom (was `propext, Quot.sound`) |
| I5: every generated legality evidence, unchanged up to X3 | Done | `lake build --wfail` rebuilds every `@[logic]` module; every `#logic_legal` pin and every generated `q.legal`/`f.L.legal` elaborates with its statement unchanged (`LegalS ctx [] (q.L n Supply.root)`). The audit counts (1904 declarations, 6172 proofs) did not move. Pins moved: `N.L.Legal.probe` axioms (`propext` only now), `LegalS.refsLegal` axioms (none now), generator closure 133 → 134 (`KicsLean.Legal` imports `KicsLean.PairField`; `Cleap/Bridge/PairRouteClient.lean`). `Cleap/Tests/S5Legal.lean` V4 re-proved: `x.0` of a number is neither in scope nor on a sole path |
| Z5 (S10.3): a generated term posting the mixed atom below a match | **Fallback (I7)** | The surface can't write the term (I7 below). Built through the lift by hand: `S10Tests.z5` (`N.L.narrow`, `linAtom`, `ensure.L`); legality by `cleap_legal` with the lemmas `@[logic]` emission passes (`z5_legal`); derivation at every coherent, well-typed valuation whose meaning is a value (`z5_derivation`, through `LegalS.refsLegal`). No coverage claim: the term has no source and no registration |
| Z6: S9's hand-built terms legal by the walk, by evaluation | Done | `z6_legal`, `tN_legal`, `tAl_legal`, `tAr_legal` (`cleap_legal`, atom premise by `AtomLegal.of_check` and `rfl`); derivations `z6_derivation`, `z6_nested`, `z6_alias`, `z6_alias'` through the bridge, with no hand proof at a branch (S9's `derivation_of_guards` did that by hand) |
| I1 | Done | `i1`: both orders and one reference twice are legal, one opening each |
| I2 | Done | `i2`, `tAl_legal`, `tAr_legal` |
| I3 | Done | `i3`: `atomCheck` gives `(deadField, x.0)` |
| I4 | Done | `i4`: `(wrongType, p)`; `i4_order`: a wrong first reference and a dead second one give `deadField`, as the search's reason does |
| I6 | Done | `i6`, `i6_search` (section 2, F5) |
| I7 | Pinned | `Cleap/Bridge/S10Surface.lean`: `atom!(m ≤ p.1)` is refused by `@[logic]` ("`Prod.fst` is called rigidly (tier 2), but an argument type is not connected to the runtime (J1)"); with `match p with | (a, _) => atom!(m ≤ a)` the match site has no legality ("it calls `….i7_match.M1.L`, which has no legality proof") and a query calling it is declined ("products are declined: `Prod.L` has no legality predicate") |
| X8: one evaluation | **Not as stated** | `x8` shows agreement (the children and the reason are functions of one prepared value). The search does not share that value: section 2, F4 **[Tim]** |
| Checks of `doc/CHECKS.md` | Done | C1, C2 (`lake build --wfail`), C3 (`lake test`), C4, C6, C7, CS1, CO1, CI1 (`lake exe inventory`), CI2 (`lake exe coverage`); both new modules listed in `Audit/Inventory.lean` as examples |

Callers of `LegalProbe.probe` (Fable asked for the list): one, `LegalS.refsLegal` in `KicsLean/Derive.lean`, which has `b.Valid S` from `DInv.valid`; plus the transport `LegalProbe.ofRef`, which passes it on. Users of `LegalS.refsLegal`, all unchanged: `Cleap/Tests/S5Legal.lean`, `Cleap/Tests/EmptyLog.lean`, `Cleap/Bridge/{ClaimsTests, B4Tests, B5Tests, B6View, T6Run, S5Call5, PairRoute, PairRouteAt, S10Tests}.lean`, `Cleap/Meta/Legal.lean` (documentation).

## 2. Design findings (against D36, D41, Q27 and X1–X9)

**F1. The fold's invariant (X2).** It had to be: the current map is valid (well-scoped, compatible) and contains the starting map. Nothing about earlier references is carried: a reference justified by the scope is reachable in the starting map, so in every map that contains it (`Reach.extends`); a reference justified by a sole path needs only validity (`prepareID_ok_of_solePath`). Reachability of every reference in the result comes for free from S9's `prepareRefs_spec`. The proof (`prepareRefs_ok_of_just`) is 15 lines.

**F2. The class needs validity (X3).** The old probe needed only `ScopeIn b.map Γ`. The walk along a sole path needs a compatible, well-scoped map (a decided pair carries its one constructor, `decision_sole`; a representative is never an alias). So `LegalProbe.probe` gains `b.Valid S`. Every caller has it. The per-type theorems (`N.L.Legal.probe`, `Bool.L.Legal.probe`) stay map-free: they conclude that the atom is legal in some scope the map decides, and the generic `AtomLegal.prepare` finishes. A pair instance (P11) needs only that map-free half.

**F3. No instance failed, but X6 is worded too strongly.** The instances were re-proved over the changed `guard` constructor (`AtomRefs` → `AtomLegal`), not obtained "from their present proofs through X3's agreement" (Fable's ruling: record this). The change in each proof is one line (`exact ⟨_, hΓ, ha⟩` for `ha.refsOK hΓ`). The emitted `T.L.Legal` changed in one binder; `T.L.Legal.weaken`, `toRef_legal`, `ofRef_legal` and `instLegalProbe` are emitted from the same text as before.

**F4. X8 is false of the code as it stands. [Tim]** `bvisit` returns `(bchildren S b p, brecord S b r p)`. At a post, `bchildren` evaluates `preparePost S b.map a` and `brecord` evaluates it again through `refusalOf`. Agreement holds because both apply one pure definition (`x8`), but no prepared result is shared, and the brief forbids changing the search. The test makes no claim about what the compiler shares. Proposal 3 below.

**F5. Measurements (X7, I6).** Visits are per reference and openings are per map: `p.0 + p.1` visits 4 and opens 1; the mixed atom visits 4 and opens 1; two atoms on `p.0` in succession visit 2 + 2 and open 1 in all (the second post finds `p` decided: `i6`, and `i6_search` through the running search: three nodes, one candidate witnessed by `[1]`, the map `[(p, ctor 0 2)]`). Neither count is the cost of looking up representatives, and nothing is charged to the node count.

**F6. Where projections are legal (Q27).** Only as operands of `atom!` (`OpsLegal.proj`). The hole rule of `N.L.Legal` keeps the scope, because a match on a projection of an unopened pair would put a choice on an ID the search can't reach (Fable's ruling). `TermsLegal` carries the per-reference disjunction, and `linOps_lg` gained one case.

**F7. Diagnostics (X4).** `atomCheck` decides X1 in two passes, dead fields over all references first, then types, so the walk and the search (`refusalOf`, through `preparePost`) name the same reason on an atom with one wrong and one dead reference (`i4_order`; Fable's ruling). Soundness is the direction the walk uses (`AtomLegal.of_check`). Completeness of the check against X1 is not proved. It is not needed, since a failed check only fails a proof.

**F8. A decided prefix before a sole path is not covered by X1, and can't occur today. [Tim]** Fable asked about a reference like `n.0.0` with `n` matched and `n.0` a pair. `preparePost` would admit it (the walk finds `n` decided, then opens `n.0`), but it is neither in scope (`n.0` is not in the scope) nor on a sole path (`n` has two constructors). With today's type codes the case can't arise: the only type code with two constructors and a field is a number, whose field is a number (`TypeCode.ctors`: `nat => [[], [nat]]`). It arises with sums (Q21, out of scope). X1 was not widened.

**F9. What the surface reads (I7). [Tim]** Nothing yet: two gaps, both outside this step's files. (a) `p.1` on a free pair is a tier 2 rigid call of `Prod.fst` on an unconnected type. (b) `Prod.L` has no legality predicate, so any term with pairs is declined by legality, even when the match puts the fields in scope. Z5 is therefore met only in the fallback form: legality is walked by `cleap_legal`, not emitted by `@[logic]`.

**F10. What a `LegalProbe` instance for pairs will need (X9, P11).** (1) A `Prod.L.Legal` predicate (the shape of `T.L.Legal`, `mk` with legal fields, `hole` in scope), with a `LegalShape` instance. (2) A map-free probe: every post or clash the pair's `bprobe` reaches has an atom legal in a scope the map decides, by the field probes, as `N.L.Legal.probe`. (3) Then `AtomLegal.prepare` gives the class. (4) For the surface, a lift of `Prod.fst`/`Prod.snd` on a free pair that yields `.hole (p.child k)` without narrowing, so that `OpsLegal.proj` fires.

## 3. Proposals for `doc/DESIGN.md`

1. **Q27 / L19:** record X1 as the legality rule, "each reference a number, justified by the scope or by a path of single-constructor parents", with the projection legal at operand position only (F6), and `LegalProbe` stated through non-refusal with a validity premise (F2).
2. **X6 wording:** "re-proved over the changed guard rule, one line each" in place of "from their present proofs" (F3).
3. **X8 / D36:** either drop the sharing claim, or authorize a statement-preserving refactor of `bvisit` that computes `preparePost` once per post and passes it to `bchildren` and `brecord` (a `let`), with every theorem about `bvisit`/`bbfs` re-proved unchanged in statement (F4).
4. **Sums (Q21):** when sums arrive, widen X1 to "a decided prefix, then a sole path" (F8), which `preparePost` already admits.
5. **Surface (follow-up brief):** a projection of a free pair in an atom (F9 a), and `Prod.L.Legal` (F9 b, F10); the second is P11's.
