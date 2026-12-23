# Report: step I20 (modules: `Printing` and `Core`, and what clients need of `Search`)

23 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-I20.md` · Trace `doc/trace/I20.md`

## 1. Summary

- **`Printing` and `Core` are Lean modules, and no function of either shows its body.** Nineteen laws say what the functions of `Core` do. Only instances are exposed. No legacy client needed a change.
- **`Search` can hide too.** Of the 43 definitions that the files above unfold, no library file needs one in a type. 36 are needed only for facts, five have no client, and two are fields, public by nature. This corrects REPORT-I18 section 6, which read the text and expected nearly all of them in the header.
- **One reading decides N5.** Example theorems in seven library files run searches in the kernel, through 32 of the 43. I count them with the tests (N3). Counted as clients they would be more than half, and `Search` would stay as it is.
- **The road to `Equality` doesn't pass through `Search`.** `Equality` uses nothing of it, and `Meaning` one abbreviation, `Program`. With that line moved, both compile without `Search` (section 5). I recommend this as the next step.
- **No build time is saved yet.** Every file above `Core` but two new test files is legacy, and is rebuilt as before.

## 2. `Printing` and `Core` (I20.1)

**Laws.** `ID.beq_iff`, `ID.child_eq`, `Supply.root_eq`, `Supply.split_eq`, `Supply.id_eq`, `cutK_eq`, `coin_branches`, `free_eq`, `narrow_branches` for each of the five lifted types, `N.L.ofNat_zero` and `ofNat_succ`, `N.L.toNat?_eq_some_iff`, `Bool.L.ofBool_false` and `ofBool_true`, `Bool.L.toBool?_eq_some_iff`. A law of `narrow` states each branch apart, so it doesn't fix how the function that holds the branches is written.

**Exposed bodies.**

| Body | For whom |
| --- | --- |
| The five instances of `NonDet` | The instances of `Branch`, `Legal`, `KeyShape`, `SortedSearch`, `SplitComplete`, `AltBound` and `RigidProofs` at a lifted type. They name `NonDet.choice` where a program names `N.L.choice`, and their types agree only by the instance's body |
| The nineteen instances of `BEq`, `Hashable`, `DecidableEq`, `Repr` and `Inhabited` | No client in particular. Lean 4.36.0 exposes an `instance` unless told otherwise. Twelve only name a hidden function. The five of `Inhabited` with their default values, and `DecidableEq` of `Color` and `LinRel`, are shown whole |

`Printing` exposes nothing.

**`import all`.** `Printing` says it for three files of Lean's own library. It proves its printers equal to core's, and core's are hidden from a module. Each line has its reason, as CH2 asks.

**What an edit of `Core` rebuilds (T2).** On the real files, `Core` with seven neighbours, before and after:

| Edit | Before | After, legacy files | After, converted client |
| --- | --- | --- | --- |
| A private proof | `Core`, and `Lifted`, `Order`, `Rigid`, `Search` | The same | Not rebuilt |
| A private implementation (`split`) | The same | The same | Not rebuilt, but for `I20Run`, which runs it |
| A public law | The same | The same | Rebuilt |

In the whole tree each edit reached 655 of 753 modules before, by the import graph, and reaches the same modules now. The three edits are in `scripts/module_chain.py` (CH3), each compared with a clean build.

**The three questions (N6)**, each with its test for `Core`:

| Question | Test |
| --- | --- |
| Can the client unfold it? | No: six refusals with pinned messages in `Cleap/Tests/I20Client.lean`, which proves its theorems by the laws alone (T1) |
| Does the public file change when the body does? | No: `scripts/module_chain.py`; CH2 finds no hidden body in it |
| Must the client run it? | It can: `Cleap/Tests/I20Run.lean` says `meta import`, and is rebuilt when the code changes |

## 3. How the needs of `Search` were found (I20.2)

`scripts/closures.lean` reads names in the text. It misses `rfl` and `decide`, and counts a name that isn't the definition. On Lean 4.36.0 most unfolding by `simp` leaves no trace in the proof either.

So the kernel is asked. `scripts/body-needs.lean` replaces one definition of a compiled module by an axiom of the same type, and has the kernel check every constant above it again. This is what a client sees when a body is hidden. What fails needs the body: in its type, in a decision that the kernel runs, in a proof, or through an equation lemma.

It checked 18,609 constants of `KicsLean` and `Cleap`. The bodies are withheld one at a time, so it doesn't show what a header without any of them would need.

## 4. The table

A client is *incidental* when the tree already has a law that states what it needs. The law may have to move to a file below the client. No client of the library is *computes*. Two definitions of the 43 are fields, and five have no client: the text scan had taken another name for them.

| Definition | What clients need, as a law | *Needs this fact* | *Incidental* (the law the tree has) |
| --- | --- | --- | --- |
| `DecisionMap.lookup` | `lookup [] i = none`; `lookup ((j, d) :: D) i` is `some d` when `i = j`, else `lookup D i` | Accumulated: `lookup_append`; ExactStore: `Linear.lookupDec_eq`; Grounding: `chain_lookup_ge`, `lookup_cons_eq`, `lookup_cons_ne`; WellScoped: `lookup_mem`, `lookup_none`, `lookup_of_mem` | `ExactStore.Linear.lookup_cons_ne` (`lookup_cons_ne` of `Grounding`); `Goodness.addBind_ctor_decides`, `Prepare.open_one` (`lookup_cons_eq`); `Prepare.lookup_alias_mem` (`lookup_mem`) |
| `DecisionMap.canonLook` | `canonLook rec r` is `rec j` when `r` is an alias of `j`, else `r` | Accumulated: `SameLook.canonF`; Agreement: `canonLook_agree`; Goodness: `canonF_extends`; Invariants: `canonF_noAlias`, `canonStep_congr`, `canonStep_scoped`, `canon_alias`, `canon_fix`, `chain_stable`, `lookup_canon_ne_alias`; Prepare: `canonLook_root`; SortedModel: `canon_arg_undecided`; Sorts: `isBranch_canon`, `typeCodeOf_canonF` | — |
| `DecisionMap.canonStep` | `canonStep rec (prog p) = canonLook rec (prog p)`; `canonStep rec (arg t i) = canonLook rec (arg t (canonStep rec i))` | Accumulated: `SameLook.canonF`; Agreement: `canonStep_agree`; Goodness: `canonF_extends`; Invariants: `canonF_noAlias`, `canonStep_congr`, `canonStep_scoped`, `canon_arg`, `lookup_canon_ne_alias`; Prepare: `canonStep_root`; Sorts: `isBranch_canon`, `typeCodeOf_canonF` | — |
| `DecisionMap.hasAlias` | `hasAlias D = true` iff an entry `(i, alias j)` is in `D` | Accumulated: `SameLook.append`, `sameAs_hasAlias`; Grounding: `chain_hasAlias`; Invariants: `canonF_noAlias` | — |
| `DecisionMap.canon` | `canon D i = canonF D (D.length + 1) i`, which is `canon_eq` | Invariants: `canon_eq` | `Accumulated.SameLook.canon`, `Agreement.canon_agree`, `Prepare.canon_root` (`canon_eq`); `Canonize.canon_noAlias` (`canon_eq`, `canonF_noAlias`); `Grounding.N.L.probesLikeN` (`canon_noAlias`) |
| `DecisionMap.decision` | `decision D i = lookup D (canon D i)` | Canonize: `reach_iff_scopedIn`; Completeness: `Bool.L.children_wellScoped`, `Bool.L.probe_nf`, `Bool.L.simulate`, `N.L.children_wellScoped`, `N.L.probe_nf`, `N.L.simulate`; Goodness: `addBind_ctor_decides`, `decision_extends`; Invariants: `Reach.scoped_canon`; Legal: `ScopeIn.pick`, `scopedInB_of_scope`; PairField: `decision_sole`, `liveT_canon_value`, `prepareID_ok_of_solePath`; Prepare: `open_one`, `prepareID_spec`; Products: `ScopeIn.cons_decided`; Unification: `Reach.defined`, `ScopedIn.reach` | — |
| `DecisionMap.anyBelow` | `anyBelow p a = true` iff `p t = true` for some `t < a` | Unification: `anyBelow_of`, `anyBelow_true`, `occursF_stable` | — |
| `DecisionMap.occursF` | `occursF c 0 j = true`; one step at `f + 1`, which is `occursF_succ` | Accumulated: `SameLook.occursF`; Unification: `occursF_antitone`, `occursF_succ` | — |
| `DecisionMap.occurs` | `occurs D c j = occursF D c (D.length + 1) j` | Accumulated: `SameLook.occurs`; Unification: `occurs_no_model`, `wellScoped_add_alias` | — |
| `DecisionMap.aliasArgs` | Its two equations, for no argument and for one more | Accumulated: `aliasArgs_congr`; Agreement: `aliasArgs_extends`, `aliasArgs_same`; Derive: `aliasArgs_grows`; Sorts: `aliasArgs_compatible`; Unification: `aliasArgs_aliasOnly`, `aliasArgs_spec` | — |
| `DecisionMap.addAliasF` | `addAliasF 0 D i j = none`; one step at `f + 1`, which is `addAliasF_succ` | Accumulated: `addAliasF_congr`; Agreement: `addAliasF_extends`, `addAliasF_same`; Derive: `addAliasF_grows`; Sorts: `addAliasF_compatible`; Unification: `addAliasF_aliasOnly`, `addAliasF_succ` | — |
| `DecisionMap.addBind` | `addBind D (i, ctor k a)` by the lookup at `canon D i`; `addBind D (i, alias j) = addAliasF (D.length + 1) D i j` | Accumulated: `addBind_congr`; Agreement: `addBind_extends`, `addBind_same_holds`; Derive: `addBind_grows`; ExactStore: `Linear.addBind_fresh`; Goodness: `addBind_ctor_decides`; Prepare: `open_one`, `prepareID_spec`; Sorts: `addBind_compatible`; Unification: `aliasSpec`, `mergeSpec`, `step_alias`, `step_ctor` | — |
| `DecisionMap.addBinds` | `addBinds D [] = some D`; `addBinds D (b :: bs)` is `addBind D b`, then `addBinds` with `bs` | Accumulated: `addBinds_congr`; Agreement: `addBinds_extends`, `addBinds_same_holds`; Derive: `addBinds_grows`; ExactStore: `Linear.addBinds_append`, `Linear.addBinds_chain`, `Linear.addBinds_pins`, `Linear.bindsWS'_append`; Goodness: `BindsWS'.snoc`, `ScopeIn.addBinds`; Prepare: `open_one`, `prepareID_spec`; Sorts: `addBinds_compatible`; Unification: `addBinds_spec`, `bindingTestFrom_success` | — |
| `DecisionMap.sameAs` | `sameAs D D' = true` iff the lengths are equal and the entries are the same | Accumulated: `sameAs_length`, `sameAs_mem`, `sameAs_symm`; Proofs: `sameAs_refl` | — |
| `checkConstraint` | `= ok`, `= bad`, `= missing i D'` and `= atom`, each iff in terms of `addBinds` | Accumulated: `checkConstraint_congr`; Agreement: `checkConstraint_ok_holds`; Branch: `checkConstraint_missing_extends`; Completeness: `checkConstraint_bind`, `checkConstraint_ws`; Derive: `checkConstraint_missing_spec`; Sorts: `checkConstraint_compatible` | — |
| `Decision.pick` | `pick ars d = some k` iff `d = ctor k a` and `nth ars k = some a` | Std.ProdInst: `children_ws`, `simulate`; Std.ProdStep: `simulate`; Agreement: `choose_of_pick`; Completeness: `Bool.L.children_wellScoped`, `Bool.L.probe_nf`, `Bool.L.simulate`, `N.L.children_wellScoped`, `N.L.probe_nf`, `N.L.simulate`; Grounding: `pick_succ`, `probe_known_cut`, `probe_known_need`; Legal: `Decision.pick_some`, `ScopeIn.pick`; Products: `Pair.L.children_wellScoped`, `Pair.L.model_instance`, `Pair.L.simulate`; Proofs: `add_hole`, `not_G_value` | `AltBound.Decision.pick_lt` (`Decision.pick_some`) |
| `Probe.map` | `map f p = value c` iff `p = value a` and `f a = c`; the other four constructors are kept | Std.ProdBranch: `bprobe_need_le`, `bprobe_realize`, `bseq2_lift`, `hole_assume_extends`; Std.ProdDemand: `hole_assume`, `hole_need`; Std.ProdInst: `children_fields`, `simulate`; Std.ProdStep: `children_mk`, `hole_value`, `probe_mk`, `simulate`; Accumulated: `Probe.toOutcome_map_congr`; AltBound: `N.L.resolve_ne_need`; Branch: `BProbe.lift_map`, `BProbe.map_eq_lift`, `N.L.assume_extends`, `N.L.bprobe_realize`, `N.L.resolve_ne_assume`; BranchTransport: `Transport.branchTerm`, `Transport.simulates`; Completeness: `N.L.resolve_children`, `N.L.resolve_complete`, `N.L.simulate`, `children_map`; Legal: `N.L.resolve_ne_assume'`; MonoGeneric: `Transport.lawfulProbeOf`; Products: `Pair.L.probe_approx`, `Pair.L.simulate`, `children_seq2`; Proofs: `N.L.probe_approx`, `N.L.resolve_fuel`, `add_G_value`, `add_hole`; SortedSearch: `Probe.map_value`, `Probe.seq2_value`; Sorts: `ProbeOK.map`; Transport: `Transport.Probe.map_id'`, `Transport.Probe.map_map`, `Transport.completes`, `Transport.lawfulProbe` | `Agreement.N.L.probe_agree`, `Agreement.N.L.resolve_agree`, `Completeness.N.L.probe_nf`, `Completeness.N.L.resolve_nf`, `Proofs.N.L.map_succ_value`, `Transport.Transport.Probe.map_eq_value` (`Probe.map_value`); `BranchTransport.Transport.Probe.map_id''` (`Probe.map_id'`); `Products.Probe.seq2_value'` (`Probe.seq2_value`); `Transport.Transport.children_map` (`children_map` of `Completeness`) |
| `Probe.seq2` | `seq2 f p q = value c` iff both are values and `f` gives `c`; else the first that isn't a value | Std.ProdBranch: `bprobe_need_le`, `bprobe_realize`, `bseq2_lift`, `bseq2_lift_left`, `hole_assume_extends`; Std.ProdDemand: `hole_assume`, `hole_need`; Std.ProdInst: `children_fields`, `hole_agree`; Std.ProdModel: `probe_value`; Std.ProdStep: `children_mk`, `hole_value`, `probe_mk`, `probe_mk_assume`, `probe_mk_cut`, `probe_mk_fail`, `probe_mk_need`, `probe_mk_value`; Products: `Pair.L.probe_approx`, `Pair.L.simulate`, `children_seq2`; SortedSearch: `Probe.seq2_value`; Sorts: `ProbeOK.seq2` | `Products.Probe.seq2_value'` (`Probe.seq2_value`) |
| `Probe.toOutcome` | `toOutcome p = value v` iff `p = value v`; its values on the other constructors | Accumulated: `Bool.L.probe_congr`, `N.L.probe_congr`, `Probe.toOutcome_map_congr`; Proofs: `add_adequate`, `eval_value_iff`, `not_adequate` | `Accumulated.earlier_answer_covers`, `Accumulated.probe_of_eval`, `Agreement.eval_value_iff'`, `Completeness.searchAt_complete`, `Completeness.searchAt_has_instance`, `FairDiscovery.searchAt_complete_of_finite`, `FairDiscovery.sem_of_derivation`, `Proofs.Bool.L.eval_mono`, `Proofs.N.L.eval_mono`, `Proofs.visit_sound`, `SortedSearch.searchAt_has_instance_wellTyped`, `SplitComplete.searchAt_probe`, `Transport.Transport.eval_value` (`eval_value_iff`) |
| `N.L.resolve` | `resolve D 0 i = fail`; one step at `f + 1`, which is `N.L.resolve_succ` | Accumulated: `N.L.resolve_congr`; Agreement: `N.L.resolve_agree`; AltBound: `N.L.resolve_ne_need`; Branch: `N.L.resolve_ne_assume`; Completeness: `N.L.resolve_children`, `N.L.resolve_complete`, `N.L.resolve_nf`; Legal: `N.L.resolve_ne_assume'`; Proofs: `N.L.resolve_fuel`, `N.L.resolve_succ`; SortedSearch: `N.L.resolve_ok`, `N.L.resolve_value` | — |
| `N.L.probe` | One equation for each constructor of `N.L` | Std.ProdStep: `holeComplete_N`; Accumulated: `N.L.probe_congr`; Agreement: `N.L.probe_agree`; Branch: `N.L.bprobe_cases`, `N.L.bprobe_realize`, `N.L.noAtom_bprobe`; Completeness: `N.L.children_wellScoped`, `N.L.probe_nf`, `N.L.simulate`; Grounding: `N.L.probesLikeN`; Proofs: `N.L.probe_approx`, `add_G_value`, `add_hole`; SortedSearch: `N.L.probe_ok`, `N.L.probe_value`; SplitComplete: `N.L.hole_complete` | — |
| `Bool.L.resolve` | `resolve D i` by the lookup at `canon D i` | Std.ProdStep: `holeComplete_Bool`; Accumulated: `Bool.L.resolve_congr`; Agreement: `Bool.L.resolve_agree`; AltBound: `Bool.L.resolve_ne_need`; Branch: `Bool.L.resolve_ne_assume`; Completeness: `Bool.L.probe_nf`, `Bool.L.resolve_children`, `Bool.L.resolve_complete`; Proofs: `not_G_value`; SortedSearch: `Bool.L.probe_ok`, `Bool.L.probe_value`; SplitComplete: `Bool.L.hole_complete` | — |
| `Bool.L.probe` | One equation for each constructor of `Bool.L` | Std.ProdStep: `holeComplete_Bool`; Accumulated: `Bool.L.probe_congr`; Agreement: `Bool.L.probe_agree`; Branch: `Bool.L.bprobe_cases`, `Bool.L.bprobe_realize`, `Bool.L.noAtom_bprobe`; Completeness: `Bool.L.children_wellScoped`, `Bool.L.probe_nf`, `Bool.L.simulate`; Proofs: `Bool.L.probe_approx`, `not_G_value`; SortedSearch: `Bool.L.probe_ok`, `Bool.L.probe_value`; SplitComplete: `Bool.L.hole_complete` | — |
| `List.L.resolve` | No client | — | — |
| `List.L.probe` | No client | — | — |
| `Color.L.resolve` | No client | — | — |
| `Color.L.probe` | No client | — | — |
| `Pair.L.resolve` | `resolve D i` by the lookup at `canon D i` | SortedSearch: `Pair.L.probe_value`, `Pair.L.resolve_ok` | — |
| `Pair.L.probe` | One equation for each constructor of `Pair.L` | Products: `Pair.L.children_wellScoped`, `Pair.L.model_instance`, `Pair.L.probe_agree`, `Pair.L.probe_approx`, `Pair.L.simulate`; SortedSearch: `Pair.L.probe_ok`, `Pair.L.probe_value` | — |
| `Normalize.probe` | A field of a structure or class, public by its nature | — | — |
| `Answer.map` | A field of a structure or class, public by its nature | — | — |
| `eval` | `eval D t = (probe D t).toOutcome`; `eval D t = value v` iff `probe D t = value v`, which is `eval_value_iff` | Accumulated: `Bool.L.eval_sameAs`, `N.L.eval_sameAs`; Proofs: `add_adequate`, `eval_value_iff`, `not_adequate` | `Accumulated.earlier_answer_covers`, `Accumulated.probe_of_eval`, `Agreement.eval_value_iff'`, `Completeness.searchAt_complete`, `Completeness.searchAt_has_instance`, `FairDiscovery.searchAt_complete_of_finite`, `FairDiscovery.sem_of_derivation`, `Proofs.Bool.L.eval_mono`, `Proofs.N.L.eval_mono`, `Proofs.visit_sound`, `SortedSearch.searchAt_has_instance_wellTyped`, `SplitComplete.searchAt_probe`, `Transport.Transport.eval_value` (`eval_value_iff`) |
| `Flags.cut` | No client | — | — |
| `Flags.exhaustive` | `exhaustive f = true` iff the three flags are false | BranchPar: `finishP_exhaustive`; BranchPrune: `searchP_exhaustive`; BranchRounds: `searchPStages_complete`, `searchPStages_nil`; BranchSearch: `searchB_exhaustive`; CapsuleCount: `Refining.search_stable`; Completeness: `searchAt_complete`, `theoremE`; Constrained: `Linear.bridge_exhaustive`; ExactStore: `Linear.bridgeX_exhaustive`; FairSound: `Refining.searchOver_nil`; Grounding: `searchAt_exhaustive_clean`; IndexedRounds: `run_stream_stop`; LocalDiscovery: `not_exhaustive_of_cutPath`; Proofs: `searchRounds_stop_eq`; SplitComplete: `searchAt_complete_sim`; StoreBuilt: `run_stream_stop_any` | — |
| `branchMaps` | `D' ∈ branchMaps i D n ars` iff `D' = (i, ctor (n + k) a) :: D` with `nth ars k = some a`; its length | AltBound: `branchMaps_length`; Completeness: `mem_branchMaps`; Derive: `mem_branchMaps'`; Grounding: `mem_children_chain`; Sorts: `branchMaps_compatible` | `BranchSearch.branchMaps_extends`, `Completeness.branchMaps_wellScoped` (`mem_branchMaps'`) |
| `children` | `children D p` for each constructor of a probe; `children D (p.map f) = children D p`, which is `children_map` | Std.ProdInst: `children_fields`, `children_ws`, `simulate`; Std.ProdStep: `children_mk`, `simulate`; BranchPrune: `pvisit_noAtom`; BranchSearch: `bchildren_valid`, `bvisit_sim`, `covers_step`; Completeness: `Bool.L.children_wellScoped`, `Bool.L.resolve_children`, `Bool.L.simulate`, `N.L.children_wellScoped`, `N.L.resolve_children`, `N.L.simulate`, `children_map`; FairDiscovery: `levels_mono`; Grounding: `mem_children_chain`; Products: `Pair.L.children_wellScoped`, `Pair.L.simulate`, `children_seq2`; Sorts: `children_compatible` | `Transport.Transport.children_map` (`children_map` of `Completeness`) |
| `record` | Of `record D r p`: the nodes are one more; an answer is an old one, or `⟨v, D⟩` when `p = value v`; the flags | BranchPrune: `pvisit_noAtom`; BranchSearch: `bfs_shift`, `bvisit_sim`; Completeness: `visit_answer`, `visit_answers_mono`, `visit_value`; FairSound: `bfs_nodes_le`; Levels: `bfs_keeps`, `recordAll_keeps`, `recordAll_mem`; Parallel: `recordAll_closed`, `record_budgetCut`; Proofs: `record_cut`, `record_narrowingCut`, `visit_sound` | `Proofs.bfs_eq` (`record_cut`) |
| `visit` | `visit t D r = (children D (probe D t), record D r (probe D t))` | BranchPrune: `pvisit_noAtom`; BranchSearch: `bfs_shift`, `bvisit_sim`; Completeness: `bfs_answers_inv`, `bfs_answers_mono`, `bfs_covers`, `visit_answer`, `visit_answers_mono`, `visit_value`; FairSound: `bfs_nodes_le`; Grounding: `bfs_clean`; Levels: `bfs_front`, `bfs_keeps`; Parallel: `bfs_trace`; Proofs: `bfs_eq`, `bfs_narrowingCut`, `visit_eq`, `visit_sound` | — |
| `bfs` | Its five equations, by the budget and the two queues | BranchPrune: `bfs_eq_gbfs`; BranchSearch: `bbfs_sim`, `bfs_front_back`, `bfs_shift`; Completeness: `bfs_answers_inv`, `bfs_answers_mono`, `bfs_covers`; FairSound: `bfs_nodes_le`; Grounding: `bfs_clean`; Levels: `bfs_front`, `bfs_keeps`, `bfs_nil_front`; Parallel: `bfs_real`, `bfs_trace`; Proofs: `bfs_eq`, `bfs_narrowingCut`, `bfs_sound` | — |
| `searchAt` | Of `searchAt P n b`: the answers are those of `bfs`, reversed; the flags and the nodes are those of `bfs` | BranchSearch: `searchB_root_iff`; Completeness: `searchAt_complete`, `searchAt_wellScoped`; FairDiscovery: `searchAt_complete_of_finite`, `searchAt_derivation`; FairSound: `searchStage_nodes_le`; Grounding: `searchAt_exhaustive_clean`; Levels: `searchAt_levels`; Parallel: `parSearchAt_agrees`; Proofs: `Refining.searchAt_stable`, `searchAt_sound`; SortedSearch: `searchAt_compatible`; SplitComplete: `searchAt_complete_sim`, `searchAt_wellScoped_sim` | — |
| `rounds` | `rounds k` isn't empty, is in order, ends the powers of two with `k`, and extends when `k` grows | Capsule: `rounds_ne_nil`; CapsuleCount: `rounds_extend`, `rounds_pos`; Constrained: `Linear.le_of_mem_rounds`; Proofs: `rounds_sorted` | `Accumulated.Refining.search_complete`, `FairSound.Refining.search_eq_searchOver` (`rounds_ne_nil`) |
| `searchRounds` | Its two equations, for no round and for one more | Accumulated: `searchRounds_stop`; Capsule: `searchRounds_flags`; CapsuleCount: `searchRounds_append`, `searchRounds_last`; Fair: `searchRounds_eq_searchStages`; Proofs: `searchRounds_after`, `searchRounds_sound`, `searchRounds_stop_eq`; SearchSound: `searchRounds_mem` | — |
| `Refining.search` | `search P k b` is `searchRounds true` over `rounds k` | Accumulated: `Refining.search_complete`; Capsule: `capsule_undecided_of_rounds`; CapsuleCount: `Refining.search_stable`; Constrained: `Linear.Refining.search_eval_top`; FairSound: `Refining.search_eq_searchOver`; Proofs: `Refining.search_eq`, `Refining.search_sound`; SearchSound: `Refining.search_mem` | — |

The kernel test found one more, `DecisionMap.canonF`, which the text scan had missed. Its clients need two equations.

**Kernel runs, counted apart (N3).** 84 theorems are examples or counterexamples that run a search in the kernel: 68 in the test matrices (`S7Matrix`, `S8Matrix`, `S9Matrix`, `AliasMatrix`, `SortedTests`, `ReferenceMilestone`), and 16 in `ProductQueries`, `Sorts`, `SortCounterexample`, `Proofs`, `Completeness`, `AliasBranch` and `Reference`. They need the bodies of everything that they run. If `Search` hides, they stay legacy or say `import all`. Two more, `rounds_sorted` and `le_of_mem_rounds`, use a decision for a general fact, and are in the table.

**Trials.** In a scratch copy, compiled, and checked by the kernel with the body of the row withheld:

| Kind | Rows, each with the client that was proved another way |
| --- | --- |
| *Needs this fact*, proved from the stated law | `Flags.exhaustive` (`theoremE`), `lookup` (`lookup_append`), `addBinds` (`addBinds_grows`), `addBind` (`addBind_extends`), `checkConstraint` (`checkConstraint_missing_extends`), `searchAt` (`searchAt_wellScoped`), `record` (`recordAll_keeps`), `sameAs` (`sameAs_symm`), `Decision.pick` (`choose_of_pick`), `canonLook` (`canonLook_agree`) |
| *Incidental*, proved from the tree's law | `eval` (`probe_of_eval`), `lookup` (`lookup_alias_mem`), `canon` (`canon_agree`), `Probe.seq2` (`Probe.seq2_value'`), `rounds` (`Refining.search_eq_searchOver`) |

All fifteen passed. Nine of the ten laws are one or two lines to state, and most proofs got shorter.

## 5. Verdict and recommendation

**`Search` needn't stay computational**, by the reading above. A header for it would hold about fifty equations and laws, and 291 theorems in 46 files would use them. That is a lot of work for no saved time while those files are legacy.

**It isn't on the road to `Equality`,** so I would not do it now. What was tried in a scratch copy: `Meaning` with `Program` defined in it and the import of `Search` replaced by `Lifted`, `Order` and `Nth`. It compiles, and `Equality` above it.

**Next step, in this order:**

1. Move `Program` to a file below `Search`, and cut `Meaning`'s import of it. An edit of `Search` then doesn't reach `Meaning` or `Equality`. Files that get `Search` through `Meaning` must name it.
2. `Lifted` and `Meaning` as modules, then `Equality`. The kernel test on `Meaning` finds 35 of 47 bodies needed. Three functions (`N.L.sem`, `Bool.L.sem`, `Instance`) and its instances are needed in a type. The rest are needed in proofs, and many are predicates whose meaning is the body (`Sat`, `InScope`, `Coherent`), which should be exposed.

A header for `Search` waits until a client asks for one.

## 6. Tests

- **T1, T2:** section 2.
- **T3:** the full build, `lake test`, coverage and inventory pass. Against main's CI run at `93bf2f8b`, the coverage counts are the same line for line. The audit reads 53 declarations more. The inventory has two modules more, the test files.
- **T4:** every constant of the 252 library modules was compared by name with main, with its type and axioms: 34,213 of them. None is lost and no axiom changed. 53 are new: the nineteen laws, three private lemmas, and what Lean makes for them. The type of two private lemmas changed, since they name a local function of `ID.beq` that is now private.

## 7. Differences from the brief

- The brief expected at most six exposed bodies in `Core`. The six functions are hidden, and the instances are exposed.
- The classes are given for each client theorem, and the kernel, not the text, decides who is a client.
- I20.2 changes no file of the library. It adds a script and this report, so both parts are in one pull request.
