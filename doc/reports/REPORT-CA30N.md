# Report: step CA30N (kept membership answers with a limit for entries and one for work)

27 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA30.md` (PR 1202), CA30N · Trace [`doc/trace/CA30N.md`](../trace/CA30N.md) · Base `087b1f369ed54d39dcb70968ec6951830119a4de` · Sources [`agda/clients/CA30N/`](../../agda/clients/CA30N), [`agda/test/refused/CA30N/`](../../agda/test/refused/CA30N), [`agda/ca30n/`](../../agda/ca30n)

## 1. Answer

**CA29N's client can keep CA29M's two limits, and no reply changes.** The pairs in order, their decisions and spare fuel, and the status are the ordinary search's (`limited-right`, `limited-states`). The entries of all live records are at most the places, and all visits are at most the work (`both-kept`). Both hold for all trees, fuel, decisions, limits and clients, without a premise.

**What each step brings to the combination:**

- **From CA29N and CA28M: the first pair costs nothing extra.** The first success is searched, and the keys are bought at the second one. CA29M's product finds all keys first. For `triangle 60` the first pair comes after 0.1 ms, as in the search, where CA29M needs 23.
- **From CA29M: places that come back.** CA29N's client has no limit for entries and no rule that releases a record. In `common-last 5` it holds 6.5 MB, and this client 0.3.
- **No fewer comparisons.** CA29M's product already asks once for each decision, because its walk goes through scopes. So all three compare the same number of keys (section 5).

All answers, ms for one request:

| Trees | Search | CA29N, work | CA29M, both | This step, enough | One place too few | Half the places | Half the work | No work |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `nested 40`, 40 records in each other | 23 | 12 | 11 | 12 | 12 | 24 | 21 | 22 |
| `loose 40`, one record for all | 132 | 13 | 11 | 13 | **143** | 142 | 140 | 135 |
| `captured 40`, 40 records in turn | 98 | 21 | 19 | 20 | 27 | 98 | 78 | 100 |
| `triangle 60`, no record serves twice | 15 | **38** | **38** | **38** | 38 | 41 | 37 | 15 |
| `common-last 5`, the same | 8.8 | 22 | 11 | 12 | 16 | 15 | 11 | 10 |
| `woven 6`, an outer record behind inner ones | 15 | 20 | 16 | 17 | 21 | 20 | 17 | 18 |

**The first pair:**

| Trees | Search | CA29N | CA29M | This step |
| --- | ---: | ---: | ---: | ---: |
| `nested 40` | 0.1 | 0.1 | 0.5 | 0.1 |
| `loose 40` | <0.1 | <0.1 | 6.8 | <0.1 |
| `captured 40` | <0.1 | <0.1 | 5.1 | <0.1 |
| `triangle 60` | <0.1 | <0.1 | 23 | 0.1 |
| `common-last 5` | <0.1 | <0.1 | 0.4 | <0.1 |
| `woven 6` | <0.1 | <0.1 | 2.6 | <0.1 |

## 2. How it is built

**The walk has two parts** (`Both.Limited`), and so there is no state in which a record is alive without keys.

1. **`early`: no keys yet.** The first success is searched. The second one pays for the keys. If the work ends before they are all found, the call goes on as the ordinary search to its end.
2. **`scoped`: the keys are fixed.** Each new decision is asked about once, and the answer is in the type of what is known at that place (CA29N's `Answers`). A key of the second tree opens a scope on each side. A scope has one record at most, and its places come back when the scope ends.

**A record that is given up gives its places back and not its work.** The scope is then searched, and scopes further in try again.

**Nobody asks where the answer is of no use.** Without work, and without a record in scope, `asked` says yes, and a yes is always safe. So a call without work compares no key.

**CA29M's early release is not here.** That rule gives a record back before its scope ends, if no later success can use it. In CA29M's own product it saves 13% in `common-last` and costs 15% in `nested` (`recorded/measured.txt`).

## 3. The same second tree, or new keys

**The proofs need the answers to be about the second tree of this call.** Inside a call that is so by construction. Between calls it's the question of the brief, and there are three ways to have it:

| Way | What it costs | Here |
| --- | --- | --- |
| Compare the two trees while running | a visit of each node, as many as finding the keys again | not built |
| The type says which tree | nothing at run time | `Known-keys n δ u` |
| The caller has names for its trees | one comparison of names | `for-name` |

- **`Known-keys n δ u` belongs to one tree, one fuel and the caller's decisions.** `carried-right` holds for every such value, and the two bounds as well (`carried-entries`, `carried-work`).
- **`for-name` goes by names, and the names come with a function to trees.** If the names are equal, so are the trees, and the keys are used. If not, nothing is carried, and the call buys its own keys from its own work.
- **A tree that is changed under an unchanged name can't be written with this type.** The name would have two trees.

**What a cache without this check does,** as closed cases. The keys, and the split at each of them, are the same as in the old tree:

| Second tree now | With the old keys | Fresh |
| --- | --- | --- |
| `changed`: the same keys, other answers | `(1,12)`, the old answer | `(1,22)` |
| `grown`: one key more | `(1,12)`, one answer is lost | `(1,12)`, `(1,13)` |

**With carried keys the first success is served from a record.** So the client has less work to do in total, and more before the first pair: in `woven 6` it visits 59,263 nodes and not 67,454, but 8,191 of them before the first pair and not 0.

## 4. The contract

| Statement | Name |
| --- | --- |
| Without the notes, a call is the client's on the ordinary search, for each client that CA23R's equations allow | `limited-right`, `limited-search` |
| The same with decisions and spare fuel | `limited-states` |
| The same from any fitting state in the middle | `run-right` |
| Both accounts are kept at every point, and at the end no record is alive | `both-kept`, `run-keeps` |
| Entries at one time are at most the places, and visits at most the work | `entries-bounded`, `work-bounded` |
| Both hold for a reader who stops after `k` notes | `stopped-entries-bounded`, `stopped-work-bounded` |
| All of it with keys carried from another call | `carried-right`, `carried-kept` |

**Fuel** goes to each record as its scope began with it, less what the way to the scope has spent. **Order, multiplicity and status** are in the equations, since they are about whole streams.

**The bounds are about entries and visits,** as in CA29M. They are no bound on bytes, time, comparisons of keys, or the search itself.

## 5. Charging comes first, and comparisons are counted

**In the proofs:** without work, `make` gives up without looking at the tree, for every tree. Without a place, it keeps no answer, for every answer. One unit pays for a split and for neither side (`no-node-looked-at`, `no-answer-kept`, `split-only`).

**In the compiled program:** one node of the second tree stops the program when it is looked at. The notes are printed one by one.

| Bought | Too little work for the node | Enough work for it |
| --- | --- | --- |
| The keys | 84 cases: the refusal is printed, and only the search after it stops | 35 cases: it stops before the note |
| A record | 120 cases, the same | 135 cases, the same |

**Comparisons of keys,** counted by GHC in the compiled program, and equal to the account's number in all nine cases. Four of them:

| Trees | CA28M | CA29N | CA29M | This step | For finding the keys | For questions | Without work |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `captured 40` | 267,039 | 102,500 | 102,500 | 102,500 | 35,220 | 67,280 | 0 |
| `loose 40` | 44,940 | 38,460 | 38,460 | 38,460 | 35,220 | 3,240 | 0 |
| `common-last 5` | 111,491 | 9,161 | 9,161 | 9,161 | 2,036 | 7,125 | 0 |
| `woven 5` | 21,362 | 3,206 | 3,206 | 3,206 | 2,036 | 1,170 | 0 |

They aren't in the work limit. Without places the number is the same as with them.

## 6. Controls

**Closed cases by `refl`,** results written by hand: enough of both, one place short, one visit short, no place, keys too dear by one visit, records in each other, a decision of the caller, a cut, a reader who stops, and the cases of section 3.

**Three refused files,** each with an accepted twin: `OtherTree` (the keys of `second` for `changed`), `OtherFuel`, `WorkComesBack`.

**The compiled program** agreed with an account in Python on 34,170 requests: 19,900 for this client, 8,186 with keys carried from another call, 1,872 offered the keys of another tree, 4,212 for CA29N's client. 22 more have results written by hand. The account lists ways and joins them, and tells both limits from the list of successes.

**Eleven changed programs.** Ten are noticed:

| Wrong | Requests that differ |
| --- | ---: |
| a released record gives no places back | 150 |
| the visits of a record that is given up can be spent again | 59 |
| the visits of a finished record can be spent again | 160 |
| the visits for the keys can be spent again | 680 |
| a record that is given up keeps its places | 114 |
| a scope begins with the record outside it | 72 |
| each key is taken for one that the second tree doesn't have | 396 |
| the decisions made before the keys were found are taken for other keys | 882 |
| a record is made with the fuel of the success that needs it | 412 |
| the keys of another tree are used, because the name isn't compared | 531 |

- **The eleventh changes no reply:** the question is asked although nobody needs the answer. Only the count shows it.
- **Agda refuses the tenth as it stands.** The two equations had to be taken out of `Known-keys` first.

## 7. Measurements

Medians of seven interleaved rounds after a warm-up, 103 requests, every output compared with the account. No request stopped or was left out. One run repeats a request 2 to 20 times. The start of the program, 3.1 ms, is taken off. `agda/ca30n/recorded/` has ranges, allocation and all samples.

**Live memory,** MB:

| Trees | Search | CA29N, work | CA29M, both | This step, enough | Half the places | No place |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `nested 40` | 0.18 | 1.41 | 1.46 | 1.40 | 0.80 | 0.20 |
| `loose 40` | 0.17 | 0.45 | 0.69 | 0.44 | 0.21 | 0.20 |
| `common-last 5` | 0.17 | **6.47** | 0.27 | 0.30 | 0.26 | 0.26 |

- **The two limits together cost nothing that shows** beside CA29N's one, and save time where records pile up: 12 ms against 22 in `common-last`.
- **It allocates more than CA29M's product,** 13% to 50%. The time differs by at most a quarter (`loose`: 13.1 ms for 10.6).
- **One place too few still loses the gain** in `loose`, and few places cost the search and the failed records.
- **The time that carried keys save is not known from here.** The program finds them in the same run, and that is in its times. The visits saved are those for the keys.

## 8. Limits

- **All or nothing** for each record, and first come, first served, as in CA29M.
- **One tree at a time is remembered.** `for-name` is a rule for using keys again. It's no cache, and it says nothing about how many trees to remember.
- **The balance is about the notes in the stream.** That the compiled program holds no more than they say is measured, not proved. The same is true of what is looked at after compilation.
- **One host, one build.** Agda 2.8.0.2 of the study's pin with its GHC and Agda's own flags, four processors.

## 9. Recommendation

1. **Among the limited clients this is the one to build on.** It has the quick first pair of CA28M and the memory of CA29M, and it serves any client that goes on at a pair.
2. **Offer both limits or none, without a default,** as CA29M's report says.
3. **Carry keys only by type or by name.** Don't build a comparison of trees at run time, since it costs what it saves.

Nothing is installed by this step.

## 10. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca30n/run.py check'`, and `count`, `force`, `fault`, `memory`, `measure 7 raw.csv`. Each takes 1 to 6 minutes.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca30n/roots.txt)`. Inventory: `agda/caf3/inventory/CA30N.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=087b1f369ed54d39dcb70968ec6951830119a4de agda/scripts/check.sh`. CI runs all of it.
- Trusted: Agda and GHC of the pin, `Agda.Builtin.Strict` in the measured program only, and the driver's one postulate for input and output. The forcing test has a driver of its own, written by the script, with a second postulate that stops the program.
