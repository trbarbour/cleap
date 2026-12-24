# Report: step M18 (what a retry can claim about exactness and listings)

24 December 2026 · brief: `doc/TASK-LEAN-AFTER-476.md`, M18 (PR 478) · base: main c524fd6 · model: `Cleap/Bridge/M18Reply.lean` · tests: `Cleap/Bridge/M18Tests.lean` · trace: `doc/trace/M18.md`

**"No rule applies" and "this listing is complete" are claims about every certificate of a language.** Two rules follow, and both are proved:

- **A second search over the same certificates never has to give up a claim.** It can even make more of them.
- **With a new kind of certificate, an old claim about that kind's rule needs a new proof.** For step M15's sum a sufficient one is: the result's equation isn't read, or numbers satisfy every row (`noSums`). Where `valueClash` isn't in the table nothing is needed.

A search that ends, or stops at a limit, with nothing found is never such a proof.

No rule, table, text or default is changed. Whether the sum becomes a certificate stays Tim's decision.

## 1. Decision table

"Settled" means that today's searches are exact for the table at this input. "Proof" is `noSums` for this value and this input. The sum is asked after the whole table (`withSums`). If step M14's sums of guards are asked in between, one of those that is found is the reply, in place of any miss.

| Today | `valueClash` in the table | Sum found | Proof | Reply with the sum | Listing, if asked for |
| --- | --- | --- | --- | --- | --- |
| A certificate | either | either | either | the same certificate | the old roots, and the sum's if found; complete by the rule below |
| Settled miss | no | not tried | not needed | no rule applies | none is shown |
| Settled miss | yes | yes | impossible | **value excluded** | complete by the rule below |
| Settled miss | yes | no | yes | no rule applies | none is shown |
| Settled miss | yes | no, or stopped | no | **no certificate found**, `valueClash` named | none is shown |
| Unsettled miss | yes | yes | impossible | **value excluded** | complete by the rule below |
| Unsettled miss | either | no, or stopped | either | no certificate found | none is shown |

**When a listing is complete:** each enabled root is in the listing, or the search for it is exact.

A request for any result has the same reply as today in every row, since the sum is about one value. A result that is found comes before all of this.

| Row | Lean proof | Example in `M18Tests` |
| --- | --- | --- |
| Certificate stays | `withSums_keep`, `passes_list_keep` | `turn` |
| `valueClash` off | `withSums_exact` | `still_exact` (`pinnedOff`: the sum passes, and isn't a certificate of the table) |
| Settled, sum | `no_exact_miss` | `chased_new` |
| Settled, proof | `withSums_exact`, `noSums_spec` | `still_exact` (`pinnedSum` unread; `pinned` at 0) |
| Settled, no proof | none: this is the claim that is lost | `chased_new`, last line |
| Listing | `passes` (`list_exact`), `no_exact_listing` | `turn`, `incomplete_not_wrong` |
| "No result" | `lift_absentExact` | `any_result`, `as_M14` |

## 2. One language: step M14's retry (M18.1)

`retry ck ck'` asks `ck'` only where `ck` found nothing and doesn't know that there is nothing. Field by field:

| Field | After a success of `ck` | At its exact miss | At its inexact miss | Can it be better? |
| --- | --- | --- | --- | --- |
| `check` | kept | none | `ck'`'s | no |
| `exactAt` | kept | kept | off, whatever `ck'` knows | yes: `join` uses both |
| `listAll` | kept; nothing from `ck'` | empty | `ck'`'s | yes: add the roots that `ck` left out |
| `listExact` | kept | **lost** | off | yes |
| `absent` | kept | none | `ck'`'s | no |
| `absentExact` | kept | kept | off | yes, as `exactAt` |
| `gaps`, `absGaps` | kept | kept | `ck`'s, so `ck'`'s knowledge is missing | yes |
| `coherent` | holds | holds | holds | |

**The lost flag can't be seen.** On an empty table the old checker says "exact miss, complete listing", and the retry says "exact miss, listing not known to be complete" (`empty_table`). The reply is the same, for these reasons:

1. The status after a miss reads no listing. That is so for every checker (`miss_hides_listing`), with all rules asked for or not.
2. The one other way to a listing is from a certificate of "no result" beside a value. At an exact miss there is none (`no_absent_at_exact_miss`).
3. So **every status that rests on a certificate or an exact miss is kept**, for each kind of request (`retry_status`, `retry_any_status`). What changes is the text of an inexact miss, which names the checker.

It is a loss for code that reads the field, not for a user. `passes` and `join` keep the flag.

`passes` is a list of searches by root, each over the whole table before the next. Over one language the first one's certificates, listed roots and three claims are all kept (the `passes_` theorems). Leaving out the later searches at an exact miss saves work there and changes no reply (`passes_exact_miss`).

**Today's flag is stricter than it has to be.** It asks for an exact search for every root. A root that is listed needs none (`listed_is_enough`): `round3H`'s listing of `freeN` is complete, and today it is called inexact. This could be changed without any of the rest.

## 3. A larger language (M18.2)

`extend L K` adds one kind of certificate under a root that `L` has. The roots stay the same, so every table stays a table. `valueSum` is the sum of step M15 under `valueClash`.

**The old claim can't be carried over.** `chased` says `u + a ≤ w` and `w ≤ u`. At `a = 1` the table is exact today, and `[1, 1, 0, 1]` excludes 1. `chased_naive` proves that **no** checker of the larger language that finds nothing there can be exact, however it is built. The type of `lift` puts this at compile time: it takes no old claim for the root without a test and its proof (`KindSearch.none?_spec`).

**What replaces it** (`withSums_exact`): the table is exact today, and, if `valueClash` is enabled, `noSums` holds. Two cases make that up:

- the equation isn't read, so the check refuses every list; or
- the library's search has numbers that satisfy every row (`noSum_exact`).

`noSums` implies the old condition for `valueClash` (`noSums_settled`), so in the rule it would replace it rather than join it.

**It is about one value and one input** (`precise`): `pinned` meets it at 0 and not at 1; `pinnedBy` at 1 for the public number 2 and not for 1.

**A stop says nothing** (`stop_says_nothing`). With no budget the search stops with the same words for `pinned` at 0, where no sum exists, and at 1, where one does. The replies differ, "no rule applies" and "no certificate found", and only `noSums` tells them apart.

**In practice few replies would keep "no rule applies" by the second case.** Numbers that satisfy every row are normally a result, and the command looks for that first (`pinned` at 0 has the reply "has a result"). So with `valueClash` in the table, "no rule applies" would stay mostly for results that aren't read. This is what I expect from the examples; I have no theorem or count for it.

## 4. Order and listings (M18.3)

| Test | Result | In `M18Tests` |
| --- | --- | --- |
| The sum put into `valueClash`, table `[valueClash, freeN]`, query `loop` | `freeN`'s "no result" is replaced by "this value is excluded", which is weaker | `turn` |
| The same with `freeN` first | `freeN` stays | `turn` |
| The sum after the table, both orders | `freeN` stays; the listing has both roots and is complete | `turn` |
| A success with another applicable root | as above, and `[guardsClash, freeN]` | `turn`, `weaker` |
| Supplied multipliers | a good list stays first; after one that doesn't check the next search has its turn | `hints` |
| A supplied checker that claims nothing, before and after the command's | the first one's certificate stays; `join` has the other's claims; `retry` hasn't | `weaker`, `weaker_miss` |
| An exact miss and an inexact one | section 2 | `empty_table`, `inexact_miss` |

**Incomplete is not wrong.** For `loop`, today's listing `{freeN}` is complete. In the larger language the same listing lacks a root. It may be shown, if its flag is off. No checker may show it with the flag on (`incomplete_not_wrong`). So the failure to avoid is keeping the flag when the language grows. The library's type of a checker rejects that already, since `list_exact` would have no proof.

## 5. Reporting limits (M18.4)

**Design: notes beside the status.** `Noted` has a status and a list of notes. A note says which search it is about (sums of guards, or sums for the value) and has step M14's reply: the limit, the unknown whose turn it was, how much the next step needs, and what was used. The text puts one line for each note below the reply, as "reason:" lines are today.

- **The status doesn't mention notes**, so nothing proved about a status can depend on them. Without notes the text is today's (`Noted.render_nil`).
- **I chose this over a field in the status.** `Status` has decidable equality and theorems that say it depends on the request alone. With a budget inside, equal requests with other budgets would have unequal statuses, and "no rule applies" would invite a note as its reason.
- **The need is for the next step only** (`need_is_one_step`): with the rows that a stop asked for, the search can stop again. The text shouldn't promise more.
- **A note costs a second search** in this model, since `notes` asks again. In a command the search should return its reply once, for both uses.

## 6. What can't be avoided if the sum is registered

Nothing of it is done here.

| Part | Change |
| --- | --- |
| Certificates | a constructor in `ValCert` and one in `LineCert` under `valueClash`. Then `lineExact`, which `alternatives` uses, needs the same new condition |
| Replies | a settled miss can become "value excluded" or "no certificate found", as `chased` at 1 does. "No certificate found" is a weaker reply than today's, where neither a sum nor the proof is found |
| Text | the certificate's text; what the checker says about where it is exact (`exactShared`, the description in `NegTableGen`) and its pins; the checker's name in open replies |
| Inventory | a row for the new constructor, which the rule inventory demands |
| `NegTableGen` | the reader and writer of certificates, and the reason "valueClash", which today belongs to the shared guards only |
| Theorems | none about soundness. `ValRoot.findExact` and its proof change (section 3) |

Not affected: the roots, so every table; "no result" and its claim; the theorems `negSound` and `coversRules`, whose statements are about the language and so speak of more certificates.

## 7. Recommendation

1. **Ask new searches after the table, and make the listing anew** (`passes`, or `join` for a supplied checker). It keeps every certificate and every claim that can be kept.
2. **If the sum is registered, use `noSums`** in place of today's condition for `valueClash`.
3. **Complete listings where each root is listed or exact.** It is independent of the sum and has no cost.
4. **Put limits into notes**, never into the status.

## 8. Acceptance

| Brief | Evidence | Kind |
| --- | --- | --- |
| M18.1 | section 2 | theorems for every checker, table and request; two queries |
| M18.2 | section 3 | theorems; `chased`, `pinned`, `pinnedOff`, `pinnedSum`, `pinnedBy` |
| M18.3 | section 4 | theorems for "the first stays" and for the flags; small queries for the rest |
| M18.4 | sections 1, 5 and 6 | theorems for the claims; the design is a model; section 6 is from reading the code |
| Comparison with M14 and M15 | `as_M14`: the same "no result" on five queries. `as_M15`: the same multipliers, or none, at six requests | finite |

**Differences from the brief:** none in the targets. `join` and the finding on today's flag (section 2) are additions. The language with one more kind is a model beside the library: `ValCert` is as it was.

**Not proved:** that `noSums` is needed. Where it fails and no sum is found, a sum may still be impossible, for example where only fractions satisfy the rows; the reply is then "no certificate found", which is right but weak. Nor is there a claim about how often each row of the table occurs. That is measured by step M17.

**Trusted:** Lean's kernel. The examples are checked in it (`decide +kernel`), and none rests on compiled code except the text of a note. Axioms are `propext` and `Quot.sound` at most, pinned in `M18Tests`.

## 9. Checks

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail`; `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`, and the self-tests of the integration scripts, none of which this step touches. No measurement was made.
