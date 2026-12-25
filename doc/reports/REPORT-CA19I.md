# Report: step CA19I (which derivation each answer is, with compressed stores)

25 December 2026 · Claude for Timothy Barbour · Brief [CA19I](../TASK-AGDA-CA19.md) · Trace [`doc/trace/CA19I.md`](../trace/CA19I.md) · Base `c353322ba229bb862f5ac0eda121e833d5f614bd` · Sources [`agda/clients/CA19I/`](../../agda/clients/CA19I), [`agda/test/refused/CA19I/`](../../agda/test/refused/CA19I)

## 1. Answer

**Yes: CA18A's guarantee holds for the compressed store too.** The answer at place n of a session is the derivation at place n of CA17A's order, as the store's own certificate reads it. This is proved for every linked program, first limit and list of requests, also when the search is cut.

**So the store and the paging don't matter.** With one program and one first limit, equal places have the same origin, whichever store each session uses and however its requests are split.

**The first limit does matter.** In a small session, limits 0 and 4 give the same value at place 5 from different derivations.

## 2. What is proved

An *origin* is an answer's value together with its derivation in the source program. `origins p first` lists them in CA17A's order, and names no store and no request. The *place* of an answer counts from 0. Names are in `CA19I.Stores`.

| Statement | Name |
| --- | --- |
| Along any equation of outcomes, each position has a position in the old outcome with the same place and the same derivation read there | `moved` |
| For either store and any requests: `origins p first ‼ place m ≡ just (origin m)` | `certified-in` |
| Two sessions, each with any store and requests: equal places have equal origins | `same-origin` |
| An answer of a second page: its place in the order is the length of the first page plus its place in the page | `certified₂` |
| Two splits, each with its store: equal such sums have equal origins | `same-origin-on-pages` |

## 3. How it is proved

`CA11J.RoundsStoresCertified` proves that both stores give the same outcome (`same-given`). Its certificate for the compressed store is the list store's, transported along that equation. `moved` says what such a transport does, by induction on the equation. CA18A's `certified-source` then gives the rest as it stands.

The planning round's probe already had `moved` and `certified-in`, and I kept both. New here are the comparison of sessions, the pages and the controls. No sorting argument, axiom about equality proofs or reading of private names was added.

## 4. Smallest separating example

CA11J's program `draws` gives (2,2), (2,0), (2,1), (2,0), (2,1) to a request for five answers with the compressed store. The second and the fourth are equal, with branches `false, true, true` and `false, false, true, true` (`apart`).

`swapped` exchanges these two in the store's certificate. The outcome and all of CA10A's interface stay the same. The theorem fails for it (`refuted`), because at place 1 it reads the origin of place 3.

## 5. Controls

| Case asked for | Name | What it shows |
| --- | --- | --- |
| Equal values on different branches | `apart` | Two origins for (2, 0) |
| Empty replies | `empty-replies`, `undisturbed` | A request for 0 answers and one with quota 0 move no place |
| An early cut | `stopped`, `undisturbed` | Two of five answers arrive. The last one has the origin it has without the cut |
| Two page splits | `two-splits`, `later-word` | Two answers then three with the compressed store, against one then four with the list |
| Another first limit | `other-limit` | (2, 0) at place 5 is another derivation with limit 0 than with limit 4 |

**Three refused files, each with an accepted twin:** `Exchanged` (the theorem's proof offered for the exchanged certificate), `OtherLimit` (place 5 with limits 0 and 4 taken as one origin) and `PageFromZero` (an answer of the second page looked up without the length of the first, where the values agree).

## 6. Limits

- Finite trees, limits rising in steps of one, and sessions from the public start `by-rounds-in`, as in CA18A.
- The theorem speaks about one program. The same first limit and count say nothing about another one.
- A client that has only the `Answers` record can't see the place. It needs `certified-in`.
- It is a statement about proofs. No answer carries its place or origin at run time, nothing was compiled, and nothing was measured.
- It depends on `CA18A.Hidden`, which reads two private names. Making them public, as CA18A proposed, would remove that here too.

## 7. Recommendation

1. The promise of a stable origin for each place, across pages, may cover both stores.
2. A client may change the store between two sessions and keep its count, if the program and the first limit stay the same. What such a mark may hold is CA19J.
3. No change to shared code is needed.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca19i/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base c353322ba229bb862f5ac0eda121e833d5f614bd`
- `CLEAP_AGDA_BASE=c353322ba229bb862f5ac0eda121e833d5f614bd agda/scripts/check.sh`

The third runs all eight parts, and CI runs the same parts on every head of the pull request.
