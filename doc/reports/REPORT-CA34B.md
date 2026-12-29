# Report: step CA34B (the places of the draws, from the translation evidence)

29 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA34.md` (PR 1439), CA34B · Trace [`doc/trace/CA34B.md`](../trace/CA34B.md) · Base `792233c37b65f754441c27bf58c994f6867b4e09` · Sources [`agda/clients/CA34B/`](../../agda/clients/CA34B), [`agda/test/refused/CA34B/`](../../agda/test/refused/CA34B), [`agda/ca34b/`](../../agda/ca34b)

## 1. Answer

**The names that CA33Q read off by hand can be computed from the evidence that `derive` already makes.** `sites` goes through the evidence and lists the draws, each with its place in the supply, its bound, how it goes on, and the name each step uses. Nobody writes a path.

**Two programs use it:** the guide's connector `joined`, and CA11H's `change`. For both, any first answers in the source's words are translated by the derived names, and the search returns what the answers leave: the same rows, order and status, **at every supply**, for all numbers and every fuel (`derived`). For `joined` the derived names are equal to CA33Q's (`as-by-hand`).

**The weaker link between source and tree isn't enough.** CA33A's reverse-order tree has it, and no names for the answers exist there at all (`link-is-not-enough`).

## 2. What is in the evidence

| Part of a site | Which rule has it |
| --- | --- |
| place of the first question | the recursion rule, `recᵗ`, which names the supply where the recursion starts |
| from one question to the next | the same rule |
| name of a question | the choice rule, `choiceᵗ`, inside the step of the recursion |
| bound | the recursion's argument, for the given arguments of the program |
| region of all its names | the recursion rule |
| "is it v?" is the meaning of a choice | the source term of the step: `suc n ⁇ (the rest)`, checked by `counts-down` |

- **That two draws share no name comes from the evidence as well.** The rules for binding, calling and pairing each have a proof that their parts choose apart. `separate` puts these together for all listed draws of any program. CA33Q proved it from the paths.
- **What isn't covered is said.** `Covered` holds if every choice belongs to a listed draw. It's true of both programs, and false for a choice outside a draw and for one in another recursion (`coin-not-covered`, `shared-not-covered`).

## 3. Where the location gets lost

**The registry has no location.** For each function it has the names of its source term, its program and its type link. So `certify` makes a program that puts its choices in places, and the registry's entry doesn't say where.

**The explicit evidence is the certificate of `upTo`,** `Translated.upToᵗ`. It says where a step chooses (`at`) and where the next one goes on. It was written by hand, since `derive` doesn't cover recursion. `derive` finds all else from the source term and the generator's rule for places, and Agda checks that against the program. Without this one certificate it refuses (`NoCertificate`).

## 4. Which evidence can't be left out

- **The reverse-order tree** has the same two rows for a run of 4, and is linked to the same source term. Its single question separates the two rows. Take the answers "not 4 short pieces" and "not 1 long piece". They leave nothing, but in this tree **every** list of decisions leaves a row (`always-a-row`). So no function of the source term and the link is right for every linked tree.
- **Among the generated trees,** the source term alone isn't enough either, because the supply is missing (`source-is-not-enough`, from CA33Q's `no-list-for-all`).

## 5. Controls

- By hand: runs of both programs, at two supplies, and names used at a wrong supply (`runs`, `elsewhere`).
- `redrawn` draws x a second time for its test. That third draw is listed too (`three-draws`).
- **Three refused files,** each with an accepted twin: `NoCertificate`, `ThirdDraw` and `OtherSupply`.

## 6. Limits

- `agrees` is for two draws up to numerals and a test of x plus a price of y, as in CA32B's `problem`. That the tree has this form is checked by Agda for each program. The form is written there, without places.
- `sites` works for any program with evidence. It lists a draw whose bound is another draw too, but nothing here says what its names mean. CA34A studies such a draw, and CA34Q compares the two.
- That `Covered` implies that the search asks for no other name isn't proved. For the two programs `derived` settles it.
- The description is private to this study. No program was compiled and nothing was timed.

## 7. Reproducing this

- The audit: `agda/caf2/run.sh roots $(cat agda/ca34b/roots.txt)`. Inventory: `agda/caf3/inventory/CA34B.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=792233c37b65f754441c27bf58c994f6867b4e09 agda/scripts/check.sh`. CI runs all of it.
- No unresolved assumption. The evidence of CA11H and CA33A, and the theorems of CA33B and CA33Q, are used as landed.
