# Step CA29M: one limit for entries and one for work, in one product (27 December)

Source: `doc/TASK-AGDA-CA29.md`, CA29M and its acceptance (PR 1148). Report `doc/reports/REPORT-CA29M.md`. Starting commit `b19ded70`. New files only, under `agda/clients/CA29M/`, `agda/test/refused/CA29M/` and `agda/ca29m/`, and the step's own lines in `agda/caf3/inventory/CA29M.tsv`. The modules import `Kics` and landed steps only. The script uses the runner of CA10F, the memory reader of CA13B and the lists of ways of CA24N, CA27M and CA28M.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA27M's bound on entries at one time and CA28M's bound on work, in one scoped product | `Scoped.events` | `entries-bounded`, `work-bounded` |
| The two accounts are threaded separately | two numbers, `free` and `w` | `Tally.Kept`, which splits each by itself; `both-kept` |
| Through key collection | `with-keys` | `both-kept`; `no-keys-known`, `only-keys` |
| Through nested scopes | `scope`, `at-key` | `both-enough`, `one-place-short`; trees `nested`, `o` |
| Through early release | `before-scope` | `given-back-early`, `kept-till-the-end`; engine `k` |
| Through failed construction | `Making.Fate`, `if-made` | `make-bought`; the wrong programs that lose places or give work back |
| Ordinary traces | the pairs of the stream | `limited-means`, `limited-traced`, without a premise |
| Conservation | `Tally.Kept` | `both-kept`, without a premise |
| Return places on abandonment, keep every spent visit charged | `no-place`, `no-work` | `places-come-back`; `GivenUpIsFree`, `WorkComesBack` |
| Empty expensive records | trees `y` and `z` | `free-of-places`, `not-of-work`; `EmptyIsFree`; `recorded/measured.txt` |
| A full parent | an outer record with all places | `full-parent`; `nested` in `recorded/paid.txt` |
| Completion one unit short | one place and one visit less | `one-place-short`, `one-visit-short`; `OnePlaceShort`, `OneVisitShort`; the rows "one too few" |
| First visible output as well as all answers | `spent-first`; demands `1` and `s` | `first-bounded`; `recorded/measured.txt` |
| Initial decisions, fuel, order, multiplicity and status | the equations have no premise | `still-cut`, `decided-before`; `CutForgotten` |
| A passing neighbour for each negative control | `accepted` in each refused file | six refused files |
| An independent model, seven interleaved rounds, raw samples | `agda/ca29m/run.py` | 70,916 requests, 31 with results written by hand; `recorded/samples.csv` |
