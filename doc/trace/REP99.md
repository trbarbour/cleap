# Step REP99 (December 2026): labels of separately supplied pieces

Brief REP99 of the work packages after #976 (`TASK-LEAN-AFTER-976.md`, #1017). Report `doc/reports/REPORT-REP99.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `labels`, `avoids_iff` | brief: a syntactic discipline; Q22 | function; theorem that joins it to step REP18's `Tm.Avoids` |
| `Within`, `within_avoids`, `regions_iff` | brief: separately supplied pieces and environment | a check of one piece alone; theorems, both directions |
| `distinct_avoids` | the other candidate: different labels in the whole program | theorem |
| `fill`, `fill_labels`, `fill_within`, `fill_avoids` | brief: the avoidance after substitution | functions and theorems |
| `seen_in_text` | what a client sees, not only what the text says | theorem |
| `next`, `one_test_next` | step REP18 without a premise on labels | function and theorem |
| `apart`, `apart_avoids`, `apart_next`, `of_apart`, `of_apart_code` | brief: preserve literal labels | functions and theorems |
| `supplied` (tests) | common delivery: an importing client | theorem |
| `private_toss`, `alias`, `repeated_run`, `same_number` (tests) | brief: the four cases | kernel-checked |
| `distinct_each`, `copies`, `code_outside`, `never_run` (tests) | common delivery: adverse controls | kernel-checked |
| `moved_alone`, `moved_both`, `not_back` (tests) | brief: renaming the whole observation, or literal labels | kernel-checked, theorem |
| `every_client` (tests) | a use of `one_test_next` | theorem |
