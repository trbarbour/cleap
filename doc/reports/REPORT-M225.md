# Report M225: a Boolean graph with one draw

2 January 2027 · brief: `doc/TASK-LEAN-AFTER-1702.md`, M225 (PR 1763) · base: main at `ab819a023` · trace: `doc/trace/M225.md`

**A query with a `match` on a `Bool` unknown can have a graph, and then `#logic_neg_table`, `#logic_neg_find` and `#logic_neg_show` work on it without any change.** The graph is proved to have exactly the source's results. 64 generated queries were asked: each request about the 63 with at most eight alternatives got its answer (307 of 307), and none was wrong.

No public command changes. The command that writes the graph, `#m225_graph`, is private.

## 1. Why `#logic_graph` refuses

It translates the compiled query (`#logic_pairing`) to prove facts about its run, and that translation knows no `match` on a `Bool`. But the "no result" side never uses these facts. It needs the public numbers, the query's body after them, and that their roots are typed and different. `#m225_graph` writes these, and the record by which the other commands find a graph:

```
#m225_graph shift public hours
#logic_neg_table shift rules [guardAtom, letFree, guardsClash, alternatives]
#logic_neg_find shift.reply (Request.value (shift.input 2) (.ofNat 4)) ⟨0, defaultSchedule, 2⟩
```

## 2. One draw

With the body as it was written, every request about `shift` was open. So the body of the graph has one alternative for each value of the unknown. The unknown is drawn once, where it is bound, and each `match` on it is the branch of that value (step M219's `split`).

One thing was new. The table's readers stop at a name of type `Bool`, even if nobody uses it any more. `M225Lower.drop` leaves such a name out.

- **`outcomes`**: a value of the query is one with the unknown `false` or with it `true`, and there every `match` on it is that branch.
- **`draw_iff`**: the same total values in the same environment, both directions.
- **`q.source`**, written for each query: a result is in the graph exactly where the source query has it, at every input.
- Only `propext` and `Quot.sound` are used.

## 3. The cases of the brief (`Cleap/Tests/M225Tests.lean`)

| Asked for | What happens |
| --- | --- |
| A witness and an exclusion | `shift` has 4 with 3 hours, and 2 never. Both `#logic_neg_find` and the table alone say so |
| **`drawnTwice`** | With an unknown for each `match`, 2 is a result. So a graph that drew twice would be wrong for `shift` |
| Shadowing | An inner and an outer `b` give four cases |
| A dead branch | It is excluded by its own guard. An unknown that nobody looks at gives no case |
| **Past eight** | With nine alternatives the body stays as it was written. The first alternative still has its answer, the other one is open |
| A changed input | `(changing := hours)` names the nearest number |

## 4. What is still refused

`#logic_graph_sound` is the first request that fails, with the same refusal as `#logic_graph`: the `match` has no reading in `#logic_pairing`. So nothing is proved here about the compiled query `shift.L`, neither that what it finds is a result nor that it finds all. The replies above don't rest on it. They speak of the source query.

If `#logic_graph` itself should accept such queries, there are two ways. It can write the graph without those facts, as here, and refuse only the later requests. Or the translation learns the `match`. The first is small and proved here. Either would change a public command, which is Tim's choice. No user's query with such a `match` is known, so I don't ask it now.

## 5. Generated queries (`scripts/m225`)

The queries and the truth are step M219's, which knows nothing of alternatives or graphs. Seed 3 is the one that step M219 kept for its verdict. Seed 4 is new. The rules were written first.

| | Queries | Requests | Answered by `#logic_neg_find` | Open | Answered by the table alone | Wrong |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Seed 3 | 40 | 190 | 186 | 4 | 27 | 0 |
| Seed 4 | 24 | 121 | 121 | 0 | 41 | 0 |

- The four open requests are about the one query with more than eight alternatives.
- Of 201 requests with a changed input 52 name a number, 145 say that no number helps, and the four just mentioned say nothing. No number was wrong.
- **The table alone answers few of them.** Its readers want a sum with one private number, or with two of them once each, and most of these queries have more. That limit isn't about `match`.

## 6. Limits

- Only a `Bool` unknown with a name, as in step M219. A `match` on a comparison or on another name for the unknown stays as it is, and is open.
- Which case an alternative is, is said by `#m225_graph` and not by the replies.
- The command reads the names of private numbers off the definition, one list for each alternative there. After the split there are more, so they are shown as `unknown 1` (`M225Tests.named`).
- Only public numbers that are leading unknowns, as for `#logic_graph`.
