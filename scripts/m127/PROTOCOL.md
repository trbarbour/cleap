# Step M127: what is tested, and how

Brief: `doc/TASK-LEAN-AFTER-1017.md`, M127 (PR 1033). Base: 6e98e1c3dd945540de99df884d82dddcf21c889b. Written on 27 December 2026 after a first look at Lean's sources and four trials of `addDecl` under a set token, before the boundary, the tests and the runs.

## Requirements

- **R1.** After an interruption the caller's environment has what it had before: declarations in the elaborator's view and in the kernel's, and the entries of every persistent extension.
- **R2.** The interruption is thrown on. The boundary never turns it into a value or into another error.
- **R3.** The same request works afterwards, and gives what it gives in an environment that never saw the interruption.
- **R4.** Without an interruption the boundary changes nothing: the same declarations, entries, messages and errors.
- **R5.** `Atomic.atomically`, the commands and Lean stay as they are.

## The choice

| Boundary | For | Against |
| --- | --- | --- |
| catch, put back the environment, throw on | like `atomically` | a list of the fields to put back, which has to be right |
| **run on a copy of the state, write it back at success** | nothing to put back, no `catch`, so R1 and R2 hold by the shape of the code | an interruption also drops messages and traces of the attempt |
| leave it to Lean | no code | says nothing about a caller that goes on |

The second is taken. A model of it is proved, and the real one is tested.

## The points

A small generator adds a definition, records it, adds a theorem and records that. It runs under `atomically`. The token is set

1. at the start,
2. after the definition is added and before it is recorded,
3. just before the kernel checks the theorem, so that the kernel sees it,
4. after the kernel has rejected a wrong theorem,
5. after everything is added and recorded, before the generator returns.

Each point is tried with the generator as one `CoreM` computation and as a command of several steps, and with three callers: one that catches and goes on, the same through the boundary, and Lean's own loop over the commands of a file.

After each: the kind of both names in the elaborator's view and in the kernel's, what `Lean.mkModuleData` would write, the project's extension entries, `#print axioms`, a theorem that uses what is left, and the same request again.

## The runs on commands of the tree

`run.sh` interrupts `@[logic] def`, `#logic_graph`, `#logic_neg_table` and `#logic_neg_confirm` at 20 moments spread evenly over the time that each takes, with and without the boundary. The claim fails if one run through the boundary leaves anything, ends
otherwise than interrupted or finished, or if the same request then gives anything but what it gives undisturbed. What is left without the boundary is counted, not judged. Cost: the boundary must add less than 5% at the median of five runs of each command.
