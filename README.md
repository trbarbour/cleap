# CLeaP: constraint logic programming for Lean 4

CLeaP is COPYRIGHT (c) Timothy R. Barbour 2026. It is free software under the GNU Lesser General Public License, version 3 only; see [Licence](#licence).

CLeaP adds constraint logic programming (CLP) to Lean 4. The name comes from “CLeaP adds CLP to Lean”. You can introduce unknowns, constrain them and ask which values a program can return. For example, [this query](Cleap/Bridge/M19Client.lean) asks for a natural number `a` satisfying both `1 ≤ a` and `a ≤ 0`. The constraints alone rule out every answer.

CLeaP combines this with functional logic programming in the style of Curry. A definition marked `@[logic]` can use recursion, share an unknown between expressions and choose between alternatives. CLeaP translates it, by the KiCS2 transformation, into an ordinary total Lean definition, and generates Lean proofs about what a search of it finds.

It is a conservative, definitional extension. Lean's syntax and semantics are kept, recursion stays total, and nothing is added to the kernel. For supported queries CLeaP generates theorems that Lean's kernel checks. A search that runs out of work without finding an answer can leave the question open. Ruling out a value needs its own evidence.

**Status — a working research prototype.** The Lean implementation runs queries and generates proofs for a supported fragment. The examples below use the checked library. Language coverage and proof generation are still evolving, and interfaces can change. Treat the interfaces as experimental in downstream projects.

**Try the Lean implementation** · [Getting started](doc/GETTING-STARTED.md) · [Hands-on tutorial](doc/TUTORIAL.md) · [Readiness and outlook](doc/LEAN-OUTLOOK.md)

For the separate **Cubical Agda study**, [run a coin-change program and modify it](doc/GETTING-STARTED-AGDA.md) or read the [readiness assessment](doc/CA-OUTLOOK.md).

## An example

A client module defines its own recursion and a query that leaves a number unknown:

```lean
import Cleap.Meta.PairGen
open Cleap.Std (N)

/-- `6 * x + y`. -/
@[logic] def sixPlus : N → N → N
  | .zero, y => y
  | .succ x, y => N.succ (N.succ (N.succ (N.succ (N.succ (N.succ (sixPlus x y))))))

/-- The query: six times an unknown number. -/
@[logic] def sixFree : N := let x : N := free; sixPlus x N.zero

#logic_pairing sixFree
#logic_derive_claims sixFree

example : Cleap.Bridge.Correct sixFree.ctx Cleap.Bridge.defaultSchedule (source% sixFree)
    Cleap.Bridge.scalarView sixFree.L := sixFree.correct
```

No theorem about the query is written by hand. The generated claims are kept apart, because they answer different questions:

- **certified**: every answer the search shows is checked against a model;
- **sound**: every answer it represents is a solution of the source program;
- **covered**: every solution of the source program is eventually represented, at a stated schedule;
- **correct**: the three together.

This example is `Cleap/Bridge/V5Client.lean`, which CI builds.

### Naming a library logic definition

A definition marked `@[logic]` declares no ordinary constant at its own name: only its lift (`add.L`), its group and its skeleton. So a selective open such as `open Cleap.Std (add)` can't name the library's addition, and CLeaP refuses it with a message that says what to write instead. In a logic body, write the qualified name, or open the whole namespace:

```lean
@[logic] def twice (x : N) : N := Cleap.Std.add x x

open Cleap.Std in
@[logic] def twice' (x : N) : N := add x x
```

Ordinary constants such as `Cleap.Std.N` and `Cleap.Std.gn` can be opened selectively as usual (`Cleap/Bridge/E12OpenAdd.lean`).

## What is here

| Path | Contents |
| --- | --- |
| `KicsLean/` | The runtime: lifted types, choice identifiers, decision maps, the search, the reference solver for linear arithmetic, and their proofs |
| `Cleap/Meta/` | The generators: the lift, typing, goodness, bounds, legality, the pairing with the source, and the claims |
| `Cleap/Source/` | An independent semantics of the source language, which the generated code is judged against |
| `Cleap/Bridge/` | Theorems that connect the source semantics to the search, with examples and tests |
| `Cleap/Std/` | Lifted types the library owns: numbers, bits, pairs |
| `Audit/`, `scripts/` | Checks on the code base: axioms, structural recursion, the module inventory, coverage of generated proofs |
| `doc/` | The design, the task briefs, the reports and the reviews |

Start with [the architecture](doc/ARCHITECTURE.md) for the relation between answers and evidence. [The design](doc/DESIGN.md) describes the requirements, decisions and open questions. [`doc/TRACE.md`](doc/TRACE.md) traces each step back to the requirements it serves, and [`doc/CHECKS.md`](doc/CHECKS.md) describes the automated checks.

## Building

The Lean implementation uses only Lean core. The toolchain is pinned in `lean-toolchain` (Lean 4.36.0).

```sh
lake build        # the libraries, tests and tools
lake test         # the audit of the runtime and of generated code
```

The full build is large. `lake build KicsLean Cleap` builds the runtime and the library without the test tree. CI also runs the scripts under `scripts/`; `doc/CHECKS.md` lists them.

## Licence

CLeaP is COPYRIGHT (c) Timothy R. Barbour 2026.

CLeaP is free software: you can redistribute it and/or modify it under the terms of the GNU Lesser General Public License, version 3 only, as published by the Free Software Foundation.

CLeaP is distributed in the hope that it will be useful, but WITHOUT ANY WARRANTY; without even the implied warranty of MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the GNU Lesser General Public License for more details.

You should have received a copy of the GNU General Public License and of the GNU Lesser General Public License along with CLeaP, in the files [`COPYING`](COPYING) and [`COPYING.LESSER`](COPYING.LESSER). If not, see <https://www.gnu.org/licenses/>.

SPDX identifier: `LGPL-3.0-only`.

### Code that CLeaP generates

CLeaP's generators add declarations to your own modules: lifts, instances, theorems and proofs. As an additional permission under section 7 of the GNU General Public License, version 3, you may use and distribute that generated code under terms of your choice. The CLeaP Generated Code Exception, in [`COPYING.EXCEPTION`](COPYING.EXCEPTION), gives the terms. It does not cover CLeaP's own runtime and library, which generated code refers to and which stay under the LGPL.

The exception has not had legal review.
