# Step CA12H: a declaration against an independent source (24 December)

Source: [CA12H](https://github.com/trbarbour/cleap/blob/main/doc/TASK-AGDA-AFTER-488.md#ca12h) (PR 502). Report [`doc/reports/REPORT-CA12H.md`](../reports/REPORT-CA12H.md). Base `358a91a185df26274b9823186eb7c33230a65e7b`. New files only: `agda/clients/CA12H/`, `agda/test/refused/CA12H/`, `agda/ca12h/`, the report and this page.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Expected source terms and binding sites, specified independently: a shared draw, a fresh draw, a choice with equal values | `Expected`: three terms, three trees of origins | Handwritten answers in `Entries` |
| The oracle must not call the reifier or take expectations from its output | `Expected` imports `Meaning.Demand` and `Kics.Base` alone | `ca12h/replay.sh apart`, from Agda's dependency graph |
| Comparison with the actual certified entries | `Entries.sourceOf`, `programOf`, which look the entry up after `Link.Certify.check` | `refl`; refused `FreshForShared`, `OtherDraw`, `ForgedEntry` |
| A checked source equality, or a labelled relation with a trust statement | Both: `Entries` sections 1 and 2; `Origins.origins-renamed`, `same-origins`; `Joined` | Agda; report, section 5 |
| Shift a variable | `Mini.shifting`; `faults/shift-source.patch` | `Faults.shift-source`, `shift-source-unseen`, `seen-refuted`; `replay.sh faults` |
| Freshen a shared use | `Mini.freshening`; `faults/freshen-both.patch`, `freshen-unmarked.patch` | `Faults.freshen-*`; `replay.sh faults` |
| Change both outputs of a miniature producer consistently | `Mini.any-front`, for every front end; `faults/shift-both.patch` | `Faults.shift-both*`, `freshen-both*`, `unseen-corresponds`, `unseen-differs` |
| Which check catches which fault | The table in `Faults`; report, sections 3 and 4 | `refl` for each row |
| Equal value bags, different origin | `Programs.outer`, `inner`, `same-look`, `different-binder`, `outer-place`, `inner-place` | Agda; refused `OtherBinder` |
| Written text, elaborated declaration, generated source, user intention | `Elaborated`; `Programs.let-entry`; report, section 5 | Agda; `replay.sh apart` for the text; refused `LetIsNoBinding` |

## Modules, for the inventory

All are under `agda/`, with the options `--safe --cubical-compatible` and warnings as errors. Class of each: verified core. Audited with `agda/caf2/run.sh roots`. The builtin modules that they reach, all nine taken together: `Agda.Primitive` and `Agda.Builtin.` `Bool`, `Char`, `Equality`, `Float`, `Int`, `List`, `Maybe`, `Nat`, `Reflection`, `Sigma`, `String`, `Unit` and `Word`. None reaches `Agda.Builtin.Strict`. `Expected` reaches no reflection.

| Path | Module |
| --- | --- |
| `clients/CA12H/Expected.agda` | `CA12H.Expected` |
| `clients/CA12H/Shape.agda` | `CA12H.Shape` |
| `clients/CA12H/Origins.agda` | `CA12H.Origins` |
| `clients/CA12H/Elaborated.agda` | `CA12H.Elaborated` |
| `clients/CA12H/Entries.agda` | `CA12H.Entries` |
| `clients/CA12H/Programs.agda` | `CA12H.Programs` |
| `clients/CA12H/Joined.agda` | `CA12H.Joined` |
| `clients/CA12H/Mini.agda` | `CA12H.Mini` |
| `clients/CA12H/Faults.agda` | `CA12H.Faults` |

Outside both classes: the five files in `test/refused/CA12H/`, which must be refused, and the patches in `ca12h/faults/`, which are only ever applied to copies.

## Decisions, and what was rejected

**Equality of source terms first, origins second.** The brief allowed either. Equality needs no trust in a relation. But it says nothing about the program, and origins are readable without knowing the generator's identities.

**Origins up to names, and not the identities.** To write the identities down one must know the generator's convention for places, and an expectation that follows it is less independent. The price is that two programs that read one or the other of two equal draws have equal origins. `outer-place` and `inner-place` show the anchored form.

**Handwritten de Bruijn terms, and no small language with names.** Names would need a function that resolves them, which is one more thing to trust. The handwritten origins and answers are a second look at the same terms.

**A miniature and patches on copies, both.** The miniature allows a theorem about every front end. The patches show that the real generator has the same weak place, and where the existing controls miss it.

**The macros come after the registry's own check.** So a forged entry is refused as such, and a comparison that succeeds is about an entry that `certify` could have made.

## Left open

The declaration with two binders in the shared examples, which is a shared change. Declarations with arguments or recursion. Anything about Lean.
