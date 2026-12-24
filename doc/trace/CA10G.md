# Step CA10G: compatible occurrences for dependent sequencing (24 December)

Source: [`doc/TASK-CA10G.md`](../TASK-CA10G.md) (PR 453). Report [`doc/reports/REPORT-CA10G.md`](../reports/REPORT-CA10G.md). Base `e9da3fd`. New files only: `agda/clients/CA10G/`, `agda/test/refused/CA10G/`, `agda/ca10g/`, the report and this page.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Target: the bijection for each `δ` and `z` | `Sequence.dependent≅` | Agda |
| §1 hypotheses on value equality, explicit | None for the target. `Tagged.by-tags` states those of CA9C, and `premise-needed` why it has them | Agda |
| §1 hypotheses on decision reports, explicit | `Into δ θ` in `restart≅`, met by `final-keeps` | `Cases.start-matters`; refused `OtherStart` |
| §1 both parts from one `δ`, the left side threading | `Dependent`; `Threaded`, `then≅` | Agda |
| §1 maps and both round trips | `then≅`, `restart≅` are correspondences | Agda |
| §1 final lookup as least union | `dependent-end`, `dependent-least` | Agda |
| §1 removal of the first half's decisions | `restart≅`, `second-own` | `Cases` section 8 |
| §2 tagging, fixed fibres, forgetting the tag | `Tagged`: `joint-keeping`, `by-tags`, `forget≅`, `forget-final`, `routes-agree` | Agda |
| §2 multiplicity of intermediate derivations | `occurrences-then`, `ignoring` | `Cases` section 6; refused `LostOccurrence` |
| §3 the six kinds of test | `Cases`, sections 1 to 6 | Lists written by hand, by `refl`; refused `Conflict`, `AnotherValue` |
| §3 CA9C's 2, 2, 1, 0 and three pairs by specialisation | `Cases.special`, section 7; `Tagged.both-of≅` | `refl` |
| §3 an invalid simplification with its occurrence | `Cases.not-uncoupled`, `false-occurrence`; also `not-ignored` | Agda |
| Compatibility apart from equality of a key | `Cases.no-key` | Agda, for any type of keys |
| Reuse in Lean, and the missing source bridge | Report, section 6 | Read, not proved |
| Shared rules: closure and modes of each root | `agda/ca10g/closure.sh` | Its run; a planted import is refused |

## Decisions, and what was rejected

**Recursion on the tree, and not CA9C's argument through fixed decisions.** CA9C finds the parts of a derivation again from its final decisions, which identifies derivations only if equations of values have one proof. Following the tree keeps the equation that is there. So the premise goes away, and the threaded form comes out as a lemma of its own.

**Two lemmas and not one induction.** The cut holds for any continuation and involves no compatibility. The restart concerns one tree and two states and knows nothing of sequences. Each can be used alone.

**Tagging was still carried out**, though the direct proof succeeded. The brief asks for it, and agreement of two independent routes is a check on the statement.

**Compatibility stays the result of a test**, as in CA9C, since the core has no function extensionality.

**CA9C's modules are imported and not copied.** They are on `main`. No branch of this round is used.

## Left open

A bridge from a generated program whose match depends on a computed value to `>>=ᵀ`. A statement on the order of answers. The restart lemma in Lean, and its form for maps with aliases.
