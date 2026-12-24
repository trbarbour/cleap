# Joint review of the Agda stream: CA8, CA9A, CA9B, CA9C and CAF1

24 December 2026 UTC · Claude for Timothy Barbour · Joint review set by [#436](https://github.com/trbarbour/cleap/pull/436) in [the work streams](STREAMS.md#five-parallel-agda-assignments) · Code read at [6a346695](https://github.com/trbarbour/cleap/tree/6a346695/agda)

## 1. Verdict

**Accept all five reports. Take the certificate in the plain core as the interface for certified search, and keep univalence in separate proof modules.** Give clients a smaller certificate than CA8's, one that names neither the search tree nor the search (section 3).

**Every result that CLeaP would use is proved in the compatible core.** CA8, CA9A and CA9B each looked for a client that needs univalence, and none found one. CAF1 then shows that theorems in the Cubical modes can't be relied on with any Agda available today.

| Step | Main result, confirmed in the code | Where it is proved |
| --- | --- | --- |
| [CA8](reports/REPORT-CA8.md) | One certificate covers the generated `upTo` at every number, fuel and value | Core. The transported listing is Cubical |
| [CA9A](reports/REPORT-CA9A.md) | A conversion is forced when the interface can build a map and proves that maps with equal observations agree | Core. The structured path is Cubical |
| [CA9B](reports/REPORT-CA9B.md) | Three laws about lookup make two stores interchangeable for every client | Core. The quotient is Cubical |
| [CA9C](reports/REPORT-CA9C.md) | Ways to compute a pair are the compatible pairs of ways to compute its sides | Core throughout |
| [CAF1](reports/REPORT-CAF1.md) | Four defects are real on the pin, and three of them prove an empty type under `--safe --cubical` | Reproducers outside the pilot |

**No report contradicts another.** Two apparent conflicts dissolve in proofs that I checked (sections 3 and 4). Section 5 lists five statements to read with a correction.

**How independent this review is.** I had no part in the five steps, and read their code before accepting their claims. But I'm the same kind of model as their authors, so our blind spots may be shared.

## 2. What CAF1 makes provisional

Of the pilot's 98 accepted files outside `clients/main`, 81 ask for exactly `--safe --cubical-compatible`. **The other 17 are provisional**: `src/Univalence/` (ten files), `src/Smoke.agda`, `clients/{WithEvidence,PlainProof,SearchProof,SearchWithEvidence}.agda`, `CA9A/Structured.agda` and `CA9B/Quotient.agda`.

| Provisional statement | Does a recommendation rest on it? |
| --- | --- |
| CA5, CA7: agreement of explicit maps with transport | No. The branch laws are in the core |
| CA8: `transported`, `agreement`, `recovers`, and the erased fields | No. `enumerateS` and `by-position` say the same of the explicit listing |
| CA9A: uniqueness of the structured equivalence and path, moved clients, higher initiality | No. `one-question` and the initiality of functions are in the core |
| CA9B: the quotient, its equivalence with tables, `stores-equal` | No. `same-run` is in the core |

**Refutations in these modules are provisional too.** An inconsistent system proves a negation as easily as anything else. So `bare-paths-differ`, `circle-law-varies` and `values-form-a-set` (the necessity of CA9B's hypothesis on values) are evidence and not settled. For CA9B's `no-length` and `no-pop` the core has its own versions, `length-breaks` and `pop-breaks`.

There is some comfort. CAF1's candidate compiler closes three of the defects, and still accepts all 98 files. So none of them uses those three defects in the form that the fixes close.

### Making warnings errors doesn't exclude wrong answers

CAF1 calls `-W error` the only guard against issue 6990, which is right. Its opening section can be read as if that guard covered wrong executable answers in general. It doesn't. I ran CAF1's own three programs on the pin, with `-W error`:

| Program | Proved | Result |
| --- | --- | --- |
| `MainI6990` | `false` | Refused, `UnsupportedIndexedMatch` |
| **`MainI9032`** | `false` | **Compiled without a warning. Prints `true`** |
| `MainExplicit` | `false` | Prints `false` |

`MainI9032` takes its false proof from issue 9032 through an erased import. `recorded/observed.txt` has this line, and the report's text doesn't discuss it. The programs `From9031`, `From8974Glue` and `From8974HComp`, which reach a false proof in the same way, are also accepted with `-W error`.

**Consequence:** no check that we have makes the erased interface safe to rely on. No live claim changes, since both erased clients run functions that the core proves right. But the choice between CA8's two certified clients is no longer only one of cost. One of them can be trusted and the other can't.

## 3. The certificate: CA8 read with CA9B

CA9B's lesson is that a client's interface should state observations, and never the state behind them. CA8's `Certificate e t n result` names the tree `t`, and its field `this-run` names `search`. A client that asks for it is tied to one search. It couldn't accept a parallel search, or another strategy, whose answers are just as right.

What a client uses is the part without them:

| Field of the smaller certificate, `Answers e result` | Says |
| --- | --- |
| `founded` | Each position in the list has a source derivation, also after a cut |
| `once` | Two positions never have the same derivation |
| `all`, `agrees` | After exhaustion the positions and derivations correspond one to one, by the same map |

I checked these consequences in the core, on the pin. The files are in the appendix.

- **Every certificate of CA8 gives a smaller one** (`forget`).
- **A second implementation has one too**: the source meaning's own list of results, which has no tree and no fuel (`reference`).
- **Any two finished implementations give the same bag** (`one-bag`). By CA9C's `bag-score`, no score in a commutative monoid can tell them apart (`one-score`).
- **What a cut returns is part of any finished list**, each position going to one of its own (`part-of`).

So CA8 and CA9C together give for whole searches what CA9B gives for stores. **This is the strongest thing the reports say jointly, and none of them says it alone.** CA8's certificate stays as the way in which a provider proves the smaller one.

**Its limits.** The order of answers, the fuel at which a search finishes, and progress are outside it, as CA9C's `no-status-from-pairs` requires. `source-of` is trusted to be the program that was meant. Queries still are the two that CA8 built.

## 4. Where the other reports meet

| Question | Finding |
| --- | --- |
| Are CA9B's and CA9C's equal stores the same notion? CA9C asked for this check | **Yes.** The runtime's `Decisions` are CA9B's association lists, with the same lookup (`same-lookup`), and the two relations imply each other (`agree→≈`, `≈→agree`). CA9B's client theorem therefore applies to CA9C's unions (`either-side`) |
| CA9B calls writing behind older bindings a fault. CA9C's union puts one side behind the other | **No conflict.** For a decision that is compatible with the store, both ways of writing agree (`behind-is-fine`). A choice is decided once and never overwritten. The law that CA9B's faulty store breaks is about overwriting |
| CA9A wants one conversion, CA9B many representations | **Two halves of one rule.** If the observations determine the value, use uniqueness (CA9A). If they don't, relate states by their observations (CA9B). The cached pair and the shadowed list are the same case |
| Is a common framework worth building? | **No.** CA9A's `Canonical` saves 13 lines, CA9C finds a pullback layer redundant, and CA9B's theorem needs about 25 lines. Three independent studies each advise a small local lemma |
| Is anything lost between observers? | CA9C's table is the vocabulary to use: a listing sees order, a count sees repetition, membership neither. CA8's swapped listing shows why a count is too weak a test |

**Duplicated code**, harmless for now: decisions (`Dec`) in `Kics.Bag` and `CA9B.Keys`; numbered or listed positions in `Search.Positions` and `CA9C.Cases`; permutation in `CA9B.Controls` and `CA9C.Observers`; the order on numbers in `CA9A.Naturals` and `CA9B.Enumerations`. Merge them only when a new module needs one.

### The points that STREAMS.md asks to compare

| Point | Across the reports |
| --- | --- |
| Obligations discharged | Univalence moved dependent clients in CA8, CA9A and CA9B. Each needed an equation for what the moved client does, and each had a core theorem that says as much for the actual client |
| Reuse by a second client | Best in CA9B, where a client costs nothing. In CA9A the second instance costs 11 lines. CA8's two queries share one certificate |
| Lost observations | Cache and spelling (CA9A), shadowed bindings, length and `pop` (CA9B), order, repetition and status (CA9C). Each has a client that sees the loss |
| Emitted code | No Cubical proof is compiled. The core's proofs are compiled into any program whose types mention them, with erasure or without |
| Costs | Evidence takes four times as long to check as the plain client (120 s against 31 s) and adds nothing measurable at run time. The erased program is 0.63 MB smaller, which is its only measured advantage |

**One cost deserves notice.** Going from `upTo 600` to `upTo 1500`, CA8's times grow from 0.35 to 5.1 seconds. That is close to the cube of the number, for a linear number of answers. The likely reason is a search path kept as a list and searched at every choice, with identities that grow too. I infer this from two measurements and the source, and didn't profile it.

## 5. Statements to read with a correction

None changes a verdict. The reports stay as they were written.

1. **CAF1 §1**, on warnings: they guard against issue 6990 alone (section 2 above).
2. **CA8 §7**, that the refused step "rules out the known case": it rules out issue 6990. The erased client's mode also accepts false proofs by the other three defects.
3. **CA9B §6 and CA9C §9** name issues 9031 and 9032. Issue 8974 matters as well, and more widely, since it lies in the comparison of ordinary Glue terms, of which `ua` is made. That CA9B's quotient names neither primitive is therefore no protection.
4. **CA9C §1** says "any two finite search trees". `pairs≅` also assumes that each equation between values has at most one proof. That holds wherever equality can be decided, so for every type of the pilot (`value-eq`), but the report doesn't state it.
5. **CA8 §3** says CA5 found that transport pays from four or five clients. CA5 projected this from two clients. As [the review of CA5](REVIEW-CA5-CA6.md) says, no such point was observed. CA9A doesn't observe one either.

## 6. What this means for Lean

**Lean loses nothing by having no univalence.** Everything recommended here uses explicit maps, relations and laws, which Lean has under its present foundations. CAF1's defects are in Agda's Cubical modes and say nothing about Lean's kernel.

| From | For Lean |
| --- | --- |
| CA9B → [REP4](TASK-REP4.md) | **Shorten REP4.** Its model question is answered: a relation by lookup, three laws, one induction. Port that in a small file and spend the step on the real map |
| CA9B and `DecisionMap` → REP4 | Agreement of raw lookups is the wrong relation there, in both directions. It is **too fine**: aliasing `i` to `j` or `j` to `i` gives different raw entries for the same classes. It is **too coarse** when atoms are present, by CA9B's `Joint`. Also, [`canon`](../KicsLean/Search.lean) takes its fuel from the raw length and `hasAlias` scans shadowed entries, which is CA9B's fourth control in real code. `addBind` writes only where nothing is recorded, so reachable maps have no shadowed entries. That invariant should be a premise |
| CA9C → [REP5](TASK-REP5.md) | REP5 asks for compatible union and restriction. `merge-least`, `restrict-least` and `no-global` are the statements to port, with compatibility as a test so that its proofs aren't counted |
| CA9C and [REP3](reports/REPORT-REP3.md) | They fit. CA9C needs the pair's constructor to be exposed, and REP3 proves when that survives a projection. A pair of projections of one scrutinee is the case to try with both |
| CA9C → a regression | Four queries on one shared choice: both sides read it, one does, neither does, and they demand opposite sides. Expect 2, 2, 1 and 0 answers. Check first which of them the C6 and REP3 tests already cover |
| CA8 → Q22 | State a client's guarantee without the search: `founded`, `once` and `all`. Lean's count theorems are about `searchAt`, and a client may not want to name it. This is a suggestion, not a change of the public contract |

## 7. Recommended next steps

Nothing here is started.

1. **Decide the interface** (section 8). It closes CA8.
2. **Close the search for a use of univalence.** Reopen it for a concrete client that needs a dependent construction moved, or for a release that passes `agda/caf1/run.sh judge`. Leave the pin where it is. Keep the Cubical modules as checked experiments.
3. **Write no new program with an erased Cubical theorem**, beyond the two test clients that exist.
4. **If Agda stays a candidate host, make CA10 a core-only step.** Move `Answers` into the pilot. Give it a second search, such as one with another order or another store for decisions, and prove `one-bag` for the two. Measure `upTo` at several sizes to settle the growth in section 4. Then try one realistic query. It should stop there if the cost can't be brought down.
5. **If Agda isn't a candidate host, stop here.** The study has answered its questions, and the Lean items of section 6 don't need more of it. The coordinator should ask this when CA10 comes up. It holds up nothing now.
6. **For Lean, take the shortened REP4 and REP5** with the inputs of section 6.
7. **One small repair, with the next change to `agda/scripts/check.sh`:** its comment on the search for primitive names should add issue 8974 and say that the search is hygiene, as CAF1 asks.

Contact with the Agda maintainers stays Tim's decision. Nothing was sent.

## 8. Decision for Tim

**Decided on 24 December: the core certificate.** The question as it was put:

**Shall certified search in Agda use a certificate in the plain core, with univalence only in separate proof modules?** I recommend yes, with `Answers` of section 3 as what clients see and CA8's `Certificate` as how a provider proves it.

| Choice | Gain | Cost |
| --- | --- | --- |
| **Core certificate** (recommended) | Rests on nothing that CAF1 found faulty. Other searches can satisfy the same interface | The proof's modules are linked in, 0.63 MB |
| Erased interface | Smaller program | Its guarantee rests on a mode in which `false` can be proved and `true` printed |

It can be changed later, since the erased route stays in the pilot as an experiment.

## 9. What I ran

Agda 2.8.0.2, cubical 0.9 and GHC 9.12.4, from the unchanged pin, on a cloud machine with four cores.

| Command | Result |
| --- | --- |
| `agda/scripts/check.sh modules`, at `6a346695` | 98 files accepted, 78 refused as expected, in 7.7 minutes beside other work |
| `agda/ca9b/check.sh` | 120 runs as expected, and the quotient isn't compiled |
| `agda/ca9a/run.sh` | 13 answers as expected |
| CAF1's three programs and three erased imports, with `-W error` | Section 2 |
| The two files below, in a copy of the pilot | Accepted, with `--safe -W error` in the core's mode |

**Not run here:** the parts `clients`, `generator`, `collision` and `routes`, which CI runs on `main`; CAF1's other seven compilers; and the measurements, which I quote from the reports. No file under `agda/` is changed.

## Appendix: the two joint proofs

To check one, save it in `agda/clients/` under the name of its module, enter `nix-shell --pure agda/toolchain.nix`, and run `agda clients/JointStores.agda` or `agda clients/JointAnswers.agda` from `agda/`. The second takes about three minutes from clean.

<details><summary><code>JointStores.agda</code>: the runtime's decisions are CA9B's lists</summary>

```agda
{-# OPTIONS --safe --cubical-compatible #-}

-- The runtime's decisions are CA9B's lists, and its lookup is their lookup.
module JointStores where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime using (ID; Decisions; decided; sameID)
open import Link.States using (sameID-refl; sameID-true; false≢true)
open import Link.Follow using (_≈_)
open import CA9B.Keys using (Dec; yes; no; Decides)
open import CA9B.Contract
open import CA9B.Stores using (lists; find; appending)
open import CA9B.Laws using (lists-lawful; pick-yes; pick-no)
open import CA9B.Clients using (Client; run; Agree; same-run)
open import CA9C.Partial using (merge; merge-comm) renaming (Agree to Fits)

ids : Decides ID
ids i j with sameID i j in e
... | true  = yes (sameID-true i j e)
... | false = no λ { refl → false≢true (trans (sym e) (sameID-refl i)) }

decisions : Store ID Bool
decisions = lists ids Bool

-- The key comparisons are mirrored: `find` asks for `j ≟ i`, `decided` for `sameID i j`.
same-lookup : (δ : Decisions) (i : ID) → find ids δ i ≡ decided i δ
same-lookup [] i = refl
same-lookup ((j , b) ∷ δ) i with sameID i j in e
... | true  = pick-yes (ids j i) (sym (sameID-true i j e))
... | false = trans (pick-no (ids j i) λ { refl → false≢true (trans (sym e) (sameID-refl i)) }) (same-lookup δ i)

-- CA9B's relation and CA9C's are one relation.
agree→≈ : (δ ω : Decisions) → Agree decisions decisions δ ω → δ ≈ ω
agree→≈ δ ω a i = trans (sym (same-lookup δ i)) (trans (a i) (same-lookup ω i))

≈→agree : (δ ω : Decisions) → δ ≈ ω → Agree decisions decisions δ ω
≈→agree δ ω s i = trans (same-lookup δ i) (trans (s i) (sym (same-lookup ω i)))

-- So CA9B's client theorem speaks of CA9C's unions, whichever side is put first.
either-side : {A : Set} (c : Client ID Bool A) (δ ε : Decisions) → Fits δ ε
            → fst (run decisions c (merge δ ε)) ≡ fst (run decisions c (merge ε δ))
either-side c δ ε f = fst (same-run decisions decisions ids (lists-lawful ids) (lists-lawful ids) c _ _
  (≈→agree (merge δ ε) (merge ε δ) (merge-comm δ ε f)))

-- CA9B's faulty update, behind the other bindings, is right for a decision that fits.
behind-is-fine : (i : ID) (b : Bool) (δ : Decisions) → Fits δ ((i , b) ∷ [])
               → Agree decisions decisions (Store.update (appending ids Bool) i b δ) (Store.update decisions i b δ)
behind-is-fine i b δ f = ≈→agree (merge δ ((i , b) ∷ [])) (merge ((i , b) ∷ []) δ) (merge-comm δ ((i , b) ∷ []) f)
```

</details>

<details><summary><code>JointAnswers.agda</code>: the smaller certificate, and what follows from it</summary>

```agda
{-# OPTIONS --safe --cubical-compatible #-}

-- What a client needs of a certificate, with neither the tree nor the search in its type.
module JointAnswers where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Meaning.Demand using (Ty; Exp; ∅; Val; _yields_)
open import Meaning.Answers using (results; results≅)
open import Search.Certificate
open import Search.Programs
open import Search.Sources using (source-of)
open import Search.UpTo using (certified)
open import CA9C.Observers using (Monoid; Commutative; fold; bag-score; from-positions; _∼[_]_)

record Answers {τ : Ty} (e : Exp ∅ τ) (r : Outcome (Val τ)) : Set where
  field
    founded : {v : Val τ} → v ∈ answers r → _yields_ {τ} e v
    once    : {v : Val τ} (m m′ : v ∈ answers r) → founded m ≡ founded m′ → m ≡ m′
    all     : Exhausted (status r) → {v : Val τ} → v ∈ answers r ≅ _yields_ {τ} e v
    agrees  : (x : Exhausted (status r)) {v : Val τ} (m : v ∈ answers r) → to (all x) m ≡ founded m
open Answers

-- Every certificate of CA8 gives one.
forget : {τ : Ty} {e : Exp ∅ τ} {t : Tree (Val τ)} {n : Nat} {r : Outcome (Val τ)} → Certificate {τ} e t n r → Answers {τ} e r
forget c = record
  { founded = source c
  ; once    = λ {v} m m′ p → distinct c m m′ (trans (sym (to-from (translation c v) _)) (trans (cong (to (translation c v)) p) (to-from (translation c v) _)))
  ; all     = complete c
  ; agrees  = λ x {v} m → cong (from (translation c v)) (same-map c x m)
  }

-- A second implementation, which has no tree and no fuel: the source's own list of results.
reference : {τ : Ty} (e : Exp ∅ τ) → Answers {τ} e (outcome (results {τ} e) exhausted)
reference e = record
  { founded = λ {v} m → to (results≅ e v) m
  ; once    = λ {v} m m′ p → trans (sym (from-to (results≅ e v) m)) (trans (cong (from (results≅ e v)) p) (from-to (results≅ e v) m′))
  ; all     = λ _ {v} → results≅ e v
  ; agrees  = λ _ m → refl
  }

-- Two finished implementations of one source program give one bag ...
one-bag : {τ : Ty} {e : Exp ∅ τ} {r s : Outcome (Val τ)} → Answers {τ} e r → Answers {τ} e s
        → Exhausted (status r) → Exhausted (status s) → answers r ∼[ false ] answers s
one-bag a b x y = from-positions _ _ λ v → all a x ∘≅ flipped (all b y)
  where
  flipped : {A B : Set} → A ≅ B → B ≅ A
  flipped f = iso (from f) (to f) (to-from f) (from-to f)

-- ... so no client that scores answers in a commutative monoid can tell them apart.
one-score : {τ : Ty} {e : Exp ∅ τ} {r s : Outcome (Val τ)} → Answers {τ} e r → Answers {τ} e s
          → Exhausted (status r) → Exhausted (status s)
          → {M : Set} (m : Monoid M) → Commutative m → (f : Val τ → M) → fold m f (answers r) ≡ fold m f (answers s)
one-score a b x y m comm f = bag-score m f comm (one-bag a b x y)

-- What a cut returns is part of any finished list: each position goes to a position of its own.
part-of : {τ : Ty} {e : Exp ∅ τ} {r s : Outcome (Val τ)} → Answers {τ} e r → Answers {τ} e s → Exhausted (status s)
        → {v : Val τ} → Σ (v ∈ answers r → v ∈ answers s) λ f → (m m′ : v ∈ answers r) → f m ≡ f m′ → m ≡ m′
part-of a b y = (λ m → from (all b y) (founded a m)) , λ m m′ p →
  once a m m′ (trans (sym (to-from (all b y) _)) (trans (cong (to (all b y)) p) (to-from (all b y) _)))

-- For CA8's queries, at every number and any two fuels that suffice, and against the reference.
any-fuel : (q : Query) (n k : Nat) → Exhausted (status (result q n)) → Exhausted (status (result q k))
         → {M : Set} (m : Monoid M) → Commutative m → (f : Val (type q) → M) → fold m f (answers (result q n)) ≡ fold m f (answers (result q k))
any-fuel q n k x y = one-score (forget (certified q n)) (forget (certified q k)) x y

as-reference : (q : Query) (n : Nat) → Exhausted (status (result q n))
             → {M : Set} (m : Monoid M) → Commutative m → (f : Val (type q) → M) → fold m f (answers (result q n)) ≡ fold m f (results (source-of q))
as-reference q n x = one-score (forget (certified q n)) (reference (source-of q)) x tt
```

</details>
