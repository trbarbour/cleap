# Unsent drafts for the Agda maintainers

24 December 2026 · **Nothing here has been sent. Tim decides whether, when, where and what.** · Step [CAF4](TASK-CAF4.md) · [Report](reports/REPORT-CAF4.md)

| Draft | Where it would go | Recommendation |
| --- | --- | --- |
| 1. A comment on issue 6990 | [agda/agda#6990](https://github.com/agda/agda/issues/6990) | **Send, after a person has read the live issue.** It is useful but not urgent |
| 2. A discussion of transport along explicit equivalences | Agda's Zulip, [developers channel](https://agda.zulipchat.com/#narrow/channel/259645-developers) | **Withhold** until a program of ours needs it |

**Before sending draft 1:** read the live issue. We read its comments in a copy of 27 September. GitHub's search shows seven comments and no change since 4 March, so that copy should be complete. But we saw the comments only in short quotes, so check that plt-amy did say that the warning shouldn't be relied on, and that the checker for left-hand sides should refuse the clause. Check also that `master` is still at 153f16c7, or run the example again.

## 1. Comment on issue 6990

**Why send.** The defect, its cause and the likely remedy are all in the issue already. New are the program without assumptions about the proof, about two thirds as long as the original without blank lines and comments, that one module can switch the warning off, and tests, of which the repository has none. **Why one might not:** the report already says that its postulates should be removable, so this confirms an expectation. The issue has the milestone "later", a comment says that it can wait, and nobody is waiting for the example.

The text, 219 words without code. In the comment itself the two files go into the folded blocks at the end.

> Here is a version of the program above in which nothing about the proof is postulated, as the report expected to be possible. `Flipped.agda` is `--safe`, uses only builtin modules, and proves `Path flipped false`. The erased path is made with `primGlue`. `Main.agda` isn't `--safe`: it holds the one remaining postulate, `putStrLn`, with its Haskell binding.
>
> ```sh
> agda --no-libraries --compile Main.agda
> ./Main    # prints true
> ```
>
> I get this with the GHC backend on Agda 2.8.0.2, 2.9.0 and master at 153f16c7 (GHC 9.12, x86_64 Linux). `unbox`, a slightly more general form of `bad`, gives the warning quoted in the report:
>
> ```
> warning: -W[no]UnsupportedIndexedMatch
> […]
> Reason: It relies on injectivity of the data constructor [_], which
>         is not yet supported
> ```
>
> With `-W error` the program is refused, but one module can switch the warning off in its own `OPTIONS`. This supports plt-amy's point that the warning isn't what should stop the clause.
>
> I found no test for this issue, so I wrote three and ran them with the test runner on master:
>
> - `Fail/Issue6990.agda`: the clause under `--cubical-compatible`. It **fails today**, because the clause is accepted.
> - `Fail/Issue6990-without-K.agda`: the same under `--without-K`. It **fails today**, too.
> - `Succeed/Issue6990.agda`: two neighbours that should stay accepted: the match in an `@0` definition, and a constructor whose argument isn't erased. It passes.
>
> Would they be useful, either with a fix, or in `test/Bugs` until there is one? The example and this comment were prepared with the help of Claude, an AI assistant.
>
> <details><summary>Flipped.agda</summary>
>
> ```agda
> {-# OPTIONS --safe --erased-cubical --erasure #-}
>
> module Flipped where
>
> open import Agda.Primitive.Cubical
>   renaming (primIMin to infixr 20 _∧_; primIMax to infixr 20 _∨_; primINeg to infix 30 ~_;
>             primHComp to hcomp; primTransp to transp)
> open import Agda.Builtin.Cubical.Path renaming (_≡_ to Path)
> open import Agda.Builtin.Cubical.Glue using (primGlue; _≃_; equiv-proof)
> open import Agda.Builtin.Bool
> open import Agda.Builtin.Equality
> open import Agda.Builtin.Sigma
>
> -- The definition that should be rejected.
>
> data Box (@0 A : Set₁) : Set₁ where
>   [_] : @0 A → Box A
>
> unbox : {A : Set₁} {x y : A} → [ x ] ≡ [ y ] → x ≡ y
> unbox refl = refl
>
> -- An erased path from Bool to Bool that swaps its elements.
>
> not : Bool → Bool
> not true  = false
> not false = true
>
> @0 not-not : ∀ b → Path (not (not b)) b
> not-not true  _ = true
> not-not false _ = false
>
> @0 notEquiv : Bool ≃ Bool
> notEquiv .fst = not
> notEquiv .snd .equiv-proof y .fst = not y , not-not y
> notEquiv .snd .equiv-proof y .snd (x , p) =
>   transp (λ k → Path {A = Σ Bool λ z → Path (not z) (p k)} (not (p k) , not-not (p k)) (x , λ j → p (k ∧ j))) i0 (at-not x)
>   where
>   at-not : ∀ x → Path {A = Σ Bool λ z → Path (not z) (not x)} (not (not x) , not-not (not x)) (x , λ _ → not x)
>   at-not true  _ = true , λ _ → false
>   at-not false _ = false , λ _ → true
>
> @0 idEquiv : Bool ≃ Bool
> idEquiv .fst b = b
> idEquiv .snd .equiv-proof y .fst = y , λ _ → y
> idEquiv .snd .equiv-proof y .snd (x , p) i = p (~ i) , λ j → p (~ i ∨ j)
>
> @0 swap : Path Bool Bool
> swap i = primGlue Bool {φ = i ∨ ~ i} (λ _ → Bool) λ { (i = i0) → notEquiv ; (i = i1) → idEquiv }
>
> -- A box holds nothing at run time, so this path need not be erased.
> boxes : Path [ Bool ] [ Bool ]
> boxes i = [ swap i ]
>
> toEq : {A : Set₁} {x y : A} → Path x y → x ≡ y
> toEq {x = x} p = transp (λ i → x ≡ p i) i0 refl
>
> cast : {A B : Set} → A ≡ B → A → B
> cast refl a = a
>
> flipped : Bool
> flipped = cast (unbox (toEq boxes)) true
>
> -- For every path, the cast along the unboxed equation agrees with transport along the path.
> @0 agrees : {A B : Set} (p : Path A B) (a : A) → Path (cast (unbox (toEq λ i → [ p i ])) a) (transp (λ i → p i) i0 a)
> agrees {A} p =
>   transp (λ k → ∀ a → Path (cast (unbox (toEq λ i → [ p (i ∧ k) ])) a) (transp (λ i → p (i ∧ k)) i0 a)) i0 constant
>   where
>   constant : ∀ a → Path (cast (unbox (toEq λ _ → [ A ])) a) (transp (λ _ → A) i0 a)
>   constant a i = hcomp (λ k → λ { (i = i0) → cast (unbox (transp (λ _ → [ A ] ≡ [ A ]) (~ k) refl)) a
>                                 ; (i = i1) → transp (λ _ → A) (~ k) a }) a
>
> @0 flipped-is-false : Path flipped false
> flipped-is-false = agrees swap true
> ```
>
> </details>
>
> <details><summary>Main.agda</summary>
>
> ```agda
> {-# OPTIONS --erased-cubical --erasure #-}
>
> module Main where
>
> open import Agda.Builtin.Bool
> open import Agda.Builtin.IO
> open import Agda.Builtin.String
> open import Agda.Builtin.Unit
> open import Flipped using (flipped)
>
> postulate putStrLn : String → IO ⊤
> {-# FOREIGN GHC import qualified Data.Text.IO #-}
> {-# COMPILE GHC putStrLn = Data.Text.IO.putStrLn #-}
>
> print : Bool → IO ⊤
> print true  = putStrLn "true"
> print false = putStrLn "false"
>
> main : IO ⊤
> main = print flipped
> ```
>
> </details>

The two files are the example of [`agda/caf4`](../agda/caf4/README.md), joined into one proof module and one program. They were extracted from this page and run on all three versions, by us and by an independent reviewer ([report](reports/REPORT-CAF4.md), section 5).

## 2. Transport along explicit equivalences: outline of a discussion

**Not a proposal for a backend, and no offer of work.** [agda/agda#3753](https://github.com/agda/agda/issues/3753) asks for compiled Cubical Agda in general. Saizan's answer there is that compiling `primTransp` well needs research. This outline is about much less.

- **The client.** A compiled search program stores which branch of a choice was taken, in one of two encodings. At run time it reads a stored value and which encoding it is in, and must return the name of the branch.
- **What must run.** The two maps of the equivalence between the encodings, chosen by input. No path has to exist at run time, and no type has to be inspected.
- **What we do now.** The program uses the maps themselves. A separate Cubical module proves that they agree with transport along `ua e`, for a variable input. This works, and costs one short lemma for each equivalence.
- **What might be asked for.** That the compiler accept `transport (ua e) x` where `e` is written in the program, and produce `e .fst x`. The equivalence would have to be usable at run time. A path that is computed, or passed as an argument, would still be refused.
- **How it differs from compiling Cubical Agda.** Nothing is said about Glue types in general, compositions, higher constructors, or paths under binders.
- **The one question.** *Is writing the map and proving that it agrees with transport the style that you recommend for compiled programs, or would a restricted rule for `transport (ua e)` be welcome in `--erased-cubical`?*

**Why withhold.** The explicit map is enough for every program that we have, and [CU0](reports/REPORT-CU0.md) found no use that it can't serve.
