{-# OPTIONS --safe --cubical-compatible #-}

-- Which check finds which fault. The faults are those of CA12H.Mini, put into one of
-- its readers alone or into what both are given. The expectations are written by
-- hand. Each row below is a computation, and `refl` says that it comes out as written.
module CA12H.Faults where

open import Kics.Base
open import Kics.Runtime
open import Kics.Bag using (cong; from)
open import Kics.Lift using (_≡ᵇ_; if_then_else_)
open import Link.Read using (observe)
open import Link.Statement using (Agrees)
open import Meaning.Demand using (Ty; nat; _⊗_; ∅; _▸_; Exp; Val; here; there; var; zeroᵉ; sucᵉ; pairᵉ; _⁇ᵉ_; bindᵉ; call; ε; _▹_)
open import Meaning.Answers using (results; results≅)
open import CA12H.Expected using (Sited; leaf; draw; none; plus)
open import CA12H.Mini
open import CA12H.Origins using (origins)
open import CA12H.Shape using (shape)

------------------------------------------------------------------------
-- Comparing

sameVal : (τ : Ty) → Val τ → Val τ → Bool
sameVal nat     m       n       = m ≡ᵇ n
sameVal (σ ⊗ τ) (a , b) (c , d) = sameVal σ a c && sameVal τ b d

module _ (τ : Ty) where
  has : Val τ → List (Val τ) → Bool
  has v []       = false
  has v (w ∷ ws) = sameVal τ v w || has v ws

  within : List (Val τ) → List (Val τ) → Bool
  within []       ws = true
  within (v ∷ vs) ws = has v ws && within vs ws

  -- as sets, and as bags
  sameSet : List (Val τ) → List (Val τ) → Bool
  sameSet vs ws = within vs ws && within ws vs

  without : Val τ → List (Val τ) → List (Val τ)
  without v []       = []
  without v (w ∷ ws) = if sameVal τ v w then ws else (w ∷ without v ws)

  sameBag : List (Val τ) → List (Val τ) → Bool
  sameBag []       []      = true
  sameBag []       (_ ∷ _) = false
  sameBag (v ∷ vs) ws      = has v ws && sameBag vs (without v ws)

  sameSited : Sited (Val τ) → Sited (Val τ) → Bool
  sameSited (leaf v)     (leaf w)      = sameVal τ v w
  sameSited (draw m a b) (draw n c d)  = (m ≡ᵇ n) && (sameSited a c && sameSited b d)
  sameSited none         none          = true
  sameSited _            _             = false

sameRow : List Nat → List Nat → Bool
sameRow []       []       = true
sameRow (m ∷ ms) (n ∷ ns) = (m ≡ᵇ n) && sameRow ms ns
sameRow _        _        = false

------------------------------------------------------------------------
-- A producer, what it records, and what was expected

record Producer : Set where
  constructor producer
  field for-source for-program : Front

record Entry (τ : Ty) : Set where
  constructor entry
  field
    term : Exp ∅ τ
    tree : Tree (Val τ)
open Entry

produce : Producer → {τ : Ty} → Text ∅ τ → Entry τ
produce (producer f g) {τ} t = entry (source (f t)) (observe τ (program (g t) [] tt))

record Expected (τ : Ty) : Set where
  constructor expected
  field
    text    : Text ∅ τ
    term    : Exp ∅ τ
    answers : List (Val τ)
    sites   : Sited (Val τ)

-- `true`: the check is content. The first two ask the producer or its outputs alone.
record Verdicts : Set where
  constructor verdicts
  field
    replayed      : Bool    -- made again by the same producer, it is the same
    corresponding : Bool    -- source term and program have the same bag of answers
    values-as-set : Bool    -- the program has the expected answers, however often
    values-as-bag : Bool    -- each as often as expected
    same-sites    : Bool    -- and each look is at the expected draw
    same-term     : Bool    -- the source term is the expected one

judge : Producer → {τ : Ty} → Expected τ → Verdicts
judge p {τ} (expected t e vs o) = verdicts
  (sameRow (shape (term made)) (shape (term again)) && sameSited τ (origins (tree made)) (origins (tree again)))
  (sameBag τ (results (term made)) found)
  (sameSet τ found vs)
  (sameBag τ found vs)
  (sameSited τ (origins (tree made)) o)
  (sameRow (shape (term made)) (shape e))
  where
  made again : Entry τ
  made  = produce p t
  again = produce p t
  found : List (Val τ)
  found = fst (runAll (tree made))

------------------------------------------------------------------------
-- The declarations, each with its text, term, answers and origins written by hand

private
  coinᵀ : ∀ {Γ} → Text Γ nat
  coinᵀ = pick (num 0) (num 1)
  coin : ∀ {Γ} → Exp Γ nat
  coin = zeroᵉ ⁇ᵉ sucᵉ zeroᵉ

-- bind x ⇐ coin inn (x + x)
shared-sum : Expected nat
shared-sum = expected (bind coinᵀ (add (use here) (use here)))
  (bindᵉ coin (call plus (ε ▹ var here ▹ var here)))
  (0 ∷ 2 ∷ [])
  (draw 0 (draw 0 (leaf 0) (leaf 1)) (draw 0 (leaf 1) (leaf 2)))

-- bind x ⇐ (0 ⁇ 0) inn pair x x
equal-pair : Expected (nat ⊗ nat)
equal-pair = expected (bind (pick (num 0) (num 0)) (two (use here) (use here)))
  (bindᵉ (zeroᵉ ⁇ᵉ zeroᵉ) (pairᵉ (var here) (var here)))
  ((0 , 0) ∷ (0 , 0) ∷ [])
  (draw 0 (draw 0 (leaf (0 , 0)) (leaf (0 , 0))) (draw 0 (leaf (0 , 0)) (leaf (0 , 0))))

-- bind x ⇐ coin inn bind y ⇐ coin inn pair x y
both-read : Expected (nat ⊗ nat)
both-read = expected (bind coinᵀ (bind coinᵀ (two (use (there here)) (use here))))
  (bindᵉ coin (bindᵉ coin (pairᵉ (var (there here)) (var here))))
  ((0 , 0) ∷ (0 , 1) ∷ (1 , 0) ∷ (1 , 1) ∷ [])
  (draw 0 (draw 1 (leaf (0 , 0)) (leaf (0 , 1))) (draw 1 (leaf (1 , 0)) (leaf (1 , 1))))

-- bind x ⇐ coin inn bind y ⇐ coin inn x
outer-read : Expected nat
outer-read = expected (bind coinᵀ (bind coinᵀ (use (there here))))
  (bindᵉ coin (bindᵉ coin (var (there here))))
  (0 ∷ 1 ∷ [])
  (draw 0 (leaf 0) (leaf 1))

------------------------------------------------------------------------
-- The table. Columns: replayed, corresponding, set, bag, sites, term.

content : Verdicts
content = verdicts true true true true true true

-- 0. Without a fault every check is content.
_ : judge (producer honest honest) shared-sum ≡ content
_ = refl
_ : judge (producer honest honest) equal-pair ≡ content
_ = refl
_ : judge (producer honest honest) both-read ≡ content
_ = refl
_ : judge (producer honest honest) outer-read ≡ content
_ = refl

-- 1. A fault in the reader of source terms alone. The outputs disagree, if the answers show it.
shift-source : judge (producer shifting honest) both-read ≡ verdicts true false true true true false
shift-source = refl
shift-source-unseen : judge (producer shifting honest) outer-read ≡ verdicts true true true true true false
shift-source-unseen = refl
freshen-source : judge (producer freshening honest) shared-sum ≡ verdicts true false true true true false
freshen-source = refl

-- 2. The same fault for both readers. The outputs agree with one another, always (Mini.any-front).
shift-both : judge (producer shifting shifting) both-read ≡ verdicts true true false false false false
shift-both = refl
freshen-both : judge (producer freshening freshening) shared-sum ≡ verdicts true true false false false false
freshen-both = refl
-- Between equal values, the set of answers is right, and only their number is wrong.
freshen-both-equal : judge (producer freshening freshening) equal-pair ≡ verdicts true true true false false false
freshen-both-equal = refl
-- The other binder has the same values. Only the term shows the fault.
shift-both-unseen : judge (producer shifting shifting) outer-read ≡ verdicts true true true true true false
shift-both-unseen = refl

-- 3. A fault in the program alone. The term is right, so the term can't show it.
freshen-program : judge (producer honest freshening) shared-sum ≡ verdicts true false false false false true
freshen-program = refl

------------------------------------------------------------------------
-- The unseen fault once more, with proofs in place of verdicts: the two outputs are
-- in one-to-one correspondence, and the term is another one.

unseen-corresponds : Agrees (source (shifting (Expected.text outer-read))) (λ s → program (shifting (Expected.text outer-read)) s tt) (observe nat)
unseen-corresponds = any-front shifting (Expected.text outer-read)

unseen-differs : source (shifting (Expected.text outer-read)) ≡ Expected.term outer-read → ⊥
unseen-differs e = differ (cong shape e)
  where
  differ : shape (source (shifting (Expected.text outer-read))) ≡ shape (Expected.term outer-read) → ⊥
  differ ()

-- With the fault in the source reader alone there is no such correspondence, where the
-- values show it: the program reaches (0 , 1), and the shifted term never yields it.
seen-refuted : Agrees (source (shifting (Expected.text both-read))) (λ s → program (Expected.text both-read) s tt) (observe (nat ⊗ nat)) → ⊥
seen-refuted agrees = absent (from (results≅ shifted (0 , 1)) (from (agrees (0 , 1)) (inl (inr refl))))
  where
  shifted : Exp ∅ (nat ⊗ nat)
  shifted = source (shifting (Expected.text both-read))
  absent : (0 , 1) ∈ results shifted → ⊥
  absent (inl ())
  absent (inr (inl ()))
  absent (inr (inr ()))
