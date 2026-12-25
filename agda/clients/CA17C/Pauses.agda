{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17C: a client may pause within a round, collect whenever it likes, and ask for
-- the next round before it has collected. What it was given and what is still due are
-- together the answers of all rounds so far, in order. So nothing comes twice when the
-- search changes over, and nothing is lost.
module CA17C.Pauses where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA11E.Price using (price)
open import CA11F.Machine as F using (onto)
open import CA11F.Meaning using (++-assoc; ++-[]; onto-[]; both-exhaustedʳ)
open import CA14G.Machine
open import CA14G.Bands
open import CA14G.Rounds using (module Kept; module Repeated)
open import CA17C.Agreement using (no-band; still-exhausted)
open import CA17C.Switch

private variable
  S A : Set

data Op : Set where
  go   : Nat → Op
  take : Op
  on   : Op

module _ (build : S → Tree A) (δ : Decisions) (θ : Nat) where

  act : Op → State S A → State S A
  act (go q) s = resume build δ q s
  act take   s = snd (collect build δ s)
  act on     s = next build δ θ s

  gives : Op → State S A → List A
  gives (go q) s = []
  gives take   s = fst (collect build δ s)
  gives on     s = []

  after : List Op → State S A → State S A
  after []       s = s
  after (o ∷ os) s = after os (act o s)

  given : List Op → State S A → List A
  given []       s = []
  given (o ∷ os) s = gives o s ++ given os (act o s)

  -- Collected later: what is in the buffer, and then what the rest of this round finds
  due : State S A → List A
  due (state n x (keeping σ))   = Kept.answered σ
  due (state n x (repeating σ)) = Repeated.answered σ

  module _ (x : S) where
    private
      t : Tree A
      t = build x

    -- The answers of all rounds up to this limit, each round's at the end
    data Answers : Nat → List A → Set where
      first : (n : Nat) → Answers n (answers (search n δ t))
      more  : (n : Nat) (vs : List A) → Answers n vs → Answers (n + 1) (vs ++ band n 0 δ t)

    -- What the state must know of this limit: what will wait, or how the round will end
    Knows : State S A → Set
    Knows (state n y (keeping σ))   = (y ≡ x) × (Kept.waiting σ ≡ defer n δ t)
    Knows (state n y (repeating σ)) = (y ≡ x) × (Repeated.ending σ ≡ status (search n δ t))

    record Good (before : List A) (s : State S A) : Set where
      constructor good
      field
        known : Knows s
        all   : Answers (limit s) (before ++ due s)
    open Good public

    private
      onto-++ : {B : Set} (vs : List B) (ws : List B) → onto vs ws ≡ onto vs [] ++ ws
      onto-++ vs ws = sym (onto-[] vs ws)

      moved : {n : Nat} {us ws : List A} → us ≡ ws → Answers n us → Answers n ws
      moved refl h = h

      by-collect : (before vs k : List A) → before ++ onto vs k ≡ (before ++ onto vs []) ++ k
      by-collect before vs k = trans (cong (before ++_) (onto-++ vs k)) (sym (++-assoc before (onto vs []) k))

      -- A round more, with this new part
      longer : (n : Nat) (before vs new : List A) → new ≡ band n 0 δ t → Answers n (before ++ onto vs []) → Answers (n + 1) (before ++ onto vs new)
      longer n before vs new e h = moved (trans (cong ((before ++ onto vs []) ++_) (sym e)) (sym (by-collect before vs new))) (more n (before ++ onto vs []) h)

      found-all : (n : Nat) → band n 0 δ t ++ [] ≡ band n 0 δ t
      found-all n = ++-[] (band n 0 δ t)

      turned : (b : Bool) (n : Nat) (before vs : List A) (ws : List (Waiting A)) → onto ws [] ≡ defer n δ t → Answers n (before ++ onto vs []) → Good before (turn build δ b n x vs ws)
      turned false n before vs ws w h = good (refl , trans (cong left-by now≡) (deeper n 0 δ t)) (longer n before vs _ (trans (cong found now≡) (below n 0 δ t)) h)
        where
        now≡ : Keep.opened 0 ws [] ≡ sides 0 (defer n δ t)
        now≡ = trans (Kept.opened-sides 0 ws []) (cong (sides 0) w)
      turned true  n before vs ws w h = good (refl , both-exhaustedʳ (status (search (n + 1) δ t))) (longer n before vs _ (found-all n) h)

      restarts : (n : Nat) (before vs : List A) → Answers n (before ++ onto vs []) → Good before (turn build δ true n x vs [])
      restarts n before vs h = good (refl , both-exhaustedʳ (status (search (n + 1) δ t))) (longer n before vs _ (found-all n) h)

      act-good : (o : Op) (before : List A) (s : State S A) → Good before s → Good (before ++ gives o s) (act o s)
      act-good (go q) before (state n y (keeping σ)) (good (e , w) h) =
        good (e , trans (Kept.resume-waiting q σ) w) (moved (trans (cong (before ++_) (sym (Kept.resume-answered q σ))) (cong (_++ Kept.answered (Keep.resume q σ)) (sym (++-[] before)))) h)
      act-good (go q) before (state n y (repeating σ)) (good (e , w) h) =
        good (e , trans (Repeated.resume-ending q σ) w) (moved (trans (cong (before ++_) (sym (Repeated.resume-answered q σ))) (cong (_++ Repeated.answered (Again.resume q σ)) (sym (++-[] before)))) h)
      act-good take before (state n y (keeping (Keep.state vs k ws)))   (good w h) = good w (moved (by-collect before vs (found k)) h)
      act-good take before (state n y (repeating (Again.state vs s k))) (good w h) = good w (moved (by-collect before vs (Repeated.foundᴬ k)) h)
      act-good on before s g = subst (λ us → Good us (next build δ θ s)) (sym (++-[] before)) (go-on s g)
        where
        go-on : (s : State S A) → Good before s → Good before (next build δ θ s)
        go-on (state n .x (keeping (Keep.state vs [] ws)))            (good (refl , w) h) = turned (exceeds θ ws) n before vs ws w h
        go-on (state n y (keeping (Keep.state vs (_ ∷ _) ws)))        g                   = g
        go-on (state n .x (repeating (Again.state vs exhausted [])))  (good (refl , w) h) =
          good (refl , sym (still-exhausted δ t n (sym w))) (longer n before vs [] (sym (no-band δ t n (sym w))) h)
        go-on (state n .x (repeating (Again.state vs cut [])))        (good (refl , w) h) = restarts n before vs h
        go-on (state n y (repeating (Again.state vs exhausted (_ ∷ _)))) g                = g
        go-on (state n y (repeating (Again.state vs cut (_ ∷ _))))       g                = g

    good-after : (os : List Op) (before : List A) (s : State S A) → Good before s → Good (before ++ given os s) (after os s)
    good-after []       before s g = subst (λ us → Good us s) (sym (++-[] before)) g
    good-after (o ∷ os) before s g =
      subst (λ us → Good us (after os (act o s))) (++-assoc before (gives o s) (given os (act o s))) (good-after os (before ++ gives o s) (act o s) (act-good o before s g))

    -- For any way to use the search, from the start
    module _ (n : Nat) (os : List Op) where
      now-at : State S A
      now-at = after os (start build δ n x)

      as-given : Good (given os (start build δ n x)) now-at
      as-given = good-after os [] (start build δ n x) (good (refl , ++-[] (defer n δ t)) (moved (sym (++-[] (answers (search n δ t)))) (first n)))

      -- What was given and what is due: each derivation within the limit, once
      each-once : {v : A} → v ∈ (given os (start build δ n x) ++ due now-at) ≅ Within (price {v = v} δ t) (limit now-at)
      each-once = counted (all as-given)
        where
        counted : {m : Nat} {vs : List A} {v : A} → Answers m vs → v ∈ vs ≅ Within (price {v = v} δ t) m
        counted (first m)     = affordable m δ t
        counted (more m vs h) = ∈-++ vs ∘≅ ((counted h ∘≅ turnᵇ (affordable m δ t)) ⊎≅ iso (λ z → z) (λ z → z) (λ _ → refl) (λ _ → refl)) ∘≅ turnᵇ (∈-++ (answers (search m δ t))) ∘≅ together m 0 δ t ∘≅ affordable (m + 1) δ t
          where
          turnᵇ : {B C : Set} → B ≅ C → C ≅ B
          turnᵇ f = iso (from f) (to f) (to-from f) (from-to f)

      -- When it says that it has ended, the search at this limit is exhausted.
      truly-ended : look build δ now-at ≡ ended → status (search (limit now-at) δ t) ≡ exhausted
      truly-ended = by now-at (known as-given)
        where
        by : (s : State S A) → Knows s → look build δ s ≡ ended → status (search (limit s) δ t) ≡ exhausted
        by (state m y (keeping (Keep.state vs [] [])))           (_ , w) e = trans (sym (same-status m δ t)) (cong Keep.finished (sym w))
        by (state m y (keeping (Keep.state vs [] (_ ∷ _))))      _ ()
        by (state m y (keeping (Keep.state vs (_ ∷ _) ws)))      _ ()
        by (state m y (repeating (Again.state vs exhausted []))) (_ , w) e = sym w
        by (state m y (repeating (Again.state vs cut [])))       _ ()
        by (state m y (repeating (Again.state vs exhausted (_ ∷ _)))) _ ()
        by (state m y (repeating (Again.state vs cut (_ ∷ _))))       _ ()

      -- So when it has ended, there is nothing else anywhere: every derivation is there once.
      complete : {v : A} → look build δ now-at ≡ ended → v ∈ (given os (start build δ n x) ++ due now-at) ≅ Derivation δ t v
      complete {v} e = each-once ∘≅ back (affordable (limit now-at) δ t) ∘≅ exact (limit now-at) δ t (known-end (truly-ended e))
        where
        back : {B C : Set} → B ≅ C → C ≅ B
        back f = iso (from f) (to f) (to-from f) (from-to f)
        known-end : {p : Status} → p ≡ exhausted → Exhausted p
        known-end refl = tt
