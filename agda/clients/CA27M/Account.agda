{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27M, the places are never lost and never lent twice. At every point of the stream the
-- entries of the live records and the free places are together the allowance. A record that is given up had filled
-- just the free places. At the end no record is alive.
module CA27M.Account where

open import Agda.Builtin.Nat using (_-_)
open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import CA13A.Stream using (Stream ; yield ; done)
open import CA13I.Keys using (known)
open import CA13I.Replay using (Trace ; trace)
open import CA20L.Priced
open import CA22J.Flow using (walk-on ; walk-onC)
open import CA22K.Condition using (trimmed)
open import CA22K.Tests using (distinct)
open import CA24N.Reuse using (module Products)
open import CA27M.Live
open import CA27M.Room

private variable
  A B C : Set

------------------------------------------------------------------------
-- The balance, read off the stream. Every split of a number is given, so nothing is cut off at 0.

Kept : (live free : Nat) → Stream (Event C) → Set
Kept live free (yield (found _) s)    = Kept live free s
Kept live free (yield (made k) s)     = Σ Nat λ left → (k + left ≡ free) × Kept (k + live) left s
Kept live free (yield (given-up k) s) = (k ≡ free) × Kept live free s
Kept live free (yield (released k) s) = Σ Nat λ rest → (k + rest ≡ live) × Kept rest (k + free) s
Kept live free (done _)               = live ≡ 0

------------------------------------------------------------------------
-- What a reader can add up, for the measured program too. The highest number of entries that exist
-- at one time counts those of a record that is given up. All that were made counts them as well.

bigger : Nat → Nat → Nat
bigger zero    b       = b
bigger (suc a) zero    = suc a
bigger (suc a) (suc b) = suc (bigger a b)

highest : Nat → Stream (Event C) → Nat
highest live (yield (found _) s)    = highest live s
highest live (yield (made k) s)     = highest (k + live) s
highest live (yield (given-up k) s) = bigger (k + live) (highest live s)
highest live (yield (released k) s) = bigger live (highest (live - k) s)
highest live (done _)               = live

all-made : Stream (Event C) → Nat
all-made (yield (found _) s)    = all-made s
all-made (yield (made k) s)     = k + all-made s
all-made (yield (given-up k) s) = k + all-made s
all-made (yield (released _) s) = all-made s
all-made (done _)               = 0

private
  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

  +-comm : (a b : Nat) → a + b ≡ b + a
  +-comm zero    zero    = refl
  +-comm zero    (suc b) = cong suc (+-comm zero b)
  +-comm (suc a) b       = trans (cong suc (+-comm a b)) (sym (+-suc b a))

  less-sum : (a b : Nat) → a ≤ a + b
  less-sum zero    b = tt
  less-sum (suc a) b = less-sum a b

  bigger-least : (a b c : Nat) → a ≤ c → b ≤ c → bigger a b ≤ c
  bigger-least zero    b       c       p q = q
  bigger-least (suc a) zero    c       p q = p
  bigger-least (suc a) (suc b) (suc c) p q = bigger-least a b c p q

  minus-first : (k rest : Nat) → (k + rest) - k ≡ rest
  minus-first zero    rest = refl
  minus-first (suc k) rest = minus-first k rest

  moved : (k live left : Nat) → (k + live) + left ≡ live + (k + left)
  moved k live left = trans (cong (_+ left) (+-comm k live)) (+-assoc live k left)

-- If the places are kept, there are never more entries than the live ones and the free places.
kept-highest : (live free : Nat) (s : Stream (Event C)) → Kept live free s → highest live s ≤ live + free
kept-highest live free (yield (found _) s)    e              = kept-highest live free s e
kept-highest live free (yield (made k) s)     (left , p , e) = subst (highest (k + live) s ≤_) (trans (moved k live left) (cong (live +_) p)) (kept-highest (k + live) left s e)
kept-highest live free (yield (given-up k) s) (p , e)        = bigger-least (k + live) (highest live s) (live + free)
  (subst (λ x → k + live ≤ live + x) p (subst (k + live ≤_) (+-comm k live) (≤-refl (k + live)))) (kept-highest live free s e)
kept-highest live free (yield (released k) s) (rest , p , e) = bigger-least live (highest (live - k) s) (live + free) (less-sum live free)
  (subst (λ l → highest (l - k) s ≤ l + free) p (subst (λ r → highest r s ≤ (k + rest) + free) (sym (minus-first k rest))
    (subst (highest rest s ≤_) (sym (moved k rest free)) (kept-highest rest (k + free) s e))))
kept-highest live free (done _)               e              = less-sum live free

------------------------------------------------------------------------
-- The product keeps them.

module _ {A B : Set} (early : Bool) (relevant : ID → Bool) (δ : Decisions) (u : Tree B) where
  open Run {A} {B} early relevant δ u

  places : Slot B → Nat
  places waiting     = 0
  places (alive k _) = k
  places refused     = 0

  private
    found-only : (cs : List (Trace (A × B))) (p : Status) (next : Ending (Trace (A × B))) {live free : Nat} → ((q : Status) → Kept live free (next q)) → Kept live free (emit cs p next)
    found-only []       p next e = e p
    found-only (_ ∷ cs) p next e = found-only cs p next e

    searched  : (v : Tree B) (n : Nat) (own ε : Decisions) (a : A) (p : Status) (next : Ending (Trace (A × B))) {live free : Nat} → ((q : Status) → Kept live free (next q))
              → Kept live free (walk-on (λ m own b q later → yield (found (trace (a , b) own m)) (later q)) n own ε v p next)
    searchedC : (d : Maybe Bool) (n : Nat) (own ε : Decisions) (a : A) (i : ID) (l r : Tree B) (p : Status) (next : Ending (Trace (A × B))) {live free : Nat} → ((q : Status) → Kept live free (next q))
              → Kept live free (walk-onC (λ m own b q later → yield (found (trace (a , b) own m)) (later q)) d n own ε i l r p next)
    searched (ret b)        n own ε a p next e = e p
    searched (choice i l r) n own ε a p next e = searchedC (decided i ε) n own ε a i l r p next e
    searched fail           n own ε a p next e = e p
    searchedC (just false) n       own ε a i l r p next e = searched l n own ε a p next e
    searchedC (just true)  n       own ε a i l r p next e = searched r n own ε a p next e
    searchedC nothing      zero    own ε a i l r p next e = e cut
    searchedC nothing      (suc n) own ε a i l r p next e = searched l n _ _ a p _ (λ q → searched r n _ _ a q next e)

    -- What may come next: `rest` are the entries of the records outside.
    Goes-on : (rest total : Nat) → Then → Set
    Goes-on rest total next = (q : Status) (free : Nat) (s : Slot B) → places s + free ≡ total → Kept (places s + rest) free (next q free s)

    released-all : (s : Slot B) (free rest : Nat) (next : Nat → Stream Event′) → Kept rest (places s + free) (next (places s + free)) → Kept (places s + rest) free (release s free next)
    released-all waiting     free rest next e = e
    released-all (alive k r) free rest next e = rest , refl , e
    released-all refused     free rest next e = e

  answer-keeps : (last : Bool) (s : Slot B) (limit n free rest : Nat) (own rel ε : Decisions) (a : A) (p : Status) (next : Then) → Goes-on rest (places s + free) next
               → Kept (places s + rest) free (at-answer last s limit n free own rel ε a p next)
  answer-keeps last  (alive k r) limit n free rest own rel ε a p next e = found-only (answers (select (as-trace own a) n r)) p _ (λ q → e _ free (alive k r) refl)
  answer-keeps last  refused     limit n free rest own rel ε a p next e = searched u n own ε a p _ (λ q → e q free refused refl)
  answer-keeps true  waiting     limit n free rest own rel ε a p next e = searched u n own ε a p _ (λ q → e q free waiting refl)
  answer-keeps false waiting     limit n free rest own rel ε a p next e = subst (λ F → Kept rest free (if-fits F n free own ε a p next)) (sym (fill-right with-way free limit 0 [] (rel ++ δ) u))
    (by (limited free R) (limited-fits free R))
    where
    R = gather with-way limit 0 [] (rel ++ δ) u
    by : (F : Filled (Row B)) → Fits-in free R F → Kept rest free (if-fits F n free own ε a p next)
    by full          _       = refl , searched u n own ε a p _ (λ q → e q free refused refl)
    by (fits left r) (_ , t) = left , t , found-only (answers (select (as-trace own a) n r)) p _ (λ q → e _ left (alive (free - left) r) t)

  within-keeps  : (last : Bool) (s : Slot B) (limit n free rest : Nat) (own rel ε : Decisions) (t : Tree A) (p : Status) (next : Then) → Goes-on rest (places s + free) next
                → Kept (places s + rest) free (within last s limit n free own rel ε t p next)
  within-keepsC : (d : Maybe Bool) (last : Bool) (s : Slot B) (limit n free rest : Nat) (own rel ε : Decisions) (i : ID) (t t′ : Tree A) (p : Status) (next : Then) → Goes-on rest (places s + free) next
                → Kept (places s + rest) free (withinC d last s limit n free own rel ε i t t′ p next)
  key-keeps     : (c : Bool) (last : Bool) (s : Slot B) (limit n free rest : Nat) (own rel ε : Decisions) (i : ID) (t t′ : Tree A) (p : Status) (next : Then) → Goes-on rest (places s + free) next
                → Kept (places s + rest) free (at-key c last s limit n free own rel ε i t t′ p next)
  scope-keeps   : (n free rest : Nat) (own rel ε : Decisions) (t : Tree A) (p : Status) (next : Status → Nat → Stream Event′) → ((q : Status) → Kept rest free (next q free))
                → Kept rest free (scope n free own rel ε t p next)
  within-keeps last s limit n free rest own rel ε (ret a)         p next e = answer-keeps last s limit n free rest own rel ε a p next e
  within-keeps last s limit n free rest own rel ε (choice i t t′) p next e = within-keepsC (decided i ε) last s limit n free rest own rel ε i t t′ p next e
  within-keeps last s limit n free rest own rel ε fail            p next e = e p free s refl
  within-keepsC (just false) last s limit n       free rest own rel ε i t t′ p next e = within-keeps last s limit n free rest own rel ε t p next e
  within-keepsC (just true)  last s limit n       free rest own rel ε i t t′ p next e = within-keeps last s limit n free rest own rel ε t′ p next e
  within-keepsC nothing      last s limit zero    free rest own rel ε i t t′ p next e = e cut free s refl
  within-keepsC nothing      last s limit (suc n) free rest own rel ε i t t′ p next e = key-keeps (relevant i) last s limit n free rest own rel ε i t t′ p next e
  key-keeps false last s limit n free rest own rel ε i t t′ p next e = within-keeps false s limit n free rest _ rel _ t p _ λ q free₁ s₁ same →
    within-keeps last s₁ limit n free₁ rest _ rel _ t′ q next λ q free₂ s₂ same₂ → e q free₂ s₂ (trans same₂ same)
  key-keeps true true s limit n free rest own rel ε i t t′ p next e = released-all s free rest _
    (scope-keeps n (places s + free) rest _ _ _ t p _ λ q → scope-keeps n (places s + free) rest _ _ _ t′ q _ λ q → e q (places s + free) waiting refl)
  key-keeps true false s limit n free rest own rel ε i t t′ p next e =
    scope-keeps n free (places s + rest) _ _ _ t p _ λ q → scope-keeps n free (places s + rest) _ _ _ t′ q _ λ q → e q free s refl
  scope-keeps n free rest own rel ε t p next e = within-keeps early waiting n n free rest own rel ε t p _ λ q free₁ s₁ same →
    released-all s₁ free₁ rest (next q) (subst (λ f → Kept rest f (next q f)) (sym same) (e q))

------------------------------------------------------------------------
-- For all trees, fuel, decisions and allowances

module _ {A B : Set} (early : Bool) (allowance n : Nat) (δ : Decisions) (t : Tree A) (u : Tree B) where

  live-kept : Kept 0 allowance (events early allowance n δ t u)
  live-kept = scope-keeps early (λ i → known i (distinct (trimmed n δ u))) δ (trimmed n δ u) n allowance 0 [] [] δ t exhausted (λ q _ → done q) (λ q → refl)

  -- However the records lie in each other, and with those that are given up
  live-bounded : highest 0 (events early allowance n δ t u) ≤ allowance
  live-bounded = kept-highest 0 allowance (events early allowance n δ t u) live-kept
