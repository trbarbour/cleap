{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29M, both accounts are kept, at every point of the stream and for all inputs. A record
-- that is given up gives its places back and not its work. So there are never more entries at one time
-- than places, and never more visits in a call than the budget.
module CA29M.Balance where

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
open import CA24N.Reuse using (everything)
open import CA27M.Account using (bigger)
open import CA27M.Live using (Row ; with-way ; as-trace ; Slot ; waiting ; alive ; refused)
open import CA28M.Work using (survey ; survey-bought ; visits ; collected) renaming (Bought to Surveyed)
open import CA29M.Making
open import CA29M.MakingRight
open import CA29M.Scoped
open import CA29M.Tally

private variable
  A B C : Set

private
  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  +-0 : (a : Nat) → a + 0 ≡ a
  +-0 zero    = refl
  +-0 (suc a) = cong suc (+-0 a)

  +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

  +-comm : (a b : Nat) → a + b ≡ b + a
  +-comm zero    b = sym (+-0 b)
  +-comm (suc a) b = trans (cong suc (+-comm a b)) (sym (+-suc b a))

  -- What is written down as taken is what was taken.
  minus-last : (a b : Nat) → (a + b) - b ≡ a
  minus-last a zero    = trans (minus-0 (a + 0)) (+-0 a)
    where
    minus-0 : (a : Nat) → a - 0 ≡ a
    minus-0 zero    = refl
    minus-0 (suc a) = refl
  minus-last a (suc b) = trans (cong (_- suc b) (+-suc a b)) (minus-last a b)

  minus-first : (a b : Nat) → (a + b) - a ≡ b
  minus-first zero    b = refl
  minus-first (suc a) b = minus-first a b

  taken : (k rest : Nat) {all : Nat} → k + rest ≡ all → (all - rest) + rest ≡ all
  taken k rest refl = cong (_+ rest) (minus-last k rest)

  less-sum : (a b : Nat) → a ≤ a + b
  less-sum zero    b = tt
  less-sum (suc a) b = less-sum a b

  beyond : (a b c : Nat) → b ≤ c → a + b ≤ a + c
  beyond zero    b c p = p
  beyond (suc a) b c p = beyond a b c p

  bigger-least : (a b c : Nat) → a ≤ c → b ≤ c → bigger a b ≤ c
  bigger-least zero    b       c       p q = q
  bigger-least (suc a) zero    c       p q = p
  bigger-least (suc a) (suc b) (suc c) p q = bigger-least a b c p q

  moved : (k live rest : Nat) → (k + live) + rest ≡ live + (k + rest)
  moved k live rest = trans (cong (_+ rest) (+-comm k live)) (+-assoc live k rest)

  -- Entries of a record that is given up, beside the live ones
  beside-live : (k live free rest : Nat) → k + rest ≡ free → k + live ≤ live + free
  beside-live k live free rest e = subst (k + live ≤_) (trans (moved k live rest) (cong (live +_) e)) (less-sum (k + live) rest)

------------------------------------------------------------------------
-- 1. What a kept balance means

kept-highest : (live free w : Nat) (s : Stream (Event C)) → Kept live free w s → highest live s ≤ live + free
kept-highest live free w (yield (found _) s)      e                      = kept-highest live free w s e
kept-highest live free w (yield (has-keys _) s)       (w′ , _ , e)           = kept-highest live free w′ s e
kept-highest live free w (yield (no-keys _) s)    (_ , e)                = kept-highest live free 0 s e
kept-highest live free w (yield (made k _) s)     (free′ , w′ , p , _ , e) = subst (highest (k + live) s ≤_) (trans (moved k live free′) (cong (live +_) p)) (kept-highest (k + live) free′ w′ s e)
kept-highest live free w (yield (no-place k _) s) (w′ , p , _ , e)       = bigger-least (k + live) (highest live s) (live + free) (beside-live k live free 0 (trans (+-0 k) p)) (kept-highest live free w′ s e)
kept-highest live free w (yield (no-work k _) s)  (free′ , p , _ , e)    = bigger-least (k + live) (highest live s) (live + free) (beside-live k live free free′ p) (kept-highest live free 0 s e)
kept-highest live free w (yield (released k) s)   (rest , p , e)         = bigger-least live (highest (live - k) s) (live + free) (less-sum live free)
  (subst (λ l → highest (l - k) s ≤ l + free) p (subst (λ r → highest r s ≤ (k + rest) + free) (sym (minus-first k rest))
    (subst (highest rest s ≤_) (sym (moved k rest free)) (kept-highest rest (k + free) w s e))))
kept-highest live free w (done _)                 e                      = less-sum live free

private
  -- One payment and all later ones
  pays : (c w′ w x : Nat) → c + w′ ≡ w → x ≤ w′ → c + x ≤ w
  pays c w′ w x e p = subst (c + x ≤_) e (beyond c x w′ p)

kept-spent : (live free w : Nat) (s : Stream (Event C)) → Kept live free w s → spent s ≤ w
kept-spent live free w (yield (found _) s)      e                        = kept-spent live free w s e
kept-spent live free w (yield (has-keys c) s)       (w′ , q , e)             = pays c w′ w (spent s) q (kept-spent live free w′ s e)
kept-spent live free w (yield (no-keys c) s)    (q , e)                  = pays c 0 w (spent s) (trans (+-0 c) q) (kept-spent live free 0 s e)
kept-spent live free w (yield (made k c) s)     (free′ , w′ , _ , q , e) = pays c w′ w (spent s) q (kept-spent (k + live) free′ w′ s e)
kept-spent live free w (yield (no-place _ c) s) (w′ , _ , q , e)         = pays c w′ w (spent s) q (kept-spent live free w′ s e)
kept-spent live free w (yield (no-work _ c) s)  (_ , _ , q , e)          = pays c 0 w (spent s) (trans (+-0 c) q) (kept-spent live free 0 s e)
kept-spent live free w (yield (released k) s)   (rest , _ , e)           = kept-spent rest (k + free) w s e
kept-spent live free w (done _)                 e                        = tt

private
  ≤-trans : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
  ≤-trans zero    b       c       p q = tt
  ≤-trans (suc a) (suc b) (suc c) p q = ≤-trans a b c p q

first-in-all : (s : Stream (Event C)) → spent-first s ≤ spent s
first-in-all (yield (found _) s)      = tt
first-in-all (yield (has-keys c) s)       = beyond c _ _ (first-in-all s)
first-in-all (yield (no-keys c) s)    = beyond c _ _ (first-in-all s)
first-in-all (yield (made _ c) s)     = beyond c _ _ (first-in-all s)
first-in-all (yield (no-place _ c) s) = beyond c _ _ (first-in-all s)
first-in-all (yield (no-work _ c) s)  = beyond c _ _ (first-in-all s)
first-in-all (yield (released _) s)   = first-in-all s
first-in-all (done _)                 = tt

------------------------------------------------------------------------
-- 2. The product keeps it.

module _ {A B : Set} (early : Bool) (relevant : ID → Bool) (δ : Decisions) (u : Tree B) where
  open Run {A} {B} early relevant δ u

  places : Slot B → Nat
  places waiting     = 0
  places (alive k _) = k
  places refused     = 0

  private
    found-only : (cs : List (Trace (A × B))) (p : Status) (next : Ending (Trace (A × B))) {live free w : Nat} → ((q : Status) → Kept live free w (next q)) → Kept live free w (emit cs p next)
    found-only []       p next e = e p
    found-only (_ ∷ cs) p next e = found-only cs p next e

    searched  : (v : Tree B) (n : Nat) (own ε : Decisions) (a : A) (p : Status) (next : Ending (Trace (A × B))) {live free w : Nat} → ((q : Status) → Kept live free w (next q))
              → Kept live free w (walk-on (λ m own b q later → yield (found (trace (a , b) own m)) (later q)) n own ε v p next)
    searchedC : (d : Maybe Bool) (n : Nat) (own ε : Decisions) (a : A) (i : ID) (l r : Tree B) (p : Status) (next : Ending (Trace (A × B))) {live free w : Nat} → ((q : Status) → Kept live free w (next q))
              → Kept live free w (walk-onC (λ m own b q later → yield (found (trace (a , b) own m)) (later q)) d n own ε i l r p next)
    searched (ret b)        n own ε a p next e = e p
    searched (choice i l r) n own ε a p next e = searchedC (decided i ε) n own ε a i l r p next e
    searched fail           n own ε a p next e = e p
    searchedC (just false) n       own ε a i l r p next e = searched l n own ε a p next e
    searchedC (just true)  n       own ε a i l r p next e = searched r n own ε a p next e
    searchedC nothing      zero    own ε a i l r p next e = e cut
    searchedC nothing      (suc n) own ε a i l r p next e = searched l n _ _ a p _ (λ q → searched r n _ _ a q next e)

    -- What may come next, whatever work is left: `rest` are the entries of the records outside.
    Goes-on : (rest total : Nat) → Then → Set
    Goes-on rest total next = (q : Status) (free w : Nat) (s : Slot B) → places s + free ≡ total → Kept (places s + rest) free w (next q free w s)

    After : (rest free : Nat) → After-scope → Set
    After rest free next = (q : Status) (w : Nat) → Kept rest free w (next q free w)

    released-all : (s : Slot B) (free rest w : Nat) (next : Nat → Stream Event′) → Kept rest (places s + free) w (next (places s + free)) → Kept (places s + rest) free w (release s free next)
    released-all waiting     free rest w next e = e
    released-all (alive k r) free rest w next e = rest , refl , e
    released-all refused     free rest w next e = e

  answer-keeps : (last : Bool) (s : Slot B) (limit n free w rest : Nat) (own rel ε : Decisions) (a : A) (p : Status) (next : Then) → Goes-on rest (places s + free) next
               → Kept (places s + rest) free w (at-answer last s limit n free w own rel ε a p next)
  answer-keeps last  (alive k r) limit n free w       rest own rel ε a p next e = found-only (answers (select (as-trace own a) n r)) p _ (λ q → e _ free w (alive k r) refl)
  answer-keeps last  refused     limit n free w       rest own rel ε a p next e = searched u n own ε a p _ (λ q → e q free w refused refl)
  answer-keeps true  waiting     limit n free w       rest own rel ε a p next e = searched u n own ε a p _ (λ q → e q free w waiting refl)
  answer-keeps false waiting     limit n free zero    rest own rel ε a p next e = searched u n own ε a p _ (λ q → e q free 0 waiting refl)
  answer-keeps false waiting     limit n free (suc w) rest own rel ε a p next e =
    by (make with-way free (suc w) limit 0 [] (rel ++ δ) u) (make-bought with-way free (suc w) limit 0 [] (rel ++ δ) u)
    where
    k = entries (gather with-way limit 0 [] (rel ++ δ) u)
    c = visits limit (rel ++ δ) u
    by : (F : Fate (Row B)) → Bought free (suc w) (gather with-way limit 0 [] (rel ++ δ) u) c F → Kept rest free (suc w) (if-made F n free (suc w) own ε a p next)
    by (no-place w′)     (_ , c , q , _) = w′ , refl , taken c w′ q , searched u n own ε a p _ (λ q → e q free w′ refused refl)
    by (no-work free′)   (_ , k , q , _) = free′ , taken k free′ q , refl , searched u n own ε a p _ (λ q → e q free 0 refused refl)
    by (fits free′ w′ r) (_ , q , q′)    = free′ , w′ , taken k free′ q , taken c w′ q′ , found-only (answers (select (as-trace own a) n r)) p _ (λ _ → e _ free′ w′ (alive (free - free′) r) (taken k free′ q))

  within-keeps  : (last : Bool) (s : Slot B) (limit n free w rest : Nat) (own rel ε : Decisions) (t : Tree A) (p : Status) (next : Then) → Goes-on rest (places s + free) next
                → Kept (places s + rest) free w (within last s limit n free w own rel ε t p next)
  within-keepsC : (d : Maybe Bool) (last : Bool) (s : Slot B) (limit n free w rest : Nat) (own rel ε : Decisions) (i : ID) (t t′ : Tree A) (p : Status) (next : Then) → Goes-on rest (places s + free) next
                → Kept (places s + rest) free w (withinC d last s limit n free w own rel ε i t t′ p next)
  key-keeps     : (c : Bool) (last : Bool) (s : Slot B) (limit n free w rest : Nat) (own rel ε : Decisions) (i : ID) (t t′ : Tree A) (p : Status) (next : Then) → Goes-on rest (places s + free) next
                → Kept (places s + rest) free w (at-key c last s limit n free w own rel ε i t t′ p next)
  scope-keeps   : (n free w rest : Nat) (own rel ε : Decisions) (t : Tree A) (p : Status) (next : After-scope) → After rest free next
                → Kept rest free w (scope n free w own rel ε t p next)
  within-keeps last s limit n free w rest own rel ε (ret a)         p next e = answer-keeps last s limit n free w rest own rel ε a p next e
  within-keeps last s limit n free w rest own rel ε (choice i t t′) p next e = within-keepsC (decided i ε) last s limit n free w rest own rel ε i t t′ p next e
  within-keeps last s limit n free w rest own rel ε fail            p next e = e p free w s refl
  within-keepsC (just false) last s limit n       free w rest own rel ε i t t′ p next e = within-keeps last s limit n free w rest own rel ε t p next e
  within-keepsC (just true)  last s limit n       free w rest own rel ε i t t′ p next e = within-keeps last s limit n free w rest own rel ε t′ p next e
  within-keepsC nothing      last s limit zero    free w rest own rel ε i t t′ p next e = e cut free w s refl
  within-keepsC nothing      last s limit (suc n) free w rest own rel ε i t t′ p next e = key-keeps (relevant i) last s limit n free w rest own rel ε i t t′ p next e
  key-keeps false last s limit n free w rest own rel ε i t t′ p next e = within-keeps false s limit n free w rest _ rel _ t p _ λ q free₁ w₁ s₁ same →
    within-keeps last s₁ limit n free₁ w₁ rest _ rel _ t′ q next λ q free₂ w₂ s₂ same₂ → e q free₂ w₂ s₂ (trans same₂ same)
  key-keeps true true s limit n free w rest own rel ε i t t′ p next e = released-all s free rest w _
    (scope-keeps n (places s + free) w rest _ _ _ t p _ λ q w₁ → scope-keeps n (places s + free) w₁ rest _ _ _ t′ q _ λ q w₂ → e q (places s + free) w₂ waiting refl)
  key-keeps true false s limit n free w rest own rel ε i t t′ p next e =
    scope-keeps n free w (places s + rest) _ _ _ t p _ λ q w₁ → scope-keeps n free w₁ (places s + rest) _ _ _ t′ q _ λ q w₂ → e q free w₂ s refl
  scope-keeps n free w rest own rel ε t p next e = within-keeps early waiting n n free w rest own rel ε t p _ λ q free₁ w₁ s₁ same →
    released-all s₁ free₁ rest w₁ (λ free → next q free w₁) (subst (λ f → Kept rest f w₁ (next q f w₁)) (sym same) (e q w₁))

------------------------------------------------------------------------
-- For all trees, fuel, decisions, allowances and budgets

module _ {A B : Set} (early : Bool) (allowance budget n : Nat) (δ : Decisions) (t : Tree A) (u : Tree B) where

  both-kept : Kept 0 allowance budget (events early allowance budget n δ t u)
  both-kept = by (survey-bought budget n δ u [])
    where
    v = trimmed n δ u
    by : Surveyed (survey budget n δ u []) budget (v , collected v []) (visits n δ u) → Kept 0 allowance budget (events early allowance budget n δ t u)
    by (inl (w , q , s)) = subst (λ o → Kept 0 allowance budget (with-keys early allowance budget n δ t u o)) (sym q)
      (w , taken (visits n δ u) w s , scope-keeps early (λ i → known i (collected v [])) δ v n allowance w 0 [] [] δ t exhausted (λ q _ _ → done q) (λ q w → refl))
    by (inr (q , _))     = subst (λ o → Kept 0 allowance budget (with-keys early allowance budget n δ t u o)) (sym q)
      (refl , scope-keeps early everything δ u n allowance 0 0 [] [] δ t exhausted (λ q _ _ → done q) (λ q w → refl))

  entries-bounded : highest 0 (events early allowance budget n δ t u) ≤ allowance
  entries-bounded = kept-highest 0 allowance budget (events early allowance budget n δ t u) both-kept

  work-bounded : spent (events early allowance budget n δ t u) ≤ budget
  work-bounded = kept-spent 0 allowance budget (events early allowance budget n δ t u) both-kept

  -- So the budget bounds the preparation before the first pair as well.
  first-bounded : spent-first (events early allowance budget n δ t u) ≤ budget
  first-bounded = ≤-trans (spent-first s) (spent s) budget (first-in-all s) work-bounded
    where s = events early allowance budget n δ t u
