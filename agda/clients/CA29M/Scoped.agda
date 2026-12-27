{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29M, CA27M's scoped product with two limits for a whole call: places for the entries of
-- all records that are alive together, and work for the nodes that are visited while keys are found and
-- records are made. Places go back when a scope ends or a record is given up. Work never
-- goes back. The two go through the walk as two numbers. The stream tells what is taken from each.
module CA29M.Scoped where

open import Agda.Builtin.Nat using (_-_)
open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (Stream ; yield ; done)
open import CA13I.Keys using (known)
open import CA13I.Replay using (Trace ; trace)
open import CA20L.Priced using (Priced ; select)
open import CA22J.Flow using (walk-on)
open import CA24N.Reuse using (everything)
open import CA27M.Live using (Row ; with-way ; as-trace ; Slot ; waiting ; alive ; refused)
open import CA28M.Work using (Paid ; survey)
open import CA29M.Making

private variable
  A B C : Set

------------------------------------------------------------------------
-- What the stream says. The last number is always the visits that were paid.

data Event (C : Set) : Set where
  found    : C → Event C             -- a pair
  has-keys : Nat → Event C           -- the keys of the second tree are known
  no-keys  : Nat → Event C           -- the work was all spent before they were
  made     : Nat → Nat → Event C     -- a record with that many entries, from now on alive
  no-place : Nat → Nat → Event C     -- a record that filled that many places, all that were free, and needed more
  no-work  : Nat → Nat → Event C     -- a record that had filled that many places when the work was all spent
  released : Nat → Event C           -- a record with that many entries is alive no longer

Ending : Set → Set
Ending C = Status → Stream (Event C)

only : Stream (Event C) → Stream C
only (yield (found c) s)      = yield c (only s)
only (yield (has-keys _) s)       = only s
only (yield (no-keys _) s)    = only s
only (yield (made _ _) s)     = only s
only (yield (no-place _ _) s) = only s
only (yield (no-work _ _) s)  = only s
only (yield (released _) s)   = only s
only (done p)                 = done p

emit : List C → Status → Ending C → Stream (Event C)
emit []       p next = next p
emit (c ∷ cs) p next = yield (found c) (emit cs p next)

------------------------------------------------------------------------
-- The product. `free` are the free places, and `w` is the work that is left.

module Run {A B : Set} (early : Bool) (relevant : ID → Bool) (δ : Decisions) (u : Tree B) where

  Event′ : Set
  Event′ = Event (Trace (A × B))

  Then After-scope : Set
  Then        = Status → (free w : Nat) → Slot B → Stream Event′
  After-scope = Status → (free w : Nat) → Stream Event′

  from-record : Priced (Row B) → Nat → Decisions → A → Status → Ending (Trace (A × B)) → Stream Event′
  from-record r n own a p next = shareᴸ (select (as-trace own a) n r) λ o → emit (answers o) p λ q → next (both q (status o))

  by-search : Nat → (own ε : Decisions) → A → Status → Ending (Trace (A × B)) → Stream Event′
  by-search n own ε a p next = walk-on (λ m own b q later → yield (found (trace (a , b) own m)) (later q)) n own ε u p next

  release : Slot B → Nat → (Nat → Stream Event′) → Stream Event′
  release waiting     free next = next free
  release (alive k r) free next = yield (released k) (next (k + free))
  release refused     free next = next free

  -- `last` says that no other success can ask for the scope's record. As in CA27M such a record
  -- isn't made. Without work nothing is begun.
  at-answer : Bool → Slot B → (limit n free w : Nat) → (own rel ε : Decisions) → A → Status → Then → Stream Event′
  if-made   : Fate (Row B) → (n free w : Nat) → (own ε : Decisions) → A → Status → Then → Stream Event′
  at-answer last  (alive k r) limit n free w       own rel ε a p next = from-record r n own a p λ q → next q free w (alive k r)
  at-answer last  refused     limit n free w       own rel ε a p next = by-search n own ε a p λ q → next q free w refused
  at-answer true  waiting     limit n free w       own rel ε a p next = by-search n own ε a p λ q → next q free w waiting
  at-answer false waiting     limit n free zero    own rel ε a p next = by-search n own ε a p λ q → next q free zero waiting
  at-answer false waiting     limit n free (suc w) own rel ε a p next = if-made (make with-way free (suc w) limit 0 [] (rel ++ δ) u) n free (suc w) own ε a p next
  if-made (no-place w′)      n free w own ε a p next = yield (no-place free (w - w′)) (by-search n own ε a p λ q → next q free w′ refused)
  if-made (no-work free′)    n free w own ε a p next = yield (no-work (free - free′) w) (by-search n own ε a p λ q → next q free 0 refused)
  if-made (fits free′ w′ r) n free w own ε a p next = shareᴸ (free - free′) λ k → yield (made k (w - w′)) (from-record r n own a p λ q → next q free′ w′ (alive k r))

  -- A scope that isn't asked again gives its places back before another one begins.
  before-scope : Bool → Slot B → Nat → (Nat → Slot B → Stream Event′) → Stream Event′
  before-scope true  s free next = release s free λ free → next free waiting
  before-scope false s free next = next free s

  within  : (last : Bool) (s : Slot B) (limit n free w : Nat) (own rel ε : Decisions) → Tree A → Status → Then → Stream Event′
  withinC : Maybe Bool → (last : Bool) (s : Slot B) (limit n free w : Nat) (own rel ε : Decisions) → ID → Tree A → Tree A → Status → Then → Stream Event′
  at-key  : Bool → (last : Bool) (s : Slot B) (limit n free w : Nat) (own rel ε : Decisions) → ID → Tree A → Tree A → Status → Then → Stream Event′
  scope   : (n free w : Nat) (own rel ε : Decisions) → Tree A → Status → After-scope → Stream Event′
  within last s limit n free w own rel ε (ret a)         p next = at-answer last s limit n free w own rel ε a p next
  within last s limit n free w own rel ε (choice i t t′) p next = withinC (decided i ε) last s limit n free w own rel ε i t t′ p next
  within last s limit n free w own rel ε fail            p next = next p free w s
  withinC (just false) last s limit n       free w own rel ε i t t′ p next = within last s limit n free w own rel ε t p next
  withinC (just true)  last s limit n       free w own rel ε i t t′ p next = within last s limit n free w own rel ε t′ p next
  withinC nothing      last s limit zero    free w own rel ε i t t′ p next = next cut free w s
  withinC nothing      last s limit (suc n) free w own rel ε i t t′ p next = at-key (relevant i) last s limit n free w own rel ε i t t′ p next
  -- Not a key of the second tree: both sides are in the scope. The left one is never the last.
  at-key false last s limit n free w own rel ε i t t′ p next =
    within false s limit n free w ((i , false) ∷ own) rel ((i , false) ∷ ε) t p λ q free w s →
    within last s limit n free w ((i , true) ∷ own) rel ((i , true) ∷ ε) t′ q next
  -- A key of the second tree: each side has a scope of its own.
  at-key true last s limit n free w own rel ε i t t′ p next =
    before-scope last s free λ free s →
    scope n free w ((i , false) ∷ own) ((i , false) ∷ rel) ((i , false) ∷ ε) t p λ q free w →
    scope n free w ((i , true) ∷ own) ((i , true) ∷ rel) ((i , true) ∷ ε) t′ q λ q free w → next q free w s
  scope n free w own rel ε t p next = within early waiting n n free w own rel ε t p λ q free w s → release s free λ free → next q free w

------------------------------------------------------------------------
-- A whole call. The keys are paid for first. If the work ends there, every key is taken for one
-- of the second tree. That is right too (CA24N), and nothing is made, since there is no work left.

module _ {A B : Set} (early : Bool) (allowance budget n : Nat) (δ : Decisions) (t : Tree A) (u : Tree B) where

  with-keys : Paid (Tree B × List ID) → Stream (Event (Trace (A × B)))
  with-keys (just ((v , ks) , w)) = yield (has-keys (budget - w)) (Run.scope early (λ i → known i ks) δ v n allowance w [] [] δ t exhausted λ q _ _ → done q)
  with-keys nothing               = yield (no-keys budget) (Run.scope early everything δ u n allowance 0 [] [] δ t exhausted λ q _ _ → done q)

  events : Stream (Event (Trace (A × B)))
  events = with-keys (survey budget n δ u [])
