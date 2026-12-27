{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30N, CA29N's client with CA29M's two limits. The first success is searched, and
-- nothing is prepared for it. The second one pays for the keys of the second tree. From then
-- on each decision on the way is asked about once, and the answer stays with the decision. A
-- record belongs to a scope. It takes places while it is alive, and gives them back when the
-- walk leaves the scope. Work is paid for each visit and never comes back.
--
-- The walk has two parts. `early` has no keys yet, and so no record is alive. In `scoped` the
-- keys and the answers are fixed, and the two accounts and the slot of the scope go through.
-- The notes of the stream are CA29M's, so its two accounts can be read off here too.
module CA30N.Both where

open import Agda.Builtin.Nat using (_-_)
open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (Stream ; yield ; done)
open import CA13I.Keys using (known)
open import CA13I.Replay using (Trace ; trace)
open import CA20L.Priced using (Priced)
open import CA23R.Serve using (Going ; module Engine)
open import CA27M.Live using (Row ; with-way ; Slot ; waiting ; alive ; refused)
open import CA28M.Work using (Paid ; survey)
open import CA29M.Making
open import CA29M.Scoped using (Event ; found ; has-keys ; no-keys ; made ; no-place ; no-work ; released)
open import CA29N.Kept using (Answers ; ask-all ; noted-by ; begun-by)

private variable
  B C : Set

------------------------------------------------------------------------
-- 1. What is known at a place of the first tree

data Early : Set where
  untouched  : (work : Nat) → Early      -- no success yet
  one-served : (work : Nat) → Early      -- one success; nothing is prepared
  no-credit  : Early                     -- the keys were too dear, and nothing is ever prepared

data State (B : Set) (own : Decisions) : Set where
  before : Early → State B own
  ready  : (part : Tree B) (ks : List ID) → Answers own → (work free : Nat) → Slot B → State B own

-- Is it a key of the second tree? Without work and without a record nobody needs to know, and
-- a yes is always safe.
asked : Nat → Slot B → List ID → ID → Bool
asked zero    waiting     ks i = true
asked zero    refused     ks i = true
asked zero    (alive _ _) ks i = known i ks
asked (suc _) s           ks i = known i ks

-- The places of a scope's record come back when the scope ends.
release : Slot B → Nat → (Nat → Stream (Event C)) → Stream (Event C)
release waiting     free next = next free
release (alive k r) free next = yield (released k) (next (k + free))
release refused     free next = next free

------------------------------------------------------------------------
-- 2. The client, for a search that goes on at every pair

module Limited {A B C : Set} (go : Going A B C) where
  open Engine go using (afresh ; listed)

  relay : Stream C → Status → (Status → Stream (Event C)) → Stream (Event C)
  relay (yield c s) p next = yield (found c) (relay s p next)
  relay (done q)    p next = next (both p q)

  module Run (allowance n₀ : Nat) (δ : Decisions) (u : Tree B) where

    Then : Set
    Then = Status → (work free : Nat) → Slot B → Stream (Event C)

    Then-early : Decisions → Set
    Then-early own = Status → State B own → Stream (Event C)

    ordinarily : Trace A → Status → (Status → Stream (Event C)) → Stream (Event C)
    ordinarily x = relay (afresh δ u x exhausted done)

    from-record : Priced (Row B) → Trace A → Status → (Status → Stream (Event C)) → Stream (Event C)
    from-record r x = relay (listed δ r x exhausted done)

    module _ (v : Tree B) (ks : List ID) where

      if-made : Fate (Row B) → (w free : Nat) → Trace A → Status → Then → Stream (Event C)
      if-made (no-place w′)      w free x p next = yield (no-place free (w - w′)) (ordinarily x p λ q → next q w′ free refused)
      if-made (no-work free′)    w free x p next = yield (no-work (free - free′) w) (ordinarily x p λ q → next q 0 free refused)
      if-made (fits free′ w′ r) w free x p next = shareᴸ (free - free′) λ k → yield (made k (w - w′)) (from-record r x p λ q → next q w′ free′ (alive k r))

      -- The record is made with the fuel that its scope began with, so it serves the whole scope.
      serve : (own : Decisions) → Answers own → Trace A → Status → (w free : Nat) → Slot B → Then → Stream (Event C)
      serve own cs x p w       free (alive k r) next = from-record r x p λ q → next q w free (alive k r)
      serve own cs x p w       free refused     next = ordinarily x p λ q → next q w free refused
      serve own cs x p zero    free waiting     next = ordinarily x p λ q → next q 0 free waiting
      serve own cs x p (suc w) free waiting     next = if-made (make with-way free (suc w) (begun-by own cs (Trace.spare x)) 0 [] (noted-by own cs ++ δ) v) (suc w) free x p next

      scoped  : Nat → (own : Decisions) → Answers own → Decisions → Tree A → Status → (w free : Nat) → Slot B → Then → Stream (Event C)
      scopedC : Maybe Bool → Nat → (own : Decisions) → Answers own → Decisions → ID → Tree A → Tree A → Status → (w free : Nat) → Slot B → Then → Stream (Event C)
      at-key  : Bool → Nat → (own : Decisions) → Answers own → Decisions → ID → Tree A → Tree A → Status → (w free : Nat) → Slot B → Then → Stream (Event C)
      scoped n own cs ε (ret a)         p w free s next = serve own cs (trace a own n) p w free s next
      scoped n own cs ε (choice i t t′) p w free s next = scopedC (decided i ε) n own cs ε i t t′ p w free s next
      scoped n own cs ε fail            p w free s next = next p w free s
      scopedC (just false) n       own cs ε i t t′ p w free s next = scoped n own cs ε t p w free s next
      scopedC (just true)  n       own cs ε i t t′ p w free s next = scoped n own cs ε t′ p w free s next
      scopedC nothing      zero    own cs ε i t t′ p w free s next = next cut w free s
      scopedC nothing      (suc n) own cs ε i t t′ p w free s next = at-key (asked w s ks i) n own cs ε i t t′ p w free s next
      -- Another key: both sides are in the scope.
      at-key false n own cs ε i t t′ p w free s next =
        scoped n ((i , false) ∷ own) (false , cs) ((i , false) ∷ ε) t p w free s λ q w free s →
        scoped n ((i , true) ∷ own) (false , cs) ((i , true) ∷ ε) t′ q w free s next
      -- A key of the second tree: each side has a scope of its own, and the record outside stays alive.
      at-key true n own cs ε i t t′ p w free s next =
        scoped n ((i , false) ∷ own) (true , cs) ((i , false) ∷ ε) t p w free waiting λ q w free s₁ → release s₁ free λ free →
        scoped n ((i , true) ∷ own) (true , cs) ((i , true) ∷ ε) t′ q w free waiting λ q w free s₂ → release s₂ free λ free →
        next q w free s

    -- The keys are found at the second success, and the decisions so far are asked about then.
    bought-keys : (own : Decisions) → Nat → Trace A → Status → Paid (Tree B × List ID) → Then-early own → Stream (Event C)
    bought-keys own w x p (just ((v , ks) , left)) next =
      yield (has-keys (w - left)) (shareᴸ (ask-all ks own) λ cs → serve v ks own cs x p left allowance waiting λ q w free s → next q (ready v ks cs w free s))
    bought-keys own w x p nothing                  next = yield (no-keys w) (ordinarily x p λ q → next q (before no-credit))

    serve-early : (own : Decisions) → Trace A → Status → Early → Then-early own → Stream (Event C)
    serve-early own x p (untouched w)  next = ordinarily x p λ q → next q (before (one-served w))
    serve-early own x p (one-served w) next = bought-keys own w x p (survey w n₀ δ u []) next
    serve-early own x p no-credit      next = ordinarily x p λ q → next q (before no-credit)

    -- Back above a decision
    up : {i : ID} {b : Bool} {own : Decisions} → State B ((i , b) ∷ own) → (State B own → Stream (Event C)) → Stream (Event C)
    up (before e)                        next = next (before e)
    up (ready v ks (true , cs) w free s)  next = release s free λ free → next (ready v ks cs w free waiting)
    up (ready v ks (false , cs) w free s) next = next (ready v ks cs w free s)

    -- From the first side into the other one. A scope that ends gives its places back.
    across : {i : ID} {b : Bool} {own : Decisions} (b′ : Bool) → State B ((i , b) ∷ own) → (State B ((i , b′) ∷ own) → Stream (Event C)) → Stream (Event C)
    across b′ (before e)                        next = next (before e)
    across b′ (ready v ks (true , cs) w free s)  next = release s free λ free → next (ready v ks (true , cs) w free waiting)
    across b′ (ready v ks (false , cs) w free s) next = next (ready v ks (false , cs) w free s)

    from    : Nat → (own ε : Decisions) → Tree A → Status → State B own → Then-early own → Stream (Event C)
    early   : Nat → (own ε : Decisions) → Tree A → Status → Early → Then-early own → Stream (Event C)
    earlyC  : Maybe Bool → Nat → (own ε : Decisions) → ID → Tree A → Tree A → Status → Early → Then-early own → Stream (Event C)
    from n own ε t p (before e)               next = early n own ε t p e next
    from n own ε t p (ready v ks cs w free s) next = scoped v ks n own cs ε t p w free s λ q w free s → next q (ready v ks cs w free s)
    early n own ε (ret a)         p e next = serve-early own (trace a own n) p e next
    early n own ε (choice i t t′) p e next = earlyC (decided i ε) n own ε i t t′ p e next
    early n own ε fail            p e next = next p (before e)
    earlyC (just false) n       own ε i t t′ p e next = early n own ε t p e next
    earlyC (just true)  n       own ε i t t′ p e next = early n own ε t′ p e next
    earlyC nothing      zero    own ε i t t′ p e next = next cut (before e)
    earlyC nothing      (suc n) own ε i t t′ p e next =
      early n ((i , false) ∷ own) ((i , false) ∷ ε) t p e λ q st → across true st λ st →
      from n ((i , true) ∷ own) ((i , true) ∷ ε) t′ q st λ q st → up st (next q)

    -- At the end the last record gives its places back.
    finish : Then-early []
    finish p (before e)              = done p
    finish p (ready _ _ _ _ free s) = release s free λ _ → done p

    run-from : State B [] → Tree A → Stream (Event C)
    run-from st t = from n₀ [] δ t exhausted st finish

  limited : (allowance budget n : Nat) → Decisions → Tree A → Tree B → Stream (Event C)
  limited allowance budget n δ t u = Run.run-from allowance n δ u (before (untouched budget)) t
