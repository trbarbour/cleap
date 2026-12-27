{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28M, CA25P's records in scope for a client that goes on at every pair, with one budget
-- for all work of making them. The purse pays for the walk that finds the keys of the second tree and
-- for every record, whether it has an answer or not and whether it is finished or not. If a visit can't be
-- paid, what was begun is thrown away. That success and all later ones are searched as usual, each from its own
-- decisions and fuel. As in CA25P the first success is searched, and nothing is prepared for it.
module CA28M.Client where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import Link.States using (sameID-true)
open import CA10D.Agreement using (newest ; decided-newest)
open import CA13A.Agreement using (encode ; encoded)
open import CA13A.Stream using (Stream ; yield ; done ; decode)
open import CA13I.Keys using (keys ; Agree ; agree-refl ; known)
open import CA13I.Replay using (Trace ; trace ; made ; traced ; on-answers)
open import CA20L.Priced using (walk ; walkC ; traces ; Priced ; gather)
open import CA20L.Product using (pair)
open import CA22J.Continue using (Client ; with-way ; searching)
open import CA22J.Flow using (Next ; placed)
open import CA22K.Condition using (trimmed)
open import CA23R.Routes using (over ; flat ; over-search ; over-traces ; tracing ; its-state ; tracing-gives ; from-caller ; going-on ; going-on-gives)
open import CA23R.Serve
open import CA23R.Streams
open import CA24N.Reach using (size ; Ahead ; fill ; within)
open import CA24N.Reuse using (Notes ; noted-down ; note-one)
open import CA25P.Scoped using (module Successes ; listed-means)
open import CA28M.Work
open import Agda.Builtin.Nat using (_-_)

private variable
  A B C X : Set

------------------------------------------------------------------------
-- The run is one stream: the client's results, and a note for each payment.

data Purchase : Set where
  the-keys a-record nothing-more : Purchase      -- the last one is what a purchase cost that wasn't finished

data Event (C : Set) : Set where
  gives : C → Event C
  spent : Purchase → Nat → Event C

results : Stream (Event C) → Stream C
results (yield (gives c) s)   = yield c (results s)
results (yield (spent _ _) s) = results s
results (done p)              = done p

total : Stream (Event C) → Nat
total (yield (gives _) s)   = total s
total (yield (spent _ k) s) = k + total s
total (done _)              = 0

------------------------------------------------------------------------
-- What is known at one place of the first tree. A record belongs to the innermost decision on a key
-- of the second tree, and is there once a success has needed it.

Record : Set → Set
Record B = Priced (Decisions × B)

data State (B : Set) : Set where
  untouched : Nat → State B                                              -- no success yet; the whole budget
  one-served : Nat → State B                                             -- one success; nothing is prepared
  ready     : Tree B → List ID → Nat → Maybe (Record B) → State B        -- the reached part, its keys, the purse, the record in scope
  used-up   : State B

Next-with : Set → Set → Set
Next-with B C = Status → State B → Stream (Event C)

if-known : Bool → X → X → X
if-known true  x y = x
if-known false x y = y

-- Below a decision on such a key there is no record yet. When the walk comes back, the one from before is in scope again.
in-scope-of : State B → Maybe (Record B)
in-scope-of (ready _ _ _ r) = r
in-scope-of _               = nothing

enter : ID → State B → State B
enter i (ready v ks w r) = ready v ks w (if-known (known i ks) nothing r)
enter i st               = st

leave : ID → State B → State B → State B
leave i before (ready v ks w r) = ready v ks w (if-known (known i ks) (in-scope-of before) r)
leave i before st               = st

-- The decisions of the way on the collected keys, and the fuel that was left at the last of them
noted : List ID → Decisions → Decisions
noted ks []              = []
noted ks ((i , b) ∷ own) = noted-down (known i ks) i b (noted ks own)

begun : List ID → Decisions → Nat → Nat
begun ks []              n = n
begun ks ((i , b) ∷ own) n = if-known (known i ks) n (begun ks own (suc n))

module Budgeted {A B C : Set} (go : Going A B C) where
  open Engine go using (afresh ; listed)

  -- The client's own stream, put into the run
  relay : Stream C → Status → State B → Next-with B C → Stream (Event C)
  relay (yield c s) p st next = yield (gives c) (relay s p st next)
  relay (done q)    p st next = next (both p q) st

  module Run (n₀ : Nat) (δ : Decisions) (u : Tree B) where

    ordinarily : Trace A → State B → Status → Next-with B C → Stream (Event C)
    ordinarily x st p next = relay (afresh δ u x exhausted done) p st next

    from-record : Tree B → List ID → Nat → Record B → Trace A → Status → Next-with B C → Stream (Event C)
    from-record v ks w r x p next = relay (listed δ r x exhausted done) p (ready v ks w (just r)) next

    bought-record : (v : Tree B) (ks : List ID) (w : Nat) → Trace A → Status → Next-with B C → Paid (Record B) → Stream (Event C)
    bought-record v ks w x p next (just (r , left)) = yield (spent a-record (w - left)) (from-record v ks left r x p next)
    bought-record v ks w x p next nothing           = yield (spent nothing-more w) (ordinarily x used-up p next)

    make-record : (v : Tree B) (ks : List ID) (w : Nat) → Trace A → Status → Next-with B C → Stream (Event C)
    make-record v ks w x p next = bought-record v ks w x p next (gather-within with-way w (begun ks (made x) (Trace.spare x)) 0 [] (noted ks (made x) ++ δ) v)

    bought-keys : Nat → Trace A → Status → Next-with B C → Paid (Tree B × List ID) → Stream (Event C)
    bought-keys w x p next (just ((v , ks) , left)) = yield (spent the-keys (w - left)) (make-record v ks left x p next)
    bought-keys w x p next nothing                  = yield (spent nothing-more w) (ordinarily x used-up p next)

    prepare : Nat → Trace A → Status → Next-with B C → Stream (Event C)
    prepare w x p next = bought-keys w x p next (survey w n₀ δ u [])

    serve : Trace A → Status → State B → Next-with B C → Stream (Event C)
    serve x p (untouched w)           next = ordinarily x (one-served w) p next
    serve x p (one-served w)          next = prepare w x p next
    serve x p (ready v ks w nothing)  next = make-record v ks w x p next
    serve x p (ready v ks w (just r)) next = from-record v ks w r x p next
    serve x p used-up                 next = ordinarily x used-up p next

    -- `own` is the way and `ε` all decisions, as in CA25P.
    along-tree  : Nat → (own ε : Decisions) → Tree A → Status → State B → Next-with B C → Stream (Event C)
    along-treeC : Maybe Bool → Nat → (own ε : Decisions) → ID → Tree A → Tree A → Status → State B → Next-with B C → Stream (Event C)
    along-tree n own ε (ret a)         p st next = serve (trace a own n) p st next
    along-tree n own ε (choice i t t′) p st next = along-treeC (decided i ε) n own ε i t t′ p st next
    along-tree n own ε fail            p st next = next p st
    along-treeC (just false) n       own ε i t t′ p st next = along-tree n own ε t p st next
    along-treeC (just true)  n       own ε i t t′ p st next = along-tree n own ε t′ p st next
    along-treeC nothing      zero    own ε i t t′ p st next = next cut st
    along-treeC nothing      (suc n) own ε i t t′ p st next =
      along-tree n ((i , false) ∷ own) ((i , false) ∷ ε) t p (enter i st) λ q s → let st₁ = leave i st s in
      along-tree n ((i , true) ∷ own) ((i , true) ∷ ε) t′ q (enter i st₁) λ q′ s′ → next q′ (leave i st₁ s′)

  bounded : Nat → Nat → Decisions → Tree A → Tree B → Stream (Event C)
  bounded budget n δ t u = Run.along-tree n δ u n [] δ t exhausted (untouched budget) λ p _ → done p

------------------------------------------------------------------------
-- 1. The whole of all payments is within the budget. No premise.

left-in : State B → Nat
left-in (untouched w)   = w
left-in (one-served w)  = w
left-in (ready _ _ w _) = w
left-in used-up         = 0

private
  ≤-trans : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
  ≤-trans zero    b       c       p q = tt
  ≤-trans (suc a) (suc b) (suc c) p q = ≤-trans a b c p q

  beyond : (a b c : Nat) → b ≤ c → a + b ≤ a + c
  beyond zero    b c p = p
  beyond (suc a) b c p = beyond a b c p

  less-left : (c l : Nat) → (c + l) - l ≡ c
  less-left c zero    = trans (minus-0 (c + 0)) (+-0 c)
    where
    minus-0 : (a : Nat) → a - 0 ≡ a
    minus-0 zero    = refl
    minus-0 (suc a) = refl
    +-0 : (a : Nat) → a + 0 ≡ a
    +-0 zero    = refl
    +-0 (suc a) = cong suc (+-0 a)
  less-left c (suc l) = trans (cong (_- suc l) (+-suc c l)) (less-left c l)
    where
    +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
    +-suc zero    b = refl
    +-suc (suc a) b = cong suc (+-suc a b)

  -- What is written down as spent is the number of visits.
  the-price : {c l w : Nat} → c + l ≡ w → w - l ≡ c
  the-price {c} {l} refl = less-left c l

module _ {A B C : Set} (go : Going A B C) (n₀ : Nat) (δ : Decisions) (u : Tree B) where
  open Engine go using (afresh ; listed)
  open Budgeted go
  open Run n₀ δ u

  private
    Within : Next-with B C → Set
    Within next = (p : Status) (st : State B) → total (next p st) ≤ left-in st

    relay-within : (s : Stream C) (p : Status) (st : State B) (next : Next-with B C) → Within next → total (relay s p st next) ≤ left-in st
    relay-within (yield c s) p st next w = relay-within s p st next w
    relay-within (done q)    p st next w = w (both p q) st

    paid : (c l w k : Nat) → c + l ≡ w → k ≤ l → (w - l) + k ≤ w
    paid c l w k e q = subst (λ c → c + k ≤ w) (sym (the-price {c} {l} e)) (subst (c + k ≤_) e (beyond c k l q))

    all-gone : (w k : Nat) → k ≤ 0 → w + k ≤ w
    all-gone w k q = subst (w + k ≤_) (+-0 w) (beyond w k 0 q)
      where
      +-0 : (a : Nat) → a + 0 ≡ a
      +-0 zero    = refl
      +-0 (suc a) = cong suc (+-0 a)

    record-within : (v : Tree B) (ks : List ID) (w : Nat) (x : Trace A) (p : Status) (next : Next-with B C) → Within next → total (make-record v ks w x p next) ≤ w
    record-within v ks w x p next e = by (gather-bought with-way w m 0 [] base v)
      where
      m    = begun ks (made x) (Trace.spare x)
      base = noted ks (made x) ++ δ
      rec  = gather with-way m 0 [] base v
      by : Bought (gather-within with-way w m 0 [] base v) w rec (visits m base v) → total (make-record v ks w x p next) ≤ w
      by (inl (l , q , s)) = subst (λ o → total (bought-record v ks w x p next o) ≤ w) (sym q) (paid _ l w _ s (relay-within (listed δ rec x exhausted done) p (ready v ks l (just rec)) next e))
      by (inr (q , _))     = subst (λ o → total (bought-record v ks w x p next o) ≤ w) (sym q) (all-gone w _ (relay-within (afresh δ u x exhausted done) p used-up next e))

    prepare-within : (w : Nat) (x : Trace A) (p : Status) (next : Next-with B C) → Within next → total (prepare w x p next) ≤ w
    prepare-within w x p next e = by (survey-bought w n₀ δ u [])
      where
      v = trimmed n₀ δ u
      by : Bought (survey w n₀ δ u []) w (v , collected v []) (visits n₀ δ u) → total (prepare w x p next) ≤ w
      by (inl (l , q , s)) = subst (λ o → total (bought-keys w x p next o) ≤ w) (sym q) (paid _ l w _ s (record-within v (collected v []) l x p next e))
      by (inr (q , _))     = subst (λ o → total (bought-keys w x p next o) ≤ w) (sym q) (all-gone w _ (relay-within (afresh δ u x exhausted done) p used-up next e))

    serve-within : (x : Trace A) (p : Status) (st : State B) (next : Next-with B C) → Within next → total (serve x p st next) ≤ left-in st
    serve-within x p (untouched w)           next e = relay-within (afresh δ u x exhausted done) p (one-served w) next e
    serve-within x p (one-served w)          next e = prepare-within w x p next e
    serve-within x p (ready v ks w nothing)  next e = record-within v ks w x p next e
    serve-within x p (ready v ks w (just r)) next e = relay-within (listed δ r x exhausted done) p (ready v ks w (just r)) next e
    serve-within x p used-up                 next e = relay-within (afresh δ u x exhausted done) p used-up next e

    entered : (i : ID) (st : State B) → left-in (enter i st) ≡ left-in st
    entered i (untouched w)    = refl
    entered i (one-served w)   = refl
    entered i (ready v ks w r) = refl
    entered i used-up          = refl

    left-alone : (i : ID) (before st : State B) → left-in (leave i before st) ≡ left-in st
    left-alone i before (untouched w)    = refl
    left-alone i before (one-served w)   = refl
    left-alone i before (ready v ks w r) = refl
    left-alone i before used-up          = refl

  tree-within  : (n : Nat) (own ε : Decisions) (t : Tree A) (p : Status) (st : State B) (next : Next-with B C) → Within next → total (along-tree n own ε t p st next) ≤ left-in st
  tree-withinC : (d : Maybe Bool) (n : Nat) (own ε : Decisions) (i : ID) (t t′ : Tree A) (p : Status) (st : State B) (next : Next-with B C) → Within next
               → total (along-treeC d n own ε i t t′ p st next) ≤ left-in st
  tree-within n own ε (ret a)         p st next e = serve-within (trace a own n) p st next e
  tree-within n own ε (choice i t t′) p st next e = tree-withinC (decided i ε) n own ε i t t′ p st next e
  tree-within n own ε fail            p st next e = e p st
  tree-withinC (just false) n       own ε i t t′ p st next e = tree-within n own ε t p st next e
  tree-withinC (just true)  n       own ε i t t′ p st next e = tree-within n own ε t′ p st next e
  tree-withinC nothing      zero    own ε i t t′ p st next e = e cut st
  tree-withinC nothing      (suc n) own ε i t t′ p st next e = first
    where
    after-both : State B → Next-with B C
    after-both st₁ q′ s′ = next q′ (leave i st₁ s′)
    after-one : Next-with B C
    after-one q s = along-tree n ((i , true) ∷ own) ((i , true) ∷ ε) t′ q (enter i (leave i st s)) (after-both (leave i st s))
    last-fits : (st₁ : State B) → Within (after-both st₁)
    last-fits st₁ q′ s′ = subst (total (after-both st₁ q′ s′) ≤_) (left-alone i st₁ s′) (e q′ (leave i st₁ s′))
    second : Within after-one
    second q s = subst (total (after-one q s) ≤_) (trans (entered i (leave i st s)) (left-alone i st s))
      (tree-within n ((i , true) ∷ own) ((i , true) ∷ ε) t′ q (enter i (leave i st s)) (after-both (leave i st s)) (last-fits (leave i st s)))
    first : total (along-tree n ((i , false) ∷ own) ((i , false) ∷ ε) t p (enter i st) after-one) ≤ left-in st
    first = subst (total (along-tree n ((i , false) ∷ own) ((i , false) ∷ ε) t p (enter i st) after-one) ≤_) (entered i st)
      (tree-within n ((i , false) ∷ own) ((i , false) ∷ ε) t p (enter i st) after-one second)

bounded-within : (go : Going A B C) (budget n : Nat) (δ : Decisions) (t : Tree A) (u : Tree B) → total (Budgeted.bounded go budget n δ t u) ≤ budget
bounded-within go budget n δ t u = tree-within go n δ u n [] δ t exhausted (untouched budget) (λ p _ → done p) (λ p st → tt)

------------------------------------------------------------------------
-- 2. The results are the search's, for every budget. No premise.

module _ {A B C : Set} (go : Going A B C) (W : Client A B C) (gives-W : Gives go W) (n₀ : Nat) (δ : Decisions) (u : Tree B) where
  open Engine go using (afresh ; listed)
  open Budgeted go
  open Run n₀ δ u

  private
    v₀ : Tree B
    v₀ = trimmed n₀ δ u
    ks₀ : List ID
    ks₀ = collected v₀ []

    R : Tree B → Trace A → Outcome C
    R u (trace a own m) = walk (λ l o b → W l (o ++ (own ++ δ)) a b) m [] (own ++ δ) u

    -- The record that belongs to a place
    Made : Nat → Decisions → Record B → Set
    Made n own r = r ≡ gather with-way (begun ks₀ own n) 0 [] (noted ks₀ own ++ δ) v₀

    Slot : Nat → Decisions → Maybe (Record B) → Set
    Slot n own nothing  = ⊤
    Slot n own (just r) = Made n own r

    Fits : Nat → Decisions → State B → Set
    Fits n own (ready v ks w r) = ((v ≡ v₀) × (ks ≡ ks₀)) × Slot n own r
    Fits n own _                = ⊤

    -- A place of the first tree: every decision of the way was paid for, on a key that was open.
    Place : Nat → Decisions → Set
    Place n own = (size own + n ≤ n₀) × Ahead δ (own ++ δ) (size own)

    -- A next step whose results depend on the status alone
    Steady : Nat → Decisions → Next-with B C → Next C → Set
    Steady n own next K = (p : Status) (st : State B) → Fits n own st → results (next p st) ≡ K p

    results-relay : (xs : List C) (s : Status) (p : Status) (st : State B) (next : Next-with B C) (K : Next C) → ((q : Status) → results (next q st) ≡ K q)
                  → results (relay (encode xs s) p st next) ≡ placed (outcome xs s) p K
    results-relay []       s p st next K e = e (both p s)
    results-relay (x ∷ xs) s p st next K e = cong (yield x) (results-relay xs s p st next K e)

    relayed : (s : Stream C) (o : Outcome C) → s ≡ encode (answers o) (status o) → (p : Status) (st : State B) (next : Next-with B C) (K : Next C) → ((q : Status) → results (next q st) ≡ K q)
            → results (relay s p st next) ≡ placed o p K
    relayed s o refl p st next K e = results-relay (answers o) (status o) p st next K e

    ordinary-right : (n : Nat) (own : Decisions) (a : A) (st : State B) (p : Status) (next : Next-with B C) (K : Next C) → Fits n own st → Steady n own next K
                   → results (ordinarily (trace a own n) st p next) ≡ placed (R u (trace a own n)) p K
    ordinary-right n own a st p next K f e = relayed _ (R u (trace a own n))
      (trans (through-means (own ++ δ) (λ l ε b → go l ε a b) (λ l o b → W l (o ++ (own ++ δ)) a b) (λ l o b → gives-W l (o ++ (own ++ δ)) a b) n [] u exhausted done) (placed-alone _))
      p st next K (λ q → e q st f)

    lower : (n m : Nat) → suc n ≤ m → n ≤ m
    lower zero    m       p = tt
    lower (suc n) (suc m) p = lower n m p

    all-noted : Notes (λ i → known i ks₀) v₀
    all-noted = collected-all v₀ []

    agrees : (own : Decisions) → Agree (keys v₀) (noted ks₀ own ++ δ) (own ++ δ)
    agrees []              = agree-refl (keys v₀) δ
    agrees ((i , b) ∷ own) = note-one v₀ (λ i → known i ks₀) all-noted i b {noted ks₀ own} {δ} (agrees own)

    enough : (own : Decisions) (n : Nat) → n ≤ begun ks₀ own n
    enough []              n = ≤-refl n
    enough ((i , b) ∷ own) n = by (known i ks₀)
      where
      by : (c : Bool) → n ≤ if-known c n (begun ks₀ own (suc n))
      by true  = ≤-refl n
      by false = lower n _ (enough own (suc n))

    record-right : (n : Nat) (own : Decisions) (a : A) (v : Tree B) (ks : List ID) (w : Nat) (r : Record B) (p : Status) (next : Next-with B C) (K : Next C) → Place n own
                 → Fits n own (ready v ks w (just r)) → Steady n own next K → results (from-record v ks w r (trace a own n) p next) ≡ placed (R u (trace a own n)) p K
    record-right n own a v ks w r p next K (enough-fuel , ahead) f@((e₁ , e₂) , e₃) e = relayed _ (R u (trace a own n))
      (trans (listed-means go W gives-W (λ i → known i ks₀) δ v₀ (trace a own n , r) (begun ks₀ own n , noted ks₀ own , enough own n , e₃ , agrees own) exhausted done)
        (trans (placed-alone (R v₀ (trace a own n))) (cong (λ o → encode (answers o) (status o))
          (within (λ l o b → W l (o ++ (own ++ δ)) a b) u n₀ n (size own) [] δ (own ++ δ) enough-fuel ahead))))
      p _ next K (λ q → e q _ f)

    make-right : (n : Nat) (own : Decisions) (a : A) (w : Nat) (p : Status) (next : Next-with B C) (K : Next C) → Place n own → Steady n own next K
               → results (make-record v₀ ks₀ w (trace a own n) p next) ≡ placed (R u (trace a own n)) p K
    make-right n own a w p next K here e = by (gather-bought with-way w m 0 [] base v₀)
      where
      m    = begun ks₀ own n
      base = noted ks₀ own ++ δ
      x    = trace a own n
      by : Bought (gather-within with-way w m 0 [] base v₀) w (gather with-way m 0 [] base v₀) (visits m base v₀) → results (make-record v₀ ks₀ w x p next) ≡ placed (R u x) p K
      by (inl (l , q , _)) = trans (cong (λ o → results (bought-record v₀ ks₀ w x p next o)) q) (record-right n own a v₀ ks₀ l _ p next K here ((refl , refl) , refl) e)
      by (inr (q , _))     = trans (cong (λ o → results (bought-record v₀ ks₀ w x p next o)) q) (ordinary-right n own a used-up p next K tt e)

    prepare-right : (n : Nat) (own : Decisions) (a : A) (w : Nat) (p : Status) (next : Next-with B C) (K : Next C) → Place n own → Steady n own next K
                  → results (prepare w (trace a own n) p next) ≡ placed (R u (trace a own n)) p K
    prepare-right n own a w p next K here e = by (survey-bought w n₀ δ u [])
      where
      x = trace a own n
      by : Bought (survey w n₀ δ u []) w (v₀ , ks₀) (visits n₀ δ u) → results (prepare w x p next) ≡ placed (R u x) p K
      by (inl (l , q , _)) = trans (cong (λ o → results (bought-keys w x p next o)) q) (make-right n own a l p next K here e)
      by (inr (q , _))     = trans (cong (λ o → results (bought-keys w x p next o)) q) (ordinary-right n own a used-up p next K tt e)

    serve-right : (n : Nat) (own : Decisions) (a : A) (p : Status) (st : State B) (next : Next-with B C) (K : Next C) → Place n own → Fits n own st → Steady n own next K
                → results (serve (trace a own n) p st next) ≡ placed (R u (trace a own n)) p K
    serve-right n own a p (untouched w)           next K here f e = ordinary-right n own a (one-served w) p next K tt e
    serve-right n own a p (one-served w)          next K here f e = prepare-right n own a w p next K here e
    serve-right n own a p (ready v ks w nothing)  next K here ((refl , refl) , _) e = make-right n own a w p next K here e
    serve-right n own a p (ready v ks w (just r)) next K here f e = record-right n own a v ks w r p next K here f e
    serve-right n own a p used-up                 next K here f e = ordinary-right n own a used-up p next K tt e

    enter-fits : (i : ID) (b : Bool) (n : Nat) (own : Decisions) (st : State B) → Fits (suc n) own st → Fits n ((i , b) ∷ own) (enter i st)
    enter-fits i b n own (untouched w)    f = tt
    enter-fits i b n own (one-served w)   f = tt
    enter-fits i b n own used-up          f = tt
    enter-fits i b n own (ready v ks w r) ((e₁ , refl) , s) = (e₁ , refl) , by (known i ks₀) r refl s
      where
      by : (c : Bool) (r : Maybe (Record B)) → known i ks₀ ≡ c → Slot (suc n) own r → Slot n ((i , b) ∷ own) (if-known c nothing r)
      by true  r        q s = tt
      by false nothing  q s = tt
      by false (just r) q s = trans s (cong (λ c → gather with-way (if-known c n (begun ks₀ own (suc n))) 0 [] (noted-down c i b (noted ks₀ own) ++ δ) v₀) (sym q))

    leave-fits : (i : ID) (b : Bool) (n : Nat) (own : Decisions) (before st : State B) → Fits (suc n) own before → Fits n ((i , b) ∷ own) st → Fits (suc n) own (leave i before st)
    leave-fits i b n own before (untouched w)    g f = tt
    leave-fits i b n own before (one-served w)   g f = tt
    leave-fits i b n own before used-up          g f = tt
    leave-fits i b n own before (ready v ks w r) g ((e₁ , refl) , s) = (e₁ , refl) , by (known i ks₀) r refl s
      where
      outer : (before : State B) → Fits (suc n) own before → Slot (suc n) own (in-scope-of before)
      outer (untouched w)    g       = tt
      outer (one-served w)   g       = tt
      outer used-up          g       = tt
      outer (ready _ _ _ _) (_ , s) = s
      by : (c : Bool) (r : Maybe (Record B)) → known i ks₀ ≡ c → Slot n ((i , b) ∷ own) r → Slot (suc n) own (if-known c (in-scope-of before) r)
      by true  r        q s = outer before g
      by false nothing  q s = tt
      by false (just r) q s = trans s (cong (λ c → gather with-way (if-known c n (begun ks₀ own (suc n))) 0 [] (noted-down c i b (noted ks₀ own) ++ δ) v₀) q)

    +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
    +-suc zero    b = refl
    +-suc (suc a) b = cong suc (+-suc a b)

    -- One more decision, on an open key
    further : (i : ID) (b : Bool) (n : Nat) (own : Decisions) → decided i (own ++ δ) ≡ nothing → Place (suc n) own → Place n ((i , b) ∷ own)
    further i b n own open-key (p , (more , few , same)) = subst (_≤ n₀) (+-suc (size own) n) p , ((i , b) ∷ more) , few , λ j → by j (sameID j i) refl
      where
      nothing-else : (m l : Maybe Bool) → fill m l ≡ nothing → m ≡ nothing
      nothing-else (just _) l ()
      nothing-else nothing  l e = refl
      by : (j : ID) (s : Bool) → sameID j i ≡ s → decided j ((i , b) ∷ own ++ δ) ≡ fill (decided j δ) (decided j ((i , b) ∷ more))
      by j s q = trans (trans (decided-newest i b (own ++ δ) j) (cong (λ s → newest s b (decided j (own ++ δ))) q))
        (trans (at s q) (cong (fill (decided j δ)) (sym (trans (decided-newest i b more j) (cong (λ s → newest s b (decided j more)) q)))))
        where
        at : (s : Bool) → sameID j i ≡ s → newest s b (decided j (own ++ δ)) ≡ fill (decided j δ) (newest s b (decided j more))
        at true  q = cong (λ m → fill m (just b)) (sym (trans (cong (λ j → decided j δ) (sameID-true j i q)) (nothing-else (decided i δ) (decided i more) (trans (sym (same i)) open-key))))
        at false q = same j

    tree-right  : (n : Nat) (own : Decisions) (t : Tree A) (p : Status) (st : State B) (next : Next-with B C) (K : Next C) → Place n own → Fits n own st → Steady n own next K
                → results (along-tree n own (own ++ δ) t p st next) ≡ placed (walk (λ m o a → R u (trace a o m)) n own (own ++ δ) t) p K
    tree-rightC : (d : Maybe Bool) (n : Nat) (own : Decisions) (i : ID) (t t′ : Tree A) (p : Status) (st : State B) (next : Next-with B C) (K : Next C) → decided i (own ++ δ) ≡ d
                → Place n own → Fits n own st → Steady n own next K
                → results (along-treeC d n own (own ++ δ) i t t′ p st next) ≡ placed (walkC (λ m o a → R u (trace a o m)) d n own (own ++ δ) i t t′) p K
    tree-right n own (ret a)         p st next K here f e = serve-right n own a p st next K here f e
    tree-right n own (choice i t t′) p st next K here f e = tree-rightC (decided i (own ++ δ)) n own i t t′ p st next K refl here f e
    tree-right n own fail            p st next K here f e = trans (e p st f) (cong K (at-end p))
      where
      at-end : (p : Status) → p ≡ both p exhausted
      at-end exhausted = refl
      at-end cut       = refl
    tree-rightC (just false) n       own i t t′ p st next K q here f e = tree-right n own t p st next K here f e
    tree-rightC (just true)  n       own i t t′ p st next K q here f e = tree-right n own t′ p st next K here f e
    tree-rightC nothing      zero    own i t t′ p st next K q here f e = trans (e cut st f) (cong K (at-cut p))
      where
      at-cut : (p : Status) → cut ≡ both p cut
      at-cut exhausted = refl
      at-cut cut       = refl
    tree-rightC nothing      (suc n) own i t t′ p st next K q here f e = trans
      (tree-right n ((i , false) ∷ own) t p (enter i st) _ (λ r → placed N r K) (further i false n own q here) (enter-fits i false n own st f) λ r s g →
        tree-right n ((i , true) ∷ own) t′ r (enter i (leave i st s)) _ K (further i true n own q here)
          (enter-fits i true n own (leave i st s) (leave-fits i false n own st s f g)) λ r′ s′ g′ →
          e r′ (leave i (leave i st s) s′) (leave-fits i true n own (leave i st s) s′ (leave-fits i false n own st s f g) g′))
      (sym (placed-join L N p K))
      where
      L = walk (λ m o a → R u (trace a o m)) n ((i , false) ∷ own) ((i , false) ∷ own ++ δ) t
      N = walk (λ m o a → R u (trace a o m)) n ((i , true) ∷ own) ((i , true) ∷ own ++ δ) t′

    -- All successes in turn are the whole. CA23R has proved it for a client that never asks.
    in-turn-whole : (t : Tree A) → let O = walk traces n₀ [] δ t in placed (goes (R u) (answers O) (status O)) exhausted done ≡ flat (whole W n₀ δ t u)
    in-turn-whole t = trans (sym (trans (cong (λ s → but-first (afresh δ u) (λ x → afresh δ u x) s exhausted) (trans (successes-mean n₀ [] δ t exhausted done) (placed-alone O)))
        (but-first-means (afresh δ u) (λ x → afresh δ u x) (R u) (answers O) (status O) means (all-mean (answers O)) exhausted)))
      (Engine.serving-right go W gives-W (λ _ → false) n₀ δ t u u (λ h m own ε p a → refl) (never (answers O)))
      where
      O = walk traces n₀ [] δ t
      means : (x : Trace A) → Means (afresh δ u x) (R u x)
      means (trace a own m) = through-means (own ++ δ) (λ l ε b → go l ε a b) (λ l o b → W l (o ++ (own ++ δ)) a b) (λ l o b → gives-W l (o ++ (own ++ δ)) a b) m [] u
      all-mean : (xs : List (Trace A)) → All (λ x → Means (afresh δ u x) (R u x)) xs
      all-mean []       = tt
      all-mean (x ∷ xs) = means x , all-mean xs
      never : (xs : List (Trace A)) → All (Engine.Kept go W gives-W (λ _ → false) δ u) xs
      never []       = tt
      never (x ∷ xs) = (λ ()) , never xs

  bounded-right : (budget : Nat) (t : Tree A) → results (bounded budget n₀ δ t u) ≡ flat (over W n₀ δ (pair t u))
  bounded-right budget t = trans
    (tree-right n₀ [] t exhausted (untouched budget) (λ p _ → done p) done (≤-refl n₀ , ([] , tt , λ j → same (decided j δ))) tt (λ p st f → refl))
    (trans (cong (λ o → placed o exhausted done) (sym (goes-walk (R u) n₀ [] δ t))) (in-turn-whole t))
    where
    same : (m : Maybe Bool) → m ≡ fill m nothing
    same (just _) = refl
    same nothing  = refl

------------------------------------------------------------------------
-- A search that goes on, and the state of every pair

module _ (budget : Nat) (t : Tree A) (u : Tree B) (n : Nat) (δ : Decisions) where

  budget-search : (more : A × B → Tree C) → results (Budgeted.bounded (going-on more) budget n δ t u) ≡ flat (search n δ (pair t u >>=ᵀ more))
  budget-search more = trans (bounded-right (going-on more) (searching more) (going-on-gives more) n δ u budget t) (cong flat (over-search more n δ (pair t u)))

  budget-decoded : (more : A × B → Tree C) → decode (results (Budgeted.bounded (going-on more) budget n δ t u)) ≡ search n δ (pair t u >>=ᵀ more)
  budget-decoded more = trans (cong decode (budget-search more)) (encoded (answers o) (status o))
    where o = search n δ (pair t u >>=ᵀ more)

  budget-states : results (Budgeted.bounded tracing budget n δ t u) ≡ flat (on-answers (from-caller δ) (traced n δ (pair t u)))
  budget-states = trans (bounded-right tracing its-state tracing-gives n δ u budget t) (cong flat (over-traces n δ (pair t u)))
