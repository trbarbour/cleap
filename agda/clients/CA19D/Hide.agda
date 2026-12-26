{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19D, the part that runs. An alternative goes on top of an answer by CA15D's
-- `prepare` and `andThen`, so its local bits are new by their place. Hiding them is CA15D's
-- `view`, and after that CA15D's `drop` can remove them. Nothing here lists a row. No proof
-- is here.
module CA19D.Hide where

open import Kics.Base
open import CA13H.Language using (Var; Problem)
open import CA13H.Store using (Form)
open import CA15B.Program using (Partial; Lazy; none)
open import CA15B.Regions using (Path; answer; failure; waiting; paths)
open import CA15D.Rows using (Row; Next; next; map)
open import CA15D.Answer using (Answer; Continue; prepare; andThen; view; older-all; drop)
open import CA18C.Regions using (itself; restrict; on-top; translated)
open import CA19D.Spec

after : {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
after nothing  f = nothing
after (just a) f = f a

map? : {A B : Set} → (A → B) → Maybe A → Maybe B
map? f nothing  = nothing
map? f (just a) = just (f a)

-- The alternative as a continuation that returns all of its bits
opening : {j : Nat} (b : Branch j) → Next j (locals b + j)
opening {j} (branch m cs) = next m cs (itself (m + j))

-- `nothing` if the alternative contradicts what is known of the visible bits, or itself.
extended : {j : Nat} (b : Branch j) → Answer j → Maybe (Answer (locals b + j))
extended b a = after (prepare (opening b)) (andThen a)

-- The visible bits alone. A local bit has no name in the result.
raise : (m : Nat) {n j : Nat} → Row n j → Row (m + n) j
raise zero        r = r
raise (suc m) {j = j} r = older-all j (raise m r)

hide : (m : Nat) {j : Nat} → Answer (m + j) → Answer j
hide m {j} = view (raise m (itself j))

-- Then the unknowns behind the local bits, one after another. CA15D's `drop` checks each
-- time that nothing visible needs the unknown.
drops : {j : Nat} → Nat → Answer j → Answer j
drops zero    a = a
drops (suc m) a = drops m (drop a)

------------------------------------------------------------------------
-- A whole search. The four kinds are kept apart, each with its tag, as in CA18C. `X` is
-- what a success has: first an answer with its local bits, and then one without.

data Entry (n k : Nat) (X : Set) : Set where
  answered     : Partial n → X → Entry n k X
  contradicted : Partial n → Entry n k X                      -- its own alternative, or a condition, refused all its rows
  failed       : Partial n → Entry n k X
  stopped      : Partial n → Search n k → Problem k → Entry n k X

Open Closed : Nat → Nat → Set
Open   n k = Entry n k (Σ Nat λ m → Answer (m + (k + n)))
Closed n k = Entry n k (Answer (k + n))

answered? : {n k : Nat} {X Y : Set} → Partial n → (X → Y) → Maybe X → Entry n k Y
answered? σ f nothing  = contradicted σ
answered? σ f (just x) = answered σ (f x)

entry : (n k : Nat) → Path n (Leaf n k) → Open n k
entry n k (σ , answer (s , b)) = answered? σ (locals b ,_) (extended b (translated n k σ s))
entry n k (σ , failure)        = failed σ
entry n k (σ , waiting u)      = stopped σ u []

account : (n k f : Nat) → Partial n → Search n k → List (Open n k)
account n k f σ t = map (entry n k) (paths n f σ t)

-- The caller's conditions, before the local bits are hidden and after it. Before it they
-- are reindexed past the local bits.
narrow : (n k : Nat) → Problem k → Open n k → Open n k
narrow n k cs (answered σ (m , a)) = answered? σ (m ,_) (restrict (lifted m (map (on-top n k) cs)) a)
narrow n k cs (contradicted σ)     = contradicted σ
narrow n k cs (failed σ)           = failed σ
narrow n k cs (stopped σ u owed)   = stopped σ u (owed ++ cs)

narrow-closed : (n k : Nat) → Problem k → Closed n k → Closed n k
narrow-closed n k cs (answered σ a)     = answered? σ (λ a → a) (restrict (map (on-top n k) cs) a)
narrow-closed n k cs (contradicted σ)   = contradicted σ
narrow-closed n k cs (failed σ)         = failed σ
narrow-closed n k cs (stopped σ u owed) = stopped σ u (owed ++ cs)

close : {n k : Nat} → ((m : Nat) → Answer (m + (k + n)) → Answer (k + n)) → Open n k → Closed n k
close h (answered σ (m , a)) = answered σ (h m a)
close h (contradicted σ)     = contradicted σ
close h (failed σ)           = failed σ
close h (stopped σ u owed)   = stopped σ u owed

-- Hidden, and hidden with the unknowns removed
hidden removed : {n k : Nat} → Open n k → Closed n k
hidden  = close λ m a → hide m a
removed = close λ m a → drops m (hide m a)

------------------------------------------------------------------------
-- A condition from outside that was written with the names of the larger context. It can
-- be used after hiding only if it mentions no local bit.

lowered : (m : Nat) {j : Nat} → Var (m + j) → Maybe (Var j)
lowered zero    x       = just x
lowered (suc m) (inl _) = nothing
lowered (suc m) (inr x) = lowered m x
