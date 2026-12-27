{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25N, one allowance for the tests of a whole sequence of pairs. Every pair is tested with
-- what the earlier ones have left, and searched as always when nothing is left. A rule may say how
-- much one test may take at most. The answers are the search's for any rule and allowance, and
-- all tests together never use more than the allowance, however many pairs there are.
module CA25N.Series where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import CA13I.Replay using (Trace ; trace ; traced)
open import CA20L.Priced
open import CA20L.Product using (Separate ; pair)
open import CA23K.Bounded using (is-apart ; apart-separate ; module Run)
open import CA23K.Inspect
open import CA25N.Purse

-- One call: two trees, the limit of the search and the caller's decisions
record Job (A B : Set) : Set where
  constructor job
  field
    first   : Tree A
    second  : Tree B
    limit   : Nat
    already : Decisions
open Job public

------------------------------------------------------------------------
-- What one test may take. `granted` and `held` are together the purse.

data Rule : Set where
  whole   : Rule
  at-most : Purse → Rule

granted held : Rule → Purse → Purse
granted whole                   p           = p
granted (at-most (purse x y)) (purse b c) = purse (b - (b - x)) (c - (c - y))
held whole                   p           = nothing-spent
held (at-most (purse x y)) (purse b c) = purse (b - x) (c - y)

private
  -- `b` is `b - x` and something that is no more than `x`.
  parted : (b x : Nat) → Σ Nat λ k → (b ≡ k + (b - x)) × (Σ Nat λ r → k + r ≡ x)
  parted zero    zero    = 0 , refl , 0 , refl
  parted zero    (suc x) = 0 , refl , suc x , refl
  parted (suc b) zero    = 0 , refl , 0 , refl
  parted (suc b) (suc x) = let k , e , r , e′ = parted b x in suc k , cong suc e , r , cong suc e′

  less-itself : (d : Nat) → d - d ≡ 0
  less-itself zero    = refl
  less-itself (suc d) = less-itself d

  taken-off : (k d : Nat) → (k + d) - d ≡ k
  taken-off zero    d       = less-itself d
  taken-off (suc k) zero    = cong suc (+-zero k)
  taken-off (suc k) (suc d) = trans (cong (_- d) (+-suc k d)) (taken-off (suc k) d)

  the-part : (b x : Nat) → b - (b - x) ≡ fst (parted b x)
  the-part b x = trans (cong (_- (b - x)) (fst (snd (parted b x)))) (taken-off (fst (parted b x)) (b - x))

  rejoined : (b x : Nat) → (b - (b - x)) + (b - x) ≡ b
  rejoined b x = trans (cong (_+ (b - x)) (the-part b x)) (sym (fst (snd (parted b x))))

  within : (b x : Nat) → Σ Nat λ r → (b - (b - x)) + r ≡ x
  within b x = let r , e = snd (snd (parted b x)) in r , trans (cong (_+ r) (the-part b x)) e

granted-and-held : (r : Rule) (p : Purse) → granted r p ⊕ held r p ≡ p
granted-and-held whole                   p           = both-equal (+-zero (looks p)) (+-zero (compares p))
granted-and-held (at-most (purse x y)) (purse b c) = both-equal (rejoined b x) (rejoined c y)

------------------------------------------------------------------------
-- One test. Without a comparison left it isn't begun: it could only find two trees apart of
-- which one has no split at all, and there the search is as short as the product.

test : Purse → {A B : Set} → Tree A → Tree B → Finding
test (purse b zero)    t u = no-compares b
test (purse b (suc c)) t u = inspect b (suc c) t u

test-used : Purse → {A B : Set} → Tree A → Tree B → Purse
test-used (purse b zero)    t u = nothing-spent
test-used (purse b (suc c)) t u = used b (suc c) t u

test-kept : (p : Purse) {A B : Set} (t : Tree A) (u : Tree B) → test-used p t u ⊕ unused (test p t u) ≡ p
test-kept (purse b zero)    t u = refl
test-kept (purse b (suc c)) t u = used-and-left b (suc c) t u

test-separate : (p : Purse) {A B : Set} (t : Tree A) (u : Tree B) → is-apart (test p t u) ≡ true → Separate t u
test-separate (purse b zero)    t u ()
test-separate (purse b (suc c)) t u e = apart-separate b (suc c) t u e

------------------------------------------------------------------------
-- The purse, call by call. This part has nothing to do with what a caller wants of the answers.

-- An empty purse stays as it is, so that nothing piles up behind calls that don't look at it.
goes-on : Rule → Purse → Finding → Purse
goes-on r p@(purse zero    c)       v = p
goes-on r p@(purse (suc b) zero)    v = p
goes-on r p@(purse (suc b) (suc c)) v = unused v ⊕ held r p

-- After the looks or the comparisons are gone no tree is read any more, and nothing is taken.
Empty : Purse → Set
Empty p = (looks p ≡ 0) ⊎ (compares p ≡ 0)

private
  zero-less : (d : Nat) → 0 - d ≡ 0
  zero-less zero    = refl
  zero-less (suc d) = refl

  none-of-it : (b x : Nat) → b ≡ 0 → b - (b - x) ≡ 0
  none-of-it b x e = trans (cong (λ b → b - (b - x)) e) (zero-less (0 - x))

  granted-empty : (r : Rule) (p : Purse) → Empty p → Empty (granted r p)
  granted-empty whole                   p           e       = e
  granted-empty (at-most (purse x y)) (purse b c) (inl e) = inl (none-of-it b x e)
  granted-empty (at-most (purse x y)) (purse b c) (inr e) = inr (none-of-it c y e)

  unread : (q : Purse) → Empty q → {A B : Set} (t : Tree A) (u : Tree B) → test-used q t u ≡ nothing-spent
  unread (purse b zero)          e         t u = refl
  unread (purse zero (suc c))    e         t u = refl
  unread (purse (suc b) (suc c)) (inl ()) t u
  unread (purse (suc b) (suc c)) (inr ()) t u

module _ {A B : Set} (r : Rule) where

  finds : Purse → Job A B → Finding
  finds p j = test (granted r p) (first j) (second j)

  afterwards : Purse → Job A B → Purse
  afterwards p j = goes-on r p (finds p j)

  bill : Purse → Job A B → Purse
  bill p j = test-used (granted r p) (first j) (second j)

  in-the-end : Purse → List (Job A B) → Purse
  in-the-end p []       = p
  in-the-end p (j ∷ js) = in-the-end (afterwards p j) js

  bills : Purse → List (Job A B) → List Purse
  bills p []       = []
  bills p (j ∷ js) = bill p j ∷ bills (afterwards p j) js

  added-kept : (p : Purse) (j : Job A B) → bill p j ⊕ (unused (finds p j) ⊕ held r p) ≡ p
  added-kept p j = trans (sym (⊕-assoc (bill p j) (unused (finds p j)) (held r p)))
    (trans (cong (_⊕ held r p) (test-kept (granted r p) (first j) (second j))) (granted-and-held r p))

  free : (p : Purse) → Empty p → (j : Job A B) → bill p j ≡ nothing-spent
  free p e j = unread (granted r p) (granted-empty r p e) (first j) (second j)

  -- What is left is always the test's rest and what was held back.
  as-added : (p : Purse) (j : Job A B) → afterwards p j ≡ unused (finds p j) ⊕ held r p
  as-added p@(purse zero    c)       j = sym (trans (cong (_⊕ (unused (finds p j) ⊕ held r p)) (sym (free p (inl refl) j))) (added-kept p j))
  as-added p@(purse (suc b) zero)    j = sym (trans (cong (_⊕ (unused (finds p j) ⊕ held r p)) (sym (free p (inr refl) j))) (added-kept p j))
  as-added p@(purse (suc b) (suc c)) j = refl

  one-kept : (p : Purse) (j : Job A B) → bill p j ⊕ afterwards p j ≡ p
  one-kept p j = trans (cong (bill p j ⊕_) (as-added p j)) (added-kept p j)

total : List Purse → Purse
total []       = nothing-spent
total (p ∷ ps) = p ⊕ total ps

-- Everything that the tests of the sequence used, and what is left, is the allowance.
all-kept : {A B : Set} (r : Rule) (p : Purse) (js : List (Job A B)) → total (bills r p js) ⊕ in-the-end r p js ≡ p
all-kept r p []       = refl
all-kept r p (j ∷ js) = trans (⊕-assoc (bill r p j) (total (bills r (afterwards r p j) js)) (in-the-end r (afterwards r p j) js))
  (trans (cong (bill r p j ⊕_) (all-kept r (afterwards r p j) js)) (one-kept r p j))

-- One test uses no more than its rule allows.
Within : Purse → Purse → Set
Within p q = Σ Purse λ r → p ⊕ r ≡ q

one-within : {A B : Set} (x p : Purse) (j : Job A B) → Within (bill (at-most x) p j) x
one-within x@(purse a c) p@(purse b d) j =
  let q = unused (finds (at-most x) p j)
      m , e = within b a
      n , f = within d c
  in q ⊕ purse m n , trans (sym (⊕-assoc (bill (at-most x) p j) q (purse m n)))
       (trans (cong (_⊕ purse m n) (test-kept (granted (at-most x) p) (first j) (second j))) (both-equal e f))

all-within : {A B : Set} (r : Rule) (p : Purse) (js : List (Job A B)) → Within (total (bills r p js)) p
all-within r p js = in-the-end r p js , all-kept r p js

nothing-left : {A B : Set} (r : Rule) (p : Purse) → Empty p → (js : List (Job A B)) → (in-the-end r p js ≡ p) × (total (bills r p js) ≡ nothing-spent)
nothing-left r p e []       = refl , refl
nothing-left r p e (j ∷ js) = trans (cong (λ q → in-the-end r q js) same) (fst rest-of) ,
  trans (cong (_⊕ total (bills r (afterwards r p j) js)) unpaid) (trans (cong (λ q → total (bills r q js)) same) (snd rest-of))
  where
  rest-of = nothing-left r p e js
  unpaid = free r p e j
  same : afterwards r p j ≡ p
  same = trans (cong (_⊕ afterwards r p j) (sym unpaid)) (one-kept r p j)

------------------------------------------------------------------------
-- A sequence in two pieces: the second goes on with what the first has left.

infixr 5 _++ᴶ_
_++ᴶ_ : {X : Set} → List X → List X → List X
[]       ++ᴶ ys = ys
(x ∷ xs) ++ᴶ ys = x ∷ (xs ++ᴶ ys)

in-the-end-++ : {A B : Set} (r : Rule) (p : Purse) (is js : List (Job A B)) → in-the-end r p (is ++ᴶ js) ≡ in-the-end r (in-the-end r p is) js
in-the-end-++ r p []       js = refl
in-the-end-++ r p (i ∷ is) js = in-the-end-++ r (afterwards r p i) is js

------------------------------------------------------------------------
-- With enough for all of them, separate pairs are all found apart, and what they cost is known.

price : {A B : Set} → Job A B → Purse
price j = purse (nodes (first j) + nodes (second j)) (asks (splits (first j)) (second j))

prices : {A B : Set} → List (Job A B) → Purse
prices []       = nothing-spent
prices (j ∷ js) = price j ⊕ prices js

All : {X : Set} → (X → Set) → List X → Set
All P []       = ⊤
All P (x ∷ xs) = P x × All P xs

Apart : {A B : Set} → Job A B → Set
Apart j = Separate (first j) (second j)

found : {A B : Set} → Rule → Purse → List (Job A B) → List Bool
found r p []       = []
found r p (j ∷ js) = is-apart (finds r p j) ∷ found r (afterwards r p j) js

ones : {X : Set} → List X → List Bool
ones []       = []
ones (_ ∷ xs) = true ∷ ones xs

-- One more of each than they cost, because a test without a comparison left isn't begun
enough-for-all : {A B : Set} (js : List (Job A B)) (b c : Nat) → All Apart js
               → (found whole (prices js ⊕ purse (suc b) (suc c)) js ≡ ones js) × (in-the-end whole (prices js ⊕ purse (suc b) (suc c)) js ≡ purse (suc b) (suc c))
enough-for-all []       b c _        = refl , refl
enough-for-all (j ∷ js) b c (s , ss) =
  trans (cong (λ q → found whole q (j ∷ js)) (⊕-assoc (price j) (prices js) end)) (trans (cong (λ v → is-apart v ∷ found whole (afterwards whole P j) js) this-one) (cong (true ∷_) (trans (cong (λ q → found whole q js) goes) (fst later)))) ,
  trans (cong (λ q → in-the-end whole q (j ∷ js)) (⊕-assoc (price j) (prices js) end)) (trans (cong (λ q → in-the-end whole q js) goes) (snd later))
  where
  end = purse (suc b) (suc c)
  R = prices js ⊕ end
  P = price j ⊕ R
  later = enough-for-all js b c ss
  no-more : R ⊕ nothing-spent ≡ R
  no-more = both-equal (+-zero (looks R)) (+-zero (compares R))
  begun : (n x y : Nat) {A B : Set} (t : Tree A) (u : Tree B) → test (purse n (x + (y + suc c))) t u ≡ inspect n (x + (y + suc c)) t u
  begun n x y t u = subst (λ z → test (purse n z) t u ≡ inspect n z t u) (sym (trans (cong (x +_) (+-suc y c)) (+-suc x (y + c)))) refl
  this-one : finds whole P j ≡ apart (looks R) (compares R)
  this-one = trans (begun (looks P) (compares (price j)) (compares (prices js)) (first j) (second j)) (enough (looks R) (compares R) (first j) (second j) s)
  goes : afterwards whole P j ≡ R
  goes = trans (as-added whole P j) (trans (cong (λ v → unused v ⊕ nothing-spent) this-one) no-more)

------------------------------------------------------------------------
-- The answers, for CA20L's observers. A step carries what is left, so that a caller can go on
-- with a pair that wasn't known before.

record Step (C : Set) : Set where
  constructor step
  field
    result : Outcome C
    still  : Purse
open Step public

each : {X Y : Set} → (X → Y) → List X → List Y
each f []       = []
each f (x ∷ xs) = f x ∷ each f xs

module Answers {A B X C : Set} (f : Decisions → B → X) (use : Decisions → A → Nat → X → C) (h : Worker (A × B) C) where
  open Run f use h using (by-finding ; either-right)

  -- The finding is made once, for the answer and for the purse.
  by : Rule → Purse → Job A B → Finding → Step C
  by r p j v = step (by-finding (is-apart v) (limit j) (already j) (first j) (second j)) (goes-on r p v)

  ask : Rule → Purse → Job A B → Step C
  ask r p j = by r p j (finds r p j)

  series : Rule → Purse → List (Job A B) → List (Step C)
  series r p []       = []
  series r p (j ∷ js) = go (ask r p j)
    module Series where
    go : Step C → List (Step C)
    go s = s ∷ series r (still s) js

  searched : Job A B → Outcome C
  searched j = walk h (limit j) [] (already j) (pair (first j) (second j))

  series-++ : (r : Rule) (p : Purse) (is js : List (Job A B)) → series r p (is ++ᴶ js) ≡ series r p is ++ᴶ series r (in-the-end r p is) js
  series-++ r p []       js = refl
  series-++ r p (i ∷ is) js = cong (ask r p i ∷_) (series-++ r (afterwards r p i) is js)

  module _ (fits : (m : Nat) (own₁ own₂ : Decisions) (a : A) (b : B) → h m (own₂ ++ own₁) (a , b) ≡ one (use own₁ a m (f own₂ b))) where

    ask-right : (r : Rule) (p : Purse) (j : Job A B) → result (ask r p j) ≡ searched j
    ask-right r p j = either-right fits (first j) (second j) (limit j) (already j) (is-apart (finds r p j)) (test-separate (granted r p) (first j) (second j))

    series-right : (r : Rule) (p : Purse) (js : List (Job A B)) → each result (series r p js) ≡ each searched js
    series-right r p []       = refl
    series-right r p (j ∷ js) = trans (cong (_∷ each result (series r (afterwards r p j) js)) (ask-right r p j)) (cong (searched j ∷_) (series-right r (afterwards r p j) js))

------------------------------------------------------------------------
-- Pairs, and pairs with their decisions and the fuel they have left

module Pairs {A B : Set} = Answers {A} {B} (λ _ b → b) (λ _ a _ b → a , b) values
module Traces {A B : Set} = Answers {A} {B} (λ own b → own , b) (λ own₁ a m x → trace (a , snd x) (fst x ++ own₁) m) traces

each-same : {X Y : Set} {f g : X → Y} → ((x : X) → f x ≡ g x) → (xs : List X) → each f xs ≡ each g xs
each-same e []       = refl
each-same e (x ∷ xs) = trans (cong (_∷ _) (e x)) (cong (_ ∷_) (each-same e xs))

module _ {A B : Set} (r : Rule) (p : Purse) (js : List (Job A B)) where

  series-search : each result (Pairs.series r p js) ≡ each (λ j → search (limit j) (already j) (pair (first j) (second j))) js
  series-search = trans (Pairs.series-right (λ _ _ _ _ _ → refl) r p js) (each-same (λ j → walk-search (limit j) [] (already j) (pair (first j) (second j))) js)

  series-traced : each result (Traces.series r p js) ≡ each (λ j → traced (limit j) (already j) (pair (first j) (second j))) js
  series-traced = trans (Traces.series-right (λ _ _ _ _ _ → refl) r p js) (each-same (λ j → walk-traced (limit j) (already j) (pair (first j) (second j))) js)
