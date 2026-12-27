{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27G, the part that runs: CA25F's selection for many numbers of one request. The
-- answers are read from an index, a binary tree over the open requested keys. It starts as
-- the list of the successful paths, and each request reads only the places on its way that
-- no earlier one has read. A place that is read keeps the count of its side `false` and
-- gives its paths away. If no path drew the key, both sides hold the same paths, so they
-- share one index below. No proof is here.
module CA27G.Index where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Runtime using (ID ; Tree ; Decisions ; decided)
open import CA14C.Program using (Keys ; Bits)
open import CA18D.Keyed using (bit-of)
open import CA18D.Word using (known)
open import CA20C.Ends using (won ; lost ; halted)
open import CA22G.Success using (rest)
open import CA22H.Exact using (member)
open import CA22H.Index using (Index ; put ; start)
open import CA23P.Select using (Marked ; from-index)
open import CA25F.Select using (Path ; Won ; kept ; total ; ahead ; nth)

private variable
  A I : Set

------------------------------------------------------------------------
-- 1. What is held

-- Paths, or one side of them that nobody has asked for yet
data Cell (A : Set) : Set where
  ready : List (Path A) → Cell A
  later : ID → Bool → List (Path A) → Cell A

content : Cell A → List (Path A)
content (ready cs)     = cs
content (later i b cs) = kept i b cs

-- An open key that was read: the number of successes with `false`, and what is below. After
-- `same` that is one index for both bits, so it must not say which bit was taken.
data Place (I : Set) : Set where
  same  : Nat → I → Place I
  split : Nat → (l r : I) → Place I

data Node (A I : Set) : Set where
  unread : Cell A → Node A I
  read   : Place I → Node A I

-- `fs` marks the positions whose key is open and stands there first. The others have a bit
-- already, and the index has no place for them.
Held : Set → (m : Nat) → Bits m → Set
Held A zero    _            = Cell A
Held A (suc m) (true , fs)  = Node A (Held A m fs)
Held A (suc m) (false , fs) = Held A m fs

seat : (m : Nat) (fs : Bits m) → Cell A → Held A m fs
seat zero    _            c = c
seat (suc m) (true , fs)  c = unread c
seat (suc m) (false , fs) c = seat m fs c

------------------------------------------------------------------------
-- 2. An open key is read for the first time

drawn : ID → List (Path A) → Bool
drawn i []             = false
drawn i ((r , _) ∷ cs) = known (decided i r) || drawn i cs

-- What either side holds if no path drew the key
halved : List (Path A) → List (Path A)
halved []                  = []
halved ((r , v , ss) ∷ cs) = (r , v , rest ss) ∷ halved cs

look    : (m : Nat) (fs : Bits m) → ID → List (Path A) → Place (Held A m fs)
look-at : Bool → (m : Nat) (fs : Bits m) → ID → List (Path A) → Place (Held A m fs)
shared  : (m : Nat) (fs : Bits m) → List (Path A) → Place (Held A m fs)
parted  : (m : Nat) (fs : Bits m) → ID → List (Path A) → List (Path A) → Place (Held A m fs)
look m fs i cs = look-at (drawn i cs) m fs i cs
look-at false m fs i cs = shared m fs (halved cs)
look-at true  m fs i cs = parted m fs i cs (kept i false cs)
shared m fs ls      = same (total ls) (seat m fs (ready ls))
parted m fs i cs ls = split (total ls) (seat m fs (ready ls)) (seat m fs (later i true cs))

------------------------------------------------------------------------
-- 3. One number: the row, and the index as it is then

Found : Set → (m : Nat) → Bits m → Set
Found A m fs = Maybe (Won m A) × Held A m fs

at-end : List (Path A) → Nat → Maybe (Won 0 A) × Cell A
at-end cs k = nth cs k , ready cs

onto-same : {m : Nat} {fs : Bits m} → Bool → Nat → Found A m fs → Found A (suc m) (true , fs)
onto-same b s (a , t) = ahead b a , read (same s t)

onto-left onto-right : {m : Nat} {fs : Bits m} → Nat → Held A m fs → Found A m fs → Found A (suc m) (true , fs)
onto-left  s r (a , l) = ahead false a , read (split s l r)
onto-right s l (a , r) = ahead true a , read (split s l r)

find     : (m : Nat) (fs : Bits m) → Decisions → Keys m → Held A m fs → Nat → Found A m fs
at-place : (m : Nat) (fs : Bits m) → Decisions → ID → Keys m → Place (Held A m fs) → Nat → Found A (suc m) (true , fs)
in-same  : Bool → (m : Nat) (fs : Bits m) → Decisions → ID → Keys m → Nat → Held A m fs → Nat → Found A (suc m) (true , fs)
in-split : Bool → (m : Nat) (fs : Bits m) → Decisions → ID → Keys m → Nat → (l r : Held A m fs) → Nat → Found A (suc m) (true , fs)
find zero    _            ε _        c          k = at-end (content c) k
find (suc m) (false , fs) ε (i , is) t          k = known-bit (bit-of (decided i ε)) (find m fs ε is t k)
  where
  known-bit : Bool → Found _ m fs → Found _ (suc m) (false , fs)
  known-bit b (a , t) = ahead b a , t
find (suc m) (true , fs)  ε (i , is) (unread c) k = at-place m fs ε i is (look m fs i (content c)) k
find (suc m) (true , fs)  ε (i , is) (read p)   k = at-place m fs ε i is p k
at-place m fs ε i is (same s t)    k = in-same (k < s) m fs ε i is s t k
at-place m fs ε i is (split s l r) k = in-split (k < s) m fs ε i is s l r k
in-same true   m fs ε i is s t k = onto-same false s (find m fs ((i , false) ∷ ε) is t k)
in-same false  m fs ε i is s t k = onto-same true s (find m fs ((i , true) ∷ ε) is t (k - s))
in-split true  m fs ε i is s l r k = onto-left s r (find m fs ((i , false) ∷ ε) is l k)
in-split false m fs ε i is s l r k = onto-right s l (find m fs ((i , true) ∷ ε) is r (k - s))

------------------------------------------------------------------------
-- 4. The start: one search, with CA23P's count of the open keys on each path

first-open  : (m : Nat) → Keys m → Index → Bits m
first-openC : Bool → (m : Nat) → ID → Keys m → Index → Bits (suc m)
first-open zero    _        t = tt
first-open (suc m) (i , is) t = first-openC (member i t) m i is t
first-openC true  m i is t = true , first-open m is (put i false t)
first-openC false m i is t = false , first-open m is t

winning : List (Marked A) → List (Path A)
winning []                               = []
winning (((r , won v) , (_ , ss)) ∷ ms)  = (r , v , ss) ∷ winning ms
winning (((r , lost) , _) ∷ ms)          = winning ms
winning (((r , halted) , _) ∷ ms)        = winning ms

------------------------------------------------------------------------
-- 5. What a caller uses. A session holds its own request, so a number is never read with the
-- keys or decisions of another one.

record Session (A : Set) (m : Nat) : Set where
  constructor session
  field
    keys  : Keys m
    given : Decisions
    opens : Bits m
    held  : Held A m opens

opened : (m : Nat) → Keys m → Nat → Decisions → Tree A → Session A m
opened {A} m ws f δ t = from (start m ws δ)
  where
  at : Index → Bits m → Session A m
  at n fs = session ws δ fs (seat m fs (ready (winning (from-index f δ n t))))
  from : Index → Session A m
  from n = at n (first-open m ws n)

ask : {m : Nat} → Session A m → Nat → Maybe (Won m A) × Session A m
ask {A} {m} (session ws δ fs h) k = again (find m fs δ ws h k)
  where
  again : Found A m fs → Maybe (Won m A) × Session A m
  again (a , h) = a , session ws δ fs h

-- After some numbers, whatever they were
after : {m : Nat} → List Nat → Session A m → Session A m
after []       s = s
after (k ∷ ks) s = after ks (snd (ask s k))

-- All answers, in order
answers : {m : Nat} → Session A m → List Nat → List (Maybe (Won m A))
answers     s []       = []
answers {A} {m} s (k ∷ ks) = more (ask s k)
  where
  more : Maybe (Won m A) × Session A m → List (Maybe (Won m A))
  more (a , s) = a ∷ answers s ks

------------------------------------------------------------------------
-- 6. How much is held: places read, cells, and paths in the cells

record Amount : Set where
  constructor amount
  field
    places cells paths-held : Nat

infixl 6 _⊕_
_⊕_ : Amount → Amount → Amount
amount a b c ⊕ amount a′ b′ c′ = amount (a + a′) (b + b′) (c + c′)

in-cell : Cell A → Amount
in-cell c = amount 0 1 (many c)
  where
  length : List (Path _) → Nat
  length []       = 0
  length (_ ∷ cs) = suc (length cs)
  many : Cell _ → Nat
  many (ready cs)     = length cs
  many (later _ _ cs) = length cs

weigh : (m : Nat) (fs : Bits m) → Held A m fs → Amount
weigh zero    _            c                    = in-cell c
weigh (suc m) (false , fs) t                    = weigh m fs t
weigh (suc m) (true , fs)  (unread c)           = in-cell c
weigh (suc m) (true , fs)  (read (same s t))    = amount 1 0 0 ⊕ weigh m fs t
weigh (suc m) (true , fs)  (read (split s l r)) = amount 1 0 0 ⊕ weigh m fs l ⊕ weigh m fs r

held-by : {m : Nat} → Session A m → Amount
held-by {m = m} (session _ _ fs h) = weigh m fs h
