{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29I, closed cases with results written by hand, and wrong ways refuted.
module CA29I.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Runtime using (ret ; choice ; _≤_)
open import CA14C.Program using (map)
open import CA20C.Controls using (x ; y ; xyz)
open import CA24L.Controls using (xy ; second-first)
open import CA25F.Controls using (gaps)
open import CA27G.Controls using (value)
open import CA28Q.Bounded
open import CA29I.Fresh using (Seen ; seen-in ; expected ; account)
open import CA29I.Pool
open import CA29I.Within using (held-in)

------------------------------------------------------------------------
-- 1. CA25F's example. Its three keys are open, so the first number adds three places. The
-- successes have the results 0, 2, 2, 5, 6 and 7. And one key, with the results 10 and 11.

six two : Question Nat
six = question 3 xyz 3 [] gaps
two = question 1 (x , tt) 1 [] (choice x (ret 10) (ret 11))

-- An outcome in short: for a number only the result
data Word : Set where
  new new-shared new-cold : Nat → Word
  gave : Maybe Nat → Word
  done : Word
  no   : Refusal → Word

word : Outcome Nat → Word
word (opened n)        = new n
word (forked n shared) = new-shared n
word (forked n cold)   = new-cold n
word (answered m a)    = gave (value a)
word released          = done
word cleared           = done
word (declined r)      = no r

words : Policy → (slots budget : Nat) → List (Command Nat) → List Word
words p s b cs = map (λ r → word (fst r)) (history p cs (empty s b))

-- How many places there are behind each command, and how many each session has at the end
held : Policy → (slots budget : Nat) → List (Command Nat) → List Nat
held p s b cs = map (λ r → held-in (Pool.sessions (snd r))) (history p cs (empty s b))

at-the-end : Policy → (slots budget : Nat) → List (Command Nat) → List (Nat × Nat)
at-the-end p s b cs = last (history p cs (empty s b))
  where
  last : List (Told Nat) → List (Nat × Nat)
  last []             = []
  last ((_ , P) ∷ []) = charges (Pool.sessions P)
  last (_ ∷ r ∷ rs)   = last (r ∷ rs)

------------------------------------------------------------------------
-- 2. Many cold forks: four slots, and room for two of them

cold-forks : List (Command Nat)
cold-forks = open-new six ∷ fork 0 ∷ fork 0 ∷ fork 0 ∷ fork 0 ∷ lookup 0 0 ∷ lookup 1 0 ∷ lookup 2 0 ∷ lookup 3 5 ∷ []

its-words : List Word
its-words = new 0 ∷ new-shared 1 ∷ new-shared 2 ∷ new-shared 3 ∷ no no-slot ∷ gave (just 0) ∷ gave (just 0) ∷ gave (just 0) ∷ gave (just 7) ∷ []

many-cold : (words keep-all 4 6 cold-forks ≡ its-words) × (words oldest-first 4 6 cold-forks ≡ its-words)
many-cold = refl , refl

-- The first two keep their places. Or the last two have them.
many-cold-places : (held keep-all 4 6 cold-forks ≡ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 3 ∷ 6 ∷ 6 ∷ 6 ∷ []) × (held oldest-first 4 6 cold-forks ≡ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 3 ∷ 6 ∷ 6 ∷ 6 ∷ [])
                 × (at-the-end keep-all 4 6 cold-forks ≡ (3 , 0) ∷ (2 , 0) ∷ (1 , 3) ∷ (0 , 3) ∷ [])
                 × (at-the-end oldest-first 4 6 cold-forks ≡ (3 , 3) ∷ (2 , 3) ∷ (1 , 0) ∷ (0 , 0) ∷ [])
many-cold-places = refl , refl , refl , refl

------------------------------------------------------------------------
-- 3. One hot prefix. In memory there are three places all the time, and each fork is charged
-- for them. With room for nine the third fork begins cold, or the oldest one gives them up.

hot-prefix : List (Command Nat)
hot-prefix = open-new six ∷ lookup 0 0 ∷ fork 0 ∷ fork 0 ∷ fork 0 ∷ lookup 3 0 ∷ []

hot : (words keep-all 9 9 hot-prefix ≡ new 0 ∷ gave (just 0) ∷ new-shared 1 ∷ new-shared 2 ∷ new-cold 3 ∷ gave (just 0) ∷ [])
    × (words oldest-first 9 9 hot-prefix ≡ new 0 ∷ gave (just 0) ∷ new-shared 1 ∷ new-shared 2 ∷ new-shared 3 ∷ gave (just 0) ∷ [])
    × (at-the-end keep-all 9 9 hot-prefix ≡ (3 , 0) ∷ (0 , 3) ∷ (2 , 3) ∷ (1 , 3) ∷ [])
    × (at-the-end oldest-first 9 9 hot-prefix ≡ (3 , 3) ∷ (0 , 3) ∷ (2 , 3) ∷ (1 , 0) ∷ [])
hot = refl , refl , refl , refl

------------------------------------------------------------------------
-- 4. Release before reuse, with room for one session's places. A name isn't given again.

reuse : List (Command Nat)
reuse = open-new six ∷ lookup 0 0 ∷ fork 0 ∷ release 0 ∷ lookup 1 0 ∷ lookup 0 0 ∷ open-new two ∷ lookup 2 1 ∷ []

released-first : (words keep-all 2 3 reuse ≡ new 0 ∷ gave (just 0) ∷ new-cold 1 ∷ done ∷ gave (just 0) ∷ no no-session ∷ new 2 ∷ gave (just 11) ∷ [])
               × (held keep-all 2 3 reuse ≡ 0 ∷ 3 ∷ 3 ∷ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ [])
released-first = refl , refl

-- Without the release, the fork has no room for its places.
not-released : held keep-all 2 3 (open-new six ∷ lookup 0 0 ∷ fork 0 ∷ lookup 1 0 ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ []
not-released = refl

------------------------------------------------------------------------
-- 5. Edges: no slot, no budget, numbers past the end, a part that is cleared, names that
-- nobody has, and a budget that is too small for one number

edges : (words keep-all 0 9 (open-new six ∷ lookup 0 0 ∷ []) ≡ no no-slot ∷ no no-session ∷ [])
      × (words oldest-first 1 0 (open-new six ∷ lookup 0 3 ∷ lookup 0 6 ∷ clear 0 [] ∷ clear 7 [] ∷ release 7 ∷ fork 7 ∷ []) ≡ new 0 ∷ gave (just 5) ∷ gave nothing ∷ done ∷ no no-session ∷ no no-session ∷ no no-session ∷ [])
      × (held keep-all 1 9 (open-new six ∷ lookup 0 0 ∷ lookup 0 5 ∷ lookup 0 6 ∷ clear 0 (true ∷ []) ∷ []) ≡ 0 ∷ 3 ∷ 5 ∷ 5 ∷ 3 ∷ [])
      × (held oldest-first 2 2 (open-new two ∷ lookup 0 0 ∷ open-new six ∷ lookup 1 0 ∷ []) ≡ 0 ∷ 1 ∷ 1 ∷ 1 ∷ [])
edges = refl , refl , refl , refl

-- A policy may do what it likes, also ask all to give up everything each time.
all-of-them : Policy
all-of-them b n cs = map fst cs

any-policy : (words all-of-them 4 6 cold-forks ≡ its-words) × (held all-of-them 4 6 cold-forks ≡ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 3 ∷ 6 ∷ 3 ∷ 6 ∷ [])
any-policy = refl , refl

------------------------------------------------------------------------
-- 6. Wrong: a fork isn't charged for places that it shares. The session then says that it
-- has none, and the sum is right only until one of the two goes on.

free-fork : Nat → Pool Nat → Pool Nat
free-fork n (pool s b x Ss) = by (taken Live.name n Ss)
  where
  uncharged : {m : Nat} → Bounded Nat m → Bounded Nat m
  uncharged (bounded l cs z u i) = bounded l cs z 0 i
  by : Maybe (Live Nat × List (Live Nat)) → Pool Nat
  by nothing                 = pool s b x Ss
  by (just (live k q S , Ts)) = pool s b (suc x) (live x q (uncharged S) ∷ live k q S ∷ Ts)

-- What the pool charges after a session with three places was forked, and what is held
one-asked : Pool Nat
one-asked = last (history keep-all (open-new six ∷ lookup 0 0 ∷ []) (empty 9 3))
  where
  last : List (Told Nat) → Pool Nat
  last []             = empty 9 3
  last ((_ , P) ∷ []) = P
  last (_ ∷ r ∷ rs)   = last (r ∷ rs)

free-is-wrong : (charge (Pool.sessions (free-fork 0 one-asked)) ≡ 3) × (held-in (Pool.sessions (free-fork 0 one-asked)) ≡ 6)
free-is-wrong = refl , refl

not-free : (held-in (Pool.sessions (free-fork 0 one-asked)) ≤ Pool.budget one-asked) → ⊥
not-free ()

-- Sharing is lost when the first one is cleared and asks for another success: then there are
-- six places in memory, and the pool would still say three.
lost-sharing : held-in (Pool.sessions (snd (told keep-all (lookup 0 0) (snd (told keep-all (clear 0 []) (free-fork 0 one-asked)))))) ≡ 6
lost-sharing = refl

-- The fork of this step, at the same place
charged-fork : held-in (Pool.sessions (snd (told keep-all (fork 0) one-asked))) ≡ 3
charged-fork = refl

------------------------------------------------------------------------
-- 7. Wrong: a name is given again after a release. Then an old name gives answers about
-- another request.

reused-names : Pool Nat → Pool Nat
reused-names (pool s b x Ss) = pool s b (x - 1) Ss

behind : (cs : List (Command Nat)) → Pool Nat → Pool Nat
behind []       P = P
behind (c ∷ cs) P = behind cs (snd (told keep-all c P))

one-gone : Pool Nat
one-gone = behind (open-new six ∷ release 0 ∷ []) (empty 9 9)

-- 0 was the session about `six`, whose success 1 has the result 2.
other-request : word (fst (told keep-all (lookup 0 1) (snd (told keep-all (open-new two) (reused-names one-gone))))) ≡ gave (just 11)
other-request = refl

old-name : word (fst (told keep-all (lookup 0 1) (snd (told keep-all (open-new two) one-gone)))) ≡ no no-session
old-name = refl

-- The account of CA29I.Fresh says the same for the long histories.
as-the-account : (seen-in oldest-first reuse (empty 2 3) ≡ expected reuse (account 2 0 [])) × (seen-in oldest-first cold-forks (empty 4 1) ≡ expected cold-forks (account 4 0 []))
as-the-account = refl , refl
