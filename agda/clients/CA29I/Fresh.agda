{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29I, the replies. `expected` is an account with names and requests only: it has no
-- places, no budget and no policy. Each number is answered in it by CA25F's selection from the
-- start. `as-expected` says that the pool tells just that, whatever was asked before, for each
-- budget and each policy. The only thing that a caller can see of the budget is whether a fork
-- began with places. So two budgets can't be told apart otherwise (`same-at-all-budgets`).
module CA29I.Fresh where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_ ; _==_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA13D.Arithmetic using (_≤ᵇ_)
open import CA14C.Program using (map)
open import CA14C.Project using () renaming (size to length)
open import CA25F.Select using (Won ; selected)
open import CA28Q.Bounded
open import CA28Q.Exact using (Right ; opened-right ; request-right ; evict-right)
open import CA29I.Pool

private variable
  A E F : Set
  m : Nat

------------------------------------------------------------------------
-- 1. The account

Entry : Set → Set
Entry A = Nat × Question A

record Account (A : Set) : Set where
  constructor account
  field
    slots   : Nat
    next    : Nat
    entries : List (Entry A)

-- What a caller is told, without the word on places
data Seen (A : Set) : Set where
  opened   : Nat → Seen A
  forked   : Nat → Seen A
  answered : (m : Nat) → Maybe (Won m A) → Seen A
  released cleared : Seen A
  declined : Refusal → Seen A

seen : Outcome A → Seen A
seen (opened x)     = opened x
seen (forked x _)   = forked x
seen (answered m a) = answered m a
seen released       = released
seen cleared        = cleared
seen (declined r)   = declined r

fresh : Question A → Nat → Seen A
fresh (question m ws f δ t) k = answered m (selected m ws f δ t k)

module _ {A : Set} where

  private
    Found : Set
    Found = Maybe (Entry A × List (Entry A))

  lookup-in : (s x k : Nat) → List (Entry A) → Found → Seen A × Account A
  lookup-in s x k all nothing             = declined no-session , account s x all
  lookup-in s x k all (just ((n , q) , es)) = fresh q k , account s x ((n , q) ∷ es)

  fork-in : (s x : Nat) → Bool → List (Entry A) → Found → Seen A × Account A
  fork-in s x _     all nothing             = declined no-session , account s x all
  fork-in s x false all (just _)            = declined no-slot , account s x all
  fork-in s x true  all (just ((n , q) , es)) = forked x , account s (suc x) ((x , q) ∷ (n , q) ∷ es)

  open-in : (s x : Nat) → Bool → List (Entry A) → Question A → Seen A × Account A
  open-in s x false all q = declined no-slot , account s x all
  open-in s x true  all q = opened x , account s (suc x) ((x , q) ∷ all)

  release-in : (s x : Nat) → List (Entry A) → Found → Seen A × Account A
  release-in s x all nothing         = declined no-session , account s x all
  release-in s x all (just (_ , es)) = released , account s x es

  clear-in : (s x : Nat) → List (Entry A) → Found → Seen A × Account A
  clear-in s x all nothing         = declined no-session , account s x all
  clear-in s x all (just (e , es)) = cleared , account s x (e ∷ es)

  expected-of : Command A → Account A → Seen A × Account A
  expected-of (open-new q) (account s x all) = open-in s x (length all < s) all q
  expected-of (fork n)     (account s x all) = fork-in s x (length all < s) all (taken fst n all)
  expected-of (lookup n k) (account s x all) = lookup-in s x k all (taken fst n all)
  expected-of (release n)  (account s x all) = release-in s x all (taken fst n all)
  expected-of (clear n _)  (account s x all) = clear-in s x all (taken fst n all)

  expected : List (Command A) → Account A → List (Seen A)
  expected []       a = []
  expected (c ∷ cs) a = fst (expected-of c a) ∷ expected cs (snd (expected-of c a))

entry : Live A → Entry A
entry (live n q _) = n , q

entries-of : Pool A → Account A
entries-of (pool s _ x Ss) = account s x (map entry Ss)

------------------------------------------------------------------------
-- 2. All of a list, and what `taken` does with it

All : (E → Set) → List E → Set
All P []       = ⊤
All P (x ∷ xs) = P x × All P xs

All-found : (E → Set) → Maybe (E × List E) → Set
All-found P nothing         = ⊤
All-found P (just (x , xs)) = P x × All P xs

taken-all : (P : E → Set) (name : E → Nat) (n : Nat) (xs : List E) → All P xs → All-found P (taken name n xs)
taken-all P name n []       h = tt
taken-all P name n (x ∷ xs) (h , hs) = by (n == name x)
  where
  put : (r : Maybe (_ × List _)) → All-found P r → All-found P (beside x r)
  put nothing         g        = tt
  put (just (y , ys)) (g , gs) = g , h , gs
  by : (b : Bool) → All-found P (taken-if b name n x xs)
  by true  = h , hs
  by false = put (taken name n xs) (taken-all P name n xs hs)

-- The one that is found has the name, and if none is found, nobody has it.
Named : (E → Nat) → Nat → List E → Maybe (E × List E) → Set
Named name n xs nothing        = All (λ x → (n == name x) ≡ false) xs
Named name n xs (just (y , _)) = (n == name y) ≡ true

taken-named : (name : E → Nat) (n : Nat) (xs : List E) → Named name n xs (taken name n xs)
taken-named name n []       = tt
taken-named name n (x ∷ xs) = by (n == name x) refl
  where
  put : (r : Maybe (_ × List _)) → (n == name x) ≡ false → Named name n xs r → Named name n (x ∷ xs) (beside x r)
  put nothing  e h = e , h
  put (just _) e h = h
  by : (b : Bool) → (n == name x) ≡ b → Named name n (x ∷ xs) (taken-if b name n x xs)
  by true  e = e
  by false e = put (taken name n xs) e (taken-named name n xs)

map-found : (E → F) → Maybe (E × List E) → Maybe (F × List F)
map-found f nothing         = nothing
map-found f (just (x , xs)) = just (f x , map f xs)

taken-map : (n : Nat) (Ss : List (Live A)) → taken fst n (map entry Ss) ≡ map-found entry (taken Live.name n Ss)
taken-map n []       = refl
taken-map n (S ∷ Ss) = by (n == Live.name S)
  where
  put : (r : Maybe (Live _ × List (Live _))) → beside (entry S) (map-found entry r) ≡ map-found entry (beside S r)
  put nothing  = refl
  put (just _) = refl
  by : (b : Bool) → taken-if b fst n (entry S) (map entry Ss) ≡ map-found entry (taken-if b Live.name n S Ss)
  by true  = refl
  by false = trans (cong (beside (entry S)) (taken-map n Ss)) (put (taken Live.name n Ss))

map-length : (f : E → F) (xs : List E) → length (map f xs) ≡ length xs
map-length f []       = refl
map-length f (_ ∷ xs) = cong suc (map-length f xs)

------------------------------------------------------------------------
-- 3. Each session is one of its request

RightFor : (q : Question A) → Bounded A (Question.width q) → Set
RightFor (question m ws f δ t) = Right m ws f δ t

Good : Live A → Set
Good (live _ q S) = RightFor q S

evict-good : (q : Question A) (bs : List Bool) (S : Bounded A (Question.width q)) → RightFor q S → RightFor q (evict bs S)
evict-good (question m ws f δ t) = evict-right m ws f δ t

-- The limit isn't in `Right`.
request-good : (q : Question A) (l : Nat) (S : Bounded A (Question.width q)) → RightFor q S → (k : Nat)
             → (answered (Question.width q) (fst (request (limited l S) k)) ≡ fresh q k) × RightFor q (snd (request (limited l S) k))
request-good (question m ws f δ t) l S@(bounded _ cs s u i) g k = cong (answered m) (fst now) , snd now
  where now = request-right m ws f δ t (limited l S) g k

given-up-good : (ns : List Nat) (S : Live A) → Good S → Good (given-up ns S) × (entry (given-up ns S) ≡ entry S)
given-up-good ns S@(live n q T) g = by (among n ns)
  where
  by : (b : Bool) → Good (given-up-if b S) × (entry (given-up-if b S) ≡ entry S)
  by true  = evict-good q [] T g , refl
  by false = g , refl

private
  two : {a a′ : E} {as as′ : List E} → a ≡ a′ → as ≡ as′ → a ∷ as ≡ a′ ∷ as′
  two refl refl = refl

all-given-up-good : (ns : List Nat) (Ss : List (Live A)) → All Good Ss → All Good (all-given-up ns Ss) × (map entry (all-given-up ns Ss) ≡ map entry Ss)
all-given-up-good ns []       h        = tt , refl
all-given-up-good ns (S ∷ Ss) (h , hs) = (fst one , fst more) , two (snd one) (snd more)
  where
  one  = given-up-good ns S h
  more = all-given-up-good ns Ss hs

-- Room is made without a change of any name or request.
roomy-good : (p : Policy) (b n : Nat) (S : Live A) (Ss : List (Live A)) → Good S → All Good Ss
           → Σ (Live A) λ S′ → Σ (List (Live A)) λ Ss′ → (roomy p b n S Ss ≡ (S′ , Ss′)) × ((Good S′ × All Good Ss′) × ((entry S′ ≡ entry S) × (map entry Ss′ ≡ map entry Ss)))
roomy-good p b n S Ss g gs = by ((n + (charge-of S + charge Ss)) ≤ᵇ b)
  where
  ns  = p b n (charges (S ∷ Ss))
  one = given-up-good ns S g
  all = all-given-up-good ns Ss gs
  by : (c : Bool) → Σ (Live _) λ S′ → Σ (List (Live _)) λ Ss′ → (roomy-if c p b n S Ss ≡ (S′ , Ss′)) × ((Good S′ × All Good Ss′) × ((entry S′ ≡ entry S) × (map entry Ss′ ≡ map entry Ss)))
  by true  = S , Ss , refl , (g , gs) , refl , refl
  by false = given-up ns S , all-given-up ns Ss , refl , (fst one , fst all) , snd one , snd all

------------------------------------------------------------------------
-- 4. One command, and a history

AllGood : Pool A → Set
AllGood P = All Good (Pool.sessions P)

-- What is told agrees with the account, and so does the pool behind it.
Agrees : Seen A × Account A → Told A → Set
Agrees e (o , P) = ((seen o ≡ fst e) × (entries-of P ≡ snd e)) × AllGood P

module _ {A : Set} (p : Policy) where

  private
    Found : Set
    Found = Maybe (Live A × List (Live A))

    looked-up-good : (s b x k : Nat) (S : Live A) (Ss : List (Live A)) → Good S → All Good Ss
                   → Agrees (fresh (Live.about S) k , account s x (entry S ∷ map entry Ss)) (looked-up p s b x k (S , Ss))
    looked-up-good s b x k (live n q S) Ss g gs = (fst now , refl) , (snd now , gs)
      where now = request-good q (b - charge Ss) S g k

    on-lookup-good : (s b x k : Nat) (all : List (Live A)) (r : Found) → All Good all → All-found Good r
                   → Agrees (lookup-in s x k (map entry all) (map-found entry r)) (on-lookup p s b x k all r)
    on-lookup-good s b x k all nothing         h _        = (refl , refl) , h
    on-lookup-good s b x k all (just (S@(live n q T) , Ss)) h (g , gs) with roomy-good p b (wants T k) S Ss g gs
    ... | S′ , Ss′ , e , (g′ , gs′) , e₁ , e₂ = subst (Agrees (fresh q k , account s x ((n , q) ∷ map entry Ss))) (cong (looked-up p s b x k) (sym e))
      (subst (λ a → Agrees a (looked-up p s b x k (S′ , Ss′))) (cong₂ (λ a as → fresh (snd a) k , account s x (a ∷ as)) e₁ e₂) (looked-up-good s b x k S′ Ss′ g′ gs′))
      where
      cong₂ : {X Y Z : Set} (f : X → Y → Z) {a a′ : X} {b b′ : Y} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
      cong₂ f refl refl = refl

    copied-good : (s b x : Nat) (S : Live A) (Ss : List (Live A)) → Good S → All Good Ss
                → Agrees (forked x , account s (suc x) ((x , Live.about S) ∷ entry S ∷ map entry Ss)) (copied-if-room p s b x (S , Ss))
    copied-good s b x S@(live n q T) Ss g gs = by ((charge-of S + (charge-of S + charge Ss)) ≤ᵇ b)
      where
      by : (c : Bool) → Agrees (forked x , account s (suc x) ((x , q) ∷ (n , q) ∷ map entry Ss)) (copied p s b x c (S , Ss))
      by true  = (refl , refl) , (g , g , gs)
      by false = (refl , refl) , (evict-good q [] T g , g , gs)

    on-fork-good : (s b x : Nat) (c : Bool) (all : List (Live A)) (r : Found) → All Good all → All-found Good r
                 → Agrees (fork-in s x c (map entry all) (map-found entry r)) (on-fork p s b x c all r)
    on-fork-good s b x false all nothing          h _ = (refl , refl) , h
    on-fork-good s b x true  all nothing          h _ = (refl , refl) , h
    on-fork-good s b x false all (just (live _ _ _ , _)) h _ = (refl , refl) , h
    on-fork-good s b x true  all (just (S@(live n q T) , Ss)) h (g , gs) with roomy-good p b (charge-of S) S Ss g gs
    ... | S′ , Ss′ , e , (g′ , gs′) , e₁ , e₂ = subst (Agrees (forked x , account s (suc x) ((x , q) ∷ (n , q) ∷ map entry Ss))) (cong (copied-if-room p s b x) (sym e))
      (subst (λ a → Agrees a (copied-if-room p s b x (S′ , Ss′))) (cong₂ (λ a as → forked x , account s (suc x) ((x , snd a) ∷ a ∷ as)) e₁ e₂) (copied-good s b x S′ Ss′ g′ gs′))
      where
      cong₂ : {X Y Z : Set} (f : X → Y → Z) {a a′ : X} {b b′ : Y} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
      cong₂ f refl refl = refl

    on-open-good : (s b x : Nat) (c : Bool) (all : List (Live A)) (q : Question A) → All Good all → Agrees (open-in s x c (map entry all) q) (on-open p s b x c all q)
    on-open-good s b x false all q                      h = (refl , refl) , h
    on-open-good s b x true  all (question m ws f δ t) h = (refl , refl) , (opened-right m ws f δ t 0 , h)

    on-release-good : (s b x : Nat) (all : List (Live A)) (r : Found) → All Good all → All-found Good r → Agrees (release-in s x (map entry all) (map-found entry r)) (on-release p s b x all r)
    on-release-good s b x all nothing         h _        = (refl , refl) , h
    on-release-good s b x all (just (S , Ss)) h (g , gs) = (refl , refl) , gs

    on-clear-good : (s b x : Nat) (bs : List Bool) (all : List (Live A)) (r : Found) → All Good all → All-found Good r
                  → Agrees (clear-in s x (map entry all) (map-found entry r)) (on-clear p s b x bs all r)
    on-clear-good s b x bs all nothing                   h _        = (refl , refl) , h
    on-clear-good s b x bs all (just (live n q S , Ss)) h (g , gs) = (refl , refl) , (evict-good q bs S g , gs)

  told-good : (c : Command A) (P : Pool A) → AllGood P → Agrees (expected-of c (entries-of P)) (told p c P)
  told-good (open-new q) (pool s b x all) h =
    subst (λ l → Agrees (open-in s x (l < s) (map entry all) q) (on-open p s b x (length all < s) all q)) (sym (map-length entry all)) (on-open-good s b x (length all < s) all q h)
  told-good (fork n) (pool s b x all) h =
    subst (λ l → Agrees (fork-in s x (l < s) (map entry all) (taken fst n (map entry all))) (told p (fork n) (pool s b x all))) (sym (map-length entry all))
      (subst (λ r → Agrees (fork-in s x (length all < s) (map entry all) r) (told p (fork n) (pool s b x all))) (sym (taken-map n all))
        (on-fork-good s b x (length all < s) all (taken Live.name n all) h (taken-all Good Live.name n all h)))
  told-good (lookup n k) (pool s b x all) h =
    subst (λ r → Agrees (lookup-in s x k (map entry all) r) (told p (lookup n k) (pool s b x all))) (sym (taken-map n all)) (on-lookup-good s b x k all (taken Live.name n all) h (taken-all Good Live.name n all h))
  told-good (release n) (pool s b x all) h =
    subst (λ r → Agrees (release-in s x (map entry all) r) (told p (release n) (pool s b x all))) (sym (taken-map n all)) (on-release-good s b x all (taken Live.name n all) h (taken-all Good Live.name n all h))
  told-good (clear n bs) (pool s b x all) h =
    subst (λ r → Agrees (clear-in s x (map entry all) r) (told p (clear n bs) (pool s b x all))) (sym (taken-map n all)) (on-clear-good s b x bs all (taken Live.name n all) h (taken-all Good Live.name n all h))

  -- What a caller sees of a whole history
  seen-in : List (Command A) → Pool A → List (Seen A)
  seen-in cs P = map (λ r → seen (fst r)) (history p cs P)

  history-good : (cs : List (Command A)) (P : Pool A) → AllGood P → seen-in cs P ≡ expected cs (entries-of P)
  history-good []       P h = refl
  history-good (c ∷ cs) P h = two (fst (fst now)) (trans (history-good cs (snd (told p c P)) (snd now)) (cong (expected cs) (snd (fst now))))
    where now = told-good c P h

  as-expected : (s b : Nat) (cs : List (Command A)) → seen-in cs (empty s b) ≡ expected cs (account s 0 [])
  as-expected s b cs = history-good cs (empty s b) tt

same-at-all-budgets : (p p′ : Policy) (s b b′ : Nat) (cs : List (Command A)) → seen-in p cs (empty s b) ≡ seen-in p′ cs (empty s b′)
same-at-all-budgets p p′ s b b′ cs = trans (as-expected p s b cs) (sym (as-expected p′ s b′ cs))
