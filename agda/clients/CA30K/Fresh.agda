{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30K, the replies. They are those of CA29I's account, which has names and requests
-- only: each number is answered by CA25F's selection from the start (`as-expected`). So the
-- pool tells the same as CA29I's, at any two budgets and with any two policies (`as-before`),
-- but for the word on whether a fork began with places. Here it always has those of the other.
module CA30K.Fresh where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA13D.Arithmetic using (_≤ᵇ_)
open import CA14C.Program using (map)
open import CA14C.Project using () renaming (size to length)
open import CA28Q.Bounded using (Bounded ; evict ; request)
open import CA28Q.Exact using (opened-right)
open import CA29I.Fresh using (Entry ; Account ; account ; Seen ; seen ; opened ; forked ; answered ; released ; cleared ; declined ; fresh ; expected ; expected-of
  ; lookup-in ; fork-in ; open-in ; release-in ; clear-in ; All ; All-found ; taken-all ; map-found ; map-length ; Good ; evict-good ; request-good)
import CA29I.Fresh as Each
import CA29I.Pool as Each-pool
open import CA30K.Pool hiding (opened ; forked ; answered ; released ; cleared ; declined)

private variable
  A : Set

entry : Tagged A → Entry A
entry T = Each.entry (Tagged.on T)

taken-map : (n : Nat) (Ts : List (Tagged A)) → taken fst n (map entry Ts) ≡ map-found entry (taken name-of n Ts)
taken-map n []       = refl
taken-map n (T ∷ Ts) = by (n Agda.Builtin.Nat.== name-of T)
  where
  put : (r : Maybe (Tagged _ × List (Tagged _))) → beside (entry T) (map-found entry r) ≡ map-found entry (beside T r)
  put nothing  = refl
  put (just _) = refl
  by : (b : Bool) → Each-pool.taken-if b fst n (entry T) (map entry Ts) ≡ map-found entry (Each-pool.taken-if b name-of n T Ts)
  by true  = refl
  by false = trans (cong (beside (entry T)) (taken-map n Ts)) (put (taken name-of n Ts))

Right-one : Tagged A → Set
Right-one T = Good (Tagged.on T)

private
  two : {X Y Z : Set} (f : X → Y → Z) {a a′ : X} {b b′ : Y} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
  two f refl refl = refl

emptied-good : (ns : List Nat) (T : Tagged A) → Right-one T → Right-one (emptied ns T) × (entry (emptied ns T) ≡ entry T)
emptied-good ns T@(tagged (live n q S) nothing)  g = g , refl
emptied-good ns T@(tagged (live n q S) (just i)) g = by (among i ns)
  where
  by : (b : Bool) → Right-one (emptied-if b T) × (entry (emptied-if b T) ≡ entry T)
  by true  = evict-good q [] S g , refl
  by false = g , refl

all-emptied-good : (ns : List Nat) (Ts : List (Tagged A)) → All Right-one Ts → All Right-one (map (emptied ns) Ts) × (map entry (map (emptied ns) Ts) ≡ map entry Ts)
all-emptied-good ns []       h        = tt , refl
all-emptied-good ns (T ∷ Ts) (h , hs) = (fst one , fst others) , two _∷_ (snd one) (snd others)
  where
  one    = emptied-good ns T h
  others = all-emptied-good ns Ts hs

-- Room is made without a change of any name or request.
Same : Tagged A → List (Tagged A) → Tagged A × List (Tagged A) → Set
Same T Ts (T′ , Ts′) = (Right-one T′ × All Right-one Ts′) × ((entry T′ ≡ entry T) × (map entry Ts′ ≡ map entry Ts))

roomy-good : (p : Policy) (b i n : Nat) (T : Tagged A) (Ts : List (Tagged A)) → Right-one T → All Right-one Ts → Same T Ts (roomy p b i n T Ts)
roomy-good p b i n T Ts g gs = by ((n + charge (T ∷ Ts)) ≤ᵇ b)
  where
  ns  = p b n (told-to i T Ts)
  one = emptied-good ns T g
  all = all-emptied-good ns Ts gs
  by : (c : Bool) → Same T Ts (roomy-if c p b i n T Ts)
  by true  = (g , gs) , refl , refl
  by false = (fst one , fst all) , snd one , snd all

------------------------------------------------------------------------
-- One command, and a history

entries-of : Pool A → Account A
entries-of P = account (Pool.slots P) (Pool.next P) (map entry (Pool.sessions P))

AllGood : Pool A → Set
AllGood P = All Right-one (Pool.sessions P)

Agrees : Seen A × Account A → Told A → Set
Agrees e (o , P) = ((seen o ≡ fst e) × (entries-of P ≡ snd e)) × AllGood P

module _ {A : Set} (p : Policy) where

  private
    Found : Set
    Found = Maybe (Tagged A × List (Tagged A))

    looked-up-good : (s b x i k : Nat) (e : Entry A) (es : List (Entry A)) (r : Tagged A × List (Tagged A))
                   → (Right-one (fst r) × All Right-one (snd r)) × ((entry (fst r) ≡ e) × (map entry (snd r) ≡ es))
                   → Agrees (fresh (snd e) k , account s x (e ∷ es)) (looked-up p s b x i k r)
    looked-up-good s b x i k e es (T@(tagged (live n q S) t) , Ts) ((g , gs) , refl , refl) = by (keeping (wants S k) (Bounded.used S) (b - charge Ts))
      where
      u = Bounded.used S + wants S k
      by : (c : Keeping) → Agrees (fresh q k , account s x ((n , q) ∷ map entry Ts)) (looked-up-as p s b x i k c (T , Ts))
      by stays = (fst (request-good q 0 S g k) , refl) , (g , gs)
      by grows = (fst (request-good q u S g k) , refl) , (snd (request-good q u S g k) , gs)

    on-lookup-good : (s b x i k : Nat) (all : List (Tagged A)) (r : Found) → All Right-one all → All-found Right-one r
                   → Agrees (lookup-in s x k (map entry all) (map-found entry r)) (on-lookup p s b x i k all r)
    on-lookup-good s b x i k all nothing         h _        = (refl , refl) , h
    on-lookup-good s b x i k all (just (T , Ts)) h (g , gs) = looked-up-good s b x i k (entry T) (map entry Ts) (roomy p b i (needs T Ts k) T Ts) (roomy-good p b i (needs T Ts k) T Ts g gs)

    on-fork-good : (s b x i : Nat) (c : Bool) (all : List (Tagged A)) (r : Found) → All Right-one all → All-found Right-one r
                 → Agrees (fork-in s x c (map entry all) (map-found entry r)) (on-fork p s b x i c all r)
    on-fork-good s b x i false all nothing                            h _        = (refl , refl) , h
    on-fork-good s b x i true  all nothing                            h _        = (refl , refl) , h
    on-fork-good s b x i false all (just (tagged (live _ _ _) _ , _)) h _        = (refl , refl) , h
    on-fork-good s b x i true  all (just (tagged (live _ _ _) _ , _)) h (g , gs) = (refl , refl) , (g , g , gs)

    on-open-good : (s b x i : Nat) (c : Bool) (all : List (Tagged A)) (q : Question A) → All Right-one all → Agrees (open-in s x c (map entry all) q) (on-open p s b x i c all q)
    on-open-good s b x i false all q                      h = (refl , refl) , h
    on-open-good s b x i true  all (question m ws f δ t) h = (refl , refl) , (opened-right m ws f δ t 0 , h)

    on-release-good : (s b x i : Nat) (all : List (Tagged A)) (r : Found) → All Right-one all → All-found Right-one r → Agrees (release-in s x (map entry all) (map-found entry r)) (on-release p s b x i all r)
    on-release-good s b x i all nothing         h _        = (refl , refl) , h
    on-release-good s b x i all (just (T , Ts)) h (g , gs) = (refl , refl) , gs

    on-clear-good : (s b x i : Nat) (bs : List Bool) (all : List (Tagged A)) (r : Found) → All Right-one all → All-found Right-one r
                  → Agrees (clear-in s x (map entry all) (map-found entry r)) (on-clear p s b x i bs all r)
    on-clear-good s b x i bs all nothing                                    h _        = (refl , refl) , h
    on-clear-good s b x i bs all (just (tagged (live n q S) nothing , Ts))  h (g , gs) = (refl , refl) , (g , gs)
    on-clear-good s b x i bs all (just (tagged (live n q S) (just j) , Ts)) h (g , gs) = by ((Bounded.used (evict bs S) + charge Ts) ≤ᵇ b)
      where
      by : (c : Bool) → Agrees (cleared , account s x ((n , q) ∷ map entry Ts)) (smaller p s b x i c n q (evict bs S) Ts)
      by true  = (refl , refl) , (evict-good q bs S g , gs)
      by false = (refl , refl) , (evict-good q [] (evict bs S) (evict-good q bs S g) , gs)

  told-good : (c : Command A) (P : Pool A) → AllGood P → Agrees (expected-of c (entries-of P)) (told p c P)
  told-good (open-new q) (pool s b x i all) h =
    subst (λ l → Agrees (open-in s x (l < s) (map entry all) q) (on-open p s b x i (length all < s) all q)) (sym (map-length entry all)) (on-open-good s b x i (length all < s) all q h)
  told-good (fork n) (pool s b x i all) h =
    subst (λ l → Agrees (fork-in s x (l < s) (map entry all) (taken fst n (map entry all))) (told p (fork n) (pool s b x i all))) (sym (map-length entry all))
      (subst (λ r → Agrees (fork-in s x (length all < s) (map entry all) r) (told p (fork n) (pool s b x i all))) (sym (taken-map n all))
        (on-fork-good s b x i (length all < s) all (taken name-of n all) h (taken-all Right-one name-of n all h)))
  told-good (lookup n k) (pool s b x i all) h =
    subst (λ r → Agrees (lookup-in s x k (map entry all) r) (told p (lookup n k) (pool s b x i all))) (sym (taken-map n all)) (on-lookup-good s b x i k all (taken name-of n all) h (taken-all Right-one name-of n all h))
  told-good (release n) (pool s b x i all) h =
    subst (λ r → Agrees (release-in s x (map entry all) r) (told p (release n) (pool s b x i all))) (sym (taken-map n all)) (on-release-good s b x i all (taken name-of n all) h (taken-all Right-one name-of n all h))
  told-good (clear n bs) (pool s b x i all) h =
    subst (λ r → Agrees (clear-in s x (map entry all) r) (told p (clear n bs) (pool s b x i all))) (sym (taken-map n all)) (on-clear-good s b x i bs all (taken name-of n all) h (taken-all Right-one name-of n all h))

  -- What a caller sees of a whole history
  seen-in : List (Command A) → Pool A → List (Seen A)
  seen-in cs P = map (λ r → seen (fst r)) (history p cs P)

  history-good : (cs : List (Command A)) (P : Pool A) → AllGood P → seen-in cs P ≡ expected cs (entries-of P)
  history-good []       P h = refl
  history-good (c ∷ cs) P h = two _∷_ (fst (fst now)) (trans (history-good cs (snd (told p c P)) (snd now)) (cong (expected cs) (snd (fst now))))
    where now = told-good c P h

  as-expected : (s b : Nat) (cs : List (Command A)) → seen-in cs (empty s b) ≡ expected cs (account s 0 [])
  as-expected s b cs = history-good cs (empty s b) tt

-- The same as CA29I's pool, at any two budgets and with any two policies
as-before : (p p′ : Policy) (s b b′ : Nat) (cs : List (Command A)) → seen-in p cs (empty s b) ≡ Each.seen-in p′ cs (Each-pool.empty s b′)
as-before p p′ s b b′ cs = trans (as-expected p s b cs) (sym (Each.as-expected p′ s b′ cs))
