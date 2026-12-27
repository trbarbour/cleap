{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27M, the scoped product of CA24N with ONE limit for all records that are alive together.
-- The free places go through the walk of the first tree. A record takes its places when it is
-- made and gives them back when its scope ends, or earlier, when nobody can ask for it any more. If it doesn't
-- fit in what is free, it's given up, and the successes of its scope search the second tree. The
-- stream tells what happens to records among the pairs. Without these notes it is the ordinary
-- stream, and the notes balance at every point.
module CA27M.Live where

open import Agda.Builtin.Nat using (_-_)
open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import CA13A.Agreement using (encode ; encoded ; onto)
open import CA13A.Stream using (Stream ; yield ; done ; decode)
open import CA13I.Keys using (keys ; Agree ; agree-refl ; known)
open import CA13I.Replay using (Trace ; trace ; traced)
open import CA20L.Priced
open import CA20L.Product using (pair)
open import CA22J.Flow using (Next ; placed ; walk-on ; walk-onC)
open import CA22K.Condition using (trimmed ; walk-ret)
open import CA22K.Tests using (distinct)
open import CA23R.Streams using (next-same ; placed-join ; placed-alone)
open import CA24N.Reach using (kept-part)
open import CA24N.Reuse using (Notes ; noted-down ; note-one ; its-keys ; its-keys-notes ; module Products)
open import CA27M.Room

private variable
  A B C X : Set

------------------------------------------------------------------------
-- What the stream says

data Event (C : Set) : Set where
  found    : C → Event C          -- a pair
  made     : Nat → Event C        -- a record with that many entries, from now on alive
  given-up : Nat → Event C        -- a record that filled that many places, all that were free, and needed more
  released : Nat → Event C        -- a record with that many entries is alive no longer

Ending : Set → Set
Ending C = Status → Stream (Event C)

only : Stream (Event C) → Stream C
only (yield (found c) s)    = yield c (only s)
only (yield (made _) s)     = only s
only (yield (given-up _) s) = only s
only (yield (released _) s) = only s
only (done p)               = done p

emit : List C → Status → Ending C → Stream (Event C)
emit []       p next = next p
emit (c ∷ cs) p next = yield (found c) (emit cs p next)

------------------------------------------------------------------------
-- The product. A pair comes with its decisions and the fuel that it has left.

Row : Set → Set
Row B = Decisions × B

with-way : {B : Set} → Decisions → B → Row B
with-way own b = own , b

as-trace : {A B : Set} → Decisions → A → Nat → Row B → Trace (A × B)
as-trace own a m x = trace (a , snd x) (fst x ++ own) m

-- The record of a scope: not asked for yet, alive with the places it takes, or given up
data Slot (B : Set) : Set where
  waiting : Slot B
  alive   : Nat → Priced (Row B) → Slot B
  refused : Slot B

module Run {A B : Set} (early : Bool) (relevant : ID → Bool) (δ : Decisions) (u : Tree B) where

  Event′ : Set
  Event′ = Event (Trace (A × B))

  -- What comes next gets the free places and the state of the scope's record.
  Then : Set
  Then = Status → Nat → Slot B → Stream Event′

  -- An answer of the first tree, with a record or without
  from-record : Priced (Row B) → Nat → Decisions → A → Status → Ending (Trace (A × B)) → Stream Event′
  from-record r n own a p next = shareᴸ (select (as-trace own a) n r) λ o → emit (answers o) p λ q → next (both q (status o))

  by-search : Nat → (own ε : Decisions) → A → Status → Ending (Trace (A × B)) → Stream Event′
  by-search n own ε a p next = walk-on (λ m own b q later → yield (found (trace (a , b) own m)) (later q)) n own ε u p next

  release : Slot B → Nat → (Nat → Stream Event′) → Stream Event′
  release waiting     free next = next free
  release (alive k r) free next = yield (released k) (next (k + free))
  release refused     free next = next free

  -- `limit` is the fuel where the scope began, and `last` says that no other success can ask for
  -- the scope's record. With `early` such a record isn't made, and one that is alive is released
  -- when a new scope begins.
  at-answer : Bool → Slot B → (limit n free : Nat) → (own rel ε : Decisions) → A → Status → Then → Stream Event′
  if-fits   : Filled (Row B) → (n free : Nat) → (own ε : Decisions) → A → Status → Then → Stream Event′
  at-answer last  (alive k r) limit n free own rel ε a p next = from-record r n own a p λ q → next q free (alive k r)
  at-answer last  refused     limit n free own rel ε a p next = by-search n own ε a p λ q → next q free refused
  at-answer true  waiting     limit n free own rel ε a p next = by-search n own ε a p λ q → next q free waiting
  at-answer false waiting     limit n free own rel ε a p next = if-fits (fill with-way free limit 0 [] (rel ++ δ) u) n free own ε a p next
  if-fits full          n free own ε a p next = yield (given-up free) (by-search n own ε a p λ q → next q free refused)
  if-fits (fits left r) n free own ε a p next = shareᴸ (free - left) λ k → yield (made k) (from-record r n own a p λ q → next q left (alive k r))

  -- A scope that isn't asked again gives its places back before another one begins.
  before-scope : Bool → Slot B → Nat → (Nat → Slot B → Stream Event′) → Stream Event′
  before-scope true  s free next = release s free λ free → next free waiting
  before-scope false s free next = next free s

  within  : (last : Bool) (s : Slot B) (limit n free : Nat) (own rel ε : Decisions) → Tree A → Status → Then → Stream Event′
  withinC : Maybe Bool → (last : Bool) (s : Slot B) (limit n free : Nat) (own rel ε : Decisions) → ID → Tree A → Tree A → Status → Then → Stream Event′
  at-key  : Bool → (last : Bool) (s : Slot B) (limit n free : Nat) (own rel ε : Decisions) → ID → Tree A → Tree A → Status → Then → Stream Event′
  scope   : (n free : Nat) (own rel ε : Decisions) → Tree A → Status → (Status → Nat → Stream Event′) → Stream Event′
  within last s limit n free own rel ε (ret a)         p next = at-answer last s limit n free own rel ε a p next
  within last s limit n free own rel ε (choice i t t′) p next = withinC (decided i ε) last s limit n free own rel ε i t t′ p next
  within last s limit n free own rel ε fail            p next = next p free s
  withinC (just false) last s limit n       free own rel ε i t t′ p next = within last s limit n free own rel ε t p next
  withinC (just true)  last s limit n       free own rel ε i t t′ p next = within last s limit n free own rel ε t′ p next
  withinC nothing      last s limit zero    free own rel ε i t t′ p next = next cut free s
  withinC nothing      last s limit (suc n) free own rel ε i t t′ p next = at-key (relevant i) last s limit n free own rel ε i t t′ p next
  -- Not a key of the second tree: both sides are in the scope. The left one is never the last.
  at-key false last s limit n free own rel ε i t t′ p next =
    within false s limit n free ((i , false) ∷ own) rel ((i , false) ∷ ε) t p λ q free s →
    within last s limit n free ((i , true) ∷ own) rel ((i , true) ∷ ε) t′ q next
  -- A key of the second tree: each side has a scope of its own.
  at-key true last s limit n free own rel ε i t t′ p next =
    before-scope last s free λ free s →
    scope n free ((i , false) ∷ own) ((i , false) ∷ rel) ((i , false) ∷ ε) t p λ q free →
    scope n free ((i , true) ∷ own) ((i , true) ∷ rel) ((i , true) ∷ ε) t′ q λ q free → next q free s
  scope n free own rel ε t p next = within early waiting n n free own rel ε t p λ q free s → release s free λ free → next q free

------------------------------------------------------------------------
-- With all places free at the start, and the keys of the part of the second tree that can be reached

module _ {A B : Set} (early : Bool) (allowance : Nat) where

  events : Nat → Decisions → Tree A → Tree B → Stream (Event (Trace (A × B)))
  events n δ t u = shareᴸ (trimmed n δ u) λ v → shareᴸ (distinct v) λ ks →
    Run.scope early (λ i → known i ks) δ v n allowance [] [] δ t exhausted λ q _ → done q

------------------------------------------------------------------------
-- 1. Without the notes it is the ordinary stream.

private
  only-emit : (cs : List C) (p : Status) (next : Ending C) → only (emit cs p next) ≡ onto p (encode cs exhausted) (λ q → only (next q))
  only-emit []       p next = cong (λ q → only (next q)) (sym (nothing-more p))
    where
    nothing-more : (p : Status) → both p exhausted ≡ p
    nothing-more exhausted = refl
    nothing-more cut       = refl
  only-emit (c ∷ cs) p next = cong (yield c) (only-emit cs p next)

  spread : (cs : List C) (p s : Status) (next : Next C) → onto p (encode cs exhausted) (λ q → next (both q s)) ≡ onto p (encode cs s) next
  spread []       exhausted s next = refl
  spread []       cut       s next = refl
  spread (c ∷ cs) p         s next = cong (yield c) (spread cs p s next)

module Right {A B : Set} (early : Bool) (relevant : ID → Bool) (δ : Decisions) (u : Tree B) (all : Notes relevant u) where
  open Run {A} {B} early relevant δ u
  open Products {A} {B} {Decisions × B} {Trace (A × B)} with-way as-trace traces using (record-of ; reuse)

  private
    -- The ordinary results of a pair from a place in the first tree
    ordinary : Nat → (own ε : Decisions) → Tree A → Outcome (Trace (A × B))
    ordinary n own ε t = walk traces n own ε (pair t u)

    record-right : (limit n : Nat) (own rel ε : Decisions) (a : A) → n ≤ limit → Agree (keys u) (rel ++ δ) ε → (p : Status) (next : Ending (Trace (A × B)))
                 → only (from-record (record-of δ u limit rel) n own a p next) ≡ placed (ordinary n own ε (ret a)) p (λ q → only (next q))
    record-right limit n own rel ε a l e p next = trans (only-emit (answers o) p _) (trans (spread (answers o) p (status o) (λ q → only (next q)))
      (cong (λ o → placed o p (λ q → only (next q))) (reuse (λ _ _ _ _ _ → refl) u δ ε rel own n limit a l e)))
      where o = select (as-trace own a) n (record-of δ u limit rel)

    search-right  : (v : Tree B) (n : Nat) (own ε : Decisions) (a : A) (p : Status) (next : Ending (Trace (A × B)))
                  → only (walk-on (λ m own b q later → yield (found (trace (a , b) own m)) (later q)) n own ε v p next) ≡ placed (walk (λ m own b → traces m own (a , b)) n own ε v) p (λ q → only (next q))
    search-rightC : (d : Maybe Bool) (n : Nat) (own ε : Decisions) (a : A) (i : ID) (l r : Tree B) (p : Status) (next : Ending (Trace (A × B)))
                  → only (walk-onC (λ m own b q later → yield (found (trace (a , b) own m)) (later q)) d n own ε i l r p next) ≡ placed (walkC (λ m own b → traces m own (a , b)) d n own ε i l r) p (λ q → only (next q))
    search-right (ret b)        n own ε a exhausted next = refl
    search-right (ret b)        n own ε a cut       next = refl
    search-right (choice i l r) n own ε a p         next = search-rightC (decided i ε) n own ε a i l r p next
    search-right fail           n own ε a exhausted next = refl
    search-right fail           n own ε a cut       next = refl
    search-rightC (just false) n       own ε a i l r p         next = search-right l n own ε a p next
    search-rightC (just true)  n       own ε a i l r p         next = search-right r n own ε a p next
    search-rightC nothing      zero    own ε a i l r exhausted next = refl
    search-rightC nothing      zero    own ε a i l r cut       next = refl
    search-rightC nothing      (suc n) own ε a i l r p         next = trans (search-right l n _ _ a p _)
      (trans (next-same p (encode (answers L) (status L)) (λ q → search-right r n _ _ a q next)) (sym (placed-join L _ p (λ q → only (next q)))))
      where L = walk (λ m own b → traces m own (a , b)) n ((i , false) ∷ own) ((i , false) ∷ ε) l

    by-search-right : (n : Nat) (own ε : Decisions) (a : A) (p : Status) (next : Ending (Trace (A × B))) → only (by-search n own ε a p next) ≡ placed (ordinary n own ε (ret a)) p (λ q → only (next q))
    by-search-right n own ε a p next = trans (search-right u n own ε a p next) (cong (λ o → placed o p (λ q → only (next q))) (walk-ret (a ,_) traces n own ε u))

    -- The record of a scope is what CA24N would have made there.
    Good : (limit : Nat) (rel : Decisions) → Slot B → Set
    Good limit rel waiting     = ⊤
    Good limit rel (alive k r) = r ≡ record-of δ u limit rel
    Good limit rel refused     = ⊤

    -- The walk hands on some state, and the pairs are the ordinary ones, whatever comes next.
    Hands-on : (Status → Then → Stream Event′) → Outcome (Trace (A × B)) → (Slot B → Set) → Set
    Hands-on f o P = Σ Nat λ free → Σ (Slot B) λ s → P s × ((p : Status) (next : Then) → only (f p next) ≡ placed o p (λ q → only (next q free s)))

    only-release : (s : Slot B) (free : Nat) → Σ Nat λ free′ → (next : Nat → Stream Event′) → only (release s free next) ≡ only (next free′)
    only-release waiting     free = free , λ next → refl
    only-release (alive k r) free = k + free , λ next → refl
    only-release refused     free = free , λ next → refl

  answer-right : (last : Bool) (s : Slot B) (limit n free : Nat) (own rel ε : Decisions) (a : A) → n ≤ limit → Agree (keys u) (rel ++ δ) ε → Good limit rel s
               → Hands-on (at-answer last s limit n free own rel ε a) (ordinary n own ε (ret a)) (Good limit rel)
  answer-right last  (alive k r) limit n free own rel ε a l e g = free , alive k r , g , λ p next →
    trans (cong (λ r′ → only (from-record r′ n own a p λ q → next q free (alive k r))) g) (record-right limit n own rel ε a l e p (λ q → next q free (alive k r)))
  answer-right last  refused     limit n free own rel ε a l e g = free , refused , tt , λ p next → by-search-right n own ε a p (λ q → next q free refused)
  answer-right true  waiting     limit n free own rel ε a l e g = free , waiting , tt , λ p next → by-search-right n own ε a p (λ q → next q free waiting)
  answer-right false waiting     limit n free own rel ε a l e g = subst (λ F → Hands-on (if-fits F n free own ε a) (ordinary n own ε (ret a)) (Good limit rel)) (sym (fill-right with-way free limit 0 [] (rel ++ δ) u))
    (by (limited free R) (limited-fits free R))
    where
    R = record-of δ u limit rel
    by : (F : Filled (Row B)) → Fits-in free R F → Hands-on (if-fits F n free own ε a) (ordinary n own ε (ret a)) (Good limit rel)
    by full          _       = free , refused , tt , λ p next → by-search-right n own ε a p (λ q → next q free refused)
    by (fits left r) (g , _) = left , alive (free - left) r , g , λ p next →
      trans (cong (λ r′ → only (from-record r′ n own a p λ q → next q left (alive (free - left) r))) g) (record-right limit n own rel ε a l e p (λ q → next q left (alive (free - left) r)))

  private
    lower : (n m : Nat) → suc n ≤ m → n ≤ m
    lower zero    m       p = tt
    lower (suc n) (suc m) p = lower n m p

    not-both : {c : Bool} → c ≡ true → c ≡ false → ⊥
    not-both refl ()

  within-right   : (last : Bool) (s : Slot B) (limit n free : Nat) (own rel ε : Decisions) (t : Tree A) → n ≤ limit → Agree (keys u) (rel ++ δ) ε → Good limit rel s
              → Hands-on (within last s limit n free own rel ε t) (ordinary n own ε t) (Good limit rel)
  within-rightC  : (d : Maybe Bool) (last : Bool) (s : Slot B) (limit n free : Nat) (own rel ε : Decisions) (i : ID) (t t′ : Tree A) → n ≤ limit → Agree (keys u) (rel ++ δ) ε → Good limit rel s
              → Hands-on (withinC d last s limit n free own rel ε i t t′) (walkC traces d n own ε i (pair t u) (pair t′ u)) (Good limit rel)
  key-right   : (c : Bool) (last : Bool) (s : Slot B) (limit n free : Nat) (own rel ε : Decisions) (i : ID) (t t′ : Tree A) → relevant i ≡ c → n ≤ limit → Agree (keys u) (rel ++ δ) ε → Good limit rel s
              → Hands-on (at-key c last s limit n free own rel ε i t t′) (walkC traces nothing (suc n) own ε i (pair t u) (pair t′ u)) (Good limit rel)
  scope-right : (n free : Nat) (own rel ε : Decisions) (t : Tree A) → Agree (keys u) (rel ++ δ) ε
              → Σ Nat λ free′ → (p : Status) (next : Status → Nat → Stream Event′) → only (scope n free own rel ε t p next) ≡ placed (ordinary n own ε t) p (λ q → only (next q free′))
  within-right last s limit n free own rel ε (ret a)         l e g = answer-right last s limit n free own rel ε a l e g
  within-right last s limit n free own rel ε (choice i t t′) l e g = within-rightC (decided i ε) last s limit n free own rel ε i t t′ l e g
  within-right last s limit n free own rel ε fail            l e g = free , s , g , λ { exhausted next → refl ; cut next → refl }
  within-rightC (just false) last s limit n       free own rel ε i t t′ l e g = within-right last s limit n free own rel ε t l e g
  within-rightC (just true)  last s limit n       free own rel ε i t t′ l e g = within-right last s limit n free own rel ε t′ l e g
  within-rightC nothing      last s limit zero    free own rel ε i t t′ l e g = free , s , g , λ { exhausted next → refl ; cut next → refl }
  within-rightC nothing      last s limit (suc n) free own rel ε i t t′ l e g = key-right (relevant i) last s limit n free own rel ε i t t′ refl (lower n limit l) e g
  key-right false last s limit n free own rel ε i t t′ no l e g =
    let side : (b : Bool) → Agree (keys u) (rel ++ δ) ((i , b) ∷ ε)
        side b = subst (λ c → Agree (keys u) (noted-down c i b rel ++ δ) ((i , b) ∷ ε)) no (note-one u relevant all i b {rel} {δ} {ε} e)
        free₁ , s₁ , g₁ , e₁ = within-right false s limit n free ((i , false) ∷ own) rel ((i , false) ∷ ε) t l (side false) g
        free₂ , s₂ , g₂ , e₂ = within-right last s₁ limit n free₁ ((i , true) ∷ own) rel ((i , true) ∷ ε) t′ l (side true) g₁
        L = ordinary n ((i , false) ∷ own) ((i , false) ∷ ε) t
    in free₂ , s₂ , g₂ , λ p next → trans (e₁ p _) (trans (next-same p (encode (answers L) (status L)) (λ q → e₂ q next)) (sym (placed-join L _ p (λ q → only (next q free₂ s₂)))))
  key-right true last s limit n free own rel ε i t t′ yes l e g =
    let side : (b : Bool) → Agree (keys u) (((i , b) ∷ rel) ++ δ) ((i , b) ∷ ε)
        side b = subst (λ c → Agree (keys u) (noted-down c i b rel ++ δ) ((i , b) ∷ ε)) yes (note-one u relevant all i b {rel} {δ} {ε} e)
        free₀ , s₀ , g₀ , e₀ = first last s g
        free₁ , e₁ = scope-right n free₀ ((i , false) ∷ own) ((i , false) ∷ rel) ((i , false) ∷ ε) t (side false)
        free₂ , e₂ = scope-right n free₁ ((i , true) ∷ own) ((i , true) ∷ rel) ((i , true) ∷ ε) t′ (side true)
        L = ordinary n ((i , false) ∷ own) ((i , false) ∷ ε) t
    in free₂ , s₀ , g₀ , λ p next → trans (e₀ _) (trans (e₁ p _)
      (trans (next-same p (encode (answers L) (status L)) (λ q → e₂ q (λ q free → next q free s₀))) (sym (placed-join L _ p (λ q → only (next q free₂ s₀))))))
    where
    first : (last : Bool) (s : Slot B) → Good limit rel s → Σ Nat λ free′ → Σ (Slot B) λ s′ → Good limit rel s′ × ((next : Nat → Slot B → Stream Event′) → only (before-scope last s free next) ≡ only (next free′ s′))
    first true  s g = fst (only-release s free) , waiting , tt , λ next → snd (only-release s free) (λ free → next free waiting)
    first false s g = free , s , g , λ next → refl
  scope-right n free own rel ε t e =
    let free₁ , s₁ , _ , e₁ = within-right early waiting n n free own rel ε t (≤-refl n) e tt
        free₂ , e₂ = only-release s₁ free₁
        O = ordinary n own ε t
    in free₂ , λ p next → trans (e₁ p _) (next-same p (encode (answers O) (status O)) (λ q → e₂ (next q)))

-- For all pairs of trees, all fuel, all decisions of the caller and every allowance, without a
-- premise: the same pairs in order, each with its decisions and spare fuel, and the same status
module _ {A B : Set} (early : Bool) (allowance n : Nat) (δ : Decisions) (t : Tree A) (u : Tree B) where

  live-means : only (events early allowance n δ t u) ≡ encode (answers (traced n δ (pair t u))) (status (traced n δ (pair t u)))
  live-means = trans (snd (Right.scope-right early (its-keys v) δ v (its-keys-notes v) n allowance [] [] δ t (agree-refl (keys v) δ)) exhausted (λ q _ → done q))
    (trans (placed-alone (walk traces n [] δ (pair t v))) (cong (λ o → encode (answers o) (status o)) (trans (kept-part traces n δ u t) (walk-traced n δ (pair t u)))))
    where v = trimmed n δ u

  live-traced : decode (only (events early allowance n δ t u)) ≡ traced n δ (pair t u)
  live-traced = trans (cong decode live-means) (encoded (answers (traced n δ (pair t u))) (status (traced n δ (pair t u))))
