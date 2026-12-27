{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29M, without its notes the stream is the ordinary one: the same pairs in order, each
-- with its decisions and spare fuel, and the same status. For every allowance and every budget,
-- without a premise.
module CA29M.ScopedRight where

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
open import CA23R.Streams using (next-same ; placed-join ; placed-alone)
open import CA24N.Reach using (kept-part)
open import CA24N.Reuse using (Notes ; noted-down ; note-one ; everything ; everything-notes ; module Products)
open import CA27M.Live using (Row ; with-way ; as-trace ; Slot ; waiting ; alive ; refused)
open import CA28M.Work using (Paid ; survey ; survey-bought ; visits ; collected ; collected-all) renaming (Bought to Surveyed)
open import CA29M.Making
open import CA29M.MakingRight
open import CA29M.Scoped

private variable
  A B C X : Set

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
    Hands-on f o P = Σ Nat λ free → Σ Nat λ w → Σ (Slot B) λ s → P s × ((p : Status) (next : Then) → only (f p next) ≡ placed o p (λ q → only (next q free w s)))

    only-release : (s : Slot B) (free : Nat) → Σ Nat λ free′ → (next : Nat → Stream Event′) → only (release s free next) ≡ only (next free′)
    only-release waiting     free = free , λ next → refl
    only-release (alive k r) free = k + free , λ next → refl
    only-release refused     free = free , λ next → refl

  answer-right : (last : Bool) (s : Slot B) (limit n free w : Nat) (own rel ε : Decisions) (a : A) → n ≤ limit → Agree (keys u) (rel ++ δ) ε → Good limit rel s
               → Hands-on (at-answer last s limit n free w own rel ε a) (ordinary n own ε (ret a)) (Good limit rel)
  answer-right last  (alive k r) limit n free w own rel ε a l e g = free , w , alive k r , g , λ p next →
    trans (cong (λ r′ → only (from-record r′ n own a p λ q → next q free w (alive k r))) g) (record-right limit n own rel ε a l e p (λ q → next q free w (alive k r)))
  answer-right last  refused     limit n free w       own rel ε a l e g = free , w , refused , tt , λ p next → by-search-right n own ε a p (λ q → next q free w refused)
  answer-right true  waiting     limit n free w       own rel ε a l e g = free , w , waiting , tt , λ p next → by-search-right n own ε a p (λ q → next q free w waiting)
  answer-right false waiting     limit n free zero    own rel ε a l e g = free , 0 , waiting , tt , λ p next → by-search-right n own ε a p (λ q → next q free 0 waiting)
  answer-right false waiting     limit n free (suc w) own rel ε a l e g =
    by (make with-way free (suc w) limit 0 [] (rel ++ δ) u) (make-bought with-way free (suc w) limit 0 [] (rel ++ δ) u)
    where
    R = record-of δ u limit rel
    by : (F : Fate (Row B)) → Bought free (suc w) R (visits limit (rel ++ δ) u) F → Hands-on (if-made F n free (suc w) own ε a) (ordinary n own ε (ret a)) (Good limit rel)
    by (no-place w′)      _       = free , w′ , refused , tt , λ p next → by-search-right n own ε a p (λ q → next q free w′ refused)
    by (no-work _)        _       = free , 0 , refused , tt , λ p next → by-search-right n own ε a p (λ q → next q free 0 refused)
    by (fits free′ w′ r) (g , _) = free′ , w′ , alive (free - free′) r , g , λ p next →
      trans (cong (λ r′ → only (from-record r′ n own a p λ q → next q free′ w′ (alive (free - free′) r))) g) (record-right limit n own rel ε a l e p (λ q → next q free′ w′ (alive (free - free′) r)))

  private
    lower : (n m : Nat) → suc n ≤ m → n ≤ m
    lower zero    m       p = tt
    lower (suc n) (suc m) p = lower n m p

  within-right  : (last : Bool) (s : Slot B) (limit n free w : Nat) (own rel ε : Decisions) (t : Tree A) → n ≤ limit → Agree (keys u) (rel ++ δ) ε → Good limit rel s
                → Hands-on (within last s limit n free w own rel ε t) (ordinary n own ε t) (Good limit rel)
  within-rightC : (d : Maybe Bool) (last : Bool) (s : Slot B) (limit n free w : Nat) (own rel ε : Decisions) (i : ID) (t t′ : Tree A) → n ≤ limit → Agree (keys u) (rel ++ δ) ε → Good limit rel s
                → Hands-on (withinC d last s limit n free w own rel ε i t t′) (walkC traces d n own ε i (pair t u) (pair t′ u)) (Good limit rel)
  key-right     : (c : Bool) (last : Bool) (s : Slot B) (limit n free w : Nat) (own rel ε : Decisions) (i : ID) (t t′ : Tree A) → relevant i ≡ c → n ≤ limit → Agree (keys u) (rel ++ δ) ε → Good limit rel s
                → Hands-on (at-key c last s limit n free w own rel ε i t t′) (walkC traces nothing (suc n) own ε i (pair t u) (pair t′ u)) (Good limit rel)
  scope-right   : (n free w : Nat) (own rel ε : Decisions) (t : Tree A) → Agree (keys u) (rel ++ δ) ε
                → Σ Nat λ free′ → Σ Nat λ w′ → (p : Status) (next : After-scope) → only (scope n free w own rel ε t p next) ≡ placed (ordinary n own ε t) p (λ q → only (next q free′ w′))
  within-right last s limit n free w own rel ε (ret a)         l e g = answer-right last s limit n free w own rel ε a l e g
  within-right last s limit n free w own rel ε (choice i t t′) l e g = within-rightC (decided i ε) last s limit n free w own rel ε i t t′ l e g
  within-right last s limit n free w own rel ε fail            l e g = free , w , s , g , λ { exhausted next → refl ; cut next → refl }
  within-rightC (just false) last s limit n       free w own rel ε i t t′ l e g = within-right last s limit n free w own rel ε t l e g
  within-rightC (just true)  last s limit n       free w own rel ε i t t′ l e g = within-right last s limit n free w own rel ε t′ l e g
  within-rightC nothing      last s limit zero    free w own rel ε i t t′ l e g = free , w , s , g , λ { exhausted next → refl ; cut next → refl }
  within-rightC nothing      last s limit (suc n) free w own rel ε i t t′ l e g = key-right (relevant i) last s limit n free w own rel ε i t t′ refl (lower n limit l) e g
  key-right false last s limit n free w own rel ε i t t′ no l e g =
    let side : (b : Bool) → Agree (keys u) (rel ++ δ) ((i , b) ∷ ε)
        side b = subst (λ c → Agree (keys u) (noted-down c i b rel ++ δ) ((i , b) ∷ ε)) no (note-one u relevant all i b {rel} {δ} {ε} e)
        free₁ , w₁ , s₁ , g₁ , e₁ = within-right false s limit n free w ((i , false) ∷ own) rel ((i , false) ∷ ε) t l (side false) g
        free₂ , w₂ , s₂ , g₂ , e₂ = within-right last s₁ limit n free₁ w₁ ((i , true) ∷ own) rel ((i , true) ∷ ε) t′ l (side true) g₁
        L = ordinary n ((i , false) ∷ own) ((i , false) ∷ ε) t
    in free₂ , w₂ , s₂ , g₂ , λ p next → trans (e₁ p _) (trans (next-same p (encode (answers L) (status L)) (λ q → e₂ q next)) (sym (placed-join L _ p (λ q → only (next q free₂ w₂ s₂)))))
  key-right true last s limit n free w own rel ε i t t′ yes l e g =
    let side : (b : Bool) → Agree (keys u) (((i , b) ∷ rel) ++ δ) ((i , b) ∷ ε)
        side b = subst (λ c → Agree (keys u) (noted-down c i b rel ++ δ) ((i , b) ∷ ε)) yes (note-one u relevant all i b {rel} {δ} {ε} e)
        free₀ , s₀ , g₀ , e₀ = first last s g
        free₁ , w₁ , e₁ = scope-right n free₀ w ((i , false) ∷ own) ((i , false) ∷ rel) ((i , false) ∷ ε) t (side false)
        free₂ , w₂ , e₂ = scope-right n free₁ w₁ ((i , true) ∷ own) ((i , true) ∷ rel) ((i , true) ∷ ε) t′ (side true)
        L = ordinary n ((i , false) ∷ own) ((i , false) ∷ ε) t
    in free₂ , w₂ , s₀ , g₀ , λ p next → trans (e₀ _) (trans (e₁ p _)
      (trans (next-same p (encode (answers L) (status L)) (λ q → e₂ q (λ q free w → next q free w s₀))) (sym (placed-join L _ p (λ q → only (next q free₂ w₂ s₀))))))
    where
    first : (last : Bool) (s : Slot B) → Good limit rel s → Σ Nat λ free′ → Σ (Slot B) λ s′ → Good limit rel s′ × ((next : Nat → Slot B → Stream Event′) → only (before-scope last s free next) ≡ only (next free′ s′))
    first true  s g = fst (only-release s free) , waiting , tt , λ next → snd (only-release s free) (λ free → next free waiting)
    first false s g = free , s , g , λ next → refl
  scope-right n free w own rel ε t e =
    let free₁ , w₁ , s₁ , _ , e₁ = within-right early waiting n n free w own rel ε t (≤-refl n) e tt
        free₂ , e₂ = only-release s₁ free₁
        O = ordinary n own ε t
    in free₂ , w₁ , λ p next → trans (e₁ p _) (next-same p (encode (answers O) (status O)) (λ q → e₂ (λ free → next q free w₁)))

module _ {A B : Set} (early : Bool) (allowance budget n : Nat) (δ : Decisions) (t : Tree A) (u : Tree B) where

  private
    whole = traced n δ (pair t u)
    v     = trimmed n δ u
    ks    = collected v []

  limited-means : only (events early allowance budget n δ t u) ≡ encode (answers whole) (status whole)
  limited-means = by (survey-bought budget n δ u [])
    where
    by : Surveyed (survey budget n δ u []) budget (v , ks) (visits n δ u) → only (events early allowance budget n δ t u) ≡ encode (answers whole) (status whole)
    by (inl (w , q , _)) = trans (cong (λ o → only (with-keys early allowance budget n δ t u o)) q)
      (trans (snd (snd (Right.scope-right early (λ i → known i ks) δ v (collected-all v []) n allowance w [] [] δ t (agree-refl (keys v) δ))) exhausted (λ q _ _ → done q))
        (trans (placed-alone (walk traces n [] δ (pair t v))) (cong (λ o → encode (answers o) (status o)) (trans (kept-part traces n δ u t) (walk-traced n δ (pair t u))))))
    by (inr (q , _))     = trans (cong (λ o → only (with-keys early allowance budget n δ t u o)) q)
      (trans (snd (snd (Right.scope-right early everything δ u (everything-notes u) n allowance 0 [] [] δ t (agree-refl (keys u) δ))) exhausted (λ q _ _ → done q))
        (trans (placed-alone (walk traces n [] δ (pair t u))) (cong (λ o → encode (answers o) (status o)) (walk-traced n δ (pair t u)))))

  limited-traced : decode (only (events early allowance budget n δ t u)) ≡ whole
  limited-traced = trans (cong decode limited-means) (encoded (answers whole) (status whole))
