{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30N, without its notes the stream is the ordinary one, for every allowance, budget,
-- fuel and decisions, and for every client that goes on at the pairs. No statement has a
-- premise. The kept answers needn't be those of asking again: a no must be true, and a yes may
-- be wrong, because it only opens a scope that wasn't needed.
module CA30N.BothRight where

open import Agda.Builtin.Nat using (_-_)
open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import Link.States using (sameID-true)
open import CA10D.Agreement using (newest ; decided-newest)
open import CA13A.Agreement using (encode ; encoded)
open import CA13A.Stream using (Stream ; yield ; done ; decode)
open import CA13I.Keys using (keys ; Agree ; agree-refl ; known)
open import CA13I.Replay using (Trace ; trace ; traced ; on-answers)
open import CA20L.Priced using (walk ; walkC ; traces ; Priced ; gather)
open import CA20L.Product using (pair)
open import CA22J.Continue using (Client ; searching)
open import CA22J.Flow using (Next ; placed)
open import CA22K.Condition using (trimmed)
open import CA23R.Routes using (over ; flat ; over-search ; over-traces ; tracing ; its-state ; tracing-gives ; from-caller ; going-on ; going-on-gives)
open import CA23R.Serve
open import CA23R.Streams
open import CA24N.Reach using (size ; Ahead ; fill ; within)
open import CA24N.Reuse using (Notes ; noted-down ; note-one ; everything ; everything-notes)
open import CA25P.Scoped using (listed-means)
open import CA27M.Live using (Row ; with-way ; Slot ; waiting ; alive ; refused)
open import CA28M.Work using (Paid ; survey ; survey-bought ; visits ; collected ; collected-all) renaming (Bought to Surveyed)
open import CA29M.Making
open import CA29M.MakingRight
open import CA29M.Scoped using (Event ; only)
open import CA29N.Kept using (Answers ; ask-all ; noted-by ; begun-by)
open import CA30N.Both

private variable
  A B C : Set

------------------------------------------------------------------------
-- 1. Which answers will do

No-is-true : List ID → (own : Decisions) → Answers own → Set
No-is-true ks []              _        = ⊤
No-is-true ks ((i , _) ∷ own) (c , cs) = (c ≡ false → known i ks ≡ false) × No-is-true ks own cs

ask-all-true : (ks : List ID) (own : Decisions) → No-is-true ks own (ask-all ks own)
ask-all-true ks []              = tt
ask-all-true ks ((i , _) ∷ own) = (λ e → e) , ask-all-true ks own

asked-true : (w : Nat) (s : Slot B) (ks : List ID) (i : ID) → asked w s ks i ≡ false → known i ks ≡ false
asked-true zero    waiting     ks i ()
asked-true zero    refused     ks i ()
asked-true zero    (alive _ _) ks i e = e
asked-true (suc _) s           ks i e = e

------------------------------------------------------------------------
-- 2. The results

module _ {A B C : Set} (go : Going A B C) (W : Client A B C) (gives-W : Gives go W) (allowance n₀ : Nat) (δ : Decisions) (u : Tree B) where
  open Engine go using (afresh ; listed)
  open Limited go
  open Run allowance n₀ δ u

  private
    v₀ : Tree B
    v₀ = trimmed n₀ δ u
    ks₀ : List ID
    ks₀ = collected v₀ []

    R : Tree B → Trace A → Outcome C
    R u (trace a own m) = walk (λ l o b → W l (o ++ (own ++ δ)) a b) m [] (own ++ δ) u

    -- The record that belongs to a scope
    of-scope : Nat → (own : Decisions) → Answers own → Priced (Row B)
    of-scope n own cs = gather with-way (begun-by own cs n) 0 [] (noted-by own cs ++ δ) v₀

    Good : Nat → (own : Decisions) → Answers own → Slot B → Set
    Good n own cs waiting     = ⊤
    Good n own cs (alive _ r) = r ≡ of-scope n own cs
    Good n own cs refused     = ⊤

  -- A state that belongs to this second tree, this fuel and these decisions
  Fits : Nat → (own : Decisions) → State B own → Set
  Fits n own (before _)               = ⊤
  Fits n own (ready v ks cs w free s) = (v ≡ v₀) × (ks ≡ ks₀) × No-is-true ks₀ own cs × Good n own cs s

  private
    -- A place of the first tree: every decision of the way was paid for, on a key that was open.
    Place : Nat → Decisions → Set
    Place n own = (size own + n ≤ n₀) × Ahead δ (own ++ δ) (size own)

    -- What comes next depends on the status alone, and on nothing that the state holds.
    Steady : Nat → (own : Decisions) → Then-early own → Next C → Set
    Steady n own next K = (p : Status) (st : State B own) → Fits n own st → only (next p st) ≡ K p

    Steady-in : Nat → (own : Decisions) → Answers own → Then → Next C → Set
    Steady-in n own cs next K = (p : Status) (w free : Nat) (s : Slot B) → Good n own cs s → only (next p w free s) ≡ K p

    relayed-list : (xs : List C) (s p : Status) (next : Status → Stream (Event C)) (K : Next C) → ((q : Status) → only (next q) ≡ K q)
                 → only (relay (encode xs s) p next) ≡ placed (outcome xs s) p K
    relayed-list []       s p next K e = e (both p s)
    relayed-list (x ∷ xs) s p next K e = cong (yield x) (relayed-list xs s p next K e)

    relayed : (s : Stream C) (o : Outcome C) → s ≡ encode (answers o) (status o) → (p : Status) (next : Status → Stream (Event C)) (K : Next C) → ((q : Status) → only (next q) ≡ K q)
            → only (relay s p next) ≡ placed o p K
    relayed s o refl p next K e = relayed-list (answers o) (status o) p next K e

    only-release : (s : Slot B) (free : Nat) (next : Nat → Stream (Event C)) (y : Stream C) → ((free : Nat) → only (next free) ≡ y) → only (release s free next) ≡ y
    only-release waiting     free next y e = e free
    only-release (alive k _) free next y e = e (k + free)
    only-release refused     free next y e = e free

    lower : (n m : Nat) → suc n ≤ m → n ≤ m
    lower zero    m       p = tt
    lower (suc n) (suc m) p = lower n m p

    agrees : (own : Decisions) (cs : Answers own) → No-is-true ks₀ own cs → Agree (keys v₀) (noted-by own cs ++ δ) (own ++ δ)
    agrees []              _            _       = agree-refl (keys v₀) δ
    agrees ((i , b) ∷ own) (true , cs)  (_ , t) = note-one v₀ everything (everything-notes v₀) i b {noted-by own cs} {δ} (agrees own cs t)
    agrees ((i , b) ∷ own) (false , cs) (f , t) = subst (λ c → Agree (keys v₀) (noted-down c i b (noted-by own cs) ++ δ) ((i , b) ∷ own ++ δ)) (f refl)
      (note-one v₀ (λ i → known i ks₀) (collected-all v₀ []) i b {noted-by own cs} {δ} (agrees own cs t))

    enough : (own : Decisions) (cs : Answers own) (n : Nat) → n ≤ begun-by own cs n
    enough []        _            n = ≤-refl n
    enough (_ ∷ own) (true , cs)  n = ≤-refl n
    enough (_ ∷ own) (false , cs) n = lower n _ (enough own cs (suc n))

    ordinary-right : (n : Nat) (own : Decisions) (a : A) (p : Status) (next : Status → Stream (Event C)) (K : Next C) → ((q : Status) → only (next q) ≡ K q)
                   → only (ordinarily (trace a own n) p next) ≡ placed (R u (trace a own n)) p K
    ordinary-right n own a p next K e = relayed _ (R u (trace a own n))
      (trans (through-means (own ++ δ) (λ l ε b → go l ε a b) (λ l o b → W l (o ++ (own ++ δ)) a b) (λ l o b → gives-W l (o ++ (own ++ δ)) a b) n [] u exhausted done) (placed-alone _))
      p next K e

    record-right : (n : Nat) (own : Decisions) (cs : Answers own) (a : A) (r : Priced (Row B)) → Place n own → No-is-true ks₀ own cs → r ≡ of-scope n own cs
                 → (p : Status) (next : Status → Stream (Event C)) (K : Next C) → ((q : Status) → only (next q) ≡ K q) → only (from-record r (trace a own n) p next) ≡ placed (R u (trace a own n)) p K
    record-right n own cs a r (enough-fuel , ahead) t g p next K e = relayed _ (R u (trace a own n))
      (trans (listed-means go W gives-W (λ i → known i ks₀) δ v₀ (trace a own n , r) (begun-by own cs n , noted-by own cs , enough own cs n , g , agrees own cs t) exhausted done)
        (trans (placed-alone (R v₀ (trace a own n))) (cong (λ o → encode (answers o) (status o))
          (within (λ l o b → W l (o ++ (own ++ δ)) a b) u n₀ n (size own) [] δ (own ++ δ) enough-fuel ahead))))
      p next K e

    serve-right : (n : Nat) (own : Decisions) (cs : Answers own) (a : A) (p : Status) (w free : Nat) (s : Slot B) (next : Then) (K : Next C) → Place n own → No-is-true ks₀ own cs → Good n own cs s
                → Steady-in n own cs next K → only (serve v₀ ks₀ own cs (trace a own n) p w free s next) ≡ placed (R u (trace a own n)) p K
    serve-right n own cs a p w       free (alive k r) next K here t g e = record-right n own cs a r here t g p _ K (λ q → e q w free (alive k r) g)
    serve-right n own cs a p w       free refused     next K here t g e = ordinary-right n own a p _ K (λ q → e q w free refused tt)
    serve-right n own cs a p zero    free waiting     next K here t g e = ordinary-right n own a p _ K (λ q → e q 0 free waiting tt)
    serve-right n own cs a p (suc w) free waiting     next K here t g e =
      by (make with-way free (suc w) m 0 [] base v₀) (make-bought with-way free (suc w) m 0 [] base v₀)
      where
      m    = begun-by own cs n
      base = noted-by own cs ++ δ
      by : (F : Fate (Row B)) → Bought free (suc w) (of-scope n own cs) (visits m base v₀) F → only (if-made v₀ ks₀ F (suc w) free (trace a own n) p next) ≡ placed (R u (trace a own n)) p K
      by (no-place w′)      _       = ordinary-right n own a p _ K (λ q → e q w′ free refused tt)
      by (no-work _)        _       = ordinary-right n own a p _ K (λ q → e q 0 free refused tt)
      by (fits free′ w′ r) (g , _) = record-right n own cs a r here t g p _ K (λ q → e q w′ free′ (alive (free - free′) r) g)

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

    at-end : (p : Status) → p ≡ both p exhausted
    at-end exhausted = refl
    at-end cut       = refl

    at-cut : (p : Status) → cut ≡ both p cut
    at-cut exhausted = refl
    at-cut cut       = refl

    -- The successes of a tree, each with what the second tree gives below it
    below : Nat → (own : Decisions) → Tree A → Outcome C
    below n own t = walk (λ m o a → R u (trace a o m)) n own (own ++ δ) t

    belowC : Maybe Bool → Nat → (own : Decisions) → ID → Tree A → Tree A → Outcome C
    belowC d n own i t t′ = walkC (λ m o a → R u (trace a o m)) d n own (own ++ δ) i t t′

    -- A slot of the scope stays good for the other side of a split on another key.
    other-side : (i : ID) (b b′ : Bool) (n : Nat) (own : Decisions) (cs : Answers own) (s : Slot B) → Good n ((i , b) ∷ own) (false , cs) s → Good n ((i , b′) ∷ own) (false , cs) s
    other-side i b b′ n own cs waiting     g = tt
    other-side i b b′ n own cs (alive _ _) g = g
    other-side i b b′ n own cs refused     g = tt

    outside : (i : ID) (b : Bool) (n : Nat) (own : Decisions) (cs : Answers own) (s : Slot B) → Good n ((i , b) ∷ own) (false , cs) s → Good (suc n) own cs s
    outside i b n own cs waiting     g = tt
    outside i b n own cs (alive _ _) g = g
    outside i b n own cs refused     g = tt

    inside : (i : ID) (b : Bool) (n : Nat) (own : Decisions) (cs : Answers own) (s : Slot B) → Good (suc n) own cs s → Good n ((i , b) ∷ own) (false , cs) s
    inside i b n own cs waiting     g = tt
    inside i b n own cs (alive _ _) g = g
    inside i b n own cs refused     g = tt

    scoped-right  : (n : Nat) (own : Decisions) (cs : Answers own) (t : Tree A) (p : Status) (w free : Nat) (s : Slot B) (next : Then) (K : Next C) → Place n own → No-is-true ks₀ own cs → Good n own cs s
                  → Steady-in n own cs next K → only (scoped v₀ ks₀ n own cs (own ++ δ) t p w free s next) ≡ placed (below n own t) p K
    scoped-rightC : (d : Maybe Bool) (n : Nat) (own : Decisions) (cs : Answers own) (i : ID) (t t′ : Tree A) (p : Status) (w free : Nat) (s : Slot B) (next : Then) (K : Next C) → decided i (own ++ δ) ≡ d
                  → Place n own → No-is-true ks₀ own cs → Good n own cs s
                  → Steady-in n own cs next K → only (scopedC v₀ ks₀ d n own cs (own ++ δ) i t t′ p w free s next) ≡ placed (belowC d n own i t t′) p K
    key-right     : (c : Bool) (n : Nat) (own : Decisions) (cs : Answers own) (i : ID) (t t′ : Tree A) (p : Status) (w free : Nat) (s : Slot B) (next : Then) (K : Next C) → (c ≡ false → known i ks₀ ≡ false)
                  → decided i (own ++ δ) ≡ nothing → Place (suc n) own → No-is-true ks₀ own cs → Good (suc n) own cs s
                  → Steady-in (suc n) own cs next K → only (at-key v₀ ks₀ c n own cs (own ++ δ) i t t′ p w free s next) ≡ placed (belowC nothing (suc n) own i t t′) p K
    scoped-right n own cs (ret a)         p w free s next K here t g e = serve-right n own cs a p w free s next K here t g e
    scoped-right n own cs (choice i l r)  p w free s next K here t g e = scoped-rightC (decided i (own ++ δ)) n own cs i l r p w free s next K refl here t g e
    scoped-right n own cs fail            p w free s next K here t g e = trans (e p w free s g) (cong K (at-end p))
    scoped-rightC (just false) n       own cs i l r p w free s next K q here t g e = scoped-right n own cs l p w free s next K here t g e
    scoped-rightC (just true)  n       own cs i l r p w free s next K q here t g e = scoped-right n own cs r p w free s next K here t g e
    scoped-rightC nothing      zero    own cs i l r p w free s next K q here t g e = trans (e cut w free s g) (cong K (at-cut p))
    scoped-rightC nothing      (suc n) own cs i l r p w free s next K q here t g e = key-right (asked w s ks₀ i) n own cs i l r p w free s next K (asked-true w s ks₀ i) q here t g e
    key-right false n own cs i l r p w free s next K no q here t g e = trans
      (scoped-right n ((i , false) ∷ own) (false , cs) l p w free s _ (λ q → placed N q K) (further i false n own q here) (no , t) (inside i false n own cs s g) λ q₁ w₁ f₁ s₁ g₁ →
        scoped-right n ((i , true) ∷ own) (false , cs) r q₁ w₁ f₁ s₁ next K (further i true n own q here) (no , t) (other-side i false true n own cs s₁ g₁) λ q₂ w₂ f₂ s₂ g₂ →
          e q₂ w₂ f₂ s₂ (outside i true n own cs s₂ g₂))
      (sym (placed-join (below n ((i , false) ∷ own) l) N p K))
      where N = below n ((i , true) ∷ own) r
    key-right true n own cs i l r p w free s next K no q here t g e = trans
      (scoped-right n ((i , false) ∷ own) (true , cs) l p w free waiting _ (λ q → placed N q K) (further i false n own q here) (no , t) tt λ q₁ w₁ f₁ s₁ g₁ →
        only-release s₁ f₁ _ _ λ f₁ → scoped-right n ((i , true) ∷ own) (true , cs) r q₁ w₁ f₁ waiting _ K (further i true n own q here) (no , t) tt λ q₂ w₂ f₂ s₂ g₂ →
          only-release s₂ f₂ _ _ λ f₂ → e q₂ w₂ f₂ s g)
      (sym (placed-join (below n ((i , false) ∷ own) l) N p K))
      where N = below n ((i , true) ∷ own) r

    ----------------------------------------------------------------------
    -- Before the keys are known

    serve-early-right : (n : Nat) (own : Decisions) (a : A) (p : Status) (e : Early) (next : Then-early own) (K : Next C) → Place n own → Steady n own next K
                      → only (serve-early own (trace a own n) p e next) ≡ placed (R u (trace a own n)) p K
    serve-early-right n own a p (untouched w)  next K here h = ordinary-right n own a p _ K (λ q → h q (before (one-served w)) tt)
    serve-early-right n own a p no-credit      next K here h = ordinary-right n own a p _ K (λ q → h q (before no-credit) tt)
    serve-early-right n own a p (one-served w) next K here h = by (survey-bought w n₀ δ u [])
      where
      x = trace a own n
      by : Surveyed (survey w n₀ δ u []) w (v₀ , ks₀) (visits n₀ δ u) → only (bought-keys own w x p (survey w n₀ δ u []) next) ≡ placed (R u x) p K
      by (inl (l , q , _)) = trans (cong (λ o → only (bought-keys own w x p o next)) q)
        (serve-right n own (ask-all ks₀ own) a p l allowance waiting _ K here (ask-all-true ks₀ own) tt λ q w f s g → h q (ready v₀ ks₀ (ask-all ks₀ own) w f s) (refl , refl , ask-all-true ks₀ own , g))
      by (inr (q , _))     = trans (cong (λ o → only (bought-keys own w x p o next)) q) (ordinary-right n own a p _ K (λ q → h q (before no-credit) tt))

    up-right : (i : ID) (b : Bool) (n : Nat) (own : Decisions) (st : State B ((i , b) ∷ own)) → Fits n ((i , b) ∷ own) st → (next : State B own → Stream (Event C)) (y : Stream C)
             → ((st : State B own) → Fits (suc n) own st → only (next st) ≡ y) → only (up st next) ≡ y
    up-right i b n own (before e)                         f                     next y h = h (before e) tt
    up-right i b n own (ready v ks (true , cs) w free s)  (e₁ , e₂ , (_ , t) , g) next y h = only-release s free _ y λ f → h (ready v ks cs w f waiting) (e₁ , e₂ , t , tt)
    up-right i b n own (ready v ks (false , cs) w free s) (e₁ , e₂ , (_ , t) , g) next y h = h (ready v ks cs w free s) (e₁ , e₂ , t , outside i b n own cs s g)

    across-right : (i : ID) (b b′ : Bool) (n : Nat) (own : Decisions) (st : State B ((i , b) ∷ own)) → Fits n ((i , b) ∷ own) st → (next : State B ((i , b′) ∷ own) → Stream (Event C)) (y : Stream C)
                 → ((st : State B ((i , b′) ∷ own)) → Fits n ((i , b′) ∷ own) st → only (next st) ≡ y) → only (across b′ st next) ≡ y
    across-right i b b′ n own (before e)                         f                 next y h = h (before e) tt
    across-right i b b′ n own (ready v ks (true , cs) w free s)  (e₁ , e₂ , t , g) next y h = only-release s free _ y λ f → h (ready v ks (true , cs) w f waiting) (e₁ , e₂ , t , tt)
    across-right i b b′ n own (ready v ks (false , cs) w free s) (e₁ , e₂ , t , g) next y h = h (ready v ks (false , cs) w free s) (e₁ , e₂ , t , other-side i b b′ n own cs s g)

    from-right   : (n : Nat) (own : Decisions) (t : Tree A) (p : Status) (st : State B own) (next : Then-early own) (K : Next C) → Place n own → Fits n own st → Steady n own next K
                 → only (from n own (own ++ δ) t p st next) ≡ placed (below n own t) p K
    early-right  : (n : Nat) (own : Decisions) (t : Tree A) (p : Status) (e : Early) (next : Then-early own) (K : Next C) → Place n own → Steady n own next K
                 → only (early n own (own ++ δ) t p e next) ≡ placed (below n own t) p K
    early-rightC : (d : Maybe Bool) (n : Nat) (own : Decisions) (i : ID) (t t′ : Tree A) (p : Status) (e : Early) (next : Then-early own) (K : Next C) → decided i (own ++ δ) ≡ d → Place n own → Steady n own next K
                 → only (earlyC d n own (own ++ δ) i t t′ p e next) ≡ placed (belowC d n own i t t′) p K
    from-right n own t p (before e)               next K here f                    h = early-right n own t p e next K here h
    from-right n own t p (ready v ks cs w free s) next K here (refl , refl , c , g) h =
      scoped-right n own cs t p w free s _ K here c g λ q w f s g → h q (ready v₀ ks₀ cs w f s) (refl , refl , c , g)
    early-right n own (ret a)        p e next K here h = serve-early-right n own a p e next K here h
    early-right n own (choice i l r) p e next K here h = early-rightC (decided i (own ++ δ)) n own i l r p e next K refl here h
    early-right n own fail           p e next K here h = trans (h p (before e) tt) (cong K (at-end p))
    early-rightC (just false) n       own i l r p e next K q here h = early-right n own l p e next K here h
    early-rightC (just true)  n       own i l r p e next K q here h = early-right n own r p e next K here h
    early-rightC nothing      zero    own i l r p e next K q here h = trans (h cut (before e) tt) (cong K (at-cut p))
    early-rightC nothing      (suc n) own i l r p e next K q here h = trans
      (early-right n ((i , false) ∷ own) l p e _ (λ q → placed N q K) (further i false n own q here) λ q₁ st f →
        across-right i false true n own st f _ _ λ st f →
        from-right n ((i , true) ∷ own) r q₁ st _ K (further i true n own q here) f λ q₂ st f →
        up-right i true n own st f _ _ λ st f → h q₂ st f)
      (sym (placed-join (below n ((i , false) ∷ own) l) N p K))
      where N = below n ((i , true) ∷ own) r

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

    finish-right : Steady n₀ [] finish done
    finish-right p (before e)              f = refl
    finish-right p (ready _ _ _ _ free s) f = only-release s free _ _ λ _ → refl

  -- From every state that fits, not only from the first one
  run-right : (st : State B []) → Fits n₀ [] st → (t : Tree A) → only (run-from st t) ≡ flat (over W n₀ δ (pair t u))
  run-right st f t = trans
    (from-right n₀ [] t exhausted st finish done (≤-refl n₀ , ([] , tt , λ j → same (decided j δ))) f finish-right)
    (trans (cong (λ o → placed o exhausted done) (sym (goes-walk (R u) n₀ [] δ t))) (in-turn-whole t))
    where
    same : (m : Maybe Bool) → m ≡ fill m nothing
    same (just _) = refl
    same nothing  = refl

  limited-right : (budget : Nat) (t : Tree A) → only (limited allowance budget n₀ δ t u) ≡ flat (over W n₀ δ (pair t u))
  limited-right budget t = run-right (before (untouched budget)) tt t

------------------------------------------------------------------------
-- 3. A search that goes on, and the state of every pair

module _ {A B : Set} (allowance budget n : Nat) (δ : Decisions) (t : Tree A) (u : Tree B) where

  limited-search : {C : Set} (more : A × B → Tree C) → decode (only (Limited.limited (going-on more) allowance budget n δ t u)) ≡ search n δ (pair t u >>=ᵀ more)
  limited-search more = trans (cong decode (trans (limited-right (going-on more) (searching more) (going-on-gives more) allowance n δ u budget t) (cong flat (over-search more n δ (pair t u)))))
    (encoded (answers o) (status o))
    where o = search n δ (pair t u >>=ᵀ more)

  limited-states : only (Limited.limited tracing allowance budget n δ t u) ≡ flat (on-answers (from-caller δ) (traced n δ (pair t u)))
  limited-states = trans (limited-right tracing its-state tracing-gives allowance n δ u budget t) (cong flat (over-traces n δ (pair t u)))
