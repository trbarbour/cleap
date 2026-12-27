{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30N, both accounts are kept at every point of the stream, for all inputs: through a
-- scope that ends, a record that is given up, keys that are too dear, and a reader that stops.
-- The accounts are CA29M's (`Tally`), and so is what a kept account means.
module CA30N.Balance where

open import Agda.Builtin.Nat using (_-_)
open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import CA13A.Stream using (Stream ; yield ; done)
open import CA13I.Replay using (Trace ; trace)
open import CA20L.Priced using (gather)
open import CA22K.Condition using (trimmed)
open import CA23R.Serve using (Going ; module Engine)
open import CA27M.Account using (bigger)
open import CA27M.Live using (Row ; with-way ; Slot ; waiting ; alive ; refused)
open import CA28M.Work using (survey ; survey-bought ; visits ; collected) renaming (Bought to Surveyed)
open import CA29M.Balance using (kept-highest ; kept-spent ; first-in-all)
open import CA29M.Making
open import CA29M.MakingRight
open import CA29M.Scoped using (Event ; found ; has-keys ; no-keys ; made ; no-place ; no-work ; released)
open import CA29M.Tally
open import CA29N.Kept using (Answers ; ask-all ; noted-by ; begun-by)
open import CA30N.Both

private variable
  C : Set

private
  +-0 : (a : Nat) → a + 0 ≡ a
  +-0 zero    = refl
  +-0 (suc a) = cong suc (+-0 a)

  +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

  -- What is written down as taken is what was taken.
  minus-last : (a b : Nat) → (a + b) - b ≡ a
  minus-last a zero    = trans (minus-0 (a + 0)) (+-0 a)
    where
    minus-0 : (a : Nat) → a - 0 ≡ a
    minus-0 zero    = refl
    minus-0 (suc a) = refl
  minus-last a (suc b) = trans (cong (_- suc b) (+-suc a b)) (minus-last a b)

  taken : (k rest : Nat) {all : Nat} → k + rest ≡ all → (all - rest) + rest ≡ all
  taken k rest refl = cong (_+ rest) (minus-last k rest)

places : {B : Set} → Slot B → Nat
places waiting     = 0
places (alive k _) = k
places refused     = 0

------------------------------------------------------------------------
-- 1. The client keeps them.

module _ {A B C : Set} (go : Going A B C) (allowance n₀ : Nat) (δ : Decisions) (u : Tree B) where
  open Engine go using (afresh ; listed)
  open Limited go
  open Run allowance n₀ δ u

  private
    relayed : (s : Stream C) (p : Status) (next : Status → Stream (Event C)) {live free w : Nat} → ((q : Status) → Kept live free w (next q)) → Kept live free w (relay s p next)
    relayed (yield c s) p next e = relayed s p next e
    relayed (done q)    p next e = e (both p q)

    -- `outer` are the entries of the records outside, and `total` the places that they leave.
    Goes-on : (outer total : Nat) → Then → Set
    Goes-on outer total next = (q : Status) (w free : Nat) (s : Slot B) → places s + free ≡ total → Kept (places s + outer) free w (next q w free s)

    released-all : (s : Slot B) (free outer w : Nat) (next : Nat → Stream (Event C)) → Kept outer (places s + free) w (next (places s + free)) → Kept (places s + outer) free w (release s free next)
    released-all waiting     free outer w next e = e
    released-all (alive k r) free outer w next e = outer , refl , e
    released-all refused     free outer w next e = e

  module _ (v : Tree B) (ks : List ID) where

    serve-keeps : (own : Decisions) (cs : Answers own) (a : A) (n : Nat) (p : Status) (w free : Nat) (s : Slot B) (outer : Nat) (next : Then) → Goes-on outer (places s + free) next
                → Kept (places s + outer) free w (serve v ks own cs (trace a own n) p w free s next)
    serve-keeps own cs a n p w       free (alive k r) outer next e = relayed (listed δ r (trace a own n) exhausted done) p _ (λ q → e q w free (alive k r) refl)
    serve-keeps own cs a n p w       free refused     outer next e = relayed (afresh δ u (trace a own n) exhausted done) p _ (λ q → e q w free refused refl)
    serve-keeps own cs a n p zero    free waiting     outer next e = relayed (afresh δ u (trace a own n) exhausted done) p _ (λ q → e q 0 free waiting refl)
    serve-keeps own cs a n p (suc w) free waiting     outer next e =
      by (make with-way free (suc w) m 0 [] base v) (make-bought with-way free (suc w) m 0 [] base v)
      where
      m    = begun-by own cs n
      base = noted-by own cs ++ δ
      k    = entries (gather with-way m 0 [] base v)
      c    = visits m base v
      by : (F : Fate (Row B)) → Bought free (suc w) (gather with-way m 0 [] base v) c F → Kept outer free (suc w) (if-made v ks F (suc w) free (trace a own n) p next)
      by (no-place w′)     (_ , c , q , _) = w′ , refl , taken c w′ q , relayed (afresh δ u (trace a own n) exhausted done) p _ (λ q → e q w′ free refused refl)
      by (no-work free′)   (_ , k , q , _) = free′ , taken k free′ q , refl , relayed (afresh δ u (trace a own n) exhausted done) p _ (λ q → e q 0 free refused refl)
      by (fits free′ w′ r) (_ , q , q′)    = free′ , w′ , taken k free′ q , taken c w′ q′ ,
        relayed (listed δ r (trace a own n) exhausted done) p _ (λ q₁ → e q₁ w′ free′ (alive (free - free′) r) (taken k free′ q))

    scoped-keeps  : (n : Nat) (own : Decisions) (cs : Answers own) (ε : Decisions) (t : Tree A) (p : Status) (w free : Nat) (s : Slot B) (outer : Nat) (next : Then) → Goes-on outer (places s + free) next
                  → Kept (places s + outer) free w (scoped v ks n own cs ε t p w free s next)
    scoped-keepsC : (d : Maybe Bool) (n : Nat) (own : Decisions) (cs : Answers own) (ε : Decisions) (i : ID) (t t′ : Tree A) (p : Status) (w free : Nat) (s : Slot B) (outer : Nat) (next : Then) → Goes-on outer (places s + free) next
                  → Kept (places s + outer) free w (scopedC v ks d n own cs ε i t t′ p w free s next)
    key-keeps     : (c : Bool) (n : Nat) (own : Decisions) (cs : Answers own) (ε : Decisions) (i : ID) (t t′ : Tree A) (p : Status) (w free : Nat) (s : Slot B) (outer : Nat) (next : Then) → Goes-on outer (places s + free) next
                  → Kept (places s + outer) free w (at-key v ks c n own cs ε i t t′ p w free s next)
    scoped-keeps n own cs ε (ret a)        p w free s outer next e = serve-keeps own cs a n p w free s outer next e
    scoped-keeps n own cs ε (choice i l r) p w free s outer next e = scoped-keepsC (decided i ε) n own cs ε i l r p w free s outer next e
    scoped-keeps n own cs ε fail           p w free s outer next e = e p w free s refl
    scoped-keepsC (just false) n       own cs ε i l r p w free s outer next e = scoped-keeps n own cs ε l p w free s outer next e
    scoped-keepsC (just true)  n       own cs ε i l r p w free s outer next e = scoped-keeps n own cs ε r p w free s outer next e
    scoped-keepsC nothing      zero    own cs ε i l r p w free s outer next e = e cut w free s refl
    scoped-keepsC nothing      (suc n) own cs ε i l r p w free s outer next e = key-keeps (asked w s ks i) n own cs ε i l r p w free s outer next e
    key-keeps false n own cs ε i l r p w free s outer next e = scoped-keeps n _ (false , cs) _ l p w free s outer _ λ q₁ w₁ f₁ s₁ same₁ →
      scoped-keeps n _ (false , cs) _ r q₁ w₁ f₁ s₁ outer next λ q₂ w₂ f₂ s₂ same₂ → e q₂ w₂ f₂ s₂ (trans same₂ same₁)
    key-keeps true n own cs ε i l r p w free s outer next e = scoped-keeps n _ (true , cs) _ l p w free waiting (places s + outer) _ λ q₁ w₁ f₁ s₁ same₁ →
      ended s₁ f₁ w₁ _ same₁ (scoped-keeps n _ (true , cs) _ r q₁ w₁ free waiting (places s + outer) _ λ q₂ w₂ f₂ s₂ same₂ →
        ended s₂ f₂ w₂ _ same₂ (e q₂ w₂ free s refl))
      where
      -- A scope that ends leaves as many places as it found.
      ended : (s′ : Slot B) (f w : Nat) (next : Nat → Stream (Event C)) → places s′ + f ≡ free → Kept (places s + outer) free w (next free) → Kept (places s′ + (places s + outer)) f w (release s′ f next)
      ended s′ f w next same e = released-all s′ f (places s + outer) w next (subst (λ f → Kept (places s + outer) f w (next f)) (sym same) e)

  ----------------------------------------------------------------------
  -- Before the keys are known no record is alive, and all places are free.

  work-in : Early → Nat
  work-in (untouched w)  = w
  work-in (one-served w) = w
  work-in no-credit      = 0

  Holds : {own : Decisions} → State B own → Stream (Event C) → Set
  Holds (before e)                s = Kept 0 allowance (work-in e) s
  Holds (ready _ _ _ w free slot) s = Kept (places slot) free w s

  -- A state in which all places are accounted for
  Full : {own : Decisions} → State B own → Set
  Full (before e)                = ⊤
  Full (ready _ _ _ w free slot) = places slot + free ≡ allowance

  private
    Keeps : {own : Decisions} → Then-early own → Set
    Keeps next = (q : Status) (st : State B _) → Full st → Holds st (next q st)

    of-slot : (slot : Slot B) {free w : Nat} {s : Stream (Event C)} → Kept (places slot) free w s → Kept (places slot + 0) free w s
    of-slot slot {free} {w} {s} = subst (λ l → Kept l free w s) (sym (+-0 (places slot)))

    without : (slot : Slot B) {free w : Nat} {s : Stream (Event C)} → Kept (places slot + 0) free w s → Kept (places slot) free w s
    without slot {free} {w} {s} = subst (λ l → Kept l free w s) (+-0 (places slot))

    emptied : (slot : Slot B) (free w : Nat) (next : Nat → Stream (Event C)) → places slot + free ≡ allowance → Kept 0 allowance w (next allowance) → Kept (places slot) free w (release slot free next)
    emptied slot free w next same e = without slot {free} {w} {release slot free next} (released-all slot free 0 w next (subst (λ f → Kept 0 f w (next f)) (sym same) e))

    early-served : (own : Decisions) (a : A) (n : Nat) (p : Status) (e : Early) (next : Then-early own) → Keeps next → Kept 0 allowance (work-in e) (serve-early own (trace a own n) p e next)
    early-served own a n p (untouched w)  next h = relayed (afresh δ u (trace a own n) exhausted done) p _ (λ q → h q (before (one-served w)) tt)
    early-served own a n p no-credit      next h = relayed (afresh δ u (trace a own n) exhausted done) p _ (λ q → h q (before no-credit) tt)
    early-served own a n p (one-served w) next h = by (survey-bought w n₀ δ u [])
      where
      x = trace a own n
      v = trimmed n₀ δ u
      ks = collected v []
      by : Surveyed (survey w n₀ δ u []) w (v , ks) (visits n₀ δ u) → Kept 0 allowance w (bought-keys own w x p (survey w n₀ δ u []) next)
      by (inl (l , q , same)) = subst (λ o → Kept 0 allowance w (bought-keys own w x p o next)) (sym q)
        (l , taken (visits n₀ δ u) l same , serve-keeps v ks own (ask-all ks own) a n p l allowance waiting 0 _ λ q w f s same → of-slot s {f} {w} {next q (ready v ks (ask-all ks own) w f s)} (h q (ready v ks (ask-all ks own) w f s) same))
      by (inr (q , _))        = subst (λ o → Kept 0 allowance w (bought-keys own w x p o next)) (sym q) (refl , relayed (afresh δ u x exhausted done) p _ (λ q → h q (before no-credit) tt))

    up-keeps : (i : ID) (b : Bool) (own : Decisions) (st : State B ((i , b) ∷ own)) (next : State B own → Stream (Event C)) → Full st → ((st : State B own) → Full st → Holds st (next st)) → Holds st (up st next)
    up-keeps i b own (before e)                         next f h = h (before e) tt
    up-keeps i b own (ready v ks (true , cs) w free s)  next f h = emptied s free w _ f (h (ready v ks cs w allowance waiting) refl)
    up-keeps i b own (ready v ks (false , cs) w free s) next f h = h (ready v ks cs w free s) f

    across-keeps : (i : ID) (b b′ : Bool) (own : Decisions) (st : State B ((i , b) ∷ own)) (next : State B ((i , b′) ∷ own) → Stream (Event C)) → Full st → ((st : State B ((i , b′) ∷ own)) → Full st → Holds st (next st))
                 → Holds st (across b′ st next)
    across-keeps i b b′ own (before e)                         next f h = h (before e) tt
    across-keeps i b b′ own (ready v ks (true , cs) w free s)  next f h = emptied s free w _ f (h (ready v ks (true , cs) w allowance waiting) refl)
    across-keeps i b b′ own (ready v ks (false , cs) w free s) next f h = h (ready v ks (false , cs) w free s) f

    from-keeps   : (n : Nat) (own ε : Decisions) (t : Tree A) (p : Status) (st : State B own) (next : Then-early own) → Full st → Keeps next → Holds st (from n own ε t p st next)
    early-keeps  : (n : Nat) (own ε : Decisions) (t : Tree A) (p : Status) (e : Early) (next : Then-early own) → Keeps next → Kept 0 allowance (work-in e) (early n own ε t p e next)
    early-keepsC : (d : Maybe Bool) (n : Nat) (own ε : Decisions) (i : ID) (t t′ : Tree A) (p : Status) (e : Early) (next : Then-early own) → Keeps next → Kept 0 allowance (work-in e) (earlyC d n own ε i t t′ p e next)
    from-keeps n own ε t p (before e)               next f h = early-keeps n own ε t p e next h
    from-keeps n own ε t p (ready v ks cs w free s) next f h = without s {free} {w} {from n own ε t p (ready v ks cs w free s) next} (scoped-keeps v ks n own cs ε t p w free s 0 _ λ q w₁ f₁ s₁ same → of-slot s₁ {f₁} {w₁} {next q (ready v ks cs w₁ f₁ s₁)} (h q (ready v ks cs w₁ f₁ s₁) (trans same f)))
    early-keeps n own ε (ret a)        p e next h = early-served own a n p e next h
    early-keeps n own ε (choice i l r) p e next h = early-keepsC (decided i ε) n own ε i l r p e next h
    early-keeps n own ε fail           p e next h = h p (before e) tt
    early-keepsC (just false) n       own ε i l r p e next h = early-keeps n own ε l p e next h
    early-keepsC (just true)  n       own ε i l r p e next h = early-keeps n own ε r p e next h
    early-keepsC nothing      zero    own ε i l r p e next h = h cut (before e) tt
    early-keepsC nothing      (suc n) own ε i l r p e next h = early-keeps n ((i , false) ∷ own) ((i , false) ∷ ε) l p e _ λ q st f →
      across-keeps i false true own st _ f λ st f →
      from-keeps n ((i , true) ∷ own) ((i , true) ∷ ε) r q st _ f λ q st f →
      up-keeps i true own st _ f λ st f → h q st f

    finish-keeps : Keeps {[]} finish
    finish-keeps q (before e)              f = refl
    finish-keeps q (ready _ _ _ w free s) f = emptied s free w _ f refl

  run-keeps : (st : State B []) → Full st → (t : Tree A) → Holds st (run-from st t)
  run-keeps st f t = from-keeps n₀ [] δ t exhausted st finish f finish-keeps

------------------------------------------------------------------------
-- 2. For all trees, clients, fuel, decisions, allowances and budgets

module _ {A B C : Set} (go : Going A B C) (allowance budget n : Nat) (δ : Decisions) (t : Tree A) (u : Tree B) where
  private
    s : Stream (Event C)
    s = Limited.limited go allowance budget n δ t u

  both-kept : Kept 0 allowance budget s
  both-kept = run-keeps go allowance n δ u (before (untouched budget)) tt t

  entries-bounded : highest 0 s ≤ allowance
  entries-bounded = kept-highest 0 allowance budget s both-kept

  work-bounded : spent s ≤ budget
  work-bounded = kept-spent 0 allowance budget s both-kept

------------------------------------------------------------------------
-- 3. A reader who stops after k notes and pairs. It has seen no more than there is.

first-notes : Nat → Stream (Event C) → Stream (Event C)
first-notes zero    s           = done cut
first-notes (suc k) (yield e s) = yield e (first-notes k s)
first-notes (suc k) (done p)    = done p

private
  beyond : (a b c : Nat) → b ≤ c → a + b ≤ a + c
  beyond zero    b c p = p
  beyond (suc a) b c p = beyond a b c p

  ≤-trans : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
  ≤-trans zero    b       c       p q = tt
  ≤-trans (suc a) (suc b) (suc c) p q = ≤-trans a b c p q

  bigger-left : (a b : Nat) → a ≤ bigger a b
  bigger-left zero    b       = tt
  bigger-left (suc a) zero    = ≤-refl a
  bigger-left (suc a) (suc b) = bigger-left a b

  bigger-right : (a b : Nat) → b ≤ bigger a b
  bigger-right zero    b       = ≤-refl b
  bigger-right (suc a) zero    = tt
  bigger-right (suc a) (suc b) = bigger-right a b

  bigger-more : (a b c : Nat) → b ≤ c → bigger a b ≤ bigger a c
  bigger-more zero    b       c       p = p
  bigger-more (suc a) zero    c       p = bigger-left (suc a) c
  bigger-more (suc a) (suc b) (suc c) p = bigger-more a b c p

  live-first : (live : Nat) (s : Stream (Event C)) → live ≤ highest live s
  live-first live (yield (found _) s)      = live-first live s
  live-first live (yield (has-keys _) s)   = live-first live s
  live-first live (yield (no-keys _) s)    = live-first live s
  live-first live (yield (made k _) s)     = ≤-trans live (k + live) _ (more k live) (live-first (k + live) s)
    where
    more : (k live : Nat) → live ≤ k + live
    more zero    live = ≤-refl live
    more (suc k) live = ≤-trans live (k + live) (suc (k + live)) (more k live) (one-more (k + live))
      where
      one-more : (a : Nat) → a ≤ suc a
      one-more zero    = tt
      one-more (suc a) = one-more a
  live-first live (yield (no-place k _) s) = ≤-trans live (highest live s) _ (live-first live s) (bigger-right (k + live) (highest live s))
  live-first live (yield (no-work k _) s)  = ≤-trans live (highest live s) _ (live-first live s) (bigger-right (k + live) (highest live s))
  live-first live (yield (released k) s)   = bigger-left live _
  live-first live (done _)                 = ≤-refl live

stopped-spent : (k : Nat) (s : Stream (Event C)) → spent (first-notes k s) ≤ spent s
stopped-spent zero    s                        = tt
stopped-spent (suc k) (yield (found _) s)      = stopped-spent k s
stopped-spent (suc k) (yield (has-keys c) s)   = beyond c _ _ (stopped-spent k s)
stopped-spent (suc k) (yield (no-keys c) s)    = beyond c _ _ (stopped-spent k s)
stopped-spent (suc k) (yield (made _ c) s)     = beyond c _ _ (stopped-spent k s)
stopped-spent (suc k) (yield (no-place _ c) s) = beyond c _ _ (stopped-spent k s)
stopped-spent (suc k) (yield (no-work _ c) s)  = beyond c _ _ (stopped-spent k s)
stopped-spent (suc k) (yield (released _) s)   = stopped-spent k s
stopped-spent (suc k) (done _)                 = tt

stopped-highest : (k live : Nat) (s : Stream (Event C)) → highest live (first-notes k s) ≤ highest live s
stopped-highest zero    live s                        = live-first live s
stopped-highest (suc k) live (yield (found _) s)      = stopped-highest k live s
stopped-highest (suc k) live (yield (has-keys _) s)   = stopped-highest k live s
stopped-highest (suc k) live (yield (no-keys _) s)    = stopped-highest k live s
stopped-highest (suc k) live (yield (made j _) s)     = stopped-highest k (j + live) s
stopped-highest (suc k) live (yield (no-place j _) s) = bigger-more (j + live) _ _ (stopped-highest k live s)
stopped-highest (suc k) live (yield (no-work j _) s)  = bigger-more (j + live) _ _ (stopped-highest k live s)
stopped-highest (suc k) live (yield (released j) s)   = bigger-more live _ _ (stopped-highest k (live - j) s)
stopped-highest (suc k) live (done _)                 = ≤-refl live

module _ {A B C : Set} (go : Going A B C) (allowance budget n : Nat) (δ : Decisions) (t : Tree A) (u : Tree B) (k : Nat) where
  private
    s : Stream (Event C)
    s = Limited.limited go allowance budget n δ t u

  stopped-entries-bounded : highest 0 (first-notes k s) ≤ allowance
  stopped-entries-bounded = ≤-trans (highest 0 (first-notes k s)) (highest 0 s) allowance (stopped-highest k 0 s) (entries-bounded go allowance budget n δ t u)

  stopped-work-bounded : spent (first-notes k s) ≤ budget
  stopped-work-bounded = ≤-trans (spent (first-notes k s)) (spent s) budget (stopped-spent k s) (work-bounded go allowance budget n δ t u)
