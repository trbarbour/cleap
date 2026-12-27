{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26R, the client that goes on at every pair, with everything together: it waits as CA25O's
-- does, its inspections share one allowance as CA25N's do, and it serves from CA25P's scoped
-- records. The inspection asks whether the two trees have a common key. If they have none, one record
-- serves all successes, and else each has the record of its scope. If the allowance ends before
-- the answer is known, the caller has said what then: scoped records, or no record at all.
module CA26R.Client where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import CA13A.Agreement using (encode ; encoded)
import CA13A.Stream
open import CA13A.Stream using (Stream ; yield ; done)
open import CA13I.Keys using (keys ; Agree ; agree-refl ; known)
open import CA13I.Replay using (Trace ; trace ; made ; traced ; on-answers)
import CA20L.Priced
open import CA20L.Priced using (walk ; traces ; walk-traced)
open import CA20L.Product using (pair)
open import CA22J.Continue using (Client ; searching)
open import CA22J.Flow using (placed)
open import CA22K.Condition using (Each ; Harmless ; trimmed ; settled-harmless ; trimmed-harmless ; separate-settled)
open import CA22K.Tests using (distinct)
open import CA23K.Bounded using (is-apart)
open import CA23K.Inspect using (Finding ; apart ; common ; no-looks ; no-compares)
open import CA23R.Routes using (over-search ; over-traces ; tracing ; its-state ; tracing-gives ; from-caller ; going-on ; going-on-gives) renaming (over to over-pair)
open import CA23R.Serve renaming (whole to the-pair)
open import CA23R.Streams
open import CA24N.Reach using (kept-part)
open import CA24N.Reuse using (its-keys ; its-keys-notes)
open import CA25N.Purse
open import CA25N.Series using (Rule ; whole ; at-most ; granted ; Job ; job ; first ; second ; limit ; already ; finds ; bill ; goes-on ; afterwards ; one-kept ; one-within ; test-separate ; total ; Within)
open import CA25O.Delay using (Way ; Patience ; always ; only)
open import CA25P.Scoped using (Record ; module Successes ; listed-means)
open import CA26R.Waits

private variable
  A B C : Set

------------------------------------------------------------------------
-- What to do when the allowance has ended before the inspection knows

data Unknown : Set where
  scoped plain : Unknown

-- The part of a call that its fuel can reach
reached : Job A B → Job A B
reached (job t u n δ) = job (trimmed n δ t) (trimmed n δ u) n δ

module Running {A B C : Set} (go : Going A B C) (patience : Patience) (rule : Rule) (unknown : Unknown) where
  open Engine go using (afresh ; listed)

  Success : Set
  Success = Trace A × Record B

  -- `v` is the reached part of the second tree, and `r` the record for trees without a common key.
  afresh-way alone-way scoped-way : Decisions → Tree B → Record B → Way Success C
  afresh-way δ v r x = afresh δ v (fst x)
  alone-way  δ v r x = listed δ r (fst x)
  scoped-way δ v r x = listed δ (snd x) (fst x)

  unknown-way : Unknown → Decisions → Tree B → Record B → Way Success C
  unknown-way scoped = scoped-way
  unknown-way plain  = afresh-way

  way-for : Finding → Decisions → Tree B → Record B → Way Success C
  way-for (apart _ _)     = alone-way
  way-for (common _ _ _)  = scoped-way
  way-for (no-looks _)    = unknown-way unknown
  way-for (no-compares _) = unknown-way unknown

  -- What was used is counted only if somebody asks for it.
  look : Job A B → Record B → Purse → Ready Success C
  look j r m = shareᴸ (finds rule m j) λ f → ready (way-for f (already j) (second j) r) (bill rule m j) (goes-on rule m f)

  successes-of : Job A B → Tree A → Record B → Stream Success
  successes-of j t r = shareᴸ (distinct (second j)) λ ks →
    Successes.with-records {A} {B} (λ i → known i ks) (already j) (second j) (limit j) [] [] (already j) r t exhausted done

  serve : Job A B → Purse → Then C → Run C
  serve j m next = shareᴸ (reached j) λ i → shareᴸ (Successes.record-at {A} {B} (λ _ → true) (already i) (second i) (limit i) []) λ r →
    Waiting.wait (afresh-way (already i) (second i) r) (look i r) patience (successes-of i (first j) r) exhausted m next

  -- One call after the other, with one purse
  calls : Purse → List (Job A B) → Run C
  calls m []       = done exhausted
  calls m (j ∷ js) = serve j m λ q m → yield (over q) (calls m js)

------------------------------------------------------------------------
-- The answers

module _ {A B C : Set} (go : Going A B C) (W : Client A B C) (gives : Gives go W) (patience : Patience) (rule : Rule) (unknown : Unknown) where
  open Engine go using (afresh ; listed)
  open Running go patience rule unknown

  -- What the search of the whole pair gives to the client
  wanted : Job A B → Outcome C
  wanted (job t u n δ) = over-pair W n δ (pair t u)

  private
    -- What the second tree gives below one success
    R : Decisions → Tree B → Trace A → Outcome C
    R δ v (trace a own m) = walk (λ l o b → W l (o ++ (own ++ δ)) a b) m [] (own ++ δ) v

    Rs : Decisions → Tree B → Success → Outcome C
    Rs δ v x = R δ v (fst x)

    afresh-means : (δ : Decisions) (v : Tree B) (x : Trace A) → Means (afresh δ v x) (R δ v x)
    afresh-means δ v (trace a own m) = through-means (own ++ δ) (λ l ε b → go l ε a b) (λ l o b → W l (o ++ (own ++ δ)) a b) (λ l o b → gives l (o ++ (own ++ δ)) a b) m [] v

    -- All successes in turn are the whole. CA23R has proved it for a client that never asks.
    in-turn-whole : (n : Nat) (δ : Decisions) (t : Tree A) (v : Tree B) → let O = walk traces n [] δ t in goes (R δ v) (answers O) (status O) ≡ the-pair W n δ t v
    in-turn-whole n δ t v = trans (sym (encoded (answers G) (status G))) (trans (cong CA13A.Stream.decode flat-same) (encoded (answers (the-pair W n δ t v)) (status (the-pair W n δ t v))))
      where
      O = walk traces n [] δ t
      G = goes (R δ v) (answers O) (status O)
      all-afresh : (xs : List (Trace A)) → All (λ x → Means (afresh δ v x) (R δ v x)) xs
      all-afresh []       = tt
      all-afresh (x ∷ xs) = afresh-means δ v x , all-afresh xs
      never : (xs : List (Trace A)) → All (Engine.Kept go W gives (λ _ → false) δ v) xs
      never []       = tt
      never (x ∷ xs) = (λ ()) , never xs
      flat-same : encode (answers G) (status G) ≡ encode (answers (the-pair W n δ t v)) (status (the-pair W n δ t v))
      flat-same = trans (sym (placed-alone G)) (trans (sym (trans (cong (λ s → but-first (afresh δ v) (λ x → afresh δ v x) s exhausted) (trans (successes-mean n [] δ t exhausted done) (placed-alone O)))
          (but-first-means (afresh δ v) (λ x → afresh δ v x) (R δ v) (answers O) (status O) (afresh-means δ v) (all-afresh (answers O)) exhausted)))
        (Engine.serving-right go W gives (λ _ → false) n δ t v v (λ h m own ε p a → refl) (never (answers O))))

  -- What is known of a call before it is served: its successes as a list, each with a good record,
  -- and all together the search.
  module Call (j : Job A B) where
    n = limit j
    δ = already j
    v = trimmed n δ (second j)
    i = reached j
    r = Successes.record-at {A} {B} (λ _ → true) δ v n []
    O = walk traces n [] δ (first j)
    open Successes {A} {B} (its-keys v) δ v using (Good ; firsts ; records-right)

    known-ones : Σ (List Success) λ xs → (successes-of i (first j) r ≡ encode xs (status O)) × ((firsts xs ≡ answers O) × All Good xs)
    known-ones = let xs , means , same , good = records-right (its-keys-notes v) n [] [] r (first j) (n , ≤-refl n , refl) (agree-refl (keys v) δ)
                 in xs , trans (means exhausted done) (placed-alone (outcome xs (status O))) , same , good

    ones = fst known-ones

    goes-firsts : (xs : List Success) (s : Status) → goes (Rs δ v) xs s ≡ goes (R δ v) (firsts xs) s
    goes-firsts []       s = refl
    goes-firsts (x ∷ xs) s = cong (join (Rs δ v x)) (goes-firsts xs s)

    all-together : goes (Rs δ v) ones (status O) ≡ wanted j
    all-together = trans (goes-firsts ones (status O)) (trans (cong (λ ys → goes (R δ v) ys (status O)) (fst (snd (snd known-ones))))
      (trans (in-turn-whole n δ (first j) v) (kept-part (λ m o x → W m (o ++ δ) (fst x) (snd x)) n δ (second j) (first j))))

    private
      plain-mean : (xs : List Success) → All (λ x → Means (afresh-way δ v r x) (Rs δ v x)) xs
      plain-mean []       = tt
      plain-mean (x ∷ xs) = afresh-means δ v (fst x) , plain-mean xs

      scoped-mean : (xs : List Success) → All Good xs → All (λ x → Means (scoped-way δ v r x) (Rs δ v x)) xs
      scoped-mean []       a       = tt
      scoped-mean (x ∷ xs) (g , a) = listed-means go W gives (its-keys v) δ v x g , scoped-mean xs a

      -- Without a common key every success has left the second tree's keys as the caller had them.
      alone-mean : (xs : List Success) → Each (λ y → Agree (keys v) δ (made y ++ δ)) (firsts xs) → Each (λ y → Trace.spare y ≤ n) (firsts xs) → All (λ x → Means (alone-way δ v r x) (Rs δ v x)) xs
      alone-mean []                     a       b       = tt
      alone-mean ((trace x own m , q) ∷ xs) (e , a) (p , b) = listed-means go W gives (its-keys v) δ v (trace x own m , r) (n , [] , p , refl , e) , alone-mean xs a b

      lower : (n m : Nat) → suc n ≤ m → n ≤ m
      lower zero    m       p = tt
      lower (suc n) (suc m) p = lower n m p

      each-++ : {P : Trace A → Set} (xs ys : List (Trace A)) → Each P xs → Each P ys → Each P (xs ++ ys)
      each-++ []       ys a       b = b
      each-++ (x ∷ xs) ys (e , a) b = e , each-++ xs ys a b

      spare-less  : (k : Nat) (own ε : Decisions) (t : Tree A) → k ≤ n → Each (λ y → Trace.spare y ≤ n) (answers (walk traces k own ε t))
      spare-lessC : (d : Maybe Bool) (k : Nat) (own ε : Decisions) (i : ID) (t t′ : Tree A) → k ≤ n → Each (λ y → Trace.spare y ≤ n) (answers (CA20L.Priced.walkC traces d k own ε i t t′))
      spare-less k own ε (ret a)         p = p , tt
      spare-less k own ε (choice i t t′) p = spare-lessC (decided i ε) k own ε i t t′ p
      spare-less k own ε fail            p = tt
      spare-lessC (just false) k       own ε i t t′ p = spare-less k own ε t p
      spare-lessC (just true)  k       own ε i t t′ p = spare-less k own ε t′ p
      spare-lessC nothing      zero    own ε i t t′ p = tt
      spare-lessC nothing      (suc k) own ε i t t′ p = each-++ (answers (walk traces k _ _ t)) _ (spare-less k _ _ t (lower k n p)) (spare-less k _ _ t′ (lower k n p))

      left-alone : (m : Purse) → is-apart (finds rule m i) ≡ true → Each (λ y → Agree (keys v) δ (made y ++ δ)) (answers O)
      left-alone m e = subst (λ o → Each (λ y → Agree (keys v) δ (made y ++ δ)) (answers o)) (sym (walk-traced n δ (first j)))
        (trimmed-harmless n δ (first j) v (settled-harmless δ n (trimmed n δ (first j)) v (separate-settled δ (trimmed n δ (first j)) v (test-separate (granted rule m) (trimmed n δ (first j)) v e))))

    ways-mean : (m : Purse) → All (λ x → Means (way (look i r m) x) (Rs δ v x)) ones
    ways-mean m = by (finds rule m i) refl
      where
      good = snd (snd (snd known-ones))
      same = fst (snd (snd known-ones))
      unknown-mean : (k : Unknown) → All (λ x → Means (unknown-way k δ v r x) (Rs δ v x)) ones
      unknown-mean scoped = scoped-mean ones good
      unknown-mean plain  = plain-mean ones
      by : (f : Finding) → finds rule m i ≡ f → All (λ x → Means (way-for f δ v r x) (Rs δ v x)) ones
      by (apart _ _)     e = alone-mean ones (subst (Each _) (sym same) (left-alone m (cong is-apart e))) (subst (Each _) (sym same) (spare-less n [] δ (first j) (≤-refl n)))
      by (common _ _ _)  e = scoped-mean ones good
      by (no-looks _)    e = unknown-mean unknown
      by (no-compares _) e = unknown-mean unknown

    serve-shows : (m : Purse) → Shows (serve j m) exhausted (wanted j)
    serve-shows m = subst (Shows (serve j m) exhausted) all-together
      (subst (λ s → Shows (Waiting.wait (afresh-way δ v r) (look i r) patience s exhausted m) exhausted (goes (Rs δ v) ones (status O))) (sym (fst (snd known-ones)))
        (wait-shows (afresh-way δ v r) (look i r) (Rs δ v) (λ x → afresh-means δ v (fst x)) patience ones (status O) exhausted m ways-mean))

  -- The answers of each call in turn, and its status
  each-wanted : List (Job A B) → Seen C
  each-wanted []       = []
  each-wanted (j ∷ js) = saw (answers (wanted j)) (inr (status (wanted j)) ∷ each-wanted js)

  -- For all calls, patiences, rules and allowances, without a premise
  calls-right : (m : Purse) (js : List (Job A B)) → shown (calls m js) ≡ each-wanted js
  calls-right m []       = refl
  calls-right m (j ∷ js) = let m′ , e = Call.serve-shows j m in trans (e (λ q m → yield (over q) (calls m js))) (cong (λ l → saw (answers (wanted j)) (inr (status (wanted j)) ∷ l)) (calls-right m′ js))

  ----------------------------------------------------------------------
  -- Nothing is inspected before the first answer of a call, if the patience lasts. The premise is
  -- about the search: one of the first successes gives an answer. Without a limit there is none.

  Patient : Job A B → Set
  Patient j = Lasts patience (R (already j) (trimmed (limit j) (already j) (second j))) (answers (walk traces (limit j) [] (already j) (first j)))

  AllPatient : List (Job A B) → Set
  AllPatient []       = ⊤
  AllPatient (j ∷ js) = Patient j × AllPatient js

  calls-calm : (m : Purse) (js : List (Job A B)) → AllPatient js → (b : Bool) → Calm b (calls m js)
  calls-calm m []       a       b = tt
  calls-calm m (j ∷ js) (p , a) b = any b
    where
    open Call j
    lasts : (w : Patience) (xs : List Success) → Lasts w (R δ v) (Successes.firsts {A} {B} (its-keys v) δ v xs) → Lasts w (Rs δ v) xs
    lasts always         xs       l       = tt
    lasts (only zero)    []       l       = tt
    lasts (only (suc k)) []       l       = tt
    lasts (only zero)    (x ∷ xs) ()
    lasts (only (suc k)) (x ∷ xs) (inl h) = inl h
    lasts (only (suc k)) (x ∷ xs) (inr l) = inr (lasts (only k) xs l)
    next : Then C
    next q m = yield (over q) (calls m js)
    first-calm : Calm false (serve j m next)
    first-calm = subst (λ s → Calm false (Waiting.wait (afresh-way δ v r) (look i r) patience s exhausted m next)) (sym (fst (snd known-ones)))
      (wait-calm (afresh-way δ v r) (look i r) (Rs δ v) (λ x → afresh-means δ v (fst x)) patience ones (status O) exhausted m next
        (lasts patience ones (subst (Lasts patience (R δ v)) (sym (fst (snd (snd known-ones)))) p)) (λ b q m → calls-calm m js a false))
    any : (b : Bool) → Calm b (calls m (j ∷ js))
    any false = first-calm
    any true  = louder (calls m (j ∷ js)) first-calm
      where
      louder : (s : Run C) → Calm false s → Calm true s
      louder (yield (answer _) s)    c = c
      louder (yield (inspected _) s) ()
      louder (yield (over _) s)      c = c
      louder (done _)                c = tt

------------------------------------------------------------------------
-- The allowance

-- What a rule allows one inspection
Fair : Rule → Purse → Set
Fair whole       b = ⊤
Fair (at-most x) b = Within b x

module _ {A B C : Set} (go : Going A B C) (patience : Patience) (rule : Rule) (unknown : Unknown) where
  open Running go patience rule unknown

  calls-paid : (m : Purse) (js : List (Job A B)) → Paid (Fair rule) m (calls m js)
  calls-paid m []       = tt
  calls-paid m (j ∷ js) = wait-paid (Fair rule) _ (look (reached j) r) (λ m → fair rule m , one-kept rule m (reached j)) patience (successes-of (reached j) (first j) r) exhausted m _ (λ q m → calls-paid m js)
    where
    r = Successes.record-at {A} {B} (λ _ → true) (already j) (trimmed (limit j) (already j) (second j)) (limit j) []
    fair : (rule : Rule) (m : Purse) → Fair rule (bill rule m (reached j))
    fair whole       m = tt
    fair (at-most x) m = one-within x m (reached j)

  -- All inspections of all calls together use no more than the allowance.
  calls-within : (m : Purse) (js : List (Job A B)) → Within (total (bills (calls m js))) m
  calls-within m js = paid-within (Fair rule) m (calls m js) (calls-paid m js)

------------------------------------------------------------------------
-- For a search that goes on from every pair, and for the state of every pair

each-search : (Job A B → Outcome C) → List (Job A B) → Seen C
each-search f []       = []
each-search f (j ∷ js) = saw (answers (f j)) (inr (status (f j)) ∷ each-search f js)

module _ {A B : Set} (patience : Patience) (rule : Rule) (unknown : Unknown) (m : Purse) where

  private
    same-each : {C : Set} (f g : Job A B → Outcome C) → ((j : Job A B) → f j ≡ g j) → (js : List (Job A B)) → each-search f js ≡ each-search g js
    same-each f g e []       = refl
    same-each f g e (j ∷ js) = trans (cong (λ o → saw (answers o) (inr (status o) ∷ each-search f js)) (e j)) (cong (λ l → saw (answers (g j)) (inr (status (g j)) ∷ l)) (same-each f g e js))

    as-each : {C : Set} (go : Going A B C) (W : Client A B C) (gives : Gives go W) (js : List (Job A B)) → each-wanted go W gives patience rule unknown js ≡ each-search (wanted go W gives patience rule unknown) js
    as-each go W gives []       = refl
    as-each go W gives (j ∷ js) = cong (λ l → saw (answers (wanted go W gives patience rule unknown j)) (inr (status (wanted go W gives patience rule unknown j)) ∷ l)) (as-each go W gives js)

  calls-search : {C : Set} (more : A × B → Tree C) (js : List (Job A B))
               → shown (Running.calls (going-on more) patience rule unknown m js) ≡ each-search (λ j → search (limit j) (already j) (pair (first j) (second j) >>=ᵀ more)) js
  calls-search more js = trans (calls-right (going-on more) (searching more) (going-on-gives more) patience rule unknown m js)
    (trans (as-each (going-on more) (searching more) (going-on-gives more) js) (same-each _ _ (λ j → over-search more (limit j) (already j) (pair (first j) (second j))) js))

  calls-states : (js : List (Job A B))
               → shown (Running.calls tracing patience rule unknown m js) ≡ each-search (λ j → on-answers (from-caller (already j)) (traced (limit j) (already j) (pair (first j) (second j)))) js
  calls-states js = trans (calls-right tracing its-state tracing-gives patience rule unknown m js)
    (trans (as-each tracing its-state tracing-gives js) (same-each _ _ (λ j → over-traces (limit j) (already j) (pair (first j) (second j))) js))
