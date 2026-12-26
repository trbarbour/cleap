{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23B: after each allowance the check that keeps no answer says what CA21D's says,
-- with the answers left out (`same`), and has made as many transitions (`same-work`). So all
-- that CA21D proves of its verdicts and its work holds here: `finished`, `never-wrong`,
-- `all-calls`.
module CA23B.Same where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import Agda.Builtin.Nat using (_-_)
open import CA11F.Machine using (Item; item)
open import CA14G.Machine using (Waiting; module Keep)
open import CA11J.Rounds
open import CA14G.Demand using (ticks)
open import CA19J.Runs using (stepped; stepped-+)
open import CA20J.Checkpoint using (having-spent; resume; all-of-it)
open import CA21D.Checking as Kept using (Checked; success; invalid; pending; _left-from_; smaller; walk; continue; start; in-parts)
open import CA21D.Right as Right using (sum; walked; made; made-in; answered)
open import CA22A.Replay using (after-transitions; skip)
open import CA22A.Exact using (is-stepped)
open import CA23B.Forgetful
open Keep using (Search; search′; State; state; tick; now; later; advance; advanceC; opened)

private variable
  A : Set

------------------------------------------------------------------------
-- The transitions that the check makes, counted along CA22A's own steps

moves    : Nat → List (Item A) → List (Waiting A) → Nat
moves-on : Nat → State A → Nat
moves zero    ps               ws         = zero
moves (suc T) []               []         = zero
moves (suc T) []               ws@(_ ∷ _) = suc (moves T (opened zero ws []) [])
moves (suc T) (item n δ t ∷ p) ws         = suc (moves-on T (advance [] ws n δ t p))
moves-on T (state _ ps ws) = moves T ps ws

moved : Nat → Session A → Nat
moved T (session ps ws) = moves T ps ws

-- The last one is only made if something is left.
last-count : Session A → Nat
last-count y = by (state-of y)
  where
  by : Status → Nat
  by exhausted = zero
  by cut       = moved 1 y

-- Up to the last one, and the last one unless the search is over.
stretch-moves : Nat → Session A → Nat
stretch-moves zero    x = zero
stretch-moves (suc n) x = moved n x + last-count (after-transitions n x)

module _ {first : Nat} {t : Tree A} {T : Nat} where

  work : Nat → Verified first t T → Nat
  work w (pending (r left-at x)) = stretch-moves (smaller w (suc r)) x
  work w _                       = zero

  work-in : List Nat → Verified first t T → Nat
  work-in []       v = zero
  work-in (w ∷ ws) v = work w v + work-in ws (go-on w v)

  -- What is left of a check of CA21D without the answers.
  without-answers : Checked first t T → Verified first t T
  without-answers (success (_ , x))        = success x
  without-answers invalid                  = invalid
  without-answers (pending (r left-from s)) = pending (r left-at snd (paused s))

------------------------------------------------------------------------
-- One transition

private
  -- The same search with these answers held.
  with-held : List A → Session A → Search A
  with-held us (session ps ws) = search′ zero (state us ps ws)

  next : Session A → Session A
  next = after-transitions 1

  chosen : (us : List A) (d : Maybe Bool) (ws : List (Waiting A)) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (p : List (Item A))
         → advanceC d us ws n δ i l r p ≡ state us (now (advanceC d [] ws n δ i l r p)) (later (advanceC d [] ws n δ i l r p))
  chosen us (just false) ws n       δ i l r p = refl
  chosen us (just true)  ws n       δ i l r p = refl
  chosen us nothing      ws zero    δ i l r p = refl
  chosen us nothing      ws (suc n) δ i l r p = refl

  data Way (us : List A) (x : Session A) : Set where
    is-over : x ≡ session [] [] → Way us x
    moves-to : (us′ : List A) → state-of x ≡ cut → ((n : Nat) → walk (suc n) (with-held us x) ≡ walk n (with-held us′ (next x)))
             → ((n : Nat) → walked (suc n) (with-held us x) ≡ suc (walked n (with-held us′ (next x)))) → ((n : Nat) → moved (suc n) x ≡ suc (moved n (next x))) → Way us x

  opaque
    unfolding after-transitions

    none-at-all : (x : Session A) → after-transitions 0 x ≡ x
    none-at-all (session ps ws) = refl

    stays-over : (n : Nat) → after-transitions n (session {A} [] []) ≡ session [] []
    stays-over zero    = refl
    stays-over (suc n) = refl

    way : (us : List A) (x : Session A) → Way us x
    way us (session [] [])                    = is-over refl
    way us (session [] (_ ∷ _))               = moves-to us refl (λ _ → refl) (λ _ → refl) (λ _ → refl)
    way us (session (item n δ (ret v) ∷ p) ws) = moves-to (v ∷ us) refl (λ _ → refl) (λ _ → refl) (λ _ → refl)
    way us (session (item n δ fail ∷ p) ws)    = moves-to us refl (λ _ → refl) (λ _ → refl) (λ _ → refl)
    way us (session (item n δ (choice i l r) ∷ p) ws) = moves-to us refl
      (λ m → cong (λ σ → walk m (search′ zero σ)) (chosen us (decided i δ) ws n δ i l r p))
      (λ m → cong (λ σ → suc (walked m (search′ zero σ))) (chosen us (decided i δ) ws n δ i l r p)) (λ _ → refl)

  first-of : (n : Nat) (x : Session A) → after-transitions (suc n) x ≡ after-transitions n (next x)
  first-of n x = trans (is-stepped (suc n) x) (trans (cong snd (stepped-+ 1 n x)) (trans (cong (λ y → snd (stepped n y)) (sym (is-stepped 1 x))) (sym (is-stepped n (next x)))))

------------------------------------------------------------------------
-- A stretch of transitions

private
  -- The same outcome of a stretch: too long, or the same place.
  data Walked {A : Set} : Maybe (Search A) → Maybe (Session A) → Set where
    neither : Walked nothing nothing
    placed  : (us : List A) (x : Session A) → Walked (just (with-held us x)) (just x)

  last-of-over : last-step (session {A} [] []) ≡ nothing
  last-of-over = refl

  last-of-cut : (x : Session A) → state-of x ≡ cut → last-step x ≡ just (next x)
  last-of-cut (session [] [])       ()
  last-of-cut (session [] (_ ∷ _))  e = refl
  last-of-cut (session (_ ∷ _) _)   e = refl

  count-of-cut : (x : Session A) → state-of x ≡ cut → last-count x ≡ moved 1 x
  count-of-cut (session [] [])       ()
  count-of-cut (session [] (_ ∷ _))  e = refl
  count-of-cut (session (_ ∷ _) _)   e = refl

  walk-same : (n : Nat) (us : List A) (x : Session A) → Walked (walk n (with-held us x)) (stretch n x)
  walk-same zero    us x = placed us x
  walk-same (suc n) us x with way us x
  ... | is-over refl = subst (Walked nothing) (sym (cong last-step (stays-over n))) neither
  ... | moves-to us′ c goes _ _ = subst (λ a → Walked a (stretch (suc n) x)) (sym (goes n)) (subst (Walked (walk n (with-held us′ (next x)))) (sym (shorter n)) (walk-same n us′ (next x)))
    where
    shorter : (n : Nat) → stretch (suc n) x ≡ stretch n (next x)
    shorter zero    = trans (cong last-step (none-at-all x)) (last-of-cut x c)
    shorter (suc n) = cong last-step (first-of n x)

  walked-same : (n : Nat) (us : List A) (x : Session A) → walked n (with-held us x) ≡ stretch-moves n x
  walked-same zero    us x = refl
  walked-same (suc n) us x with way us x
  ... | is-over refl = sym (over n)
    where
    over : (n : Nat) → stretch-moves (suc n) (session {A} [] []) ≡ 0
    over n = trans (cong (moves n [] [] +_) (cong last-count (stays-over n))) (none n)
      where
      none : (n : Nat) → moves {A} n [] [] + 0 ≡ 0
      none zero    = refl
      none (suc n) = refl
  ... | moves-to us′ c _ costs counts = trans (costs n) (trans (cong suc (walked-same n us′ (next x))) (sym (shorter n)))
    where
    shorter : (n : Nat) → stretch-moves (suc n) x ≡ suc (stretch-moves n (next x))
    shorter zero    = trans (cong (moved 0 x +_) (cong last-count (none-at-all x))) (trans (cong (_+ last-count x) (at-0 x)) (trans (count-of-cut x c) (trans (counts 0) (cong suc (at-0 (next x))))))
      where
      at-0 : (x : Session _) → moved 0 x ≡ 0
      at-0 (session _ _) = refl
    shorter (suc n) = trans (cong (moved (suc n) x +_) (cong last-count (first-of n x))) (cong (_+ last-count (after-transitions n (next x))) (counts n))

------------------------------------------------------------------------
-- The whole check

module _ {first : Nat} {t : Tree A} {T : Nat} where

  private
    -- CA21D's check and this one at the same place, whatever answers are held there.
    data Alike : Checked first t T → Verified first t T → Set where
      done    : (vs : List A) (x : Session A) → Alike (success (vs , x)) (success x)
      refused : Alike invalid invalid
      open-at : (r : Nat) (us : List A) (x : Session A) → Alike (pending (r left-from with-held us x)) (pending (r left-at x))

    settled : (r : Nat) (us : List A) (x : Session A) → Alike (Kept.settle r (with-held us x)) (settle r x)
    settled zero    us (session ps ws)          = done _ (session ps ws)
    settled (suc r) us (session [] [])          = refused
    settled (suc r) us (session [] (w ∷ ws))    = open-at r us _
    settled (suc r) us (session (p ∷ ps) ws)    = open-at r us _

    arrived : (r : Nat) {a : Maybe (Search A)} {b : Maybe (Session A)} → Walked a b → Alike (Kept.walked-to r a) (stretched-to r b)
    arrived r neither     = refused
    arrived r (placed us x) = settled r us x

    opaque
      unfolding continue go-on

      alike-on : (w : Nat) {v : Checked first t T} {h : Verified first t T} → Alike v h → Alike (continue w v) (go-on w h)
      alike-on w (done vs x)      = done vs x
      alike-on w refused          = refused
      alike-on w (open-at r us x) = arrived (suc r - smaller w (suc r)) (walk-same (smaller w (suc r)) us x)

    alike-in : (ws : List Nat) {v : Checked first t T} {h : Verified first t T} → Alike v h → Alike (in-parts ws v) (in-calls ws h)
    alike-in []       a = a
    alike-in (w ∷ ws) a = alike-in ws (alike-on w a)

    alike-start : Alike (start first t T) (begin first t T)
    alike-start = settled T [] (by-rounds first t)

    read-off : {v : Checked first t T} {h : Verified first t T} → Alike v h → without-answers v ≡ h
    read-off (done vs x)      = refl
    read-off refused          = refl
    read-off (open-at r us x) = refl

    work-on : (w : Nat) {v : Checked first t T} {h : Verified first t T} → Alike v h → made w v ≡ work w h
    work-on w (done vs x)      = refl
    work-on w refused          = refl
    work-on w (open-at r us x) = walked-same (smaller w (suc r)) us x

    work-all : (ws : List Nat) {v : Checked first t T} {h : Verified first t T} → Alike v h → made-in ws v ≡ work-in ws h
    work-all []       a = refl
    work-all (w ∷ ws) {v} {h} a = trans (cong (_+ made-in ws (continue w v)) (work-on w a)) (cong (work w h +_) (work-all ws (alike-on w a)))

  -- After any allowances: success, invalidity and what is pending.
  same : (ws : List Nat) → without-answers (in-parts ws (start first t T)) ≡ in-calls ws (begin first t T)
  same ws = read-off (alike-in ws alike-start)

  same-work : (ws : List Nat) → made-in ws (start first t T) ≡ work-in ws (begin first t T)
  same-work ws = work-all ws alike-start

  -- So no transition is made twice, however often the check stops, and none past the end.
  all-calls : (ws : List Nat) → (work-in ws (begin first t T) ≤ sum ws) × ((work-in ws (begin first t T) ≤ T) × (work-in ws (begin first t T) ≤ all-of-it first t))
  all-calls ws = subst (λ m → (m ≤ sum ws) × ((m ≤ T) × (m ≤ all-of-it first t))) (same-work ws) (Right.all-calls {first = first} {t = t} {T = T} ws)

  same-cost : (ws ws′ : List Nat) → sum ws ≡ sum ws′ → work-in ws (begin first t T) ≡ work-in ws′ (begin first t T)
  same-cost ws ws′ e = trans (sym (same-work ws)) (trans (Right.same-cost {first = first} {t = t} {T = T} ws ws′ e) (same-work ws′))

------------------------------------------------------------------------
-- And its verdicts are those of `resume`

module _ (first : Nat) (t : Tree A) (T : Nat) where

  -- Nothing if it isn't settled.
  verdict : Verified first t T → Maybe (Maybe (Session A))
  verdict (success x) = just (just x)
  verdict invalid     = just nothing
  verdict (pending _) = nothing

  place-of : Maybe (List A × Session A) → Maybe (Session A)
  place-of (just (_ , x)) = just x
  place-of nothing        = nothing

  private
    right-place : Maybe (Session A)
    right-place = place-of (resume {first = first} {t = t} (having-spent T))

    places : Maybe (Maybe (List A × Session A)) → Maybe (Maybe (Session A))
    places (just r) = just (place-of r)
    places nothing  = nothing

    verdict-is : (v : Checked first t T) → verdict (without-answers v) ≡ places (answered first t T v)
    verdict-is (success _) = refl
    verdict-is invalid     = refl
    verdict-is (pending _) = refl

    from-kept : (ws : List Nat) → verdict (in-calls ws (begin first t T)) ≡ places (answered first t T (in-parts ws (start first t T)))
    from-kept ws = trans (cong verdict (sym (same ws))) (verdict-is (in-parts ws (start first t T)))

  finished : (ws : List Nat) → (T ≤ sum ws) ⊎ (all-of-it first t ≤ sum ws) → verdict (in-calls ws (begin first t T)) ≡ just right-place
  finished ws enough = trans (from-kept ws) (cong places (Right.finished first t T ws enough))

  never-wrong : (ws : List Nat) (y : Maybe (Session A)) → verdict (in-calls ws (begin first t T)) ≡ just y → y ≡ right-place
  never-wrong ws y e = by (answered first t T (in-parts ws (start first t T))) refl (trans (sym (from-kept ws)) e)
    where
    once : {B : Set} {a b : B} → just a ≡ just b → a ≡ b
    once {a = a} e = cong (λ { (just x) → x ; nothing → a }) e
    by : (a : Maybe (Maybe (List A × Session A))) → answered first t T (in-parts ws (start first t T)) ≡ a → places a ≡ just y → y ≡ right-place
    by (just r) k e = trans (sym (once e)) (cong place-of (Right.never-wrong first t T ws r k))
    by nothing  k ()

  -- With less than T and less than the whole search it is pending, and says what is missing.
  unfinished : (ws : List Nat) → suc (sum ws) ≤ T → suc (sum ws) ≤ all-of-it first t
             → Σ Nat λ d → (T ≡ sum ws + suc d) × (in-calls ws (begin first t T) ≡ pending (d left-at snd (stepped (sum ws) (by-rounds first t))))
  unfinished ws p q = by (Right.unfinished first t T ws p q)
    where
    by : (Σ Nat λ d → (T ≡ sum ws + suc d) × (in-parts ws (start first t T) ≡ pending (d left-from ticks by-one (sum ws) (resumed (by-rounds first t)))))
       → Σ Nat λ d → (T ≡ sum ws + suc d) × (in-calls ws (begin first t T) ≡ pending (d left-at snd (stepped (sum ws) (by-rounds first t))))
    by (d , (k , e)) = d , (k , trans (sym (same ws)) (cong without-answers e))
