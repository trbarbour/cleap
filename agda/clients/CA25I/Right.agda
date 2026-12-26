{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25I, what holds of the desk, for every client of Saved.Opening, both allowances and
-- every caller, also one that chooses its commands by what it has seen.
--
--   `accounts`, `never-more`   all replays of all openings, and the credit left, are the
--                  credit given; and the same for the symbols read;
--   `read-within`  the charge for a text is its length, or both limits together if it is longer;
--   `as-saved`     within the input that is left, a text is judged as Saved judges it;
--   `sound-after`  each search that is open stands where its number says, whoever used the credit
--                  in between. So
--   `page-right`   a page is that of one search on the list after so many transitions,
--   `in-range`     and only a number that the search has gets one;
--   `refusal`      a refused number is larger than the search;
--   `others-kept`  a command to one search leaves the others as they were, and an opening leaves
--                  them all (`opening-keeps`).
module CA25I.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import Agda.Builtin.Nat using (_-_; _<_)
open import CA11J.Rounds using (Request; more; by-rounds)
open import CA11J.RoundsStores using (Keeping; SessionIn)
open import CA19J.Runs
open import CA20J.Checkpoint using (all-of-it)
open import CA21D.Checking using (smaller)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (Client; client; Standing; replaying; ready; refused; Event; work; page; move-to; Shown; answered; there; suspended; out-of-credit; no-such-number; Step; _costing_then_; step; begun; verdict; told)
open import CA23D.Within as W using (Fits; client-of; cost-of; shown-of; credit-of; left-after; within-all; Overrun)
open import Saved.Header using (First; Refusal; Admitted; refused; admitted; admit; save; within)
open import Saved.HeaderRight using (only-own)
open import Saved.Opening using (Queries; owner-of)
open import CA25I.Desk hiding (told)

private variable
  A : Set

------------------------------------------------------------------------
-- Numbers and lists

private
  below : (a b : Nat) → (a < b) ≡ true → a ≤ b
  below zero    b       e = tt
  below (suc a) (suc b) e = below a b e

  above : (a b : Nat) → (a < b) ≡ false → b ≤ a
  above a       zero    e = tt
  above (suc a) (suc b) e = above a b e

  smaller-most : (a b : Nat) → (smaller a b ≤ a) × (smaller a b ≤ b)
  smaller-most a b with a < b in e
  ... | true  = ≤-refl a , below a b e
  ... | false = above a b e , ≤-refl b

  and-rest : (n I : Nat) → n ≤ I → n + (I - n) ≡ I
  and-rest zero    I       p = refl
  and-rest (suc n) (suc I) p = cong suc (and-rest n I p)

  assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  assoc zero    b c = refl
  assoc (suc a) b c = cong suc (assoc a b c)

  up-to : (a n : Nat) → a ≤ a + n
  up-to a n = subst (_≤ a + n) (+-zero a) (≤-both a a 0 n (≤-refl a) tt)

module _ (Q : Queries) where
  open Queries Q

  count-within : (limit : Nat) (text : List Symbol) → within limit text ≡ true → count Q text ≤ limit
  count-within limit       []         e = tt
  count-within (suc limit) (_ ∷ text) e = count-within limit text e

  ----------------------------------------------------------------------
  -- Places

  put : Nat → Maybe A → List (Maybe A) → List (Maybe A)
  put _       y []       = []
  put zero    y (x ∷ xs) = y ∷ xs
  put (suc n) y (x ∷ xs) = x ∷ put n y xs

  -- What is found is what is at the place, and to put something there is to go back with it.
  Finds : (before : List (Maybe (Held Q))) (n : Nat) (hs : List (Maybe (Held Q))) → Found Q → Set
  Finds before n hs (nowhere)               = at Q n hs ≡ nothing
  Finds before n hs (found before′ x behind) = (at Q n hs ≡ just x) × ((y : Maybe (Held Q)) → back-to Q before′ (y ∷ behind) ≡ back-to Q before (put n y hs))

  finds : (before : List (Maybe (Held Q))) (n : Nat) (hs : List (Maybe (Held Q))) → Finds before n hs (look-up Q before n hs)
  finds before n       []             = refl
  finds before zero    (nothing ∷ hs) = refl
  finds before zero    (just x ∷ hs)  = refl , λ y → refl
  finds before (suc n) (x ∷ hs) with look-up Q (x ∷ before) n hs | finds (x ∷ before) n hs
  ... | nowhere                | e = e
  ... | found before′ x′ behind | e = e

  ----------------------------------------------------------------------
  -- The parts of what is served

  replayed read : Served Q → Nat
  replayed (seen _ replaying n reading _ leaving _) = n
  read     (seen _ replaying _ reading m leaving _) = m

  sight : Served Q → Seen Q
  sight (seen o replaying _ reading _ leaving _) = o

  next : Served Q → Desk Q
  next (seen _ replaying _ reading _ leaving d) = d

  credit-in input-in : Desk Q → Nat
  credit-in (desk C _ _) = C
  input-in  (desk _ I _) = I

  open-in : Desk Q → List (Maybe (Held Q))
  open-in (desk _ _ hs) = hs

  -- The whole of what a caller is charged, and the desk after it.
  all-replayed all-read : Caller Q → Desk Q → Nat
  all-replayed done      d = 0
  all-replayed (ask c k) d = replayed (serve-one Q c d) + all-replayed (k (sight (serve-one Q c d))) (next (serve-one Q c d))
  all-read done      d = 0
  all-read (ask c k) d = read (serve-one Q c d) + all-read (k (sight (serve-one Q c d))) (next (serve-one Q c d))

  after : Caller Q → Desk Q → Desk Q
  after done      d = d
  after (ask c k) d = after (k (sight (serve-one Q c d))) (next (serve-one Q c d))

  -- These are the charges beside what is seen.
  add : Nat × Nat → Nat × Nat → Nat × Nat
  add (n , m) (a , b) = (n + a) , (m + b)

  sums : List (Line Q) → Nat × Nat
  sums []                   = 0 , 0
  sums ((_ , charges) ∷ os) = add charges (sums os)

  sums-are : (k : Caller Q) (d : Desk Q) → sums (serve Q k d) ≡ (all-replayed k d , all-read k d)
  sums-are done      d = refl
  sums-are (ask c k) d = trans (cong sums (by (serve-one Q c d))) (cong (add (replayed (serve-one Q c d) , read (serve-one Q c d))) (sums-are (k (sight (serve-one Q c d))) (next (serve-one Q c d))))
    where
    by : (s : Served Q) → serve-then Q k s ≡ (sight s , (replayed s , read s)) ∷ serve Q (k (sight s)) (next s)
    by (seen _ replaying _ reading _ leaving _) = refl

  ----------------------------------------------------------------------
  -- Each open search stands where its number says

  Right : Held Q → Set
  Right (held q first T z) = Fits first (tree q) T z

  RightAt : Maybe (Held Q) → Set
  RightAt (just x) = Right x
  RightAt nothing  = ⊤

  AllRight : List (Maybe (Held Q)) → Set
  AllRight []       = ⊤
  AllRight (x ∷ xs) = RightAt x × AllRight xs

  Sound : Desk Q → Set
  Sound d = AllRight (open-in d)

  private
    is-right : (n : Nat) (hs : List (Maybe (Held Q))) → AllRight hs → RightAt (at Q n hs)
    is-right n       []       f       = tt
    is-right zero    (x ∷ hs) (f , _) = f
    is-right (suc n) (x ∷ hs) (_ , g) = is-right n hs g

    kept : (n : Nat) (y : Maybe (Held Q)) (hs : List (Maybe (Held Q))) → RightAt y → AllRight hs → AllRight (put n y hs)
    kept n       y []       r f       = tt
    kept zero    y (x ∷ hs) r (_ , g) = r , g
    kept (suc n) y (x ∷ hs) r (f , g) = f , kept n y hs r g

    added : (hs : List (Maybe (Held Q))) (y : Maybe (Held Q)) → AllRight hs → RightAt y → AllRight (hs ++ y ∷ [])
    added []       y f       r = r , tt
    added (x ∷ hs) y (f , g) r = f , added hs y g r

    good-is : (q : Query) (first : Nat) (c : Client Answer) → W.Good tree first q c → Right (held q first (W.number-of c) (W.standing-of c))
    good-is q first (client _ _ _) f = f

  -- What one command does to the two allowances, and to the searches.
  record Kept (d : Desk Q) (s : Served Q) : Set where
    constructor keeps
    field
      credit-kept : replayed s + credit-in (next s) ≡ credit-in d
      input-kept  : read s + input-in (next s) ≡ input-in d
      still-sound : Sound (next s)

  private
    judging : (q : Query) (h : Keeping) (C I : Nat) (hs : List (Maybe (Held Q))) (n : Nat) (a : Admitted) → n ≤ I → AllRight hs → Kept (desk C I hs) (judged Q q h C I hs n a)
    judging q h C I hs n (refused why)      p f = keeps refl (and-rest n I p) f
    judging q h C I hs n (admitted first T) p f = keeps refl (and-rest n I p) (added hs (just (held q first T _)) f (W.good-begun tree first q h T C))

    telling : (place : Nat) (before : List (Maybe (Held Q))) (q : Query) (first T C I : Nat) (z : Standing Answer) (behind hs : List (Maybe (Held Q))) (e : Event)
            → ((y : Maybe (Held Q)) → back-to Q before (y ∷ behind) ≡ put place y hs) → Fits first (tree q) T z → AllRight hs
            → Kept (desk C I hs) (answered-by Q before q first I behind (step tree first q e (client T C z)))
    telling place before q first T C I z behind hs e same r f = by (step tree first q e (client T C z)) (W.step-paid tree first q e (client T C z) r) (W.step-good tree first q e (client T C z) r)
      where
      by : (m : Step Answer) → cost-of m + credit-of (client-of m) ≡ C → W.Good tree first q (client-of m) → Kept (desk C I hs) (answered-by Q before q first I behind m)
      by (o costing n then client T′ C′ z′) paid good = keeps paid refl (subst AllRight (sym (same (just (held q first T′ z′)))) (kept place (just (held q first T′ z′)) hs good f))

  step-kept : (c : Command Q) (d : Desk Q) → Sound d → Kept d (serve-one Q c d)
  step-kept (open-text limit w q h text) (desk C I hs) f with within (smaller limit I) text in e
  ... | true  = judging q h C I hs (count Q text) (admit (smaller limit I) w (owner-of Q q) text) (≤-trans (count Q text) (smaller limit I) I (count-within (smaller limit I) text e) (snd (smaller-most limit I))) f
  ... | false = keeps refl (and-rest (smaller limit I) I (snd (smaller-most limit I))) f
  step-kept (tell place e) (desk C I hs) f with look-up Q [] place hs | finds [] place hs
  ... | nowhere                              | _        = keeps refl refl f
  ... | found before (held q first T z) behind | is , same = telling place before q first T C I z behind hs e same (subst RightAt is (is-right place hs f)) f
  step-kept (text-of place) (desk C I hs) f with at Q place hs
  ... | just (held q first T (replaying _ _ _)) = keeps refl refl f
  ... | just (held q first T (ready _ _))       = keeps refl refl f
  ... | just (held q first T refused)           = keeps refl refl f
  ... | nothing                                 = keeps refl refl f
  step-kept (close place) (desk C I hs) f with look-up Q [] place hs | finds [] place hs
  ... | nowhere               | _         = keeps refl refl f
  ... | found before _ behind | _  , same = keeps refl refl (subst AllRight (sym (same nothing)) (kept place nothing hs tt f))

  sound-after : (k : Caller Q) (d : Desk Q) → Sound d → Sound (after k d)
  sound-after done      d f = f
  sound-after (ask c k) d f = sound-after (k (sight (serve-one Q c d))) (next (serve-one Q c d)) (Kept.still-sound (step-kept c d f))

  accounts : (k : Caller Q) (d : Desk Q) → Sound d → (all-replayed k d + credit-in (after k d) ≡ credit-in d) × (all-read k d + input-in (after k d) ≡ input-in d)
  accounts done      d f = refl , refl
  accounts (ask c k) d f =
    let s = serve-one Q c d
        keeps p r g = step-kept c d f
        a , b = accounts (k (sight s)) (next s) g
    in trans (assoc (replayed s) _ _) (trans (cong (replayed s +_) a) p) , trans (assoc (read s) _ _) (trans (cong (read s +_) b) r)

  -- From the beginning, for any caller: whatever it opens, again and again.
  never-more : (k : Caller Q) (C I : Nat) → (all-replayed k (opening-desk Q C I) ≤ C) × (all-read k (opening-desk Q C I) ≤ I)
  never-more k C I =
    let d = opening-desk Q C I
        a , b = accounts k d tt
    in subst (all-replayed k d ≤_) a (up-to (all-replayed k d) (credit-in (after k d))) , subst (all-read k d ≤_) b (up-to (all-read k d) (input-in (after k d)))

  ----------------------------------------------------------------------
  -- One text

  -- A text costs no replay before the first `work`, and its symbols are charged once.
  read-within : (limit : Nat) (w : First) (q : Query) (h : Keeping) (text : List Symbol) (d : Desk Q) → let s = serve-one Q (open-text limit w q h text) d in
                (replayed s ≡ 0) × ((read s ≤ limit) × (read s ≤ input-in d))
  read-within limit w q h text (desk C I hs) with within (smaller limit I) text in e
  ... | false = refl , smaller-most limit I
  ... | true  = by (admit (smaller limit I) w (owner-of Q q) text)
    where
    n = count Q text
    fits : (n ≤ limit) × (n ≤ I)
    fits = ≤-trans n (smaller limit I) limit (count-within (smaller limit I) text e) (fst (smaller-most limit I)) , ≤-trans n (smaller limit I) I (count-within (smaller limit I) text e) (snd (smaller-most limit I))
    by : (a : Admitted) → (replayed (judged Q q h C I hs n a) ≡ 0) × ((read (judged Q q h C I hs n a) ≤ limit) × (read (judged Q q h C I hs n a) ≤ I))
    by (refused _)    = refl , fits
    by (admitted _ _) = refl , fits

  -- With enough input left, the verdict is that of Saved's `admit` with the caller's limit.
  verdict-of : (place : Nat) → Admitted → Seen Q
  verdict-of place (refused why)      = refused why
  verdict-of place (admitted first T) = opened place T

  as-saved : (limit : Nat) (w : First) (q : Query) (h : Keeping) (text : List Symbol) (C I : Nat) (hs : List (Maybe (Held Q))) → limit ≤ I
           → sight (serve-one Q (open-text limit w q h text) (desk C I hs)) ≡ verdict-of (count Q hs) (admit limit w (owner-of Q q) text)
  as-saved limit w q h text C I hs p = subst (λ m → sight (by-limit m) ≡ verdict-of (count Q hs) (admit limit w (owner-of Q q) text)) (sym (is-limit limit I p)) (at-limit (within limit text) refl)
    where
    is-limit : (a b : Nat) → a ≤ b → smaller a b ≡ a
    is-limit a b p with a < b in e
    ... | true  = refl
    ... | false = ≤-antisym b a (above a b e) p
    not-short : (a b : Nat) → b ≤ a → (a < b) ≡ false
    not-short a       zero    p = refl
    not-short (suc a) (suc b) p = not-short a b p
    pick : Nat → Bool → Served Q
    pick m b = opened-by Q m b limit w q h text C I hs
    by-limit : Nat → Served Q
    by-limit m = pick m (within m text)
    judged-is : (a : Admitted) → sight (judged Q q h C I hs (count Q text) a) ≡ verdict-of (count Q hs) a
    judged-is (refused _)    = refl
    judged-is (admitted _ _) = refl
    at-limit : (b : Bool) → within limit text ≡ b → sight (by-limit limit) ≡ verdict-of (count Q hs) (admit limit w (owner-of Q q) text)
    at-limit true  e = trans (cong (λ b → sight (pick limit b)) e) (judged-is (admit limit w (owner-of Q q) text))
    at-limit false e with within limit text
    at-limit false refl | .false with I < limit | not-short I limit p
    ... | .false | refl = refl

  ----------------------------------------------------------------------
  -- One open search, whoever used the credit before

  private
    private-page : (n : Nat) (c : Client Answer) {vs : List Answer} {T : Nat} {st : Status} → shown-of (told n c) ≡ answered vs T st → ⊥
    private-page n (client T C       (ready _ _))       ()
    private-page n (client T zero    (replaying _ _ _)) ()
    private-page n (client T (suc _) (replaying _ _ _)) ()
    private-page n (client T C       refused)           ()

  -- A page that is shown is the one of the search on the list that made T transitions, and T
  -- is in range.
  page-right : (q : Query) (first T C : Nat) (z : Standing Answer) → Right (held q first T z) → (r : Request) {vs : List Answer} {T′ : Nat} {st : Status}
             → shown-of (step tree first q (page r) (client T C z)) ≡ answered vs T′ st
             → (vs ≡ fst (more r (left-after first (tree q) T))) × (T ≤ all-of-it first (tree q))
  page-right q first T C (replaying h l x) f r e = ⊥-elim (private-page 0 (client T C (replaying h l x)) e)
  page-right q first T C refused           f r e = ⊥-elim (private-page 0 (client T C refused) e)
  page-right q first T C z@(ready h x)     f r {vs} {T′} e = cong first-page (trans (sym (cong (λ o → W.answered-of tree first q o []) e)) (W.one-search tree first q (page r ∷ []) (client T C z) f)) , within-all first (tree q) f
    where
    first-page : List (List Answer × Nat) → List Answer
    first-page []             = []
    first-page ((vs , _) ∷ _) = vs

  -- A search that was refused made all its transitions, and its number is larger.
  refusal : (q : Query) (first T : Nat) → Right (held q first T refused) → suc (all-of-it first (tree q)) ≤ T
  refusal q first T o = Overrun.too-large o

  ----------------------------------------------------------------------
  -- The others

  private
    other-place : (n m : Nat) (y : Maybe (Held Q)) (hs : List (Maybe (Held Q))) → (n ≡ m → ⊥) → at Q m (put n y hs) ≡ at Q m hs
    other-place n       m       y []       p = refl
    other-place zero    zero    y (x ∷ hs) p = ⊥-elim (p refl)
    other-place zero    (suc m) y (x ∷ hs) p = refl
    other-place (suc n) zero    y (x ∷ hs) p = refl
    other-place (suc n) (suc m) y (x ∷ hs) p = other-place n m y hs λ e → p (cong suc e)

    still-there : (m : Nat) (hs : List (Maybe (Held Q))) (y : Maybe (Held Q)) {x : Held Q} → at Q m hs ≡ just x → at Q m (hs ++ y ∷ []) ≡ just x
    still-there zero    (_ ∷ hs) y e = e
    still-there (suc m) (_ ∷ hs) y e = still-there m hs y e

  others-kept : (n m : Nat) (e : Event) (d : Desk Q) → (n ≡ m → ⊥) → at Q m (open-in (next (serve-one Q (tell n e) d))) ≡ at Q m (open-in d)
  others-kept n m e (desk C I hs) p with look-up Q [] n hs | finds [] n hs
  ... | nowhere                                | _        = refl
  ... | found before (held q first T z) behind | _ , same = by (step tree first q e (client T C z))
    where
    by : (s : Step Answer) → at Q m (open-in (next (answered-by Q before q first I behind s))) ≡ at Q m hs
    by (_ costing _ then client T′ _ z′) = trans (cong (at Q m) (same (just (held q first T′ z′)))) (other-place n m (just (held q first T′ z′)) hs p)

  opening-keeps : (m limit : Nat) (w : First) (q : Query) (h : Keeping) (text : List Symbol) (d : Desk Q) {x : Held Q} → at Q m (open-in d) ≡ just x
                → at Q m (open-in (next (serve-one Q (open-text limit w q h text) d))) ≡ just x
  opening-keeps m limit w q h text (desk C I hs) e with within (smaller limit I) text
  ... | false = e
  ... | true  = by (admit (smaller limit I) w (owner-of Q q) text)
    where
    by : (a : Admitted) → at Q m (open-in (next (judged Q q h C I hs (count Q text) a))) ≡ just _
    by (refused _)        = e
    by (admitted first T) = still-there m hs _ e
