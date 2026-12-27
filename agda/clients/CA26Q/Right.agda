{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26Q, what holds of the desk that reserves, for every client of Saved.Opening, every caller
-- and all limits.
--
--   `accounts`      all replays, what is set aside and what is free are the credit given; the
--                   symbols read and the input left are the input given; the open searches and
--                   the free slots are the slots given. So
--   `never-more`    none of the three is ever exceeded, and `few-lines` bounds the commands;
--   `never-out`     no search is ever out of credit;
--   `will-decide`   one call that is large enough decides on any search that is replaying,
--                   whatever is left at the desk, and
--   `kept-for-it`   whatever else is done meanwhile, by whichever commands (`untouched`);
--   `as-alone`      a search is served as by CA25J's client, with the free credit and its part;
--   `pages-right`   and its pages are those of the search that never stopped;
--   `as-saved`      a text is refused just as by Saved, if it may be looked at.
module CA26Q.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (Tree; Status; _≤_; ≤-refl; ≤-suc)
open import Agda.Builtin.Nat using (_-_; _<_; _==_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request; more)
open import CA11J.RoundsStores using (Keeping; SessionIn)
open import CA19J.Runs using (≤-trans; ≤-antisym; +-zero; +-suc)
open import CA20J.Checkpoint using (all-of-it)
open import CA21A.Counting using (ReplyIn; reply-in; more-counted-in)
open import CA21D.Checking using (smaller)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (Client; client; Standing; replaying; ready; refused; Event; work; page; move-to; Shown; answered; out-of-credit; there; no-such-number; Step; _costing_then_; step; begun; verdict; granted; settled; turned) renaming (told to telling)
open import CA23D.Within as W using (Fits; client-of; cost-of; shown-of; credit-of; left-after)
open import CA24A.Declining as G using (Guarded; _charging_leaving_; while-able; declines; passed; declined; let-through)
open import CA24A.Right as Guard using (after; charge; missing; Able; step-able)
import CA25I.Right as I
open import CA25I.Desk using (Held; held; Command; open-text; tell; text-of; close; count)
open import CA25J.Frugal
import CA25J.Right as J
open import Saved.Header using (First; Refusal; Admitted; refused; admitted; admit; within)
open import Saved.Opening using (Queries; owner-of)
open import CA26Q.Desk

private variable
  A S : Set

------------------------------------------------------------------------
-- Numbers

private
  below : (a b : Nat) → (a < b) ≡ true → suc a ≤ b
  below zero    (suc b) e = tt
  below (suc a) (suc b) e = below a b e

  above : (a b : Nat) → (a < b) ≡ false → b ≤ a
  above a       zero    e = tt
  above (suc a) (suc b) e = above a b e

  assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  assoc zero    b c = refl
  assoc (suc a) b c = cong suc (assoc a b c)

  comm : (a b : Nat) → a + b ≡ b + a
  comm zero    b = sym (+-zero b)
  comm (suc a) b = trans (cong suc (comm a b)) (sym (+-suc b a))

  and-rest : (n C : Nat) → n ≤ C → n + (C - n) ≡ C
  and-rest zero    C       p = refl
  and-rest (suc n) (suc C) p = cong suc (and-rest n C p)

  rest-and : (n C : Nat) → n ≤ C → (C - n) + n ≡ C
  rest-and n C p = trans (comm (C - n) n) (and-rest n C p)

  up-to : (a n : Nat) → a ≤ a + n
  up-to zero    n = tt
  up-to (suc a) n = up-to a n

  up-from : (n a : Nat) → a ≤ n + a
  up-from n a = subst (a ≤_) (comm a n) (up-to a n)

  all-gone : (n : Nat) → n - n ≡ 0
  all-gone zero    = refl
  all-gone (suc n) = all-gone n

  smaller-most : (a b : Nat) → (smaller a b ≤ a) × (smaller a b ≤ b)
  smaller-most a b with a < b in e
  ... | true  = ≤-refl a , ≤-trans a (suc a) b (≤-suc a a (≤-refl a)) (below a b e)
  ... | false = above a b e , ≤-refl b

  is-second : (a b : Nat) → b ≤ a → smaller a b ≡ b
  is-second a b p with a < b in e
  ... | false = refl
  ... | true  = ⊥-elim (no a (≤-trans (suc a) b a (below a b e) p))
    where
    no : (n : Nat) → suc n ≤ n → ⊥
    no (suc n) p = no n p

  same-number : (m n : Nat) → (m == n) ≡ true → m ≡ n
  same-number zero    zero    e = refl
  same-number (suc m) (suc n) e = cong suc (same-number m n e)

------------------------------------------------------------------------
-- What is set aside

aside-is : (z : Standing A) → aside-for reserving z ≡ missing z
aside-is (replaying _ _ _) = refl
aside-is (ready _ _)       = refl
aside-is refused           = refl

funded-is : (T C : Nat) (z : Standing A) → funded reserving T C z ≡ client T (C + aside-for reserving z) z
funded-is T C z@(replaying _ _ _) = refl
funded-is T C z@(ready _ _)       = cong (λ C → client T C z) (sym (+-zero C))
funded-is T C refused             = cong (λ C → client T C refused) (sym (+-zero C))

-- So the credit covers what is missing.
able-with : (T C : Nat) (z : Standing A) → Able (client T (C + aside-for reserving z) z)
able-with T C z = subst (_≤ C + aside-for reserving z) (aside-is z) (up-from C (aside-for reserving z))

------------------------------------------------------------------------
-- One event of one client

module _ (build : S → Tree A) (first : Nat) (s : S) where

  private
    go = safely build first s

    -- Three things of a guarded event, from CA25J's of a list of one.
    paid : (e : Event) (c : Client A) → W.Good build first s c → charge (go e c) + credit-of (after (go e c)) ≡ credit-of c
    paid e c f = trans (cong (_+ credit-of (after (go e c))) (sym (+-zero (charge (go e c))))) (J.accounts build first s (e ∷ []) c f)

    good : (e : Event) (c : Client A) → W.Good build first s c → W.Good build first s (after (go e c))
    good e c f = subst (W.Good build first s) (sym (J.same-client build first s (e ∷ []) c)) (Guard.good-after while-able build first s (e ∷ []) c f)

    able : (e : Event) (c : Client A) → Able c → Able (after (go e c))
    able e c = J.still-able build first s (e ∷ []) c

  -- Out of credit is only said with none, and something missing.
  private
    not-told : (n : Nat) (c : Client A) {m : Nat} → Able c → shown-of (telling n c) ≡ out-of-credit m → ⊥
    not-told n (client T zero    (replaying _ _ _)) ()
    not-told n (client T (suc _) (replaying _ _ _)) f ()
    not-told n (client T C       (ready _ _))       f ()
    not-told n (client T C       refused)           f ()

    after-telling : (n : Nat) (c : Client A) → client-of (telling n c) ≡ c
    after-telling n (client _ _ _) = refl

    told-of : (n : Nat) (c : Client A) {m : Nat} → Able (client-of (telling n c)) → shown-of (telling n c) ≡ out-of-credit m → ⊥
    told-of n c f = not-told n c (subst Able (after-telling n c) f)

    not-shown : (e : Event) (c : Client A) {m : Nat} → Able (client-of (frugal build first s e c)) → shown-of (frugal build first s e c) ≡ out-of-credit m → ⊥
    not-shown (work w) (client T C (replaying h r x)) = by (walk h n x)
      where
      n = granted w C (suc r)
      by : (a : Walked h A) {m : Nat} → Able (client-of (walked h T C (suc r) n a)) → shown-of (walked h T C (suc r) n a) ≡ out-of-credit m → ⊥
      by (came y)    = told-of n (client T (C - n) (settled h (suc r - n) y))
      by (ran-out u) = told-of (n - u) (client T (C - (n - u)) refused)
    not-shown (work w)    c@(client T C (ready _ _))       = told-of 0 c
    not-shown (work w)    c@(client T C refused)           = told-of 0 c
    not-shown (page r)    c@(client T C (replaying _ _ _)) = told-of 0 c
    not-shown (page r)    (client T C (ready h x)) {m}       = by (more-counted-in h r x)
      where
      by : (a : ReplyIn h A) → Able (client-of (turned h T C a)) → shown-of (turned h T C a) ≡ out-of-credit m → ⊥
      by (reply-in _ _ _) f ()
    not-shown (page r)    c@(client T C refused)           = told-of 0 c
    not-shown (move-to h) (client T C (replaying _ _ _))   = told-of 0 (begun build first s h T C)
    not-shown (move-to h) (client T C (ready _ _))         = told-of 0 (begun build first s h T C)
    not-shown (move-to h) c@(client T C refused)           = told-of 0 c

  sight-of : Guarded A → G.Seen A
  sight-of (o charging _ leaving _) = o

  -- What was passed on. For a declined move it doesn't matter.
  shown-in : G.Seen A → Shown A
  shown-in (passed o)     = o
  shown-in (declined _ _) = there

  -- A client that can pay what is missing is never out of credit.
  not-out : (e : Event) (c : Client A) {m : Nat} → Able c → sight-of (go e c) ≡ passed (out-of-credit m) → ⊥
  not-out e c {m} f i = by (declines while-able e c) refl i
    where
    was-passed : {o : Shown A} → passed o ≡ passed (out-of-credit m) → o ≡ out-of-credit m
    was-passed = cong shown-in
    through : (a : Step A) → Able (after (let-through a)) → sight-of (let-through a) ≡ passed (out-of-credit m) → (Able (client-of a) → shown-of a ≡ out-of-credit m → ⊥) → ⊥
    through (o costing _ then c) g i no = no g (was-passed i)
    unmoved : (c : Client A) → sight-of (G.unmoved c) ≡ passed (out-of-credit m) → ⊥
    unmoved (client _ _ _) ()
    by : (b : Bool) → declines while-able e c ≡ b → sight-of (unless build first s b e c) ≡ passed (out-of-credit m) → ⊥
    by true  j i = unmoved c i
    by false j i = through (frugal build first s e c) (subst (λ b → Able (after (unless build first s b e c))) j (able e c f)) i (not-shown e c)

  data Verdict : G.Seen A → Set where
    comes-there : Verdict (passed there)
    is-wrong    : Verdict (passed no-such-number)

  -- One call for all that is missing.
  decided : (w T C r : Nat) (h : Keeping) (x : SessionIn h A) → suc r ≤ w → suc r ≤ C → Verdict (sight-of (go (work w) (client T C (replaying h r x))))
  decided w T C r h x p q = subst (λ n → Verdict (sight-of (let-through (walked h T C (suc r) n (walk h n x))))) (sym all) (by (walk h (suc r) x))
    where
    all : granted w C (suc r) ≡ suc r
    all = trans (cong (smaller w) (is-second C (suc r) q)) (is-second w (suc r) p)
    by : (a : Walked h A) → Verdict (sight-of (let-through (walked h T C (suc r) (suc r) a)))
    by (came y)    = subst (λ n → Verdict (sight-of (let-through (telling (suc r) (client T (C - suc r) (settled h n y)))))) (sym (all-gone r)) comes-there
    by (ran-out _) = is-wrong

  -- What the desk needs to know of an event.
  record Event-kept (c : Client A) (m : Guarded A) : Set where
    constructor event-keeps
    field
      paid-for   : charge m + credit-of (after m) ≡ credit-of c
      still-good : W.Good build first s (after m)
      still-able : Able (after m)

  event-kept : (e : Event) (c : Client A) → W.Good build first s c → Able c → Event-kept c (go e c)
  event-kept e c f g = event-keeps (paid e c f) (good e c f) (able e c g)

------------------------------------------------------------------------
-- The table

module _ (Q : Queries) where
  open Queries Q
  open Serving Q reserving

  private
    T′ = Table Q

  aside : T′ → Nat
  aside []                       = 0
  aside ((_ , held _ _ _ z) ∷ hs) = aside-for reserving z + aside hs

  Right : Held Q → Set
  Right (held q first T z) = Fits first (tree q) T z

  AllRight : T′ → Set
  AllRight []             = ⊤
  AllRight ((_ , x) ∷ hs) = Right x × AllRight hs

  private
    part : Held Q → Nat
    part (held _ _ _ z) = aside-for reserving z

    aside-cons : (n : Nat) (x : Held Q) (hs : T′) → aside ((n , x) ∷ hs) ≡ part x + aside hs
    aside-cons n (held _ _ _ _) hs = refl

    swap : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
    swap a b c = trans (sym (assoc a b c)) (trans (cong (_+ c) (comm a b)) (assoc b a c))

    aside-back : (before hs : T′) → aside (back-to Q before hs) ≡ aside before + aside hs
    aside-back []                 hs = refl
    aside-back ((n , x) ∷ before) hs = trans (aside-back before ((n , x) ∷ hs)) (trans (cong (aside before +_) (aside-cons n x hs)) (trans (swap (aside before) (part x) (aside hs))
      (trans (sym (assoc (part x) (aside before) (aside hs))) (cong (_+ aside hs) (sym (aside-cons n x before))))))

    aside-at : (before : T′) (n : Nat) (x : Held Q) (behind : T′) → aside (back-to Q before ((n , x) ∷ behind)) ≡ part x + aside (back-to Q before behind)
    aside-at before n x behind = trans (aside-back before ((n , x) ∷ behind)) (trans (cong (aside before +_) (aside-cons n x behind))
      (trans (swap (aside before) (part x) (aside behind)) (cong (part x +_) (sym (aside-back before behind)))))

    length-back : (before hs : T′) → length (back-to Q before hs) ≡ length before + length hs
    length-back []           hs = refl
    length-back (x ∷ before) hs = trans (length-back before (x ∷ hs)) (+-suc (length before) (length hs))

    length-at : (before : T′) (y : Nat × Held Q) (behind : T′) → length (back-to Q before (y ∷ behind)) ≡ suc (length (back-to Q before behind))
    length-at before y behind = trans (length-back before (y ∷ behind)) (trans (+-suc (length before) (length behind)) (cong suc (sym (length-back before behind))))

    right-back : (before hs : T′) → AllRight before → AllRight hs → AllRight (back-to Q before hs)
    right-back []           hs f       g = g
    right-back (x ∷ before) hs (r , f) g = right-back before (x ∷ hs) f (r , g)

    right-parts : (before hs : T′) → AllRight (back-to Q before hs) → AllRight before × AllRight hs
    right-parts []           hs f = tt , f
    right-parts (x ∷ before) hs f = let a , (r , b) = right-parts before (x ∷ hs) f in (r , a) , b

  -- What a search was told, and which search it is. In the other cases they don't matter.
  seen-in : Seen Q → G.Seen Answer
  seen-in (told o) = o
  seen-in _        = declined 0 0

  one-in : Held Q → Maybe (Held Q) → Held Q
  one-in x (just y) = y
  one-in x nothing  = x

  private
    is-first : (n m : Nat) (x : Held Q) (hs : T′) → (m == n) ≡ true → at Q n ((m , x) ∷ hs) ≡ just x
    is-first n m x hs e with m == n
    is-first n m x hs refl | .true = refl

    is-later : (n m : Nat) (x : Held Q) (hs : T′) → (m == n) ≡ false → at Q n ((m , x) ∷ hs) ≡ at Q n hs
    is-later n m x hs e with m == n
    is-later n m x hs refl | .false = refl

  -- What was found, and where.
  Finds : (before : T′) (n : Nat) (hs : T′) → Found Q → Set
  Finds before n hs nowhere                   = at Q n hs ≡ nothing
  Finds before n hs (found before′ x behind) = (at Q n hs ≡ just x) × (back-to Q before hs ≡ back-to Q before′ ((n , x) ∷ behind))

  finds : (before : T′) (n : Nat) (hs : T′) → Finds before n hs (look-up Q before n hs)
  finds before n []             = refl
  finds before n ((m , x) ∷ hs) with m == n in e
  ... | true  = is-first n m x hs e , cong (λ m → back-to Q before ((m , x) ∷ hs)) (same-number m n e)
  ... | false = later (look-up Q ((m , x) ∷ before) n hs) (finds ((m , x) ∷ before) n hs)
    where
    later : (f : Found Q) → Finds ((m , x) ∷ before) n hs f → Finds before n ((m , x) ∷ hs) f
    later nowhere       i       = trans (is-later n m x hs e) i
    later (found _ _ _) (i , j) = trans (is-later n m x hs e) i , j

  ----------------------------------------------------------------------
  -- The parts of what was served

  sight : Served Q → Seen Q
  sight (seen o replaying _ reading _ leaving _) = o

  replayed read : Served Q → Nat
  replayed (seen _ replaying n reading _ leaving _) = n
  read     (seen _ replaying _ reading i leaving _) = i

  next : Served Q → Desk Q
  next (seen _ replaying _ reading _ leaving d) = d

  free-in input-in slots-in : Desk Q → Nat
  free-in  (desk C _ _ _ _) = C
  input-in (desk _ I _ _ _) = I
  slots-in (desk _ _ S _ _) = S

  open-in : Desk Q → T′
  open-in (desk _ _ _ _ hs) = hs

  -- The credit that isn't spent, and all slots.
  credit-in places-in : Desk Q → Nat
  credit-in d = free-in d + aside (open-in d)
  places-in d = slots-in d + length (open-in d)

  record Kept (d : Desk Q) (s : Served Q) : Set where
    constructor keeps
    field
      credit-kept : replayed s + credit-in (next s) ≡ credit-in d
      input-kept  : read s + input-in (next s) ≡ input-in d
      slots-kept  : places-in (next s) ≡ places-in d
      still-right : AllRight (open-in (next s))

  private
    -- The search goes back with C for it, of which its part is set aside again.
    put-back : (x : Held Q) (C I S N n : Nat) (before behind : T′) → part x ≤ C
             → (free-in (leaving-with x C I S N n before behind) + aside (open-in (leaving-with x C I S N n before behind)) ≡ C + aside (back-to Q before behind))
               × ((input-in (leaving-with x C I S N n before behind) ≡ I) × ((slots-in (leaving-with x C I S N n before behind) ≡ S)
               × (open-in (leaving-with x C I S N n before behind) ≡ back-to Q before ((n , x) ∷ behind))))
    put-back x@(held q f T z@(replaying _ r _)) C I S N n before behind p =
      trans (cong ((C - suc r) +_) (aside-at before n x behind)) (trans (sym (assoc (C - suc r) (suc r) _)) (cong (_+ aside (back-to Q before behind)) (rest-and (suc r) C p))) , (refl , (refl , refl))
    put-back x@(held q f T (ready _ _)) C I S N n before behind p = cong (C +_) (aside-at before n x behind) , (refl , (refl , refl))
    put-back x@(held q f T refused)     C I S N n before behind p = cong (C +_) (aside-at before n x behind) , (refl , (refl , refl))

    entering : (q : Query) (h : Keeping) (first T C I S N : Nat) (hs : T′) (n : Nat) → n ≤ I → AllRight hs → (b : Bool) → (C < T) ≡ b
             → Kept (desk C I (suc S) N hs) (entered q first b (begun tree first q h T C) C I S N n hs)
    entering q h first T C I S N hs n p f true  e = keeps refl (and-rest n I p) refl f
    entering q h first T C I S N hs n p f false e =
      let z = W.standing-of (begun tree first q h T C)
          a , (b , (c , i)) = put-back (held q first T z) C (I - n) S (suc N) N [] hs (covers z (≤-trans (missing z) T C (starts h T) (above C T e)))
      in keeps a (trans (cong (n +_) b) (and-rest n I p)) (trans (cong (λ s → s + length (open-in (leaving-with (held q first T z) C (I - n) S (suc N) N [] hs))) c) (trans (cong (λ hs → S + length hs) i) (+-suc S (length hs))))
           (subst AllRight (sym i) (W.good-begun tree first q h T C , f))
      where
      covers : (z : Standing Answer) → missing z ≤ C → aside-for reserving z ≤ C
      covers z = subst (_≤ C) (sym (aside-is z))
      starts : (h : Keeping) (T : Nat) → missing (W.standing-of (begun tree first q h T C)) ≤ T
      starts h zero    = tt
      starts h (suc r) = ≤-refl r

    judging : (q : Query) (h : Keeping) (C I S N : Nat) (hs : T′) (n : Nat) (a : Admitted) → n ≤ I → AllRight hs → Kept (desk C I (suc S) N hs) (judged q h C I S N hs n a)
    judging q h C I S N hs n (refused why)      p f = keeps refl (and-rest n I p) refl f
    judging q h C I S N hs n (admitted first T) p f = entering q h first T C I S N hs n p f (C < T) refl

    handling : (before : T′) (q : Query) (first T C I S N n : Nat) (z : Standing Answer) (behind hs : T′) (e : Event) → hs ≡ back-to Q before ((n , held q first T z) ∷ behind) → AllRight hs
             → Kept (desk C I S N hs) (answered-by before q first I S N n behind (safely tree first q e (funded reserving T C z)))
    handling before q first T C I S N n z behind _ e refl f = by (safely tree first q e c) (event-kept tree first q e c fits able)
      where
      c = funded reserving T C z
      parts = right-parts before ((n , held q first T z) ∷ behind) f
      fits : W.Good tree first q c
      fits = subst (W.Good tree first q) (sym (funded-is T C z)) (fst (snd parts))
      able : Able c
      able = subst Able (sym (funded-is T C z)) (able-with T C z)
      by : (m : Guarded Answer) → Event-kept tree first q c m → Kept (desk C I S N (back-to Q before ((n , held q first T z) ∷ behind))) (answered-by before q first I S N n behind m)
      by (o charging m leaving client T′ C′ z′) (event-keeps paid good enough) =
        let a , (b , (s , i)) = put-back (held q first T′ z′) C′ I S N n before behind (subst (_≤ C′) (sym (aside-is z′)) enough)
        in keeps
          (trans (cong (m +_) a) (trans (sym (assoc m C′ _)) (trans (cong (_+ aside (back-to Q before behind)) (trans paid (cong credit-of (funded-is T C z))))
            (trans (assoc C (aside-for reserving z) _) (cong (C +_) (sym (aside-at before n (held q first T z) behind)))))))
          b
          (trans (cong (_+ length (open-in (leaving-with (held q first T′ z′) C′ I S N n before behind))) s) (cong (S +_) (trans (cong length i) (trans (length-at before (n , held q first T′ z′) behind) (sym (length-at before (n , held q first T z) behind))))))
          (subst AllRight (sym i) (right-back before _ (fst parts) (good , snd (snd parts))))

  -- For every desk with right searches, and each command.
  step-kept : (c : Command Q) (d : Desk Q) → AllRight (open-in d) → Kept d (serve-one c d)
  step-kept (open-text limit w q h text) (desk C I zero N hs) f = keeps refl refl refl f
  step-kept (open-text limit w q h text) (desk C I (suc S) N hs) f with within (smaller limit I) text in e
  ... | true  = judging q h C I S N hs (count Q text) (admit (smaller limit I) w (owner-of Q q) text) (≤-trans (count Q text) (smaller limit I) I (I.count-within Q (smaller limit I) text e) (snd (smaller-most limit I))) f
  ... | false = keeps refl (and-rest (smaller limit I) I (snd (smaller-most limit I))) refl f
  step-kept (tell n e) (desk C I S N hs) f with look-up Q [] n hs | finds [] n hs
  ... | nowhere                              | _       = keeps refl refl refl f
  ... | found before (held q first T z) behind | _ , i = handling before q first T C I S N n z behind hs e i f
  step-kept (text-of n) (desk C I S N hs) f with at Q n hs
  ... | just (held q first T (replaying _ _ _)) = keeps refl refl refl f
  ... | just (held q first T (ready _ _))       = keeps refl refl refl f
  ... | just (held q first T refused)           = keeps refl refl refl f
  ... | nothing                                 = keeps refl refl refl f
  step-kept (close n) (desk C I S N hs) f with look-up Q [] n hs | finds [] n hs
  ... | nowhere                              | _       = keeps refl refl refl f
  ... | found before x@(held q first T z) behind | _ , refl = keeps
    (trans (assoc C (aside-for reserving z) _) (cong (C +_) (sym (aside-at before n x behind)))) refl
    (trans (sym (+-suc S _)) (cong (S +_) (sym (length-at before (n , x) behind))))
    (let a , (_ , b) = right-parts before ((n , x) ∷ behind) f in right-back before behind a b)

  ----------------------------------------------------------------------
  -- All that a caller does, with m commands

  after-all : (m : Nat) → Caller Q → Desk Q → Desk Q
  after-all m       done      d = d
  after-all zero    (ask c k) d = d
  after-all (suc m) (ask c k) d = after-all m (k (sight (serve-one c d))) (next (serve-one c d))

  all-replayed all-read : (m : Nat) → Caller Q → Desk Q → Nat
  all-replayed m       done      d = 0
  all-replayed zero    (ask c k) d = 0
  all-replayed (suc m) (ask c k) d = replayed (serve-one c d) + all-replayed m (k (sight (serve-one c d))) (next (serve-one c d))
  all-read m       done      d = 0
  all-read zero    (ask c k) d = 0
  all-read (suc m) (ask c k) d = read (serve-one c d) + all-read m (k (sight (serve-one c d))) (next (serve-one c d))

  -- They are the charges that are shown.
  sums : List (Line Q) → Nat × Nat
  sums []                   = 0 , 0
  sums ((_ , (n , i)) ∷ os) = (n + fst (sums os)) , (i + snd (sums os))

  private
    serve-is : (m : Nat) (k : Seen Q → Caller Q) (s : Served Q) → serve-then Q reserving m k s ≡ (sight s , (replayed s , read s)) ∷ serve Q reserving m (k (sight s)) (next s)
    serve-is m k (seen _ replaying _ reading _ leaving _) = refl

  sums-are : (m : Nat) (k : Caller Q) (d : Desk Q) → sums (serve Q reserving m k d) ≡ (all-replayed m k d , all-read m k d)
  sums-are m       done      d = refl
  sums-are zero    (ask c k) d = refl
  sums-are (suc m) (ask c k) d = trans (cong sums (serve-is m k (serve-one c d)))
    (cong (λ p → (replayed (serve-one c d) + fst p) , (read (serve-one c d) + snd p)) (sums-are m (k (sight (serve-one c d))) (next (serve-one c d))))

  -- At most one line for each command, and one more that says that there are no more.
  few-lines : (m : Nat) (k : Caller Q) (d : Desk Q) → length (serve Q reserving m k d) ≤ suc m
  few-lines m       done      d = tt
  few-lines zero    (ask c k) d = tt
  few-lines (suc m) (ask c k) d = subst (λ os → length os ≤ suc (suc m)) (sym (serve-is m k (serve-one c d))) (few-lines m (k (sight (serve-one c d))) (next (serve-one c d)))

  record Accounts (m : Nat) (k : Caller Q) (d : Desk Q) : Set where
    constructor add-up
    field
      credit : all-replayed m k d + credit-in (after-all m k d) ≡ credit-in d
      input  : all-read m k d + input-in (after-all m k d) ≡ input-in d
      slots  : places-in (after-all m k d) ≡ places-in d
      right  : AllRight (open-in (after-all m k d))

  accounts : (m : Nat) (k : Caller Q) (d : Desk Q) → AllRight (open-in d) → Accounts m k d
  accounts m       done      d f = add-up refl refl refl f
  accounts zero    (ask c k) d f = add-up refl refl refl f
  accounts (suc m) (ask c k) d f =
    let s = serve-one c d
        keeps p r o g = step-kept c d f
        add-up a b e i = accounts m (k (sight s)) (next s) g
    in add-up (trans (assoc (replayed s) _ _) (trans (cong (replayed s +_) a) p)) (trans (assoc (read s) _ _) (trans (cong (read s +_) b) r)) (trans e o) i

  -- What is set aside is part of the credit that was given.
  record Bounds (C I S m : Nat) (k : Caller Q) : Set where
    field
      transitions : all-replayed m k (opening-desk Q C I S) + aside (open-in (after-all m k (opening-desk Q C I S))) ≤ C
      symbols     : all-read m k (opening-desk Q C I S) ≤ I
      searches    : length (open-in (after-all m k (opening-desk Q C I S))) ≤ S

  never-more : (C I S m : Nat) (k : Caller Q) → Bounds C I S m k
  never-more C I S m k = record
    { transitions = subst (_≤ C) (comm (aside (open-in d′)) n) (subst (aside (open-in d′) + n ≤_) all (≤-of (aside (open-in d′) + n) (free-in d′)))
    ; symbols     = subst (all-read m k d ≤_) (Accounts.input a) (up-to (all-read m k d) (input-in d′))
    ; searches    = subst (length (open-in d′) ≤_) (trans (Accounts.slots a) (+-zero S)) (up-from (slots-in d′) (length (open-in d′))) }
    where
    d  = opening-desk Q C I S
    d′ = after-all m k d
    n  = all-replayed m k d
    a  = accounts m k d tt
    ≤-of : (a b : Nat) → a ≤ b + a
    ≤-of a b = up-from b a
    all : free-in d′ + (aside (open-in d′) + n) ≡ C
    all = trans (sym (assoc (free-in d′) (aside (open-in d′)) n)) (trans (comm (credit-in d′) n) (trans (Accounts.credit a) (+-zero C)))

  ----------------------------------------------------------------------
  -- The reservation

  private
    as-found : (n : Nat) (e : Event) (C I S N : Nat) (y : Held Q) {q : Query} {first T : Nat} {z : Standing Answer} → y ≡ held q first T z → (before behind : T′)
             → let m = safely tree first q e (client T (C + aside-for reserving z) z)
                   s = told-at e C I S N n [] (found before y behind)
               in (sight s ≡ told (sight-of tree first q m)) × (replayed s ≡ charge m)
    as-found n e C I S N _ {q} {first} {T} {z} refl before behind = subst (λ c → let m = safely tree first q e c in (sight (answered-by before q first I S N n behind (safely tree first q e (funded reserving T C z))) ≡ told (sight-of tree first q m))
                     × (replayed (answered-by before q first I S N n behind (safely tree first q e (funded reserving T C z))) ≡ charge m)) (funded-is T C z) (by (safely tree first q e (funded reserving T C z)))
      where
      by : (m : Guarded Answer) → (sight (answered-by before q first I S N n behind m) ≡ told (sight-of tree first q m)) × (replayed (answered-by before q first I S N n behind m) ≡ charge m)
      by (_ charging _ leaving client _ _ _) = refl , refl

  -- One search at the desk is CA25J's client, with what is free and what is set aside for it.
  as-alone : (n : Nat) (e : Event) (d : Desk Q) {q : Query} {first T : Nat} {z : Standing Answer} → at Q n (open-in d) ≡ just (held q first T z)
           → let m = safely tree first q e (client T (free-in d + aside-for reserving z) z) in
             (sight (serve-one (tell n e) d) ≡ told (sight-of tree first q m)) × (replayed (serve-one (tell n e) d) ≡ charge m)
  as-alone n e (desk C I S N hs) i with look-up Q [] n hs | finds [] n hs
  ... | nowhere                              | j     = ⊥-elim (absurd (trans (sym j) i))
    where
    absurd : {x : Held Q} → nothing ≡ just x → ⊥
    absurd ()
  ... | found before x@(held _ _ _ _) behind | j , _ = by-held x (cong (one-in x) (trans (sym j) i)) before behind
    where
    by-held = as-found n e C I S N

  -- No search ever hears that the credit is out: with any desk, any name and any event.
  never-out : (n : Nat) (e : Event) (d : Desk Q) {m : Nat} → sight (serve-one (tell n e) d) ≡ told (passed (out-of-credit m)) → ⊥
  never-out n e (desk C I S N hs) i with look-up Q [] n hs
  never-out n e (desk C I S N hs) () | nowhere
  ... | found before (held q first T z) behind = by (safely tree first q e c) i (not-out tree first q e c (subst Able (sym (funded-is T C z)) (able-with T C z)))
    where
    c = funded reserving T C z
    by : (a : Guarded Answer) {m : Nat} → sight (answered-by before q first I S N n behind a) ≡ told (passed (out-of-credit m)) → (sight-of tree first q a ≡ passed (out-of-credit m) → ⊥) → ⊥
    by (_ charging _ leaving client _ _ _) i no = no (cong seen-in i)

  data Decision : Seen Q → Set where
    comes-there : Decision (told (passed there))
    is-wrong    : Decision (told (passed no-such-number))

  -- A search that is replaying gets its verdict from one call, with nothing free at the desk.
  will-decide : (n w : Nat) (d : Desk Q) {q : Query} {first T r : Nat} {h : Keeping} {x : SessionIn h Answer} → at Q n (open-in d) ≡ just (held q first T (replaying h r x)) → suc r ≤ w
              → Decision (sight (serve-one (tell n (work w)) d))
  will-decide n w d {q} {first} {T} {r} {h} {x} i p = subst Decision (sym (fst (as-alone n (work w) d i))) (by (decided tree first q w T (free-in d + suc r) r h x p (up-from (free-in d) (suc r))))
    where
    by : {o : G.Seen Answer} → Verdict tree first q o → Decision (told o)
    by Verdict.comes-there = comes-there
    by Verdict.is-wrong    = is-wrong

  ----------------------------------------------------------------------
  -- Other searches

  About : Nat → Command Q → Set
  About n (open-text _ _ _ _ _) = ⊥
  About n (tell m _)            = m ≡ n
  About n (text-of m)           = ⊥
  About n (close m)             = m ≡ n

  -- Names that were given are smaller than the next one.
  Named : Nat → Desk Q → Set
  Named n (desk _ _ _ N _) = suc n ≤ N

  private
    not-equal : (m n : Nat) → (m ≡ n → ⊥) → (m == n) ≡ false
    not-equal m n no = by (m == n) refl
      where
      by : (b : Bool) → (m == n) ≡ b → (m == n) ≡ false
      by true  e = ⊥-elim (no (same-number m n e))
      by false e = e

    past : (n m : Nat) (x : Held Q) (hs : T′) → (m ≡ n → ⊥) → at Q n ((m , x) ∷ hs) ≡ at Q n hs
    past n m x hs no = is-later n m x hs (not-equal m n no)

    front : (n : Nat) (before hs hs′ : T′) → at Q n hs ≡ at Q n hs′ → at Q n (back-to Q before hs) ≡ at Q n (back-to Q before hs′)
    front n []                 hs hs′ e = e
    front n ((m , x) ∷ before) hs hs′ e = front n before ((m , x) ∷ hs) ((m , x) ∷ hs′) by
      where
      by : at Q n ((m , x) ∷ hs) ≡ at Q n ((m , x) ∷ hs′)
      by with m == n
      ... | true  = refl
      ... | false = e

    with-table : (x : Held Q) (C I S N n : Nat) (before behind : T′) → (open-in (leaving-with x C I S N n before behind) ≡ back-to Q before ((n , x) ∷ behind)) × ((m : Nat) → suc m ≤ N → Named m (leaving-with x C I S N n before behind))
    with-table (held _ _ _ (replaying _ _ _)) C I S N n before behind = refl , λ m p → p
    with-table (held _ _ _ (ready _ _))       C I S N n before behind = refl , λ m p → p
    with-table (held _ _ _ refused)           C I S N n before behind = refl , λ m p → p

  Same-at : Nat → Desk Q → Desk Q → Set
  Same-at n d d′ = (at Q n (open-in d′) ≡ at Q n (open-in d)) × Named n d′

  -- A command that isn't about it leaves a search just as it is.
  untouched : (n : Nat) (c : Command Q) (d : Desk Q) → Named n d → (About n c → ⊥) → Same-at n d (next (serve-one c d))
  untouched n (open-text limit w q h text) d@(desk C I zero N hs) p no = refl , p
  untouched n (open-text limit w q h text) d@(desk C I (suc S) N hs) p no = by (within (smaller limit I) text)
    where
    newer : N ≡ n → ⊥
    newer refl = one-too-many n p
      where
      one-too-many : (n : Nat) → suc n ≤ n → ⊥
      one-too-many (suc n) p = one-too-many n p
    enter : (first : Nat) (b : Bool) (c : Client Answer) (i : Nat) → Same-at n d (next (entered q first b c C I S N i hs))
    enter first true  (client T _ _) i = refl , p
    enter first false (client T _ z) i = let e , f = with-table (held q first T z) C (I - i) S (suc N) N [] hs in
      trans (cong (at Q n) e) (past n N (held q first T z) hs newer) , f n (≤-suc (suc n) N p)
    judge : (a : Admitted) → Same-at n d (next (judged q h C I S N hs (count Q text) a))
    judge (refused _)        = refl , p
    judge (admitted first T) = enter first (C < T) (begun tree first q h T C) (count Q text)
    by : (b : Bool) → Same-at n d (next (opened-by (smaller limit I) b limit w q h text C I S N hs))
    by true  = judge (admit (smaller limit I) w (owner-of Q q) text)
    by false = refl , p
  untouched n (tell m e) d@(desk C I S N hs) p no with look-up Q [] m hs | finds [] m hs
  ... | nowhere                                | _        = refl , p
  ... | found before (held q first T z) behind | _ , refl = by (safely tree first q e (funded reserving T C z))
    where
    by : (a : Guarded Answer) → Same-at n d (next (answered-by before q first I S N m behind a))
    by (_ charging _ leaving client T′ C′ z′) = let i , f = with-table (held q first T′ z′) C′ I S N m before behind in
      trans (cong (at Q n) i) (front n before _ _ (trans (past n m (held q first T′ z′) behind no) (sym (past n m (held q first T z) behind no)))) , f n p
  untouched n (text-of m) d@(desk C I S N hs) p no with at Q m hs
  ... | just (held _ _ _ (replaying _ _ _)) = refl , p
  ... | just (held _ _ _ (ready _ _))       = refl , p
  ... | just (held _ _ _ refused)           = refl , p
  ... | nothing                             = refl , p
  untouched n (close m) d@(desk C I S N hs) p no with look-up Q [] m hs | finds [] m hs
  ... | nowhere                                  | _        = refl , p
  ... | found before x@(held q first T z) behind | _ , refl = front n before behind ((m , x) ∷ behind) (sym (past n m x behind no)) , p

  Others-only : Nat → List (Command Q) → Set
  Others-only n []       = ⊤
  Others-only n (c ∷ cs) = (About n c → ⊥) × Others-only n cs

  all-untouched : (n m : Nat) (cs : List (Command Q)) (d : Desk Q) → Named n d → Others-only n cs → at Q n (open-in (after-all m (says Q cs) d)) ≡ at Q n (open-in d)
  all-untouched n m       []       d p no       = refl
  all-untouched n zero    (c ∷ cs) d p no       = refl
  all-untouched n (suc m) (c ∷ cs) d p (a , no) = let e , f = untouched n c d p a in trans (all-untouched n m cs (next (serve-one c d)) f no) e

  -- So what a move or an opening promised is kept, whatever the others spend or set aside.
  kept-for-it : (n m w : Nat) (cs : List (Command Q)) (d : Desk Q) {q : Query} {first T r : Nat} {h : Keeping} {x : SessionIn h Answer}
              → at Q n (open-in d) ≡ just (held q first T (replaying h r x)) → Named n d → Others-only n cs → suc r ≤ w
              → Decision (sight (serve-one (tell n (work w)) (after-all m (says Q cs) d)))
  kept-for-it n m w cs d i p no q = will-decide n w (after-all m (says Q cs) d) (trans (all-untouched n m cs d p no) i) q

  ----------------------------------------------------------------------
  -- Pages and texts

  -- At a right desk, a page is what the search that never stopped has after so many transitions.
  pages-right : (n : Nat) (r : Request) (d : Desk Q) {q : Query} {first T : Nat} {z : Standing Answer} → AllRight (open-in d) → at Q n (open-in d) ≡ just (held q first T z)
              → {vs : List Answer} {T₁ : Nat} {st : Status} → sight (serve-one (tell n (page r)) d) ≡ told (passed (answered vs T₁ st))
              → (vs ≡ fst (more r (left-after first (tree q) T))) × (T ≤ all-of-it first (tree q))
  pages-right n r d {q} {first} {T} {z} f i e = I.page-right Q q first T C z (right-at (open-in d) f i) r (shown (step tree first q (page r) c) (as-told _ (trans (sym (fst (as-alone n (page r) d i))) e)))
    where
    C = free-in d + aside-for reserving z
    c = client T C z
    right-at : (hs : T′) → AllRight hs → at Q n hs ≡ just (held q first T z) → Right (held q first T z)
    right-at []             f       ()
    right-at ((m , x) ∷ hs) (g , f) e with m == n
    right-at ((m , x) ∷ hs) (g , f) e    | true  = subst Right (cong (one-in x) e) g
    right-at ((m , x) ∷ hs) (g , f) e    | false = right-at hs f e
    as-told : (o : G.Seen Answer) {o′ : G.Seen Answer} → told {Q} o ≡ told o′ → o ≡ o′
    as-told o e = cong seen-in e
    shown : (m : Step Answer) {o : Shown Answer} → sight-of tree first q (let-through m) ≡ passed o → shown-of m ≡ o
    shown (_ costing _ then _) e = cong (shown-in tree first q) e

  -- What Saved says of a text.
  verdict-of : (free name : Nat) → Admitted → Seen Q
  verdict-of C N (refused why)      = refused why
  verdict-of C N (admitted first T) = by (C < T)
    where
    by : Bool → Seen Q
    by true  = unfunded T C
    by false = opened N T

  -- With a free slot, and a limit that the input covers.
  as-saved : (limit : Nat) (w : First) (q : Query) (h : Keeping) (text : List Symbol) (C I S N : Nat) (hs : T′) → limit ≤ I
           → sight (serve-one (open-text limit w q h text) (desk C I (suc S) N hs)) ≡ verdict-of C N (admit limit w (owner-of Q q) text)
  as-saved limit w q h text C I S N hs p = trans (cong (λ m → sight (opened-by m (within m text) limit w q h text C I S N hs)) (is-limit limit I p)) (at-limit (within limit text) refl)
    where
    is-limit : (a b : Nat) → a ≤ b → smaller a b ≡ a
    is-limit a b p with a < b in e
    ... | true  = refl
    ... | false = ≤-antisym b a (above a b e) p
    not-short : (a b : Nat) → b ≤ a → (a < b) ≡ false
    not-short a       zero    p = refl
    not-short (suc a) (suc b) p = not-short a b p
    judged-is : (a : Admitted) → sight (judged q h C I S N hs (count Q text) a) ≡ verdict-of C N a
    judged-is (refused _)        = refl
    judged-is (admitted first T) with C < T
    ... | true  = refl
    ... | false = refl
    at-limit : (b : Bool) → within limit text ≡ b → sight (opened-by limit (within limit text) limit w q h text C I S N hs) ≡ verdict-of C N (admit limit w (owner-of Q q) text)
    at-limit true  e = trans (cong (λ b → sight (opened-by limit b limit w q h text C I S N hs)) e) (judged-is (admit limit w (owner-of Q q) text))
    at-limit false e with within limit text
    at-limit false refl | .false with I < limit | not-short I limit p
    ... | .false | refl = refl
