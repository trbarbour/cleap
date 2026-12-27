{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27Q, what holds of the desk that reserves replays and shares an allowance for new work,
-- for every client of Saved.Opening, every caller and all limits.
--
--   `balances`     all replays, what is set aside and what is free are the credit given, and all
--                  new transitions and the allowance left are the allowance given, exactly;
--   `limits`       both, the symbols read, and the lines, with those at the cap included, are
--                  bounded by the five numbers that were given;
--   `one-desk`     it is CA26Q's desk, which was asked for pages with their quotas cut down;
--   `quotas-cover` without a cut all is as there;
--   `at-cap`       at the cap every open search has its line. It has the text at its number if
--                  the search has so many transitions, and otherwise it says that the number is wrong.
--                  What this costs was set aside for just that search (`text-again`: the text
--                  is accepted by Saved);
--   `will-decide`, `kept-for-it`   before the cap one large enough call decides on a replay;
--   `progress`, `progress-needs`   a page of a ready search makes a new transition exactly if
--                  the search isn't over, an answer and a transition are asked for, and some of the
--                  allowance is left. Nobody is promised that some is left;
--   `short-means`, `in-full`       when a page is said to be cut short, and when it isn't;
--   `pages-right`  the answers are always those of the search that never stopped.
module CA27Q.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (Status; cut; exhausted; _≤_; ≤-refl; ≤-suc)
open import Agda.Builtin.Nat using (_-_; _<_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request; _answers-within_; more; session; resumed)
open import CA11J.RoundsStores using (Keeping; list; compressed; sessionᶜ; resumedᶜ; SessionIn; state-in)
open import CA14G.Machine using (module Keep)
open import CA19J.Runs using (≤-trans; ≤-both; +-zero; +-suc)
open import CA20I.Counting using (more-counted; ask-counted; unspent)
open import CA20J.Checkpoint using (all-of-it)
open import CA21A.Counting using (more-countedᶜ; from-list; ask-countedᶜ; restᶜ; more-counted-in; transitions-in; ReplyIn; reply-in)
open import CA21D.Checking using (smaller)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (Client; client; Standing; replaying; ready; refused; Event; work; page; move-to; Shown; answered; suspended; out-of-credit; there; no-such-number; Step; _costing_then_; step; turned; granted)
open import CA23D.Within as W using (client-of; shown-of; left-after)
open import CA24A.Declining as G using (Guarded; _charging_leaving_)
open import CA24A.Right using (after; charge)
open import CA25I.Desk using (Held; held; Command; open-text; tell; text-of; close)
open import CA25J.Frugal using (Walked; came; ran-out; walk; walked; safely)
import CA26H.Paged as H
import CA26H.Right as HR
open import CA26H.Quota using (Machine; on-lists; compressed-one; rest-within; within-quota)
import CA26Q.Desk as D
import CA26Q.Right as R
open D using (reserving; aside-for; funded)
open import Saved.Header using (Owner; First; as-stored; admitted; admit; save; within)
open import Saved.HeaderRight using (own)
open import Saved.Opening using (Queries; owner-of)
open import CA27Q.Shared

private variable
  A X Y : Set

mapped : (X → Y) → List X → List Y
mapped f []       = []
mapped f (x ∷ xs) = f x ∷ mapped f xs

------------------------------------------------------------------------
-- Numbers

private
  above : (a b : Nat) → (a < b) ≡ false → b ≤ a
  above a       zero    e = tt
  above (suc a) (suc b) e = above a b e

  below : (a b : Nat) → (a < b) ≡ true → suc a ≤ b
  below zero    (suc b) e = tt
  below (suc a) (suc b) e = below a b e

  not-below : (a b : Nat) → b ≤ a → (a < b) ≡ false
  not-below a       zero    p = refl
  not-below (suc a) (suc b) p = not-below a b p

  no : (n : Nat) → suc n ≤ n → ⊥
  no (suc n) p = no n p

  smaller-most : (a b : Nat) → (smaller a b ≤ a) × (smaller a b ≤ b)
  smaller-most a b with a < b in e
  ... | true  = ≤-refl a , ≤-trans a (suc a) b (≤-suc a a (≤-refl a)) (below a b e)
  ... | false = above a b e , ≤-refl b

  smaller-left : (a b : Nat) → a ≤ b → smaller a b ≡ a
  smaller-left a b p with a < b in e
  ... | true  = refl
  ... | false = antisym b a (above a b e) p
    where
    antisym : (b a : Nat) → b ≤ a → a ≤ b → b ≡ a
    antisym zero    zero    p q = refl
    antisym (suc b) (suc a) p q = cong suc (antisym b a p q)

  and-rest : (n C : Nat) → n ≤ C → n + (C - n) ≡ C
  and-rest zero    C       p = refl
  and-rest (suc n) (suc C) p = cong suc (and-rest n C p)

  assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  assoc zero    b c = refl
  assoc (suc a) b c = cong suc (assoc a b c)

  all-gone : (n : Nat) → n - n ≡ 0
  all-gone zero    = refl
  all-gone (suc n) = all-gone n

  up-to : (a n : Nat) → a ≤ a + n
  up-to zero    n = tt
  up-to (suc a) n = up-to a n

  up-from : (n a : Nat) → a ≤ n + a
  up-from zero    a = ≤-refl a
  up-from (suc n) a = ≤-suc a (n + a) (up-from n a)

  first-of : (a b c : Nat) → a + b ≤ c → a ≤ c
  first-of a b c = ≤-trans a (a + b) c (up-to a b)

  rest-covered : (u m C : Nat) → u + m ≤ C → m ≤ C - u
  rest-covered zero    m C       p = p
  rest-covered (suc u) m (suc C) p = rest-covered u m C p

  ≤-minus : (a b C : Nat) → a ≤ b → C - b ≤ C - a
  ≤-minus zero    zero    C       p = ≤-refl C
  ≤-minus zero    (suc b) zero    p = tt
  ≤-minus zero    (suc b) (suc C) p = ≤-suc (C - b) C (≤-minus zero b C tt)
  ≤-minus (suc a) (suc b) zero    p = tt
  ≤-minus (suc a) (suc b) (suc C) p = ≤-minus a b C p

  a-first : (a : Nat) {b : Nat} → suc b ≤ a → 1 ≤ a
  a-first (suc a) p = tt

------------------------------------------------------------------------
-- When a request makes a transition

module _ {A : Set} where

  private
    at-least-one : (q r : Nat) → r ≤ q → 1 ≤ suc q - r
    at-least-one q       zero    p = tt
    at-least-one (suc q) (suc r) p = at-least-one q r p

    goes-on : {S : Set} (M : Machine S) (k q : Nat) (s : S) → Machine.state-now M s ≡ cut → 1 ≤ suc q - snd (Machine.run M (suc k) (suc q) s)
    goes-on M k q s e = subst (λ u → 1 ≤ suc q - u) (sym (cong snd (goes k q s e))) (at-least-one q (snd (run (left s k) q (tick s))) (rest-within M (left s k) q (tick s)))
      where open Machine M

    stays : {S : Set} (M : Machine S) (k q : Nat) (s : S) → Machine.state-now M s ≡ exhausted → suc q - snd (Machine.run M (suc k) (suc q) s) ≡ 0
    stays M k q s e = trans (cong (suc q -_) (cong snd (Machine.over M k q s e))) (all-gone q)

  opaque
    unfolding more-counted more-countedᶜ from-list

    -- The search isn't over, and an answer and a transition are asked for.
    makes-one : (h : Keeping) (k q : Nat) (x : SessionIn h A) → state-in h x ≡ cut → 1 ≤ transitions-in (more-counted-in h (suc k answers-within suc q) x)
    makes-one list       k q x@(session _ _)  e = goes-on on-lists k q (resumed x) e
    makes-one compressed k q x@(sessionᶜ _ _) e = goes-on compressed-one k q (resumedᶜ x) e

    none-wanted : (h : Keeping) (q : Nat) (x : SessionIn h A) → transitions-in (more-counted-in h (0 answers-within q) x) ≡ 0
    none-wanted list       q x = all-gone q
    none-wanted compressed q x = all-gone q

    none-left : (h : Keeping) (k q : Nat) (x : SessionIn h A) → state-in h x ≡ exhausted → transitions-in (more-counted-in h (k answers-within q) x) ≡ 0
    none-left h          zero    q       x                e = none-wanted h q x
    none-left list       (suc k) zero    x                e = refl
    none-left compressed (suc k) zero    x                e = refl
    none-left list       (suc k) (suc q) x@(session _ _)  e = stays on-lists k q (resumed x) e
    none-left compressed (suc k) (suc q) x@(sessionᶜ _ _) e = stays compressed-one k q (resumedᶜ x) e

------------------------------------------------------------------------
-- One command

module _ (Q : Queries) where
  open Queries Q
  open Serving Q reserving
  open D.Serving Q reserving using () renaming (serve-one to serve-inner)

  sight : Served Q → Seen Q
  sight (seen o replaying _ adding _ reading _ leaving _) = o

  again new read : Served Q → Nat
  again (seen _ replaying n adding _ reading _ leaving _) = n
  new   (seen _ replaying _ adding n reading _ leaving _) = n
  read  (seen _ replaying _ adding _ reading n leaving _) = n

  next : Served Q → Desk Q
  next (seen _ replaying _ adding _ reading _ leaving d) = d

  desk-in : Desk Q → D.Desk Q
  desk-in (d with-pages _) = d

  allowance-in : Desk Q → Nat
  allowance-in (_ with-pages P) = P

  open-now : Desk Q → D.Table Q
  open-now d = R.open-in Q (desk-in d)

  -- What the inner desk is asked for.
  inside : (P : Nat) → Command Q → Command Q
  inside P (tell n (page r))         = tell n (page (cut-to P r))
  inside P c@(tell _ (work _))       = c
  inside P c@(tell _ (move-to _))    = c
  inside P c@(open-text _ _ _ _ _)   = c
  inside P c@(text-of _)             = c
  inside P c@(close _)               = c

  -- The same but for what is said of a page, and for the new work.
  record Same-inside (P : Nat) (s : Served Q) (t : D.Served Q) : Set where
    constructor same
    field
      same-again : again s ≡ R.replayed Q t
      same-read  : read s ≡ R.read Q t
      same-desk  : desk-in (next s) ≡ R.next Q t
      new-paid   : allowance-in (next s) ≡ P - new s

  private
    settled-same : (P T : Nat) (r : Request) (t : D.Served Q) → Same-inside P (settle Q P T r t) t
    settled-same P T r (D.seen o replaying n reading i leaving d) = same refl refl refl refl

    passed-same : (P : Nat) (t : D.Served Q) → Same-inside P (pass Q P t) t
    passed-same P (D.seen o replaying n reading i leaving d) = same refl refl refl refl

    page-is : (n : Nat) (r : Request) (P T : Nat) (d : D.Desk Q) → page-for n r P T d ≡ settle Q P T r (serve-inner (tell n (page (cut-to P r))) d)
    page-is n r P zero    d = refl
    page-is n r P (suc T) d = refl

  one-inside : (c : Command Q) (d : D.Desk Q) (P : Nat) → Same-inside P (serve-one c (d with-pages P)) (serve-inner (inside P c) d)
  one-inside (tell n (page r)) d P = subst (λ s → Same-inside P s (serve-inner (tell n (page (cut-to P r))) d)) (sym (page-is n r P (number-at Q n d) d)) (settled-same P (number-at Q n d) r (serve-inner (tell n (page (cut-to P r))) d))
  one-inside c@(tell _ (work _))       d P = passed-same P (serve-inner c d)
  one-inside c@(tell _ (move-to _))    d P = passed-same P (serve-inner c d)
  one-inside c@(open-text _ _ _ _ _)   d P = passed-same P (serve-inner c d)
  one-inside c@(text-of _)             d P = passed-same P (serve-inner c d)
  one-inside c@(close _)               d P = passed-same P (serve-inner c d)

  ----------------------------------------------------------------------
  -- A page

  private
    client-for : D.Desk Q → (T : Nat) → Standing Answer → Client Answer
    client-for d T z = client T (R.free-in Q d + aside-for reserving z) z

    settled-seen : (P T : Nat) (r : Request) (t : D.Served Q) {o : Shown Answer} → R.sight Q t ≡ D.told (G.passed o)
                 → (sight (settle Q P T r t) ≡ called Q (H.judged (H.clipped P (page r)) (Request.wanted r) o)) × (new (settle Q P T r t) ≡ H.gone T o)
    settled-seen P T r (D.seen o replaying n reading i leaving d) refl = refl , refl

    through : (q : Query) (first : Nat) (m : Step Answer) → R.sight-of tree first q (G.let-through m) ≡ G.passed (shown-of m)
    through q first (_ costing _ then _) = refl

  -- A page of an open search is one step of its client, with the smaller quota.
  page-seen : (n : Nat) (r : Request) (d : D.Desk Q) (P : Nat) {q : Query} {first T : Nat} {z : Standing Answer} → D.at Q n (R.open-in Q d) ≡ just (held q first T z)
            → let o = shown-of (step tree first q (page (cut-to P r)) (client-for d T z)) ; s = serve-one (tell n (page r)) (d with-pages P) in
              (sight s ≡ called Q (H.judged (H.clipped P (page r)) (Request.wanted r) o)) × (new s ≡ H.gone T o)
  page-seen n r d@(D.desk _ _ _ _ hs) P {q} {first} {T} {z} i = subst Result (sym (page-is n r P (number-at Q n d) d)) (subst (λ m → Result (settle Q P m r t)) (sym (cong (number-in Q) i)) (settled-seen P T r t was))
    where
    t = serve-inner (tell n (page (cut-to P r))) d
    m = step tree first q (page (cut-to P r)) (client-for d T z)
    Result : Served Q → Set
    Result s = (sight s ≡ called Q (H.judged (H.clipped P (page r)) (Request.wanted r) (shown-of m))) × (new s ≡ H.gone T (shown-of m))
    was : R.sight Q t ≡ D.told (G.passed (shown-of m))
    was = trans (fst (R.as-alone Q n (page (cut-to P r)) d i)) (cong D.told (through q first m))

  private
    nobody-there : (n : Nat) (e : Event) (d : D.Desk Q) → D.at Q n (R.open-in Q d) ≡ nothing → R.sight Q (serve-inner (tell n e) d) ≡ D.nobody
    nobody-there n e (D.desk C I S N hs) i with D.look-up Q [] n hs | R.finds Q [] n hs
    ... | D.nowhere     | _     = refl
    ... | D.found _ _ _ | j , _ = ⊥-elim (absurd (trans (sym i) j))
      where
      absurd : {x : Held Q} → nothing ≡ just x → ⊥
      absurd ()

    nothing-new : (P T : Nat) (r : Request) (t : D.Served Q) → R.sight Q t ≡ D.nobody → new (settle Q P T r t) ≡ 0
    nothing-new P T r (D.seen _ replaying _ reading _ leaving _) refl = refl

    passes : (P : Nat) (t : D.Served Q) → (sight (pass Q P t) ≡ passed (R.sight Q t)) × (new (pass Q P t) ≡ 0)
    passes P (D.seen _ replaying _ reading _ leaving _) = refl , refl

  -- No command adds more than what is left.
  new-within : (c : Command Q) (d : D.Desk Q) (P : Nat) → new (serve-one c (d with-pages P)) ≤ P
  new-within (tell n (page r)) d P = by (D.at Q n (R.open-in Q d)) refl
    where
    by : (x : Maybe (Held Q)) → D.at Q n (R.open-in Q d) ≡ x → new (serve-one (tell n (page r)) (d with-pages P)) ≤ P
    by nothing                    i = subst (_≤ P) (sym (trans (cong new (page-is n r P (number-at Q n d) d)) (nothing-new P (number-at Q n d) r (serve-inner (tell n (page (cut-to P r))) d) (nobody-there n (page (cut-to P r)) d i)))) tt
    by (just (held q first T z)) i = subst (_≤ P) (sym (snd (page-seen n r d P i))) (HR.step-within tree first q P (page r) T (R.free-in Q d + aside-for reserving z) z)
  new-within c@(tell _ (work _))       d P = subst (_≤ P) (sym (snd (passes P (serve-inner c d)))) tt
  new-within c@(tell _ (move-to _))    d P = subst (_≤ P) (sym (snd (passes P (serve-inner c d)))) tt
  new-within c@(open-text _ _ _ _ _)   d P = subst (_≤ P) (sym (snd (passes P (serve-inner c d)))) tt
  new-within c@(text-of _)             d P = subst (_≤ P) (sym (snd (passes P (serve-inner c d)))) tt
  new-within c@(close _)               d P = subst (_≤ P) (sym (snd (passes P (serve-inner c d)))) tt

  -- The credit that isn't spent, set aside or free; all slots; and the input left.
  credit-in slots-in input-in : Desk Q → Nat
  credit-in d = R.credit-in Q (desk-in d)
  slots-in  d = R.places-in Q (desk-in d)
  input-in  d = R.input-in Q (desk-in d)

  AllRight : Desk Q → Set
  AllRight d = R.AllRight Q (open-now d)

  record Kept (d : Desk Q) (s : Served Q) : Set where
    constructor keeps
    field
      credit-kept    : again s + credit-in (next s) ≡ credit-in d
      allowance-kept : new s + allowance-in (next s) ≡ allowance-in d
      input-kept     : read s + input-in (next s) ≡ input-in d
      slots-kept     : slots-in (next s) ≡ slots-in d
      still-right    : AllRight (next s)

  step-kept : (c : Command Q) (d : Desk Q) → AllRight d → Kept d (serve-one c d)
  step-kept c (d with-pages P) f =
    let same a i n p = one-inside c d P
        k = R.step-kept Q (inside P c) d f
    in keeps (trans (cong₂ _+_ a (cong (R.credit-in Q) n)) (R.Kept.credit-kept k)) (trans (cong (new (serve-one c (d with-pages P)) +_) p) (and-rest (new (serve-one c (d with-pages P))) P (new-within c d P)))
         (trans (cong₂ _+_ i (cong (R.input-in Q) n)) (R.Kept.input-kept k)) (trans (cong (R.places-in Q) n) (R.Kept.slots-kept k)) (subst (λ d → R.AllRight Q (R.open-in Q d)) (sym n) (R.Kept.still-right k))
    where
    cong₂ : (f : Nat → Nat → Nat) {a b c d : Nat} → a ≡ b → c ≡ d → f a c ≡ f b d
    cong₂ f refl refl = refl

  ----------------------------------------------------------------------
  -- The end of the commands

  -- What is said of a search with the number T.
  data Checkpoint (q : Query) (first T : Nat) : Last Q → Set where
    has-text : T ≤ all-of-it first (tree q) → Checkpoint q first T (its-text (save (owner-of Q q) first T))
    is-wrong : suc (all-of-it first (tree q)) ≤ T → Checkpoint q first T wrong-number

  -- One line for each search that is open, in their order, and paid from its own part.
  data Each : D.Table Q → List (Line Q) → Set where
    []   : Each [] []
    each : {n : Nat} {q : Query} {first T : Nat} {z : Standing Answer} {hs : D.Table Q} {l : Last Q} {m : Nat} {ls : List (Line Q)}
         → Checkpoint q first T l → m ≤ aside-for reserving z → Each hs ls → Each ((n , held q first T z) ∷ hs) ((at-the-end n l , (m , (0 , 0))) ∷ ls)

  private
    Finished : (q : Query) (first T : Nat) → Standing Answer → Guarded Answer → Set
    Finished q first T z (_ charging m leaving client T′ _ z′) = Checkpoint q first T (last-of q first T′ z′) × (m ≤ aside-for reserving z)

    finish : (q : Query) (first T C : Nat) (z : Standing Answer) → R.Right Q (held q first T z) → Finished q first T z (settled q first T C z)
    finish q first T C (ready h x) f = has-text (W.within-all first (tree q) f) , tt
    finish q first T C refused     f = is-wrong (W.Overrun.too-large f) , tt
    finish q first T C z@(replaying h r x) f = by (walk h n x) (R.event-kept tree first q (work (suc r)) (client T C′ z) f (up-from C (suc r)))
      where
      C′ = C + suc r
      n  = granted (suc r) C′ (suc r)
      all : n ≡ suc r
      all = trans (cong (smaller (suc r)) (smaller-right C′ (suc r) (up-from C (suc r)))) (smaller-right (suc r) (suc r) (≤-refl r))
        where
        smaller-right : (a b : Nat) → b ≤ a → smaller a b ≡ b
        smaller-right a b p with a < b in e
        ... | false = refl
        ... | true  = ⊥-elim (no a (≤-trans (suc a) b a (below a b e) p))
      ready-now : (h : Keeping) (y : SessionIn h Answer) (z′ : Standing Answer) → z′ ≡ ready h y → W.Fits first (tree q) T z′ → Checkpoint q first T (last-of q first T z′)
      ready-now h y _ refl g = has-text (W.within-all first (tree q) g)
      by : (a : Walked h Answer) → R.Event-kept tree first q (client T C′ z) (G.let-through (walked h T C′ (suc r) n a)) → Finished q first T z (G.let-through (walked h T C′ (suc r) n a))
      by (came y)    k = ready-now h y _ (cong (λ m → CA23D.Limited.settled h m y) (trans (cong (suc r -_) all) (all-gone r))) (R.Event-kept.still-good k) , (subst (_≤ suc r) (sym all) (≤-refl r))
      by (ran-out u) k = is-wrong (W.Overrun.too-large (R.Event-kept.still-good k)) , (subst (λ n → n - u ≤ suc r) (sym all) (≤-minus 0 u (suc r) tt))

  at-cap : (C : Nat) (hs : D.Table Q) → R.AllRight Q hs → Each hs (at-the-cap C hs)
  at-cap C []                              f       = []
  at-cap C ((n , held q first T z) ∷ hs) (g , f) = by (settled q first T C z) (finish q first T C z g)
    where
    by : (m : Guarded Answer) → Finished q first T z m → Each ((n , held q first T z) ∷ hs) (then-on n q first hs m)
    by (_ charging _ leaving client _ C′ _) (c , p) = each c p (at-cap C′ hs f)

  -- Such a text is the search's own, and is accepted again.
  text-again : (limit : Nat) (q : Query) (first T : Nat) → within limit (save (owner-of Q q) first T) ≡ true → admit limit as-stored (owner-of Q q) (save (owner-of Q q) first T) ≡ admitted first T
  text-again limit q first T s = own limit as-stored (owner-of Q q) first T s

  ----------------------------------------------------------------------
  -- All that a caller does, with m commands

  after-all : (m : Nat) → Caller Q → Desk Q → Desk Q
  after-all m       done      d = d
  after-all zero    (ask c k) d = d
  after-all (suc m) (ask c k) d = after-all m (k (sight (serve-one c d))) (next (serve-one c d))

  -- Sums of what is shown.
  all-again all-new all-read : List (Line Q) → Nat
  all-again []                         = 0
  all-again ((_ , (n , _)) ∷ ls)       = n + all-again ls
  all-new   []                         = 0
  all-new   ((_ , (_ , (n , _))) ∷ ls) = n + all-new ls
  all-read  []                         = 0
  all-read  ((_ , (_ , (_ , n))) ∷ ls) = n + all-read ls

  -- The lines before the cap, and those at the cap.
  before-cap at-its-cap : (m : Nat) → Caller Q → Desk Q → List (Line Q)
  before-cap m       done      d = []
  before-cap zero    (ask c k) d = []
  before-cap (suc m) (ask c k) d = let s = serve-one c d in (sight s , (again s , (new s , read s))) ∷ before-cap m (k (sight s)) (next s)
  at-its-cap m       done      d = []
  at-its-cap zero    (ask c k) d = closing Q reserving d
  at-its-cap (suc m) (ask c k) d = let s = serve-one c d in at-its-cap m (k (sight s)) (next s)

  private
    serve-is : (m : Nat) (k : Seen Q → Caller Q) (s : Served Q) → serve-then Q reserving m k s ≡ (sight s , (again s , (new s , read s))) ∷ serve Q reserving m (k (sight s)) (next s)
    serve-is m k (seen _ replaying _ adding _ reading _ leaving _) = refl

  in-two : (m : Nat) (k : Caller Q) (d : Desk Q) → serve Q reserving m k d ≡ before-cap m k d ++ at-its-cap m k d
  in-two m       done      d = refl
  in-two zero    (ask c k) d = refl
  in-two (suc m) (ask c k) d = trans (serve-is m k (serve-one c d)) (cong (_ ∷_) (in-two m (k (sight (serve-one c d))) (next (serve-one c d))))

  -- Both balances, exactly, and the input and the slots.
  record Balances (m : Nat) (k : Caller Q) (d : Desk Q) : Set where
    constructor balanced
    field
      credit    : all-again (before-cap m k d) + credit-in (after-all m k d) ≡ credit-in d
      allowance : all-new (before-cap m k d) + allowance-in (after-all m k d) ≡ allowance-in d
      input     : all-read (before-cap m k d) + input-in (after-all m k d) ≡ input-in d
      slots     : slots-in (after-all m k d) ≡ slots-in d
      right     : AllRight (after-all m k d)

  balances : (m : Nat) (k : Caller Q) (d : Desk Q) → AllRight d → Balances m k d
  balances m       done      d f = balanced refl refl refl refl f
  balances zero    (ask c k) d f = balanced refl refl refl refl f
  balances (suc m) (ask c k) d f =
    let s = serve-one c d
        keeps a b i t g = step-kept c d f
        balanced a′ b′ i′ t′ g′ = balances m (k (sight s)) (next s) g
    in balanced (joined (again s) a′ a) (joined (new s) b′ b) (joined (read s) i′ i) (trans t′ t) g′
    where
    joined : (n : Nat) {a b c e : Nat} → a + b ≡ c → n + c ≡ e → (n + a) + b ≡ e
    joined n {a} {b} i j = trans (assoc n a b) (trans (cong (n +_) i) j)

  -- The lines at the cap: none for a caller that is done, and otherwise one for each search.
  data At-its-cap (d : Desk Q) : List (Line Q) → Set where
    was-done : At-its-cap d []
    all-told : {ls : List (Line Q)} → Each (open-now d) ls → At-its-cap d ((passed D.out-of-commands , (0 , (0 , 0))) ∷ ls)

  cap-right : (m : Nat) (k : Caller Q) (d : Desk Q) → AllRight d → At-its-cap (after-all m k d) (at-its-cap m k d)
  cap-right m       done      d f = was-done
  cap-right zero    (ask c k) (d@(D.desk C _ _ _ hs) with-pages P) f = all-told (at-cap C hs f)
  cap-right (suc m) (ask c k) d f = cap-right m (k (sight (serve-one c d))) (next (serve-one c d)) (Kept.still-right (step-kept c d f))

  private
    each-again : {hs : D.Table Q} {ls : List (Line Q)} → Each hs ls → all-again ls ≤ R.aside Q hs
    each-again []           = tt
    each-again (each {z = z} {hs = hs} {m = m} {ls = ls} _ p e) = ≤-both m (aside-for reserving z) (all-again ls) (R.aside Q hs) p (each-again e)

    each-new : {hs : D.Table Q} {ls : List (Line Q)} → Each hs ls → (all-new ls ≡ 0) × ((all-read ls ≡ 0) × (length ls ≡ length hs))
    each-new []           = refl , (refl , refl)
    each-new (each _ _ e) = let a , (b , c) = each-new e in a , (b , cong suc c)

    cap-costs : {d : Desk Q} {ls : List (Line Q)} → At-its-cap d ls → (all-again ls ≤ credit-in d) × ((all-new ls ≡ 0) × ((all-read ls ≡ 0) × (length ls ≤ suc (slots-in d))))
    cap-costs was-done               = tt , (refl , (refl , tt))
    cap-costs {d with-pages _} (all-told {ls} e) = let a , (b , c) = each-new e in
      ≤-trans (all-again ls) (R.aside Q (R.open-in Q d)) (R.credit-in Q d) (each-again e) (up-from (R.free-in Q d) (R.aside Q (R.open-in Q d)))
      , (a , (b , subst (_≤ R.places-in Q d) (sym c) (up-from (R.slots-in Q d) (length (R.open-in Q d)))))

    sum-both : (f : Line Q → Nat) (g : List (Line Q) → Nat) → g [] ≡ 0 → ((l : Line Q) (ls : List (Line Q)) → g (l ∷ ls) ≡ f l + g ls) → (xs ys : List (Line Q)) → g (xs ++ ys) ≡ g xs + g ys
    sum-both f g z s []       ys = cong (_+ g ys) (sym z)
    sum-both f g z s (x ∷ xs) ys = trans (s x (xs ++ ys)) (trans (cong (f x +_) (sum-both f g z s xs ys)) (trans (sym (assoc (f x) (g xs) (g ys))) (cong (_+ g ys) (sym (s x xs)))))

    few-before : (m : Nat) (k : Caller Q) (d : Desk Q) → length (before-cap m k d) ≤ m
    few-before m       done      d = tt
    few-before zero    (ask c k) d = tt
    few-before (suc m) (ask c k) d = few-before m (k (sight (serve-one c d))) (next (serve-one c d))

  -- All that is printed, for every caller. The transitions are those of both kinds, and with the
  -- replays that are made at the cap.
  record Limits (m C P I S : Nat) (ls : List (Line Q)) : Set where
    field
      replays : all-again ls ≤ C
      news    : all-new ls ≤ P
      symbols : all-read ls ≤ I
      lines   : length ls ≤ m + suc S

  limits : (m C P I S : Nat) (k : Caller Q) → Limits m C P I S (serve Q reserving m k (opening-desk Q C P I S))
  limits m C P I S k = subst (Limits m C P I S) (sym (in-two m k d)) record
    { replays = subst₂ _≤_ (sym (sum-both _ all-again refl (λ _ _ → refl) xs ys)) (trans (Balances.credit b) (+-zero C)) (≤-both (all-again xs) (all-again xs) (all-again ys) (credit-in d′) (≤-refl (all-again xs)) (fst c))
    ; news    = subst₂ _≤_ (sym (trans (sum-both _ all-new refl (λ _ _ → refl) xs ys) (trans (cong (all-new xs +_) (fst (snd c))) (+-zero _)))) (Balances.allowance b) (up-to (all-new xs) (allowance-in d′))
    ; symbols = subst₂ _≤_ (sym (trans (sum-both _ all-read refl (λ _ _ → refl) xs ys) (trans (cong (all-read xs +_) (fst (snd (snd c)))) (+-zero _)))) (Balances.input b) (up-to (all-read xs) (input-in d′))
    ; lines   = subst (_≤ m + suc S) (sym (sum-both (λ _ → 1) length refl (λ _ _ → refl) xs ys)) (≤-both (length xs) m (length ys) (suc S) (few-before m k d) (subst (λ n → length ys ≤ suc n) (trans (Balances.slots b) (+-zero S)) (snd (snd (snd c)))))
    }
    where
    d  = opening-desk Q C P I S
    d′ = after-all m k d
    xs = before-cap m k d
    ys = at-its-cap m k d
    b  = balances m k d tt
    c  = cap-costs (cap-right m k d tt)
    subst₂ : (F : Nat → Nat → Set) {a b c d : Nat} → a ≡ b → c ≡ d → F a c → F b d
    subst₂ F refl refl x = x

  ----------------------------------------------------------------------
  -- One desk

  -- The same caller, as CA26Q's desk hears it.
  as-heard : (m : Nat) → Caller Q → Desk Q → D.Caller Q
  as-heard m       done      d = D.done
  as-heard zero    (ask c k) d = D.ask c λ _ → D.done
  as-heard (suc m) (ask c k) d = D.ask (inside (allowance-in d) c) λ _ → as-heard m (k (sight (serve-one c d))) (next (serve-one c d))

  one-desk : (m : Nat) (k : Caller Q) (d : Desk Q) → desk-in (after-all m k d) ≡ R.after-all Q m (as-heard m k d) (desk-in d)
  one-desk m       done      d = refl
  one-desk zero    (ask c k) d = refl
  one-desk (suc m) (ask c k) d@(d′ with-pages P) = trans (one-desk m (k (sight (serve-one c d))) (next (serve-one c d)))
    (cong (R.after-all Q m (as-heard m (k (sight (serve-one c d))) (next (serve-one c d)))) (Same-inside.same-desk (one-inside c d′ P)))

  -- The quotas that a list of commands asks for.
  quota-of : Command Q → Nat
  quota-of (tell _ (page (_ answers-within q))) = q
  quota-of (tell _ (work _))                    = 0
  quota-of (tell _ (move-to _))                 = 0
  quota-of (open-text _ _ _ _ _)                = 0
  quota-of (text-of _)                          = 0
  quota-of (close _)                            = 0

  quotas : List (Command Q) → Nat
  quotas []       = 0
  quotas (c ∷ cs) = quota-of c + quotas cs

  Line′ : Set
  Line′ = Seen Q × (Nat × Nat)

  without-new : Line Q → Line′
  without-new (o , (n , (_ , i))) = o , (n , i)

  as-there : D.Line Q → Line′
  as-there (o , (n , i)) = passed o , (n , i)

  private
    not-cut : (P : Nat) (r : Request) → Request.quota r ≤ P → (o : D.Seen Q) → judged Q P r o ≡ passed o
    not-cut P (k answers-within q) p (D.told (G.passed o)) = cong (called Q) (by o)
      where
      by : (o : Shown Answer) → H.judged (P < q) k o ≡ H.passed o
      by (answered vs T st) = cong (λ b → H.stopped b (length vs < k) vs T st) (not-below P q p)
      by there              = refl
      by (suspended _)      = refl
      by (out-of-credit _)  = refl
      by no-such-number     = refl
    not-cut P r p (D.refused _)               = refl
    not-cut P r p D.out-of-input              = refl
    not-cut P r p D.no-slot                   = refl
    not-cut P r p (D.unfunded _ _)            = refl
    not-cut P r p (D.opened _ _)              = refl
    not-cut P r p (D.told (G.declined _ _)) = refl
    not-cut P r p (D.its-text _)              = refl
    not-cut P r p D.no-text                   = refl
    not-cut P r p D.closed                    = refl
    not-cut P r p D.nobody                    = refl
    not-cut P r p D.out-of-commands           = refl

    judged-seen : (P T : Nat) (r : Request) (t : D.Served Q) → sight (settle Q P T r t) ≡ judged Q P r (R.sight Q t)
    judged-seen P T r (D.seen _ replaying _ reading _ leaving _) = refl

    -- A command whose quota is covered is served as it is.
    covered : (c : Command Q) (d : D.Desk Q) (P : Nat) → quota-of c ≤ P → (inside P c ≡ c) × (sight (serve-one c (d with-pages P)) ≡ passed (R.sight Q (serve-inner c d))) × (new (serve-one c (d with-pages P)) ≤ quota-of c)
    covered (tell n (page r@(k answers-within q))) d P p = cong (λ q → tell n (page (k answers-within q))) uncut
      , trans (cong sight (page-is n r P (number-at Q n d) d)) (trans (judged-seen P (number-at Q n d) r (serve-inner (tell n (page (cut-to P r))) d)) (trans (not-cut P r p (R.sight Q (serve-inner (tell n (page (cut-to P r))) d))) (cong (λ q → passed (R.sight Q (serve-inner (tell n (page (k answers-within q))) d))) uncut)))
      , adds (D.at Q n (R.open-in Q d)) refl
      where
      uncut : smaller q P ≡ q
      uncut = smaller-left q P p
      adds : (x : Maybe (Held Q)) → D.at Q n (R.open-in Q d) ≡ x → new (serve-one (tell n (page r)) (d with-pages P)) ≤ q
      adds nothing                   i = subst (_≤ q) (sym (trans (cong new (page-is n r P (number-at Q n d) d)) (nothing-new P (number-at Q n d) r (serve-inner (tell n (page (cut-to P r))) d) (nobody-there n (page (cut-to P r)) d i)))) tt
      adds (just (held q′ first T z)) i = subst (_≤ q) (sym (snd (page-seen n r d P i))) (subst (λ m → H.gone T (shown-of (step tree first q′ (page (k answers-within m)) (client-for d T z))) ≤ q) (trans (smaller-left q q (≤-refl q)) (sym uncut))
        (HR.step-within tree first q′ q (page r) T (R.free-in Q d + aside-for reserving z) z))
    covered c@(tell _ (work _))       d P p = refl , (fst (passes P (serve-inner c d)) , subst (_≤ 0) (sym (snd (passes P (serve-inner c d)))) tt)
    covered c@(tell _ (move-to _))    d P p = refl , (fst (passes P (serve-inner c d)) , subst (_≤ 0) (sym (snd (passes P (serve-inner c d)))) tt)
    covered c@(open-text _ _ _ _ _)   d P p = refl , (fst (passes P (serve-inner c d)) , subst (_≤ 0) (sym (snd (passes P (serve-inner c d)))) tt)
    covered c@(text-of _)             d P p = refl , (fst (passes P (serve-inner c d)) , subst (_≤ 0) (sym (snd (passes P (serve-inner c d)))) tt)
    covered c@(close _)               d P p = refl , (fst (passes P (serve-inner c d)) , subst (_≤ 0) (sym (snd (passes P (serve-inner c d)))) tt)

    inner-is : (m : Nat) (k : D.Seen Q → D.Caller Q) (s : D.Served Q) → D.serve-then Q reserving m k s ≡ (R.sight Q s , (R.replayed Q s , R.read Q s)) ∷ D.serve Q reserving m (k (R.sight Q s)) (R.next Q s)
    inner-is m k (D.seen _ replaying _ reading _ leaving _) = refl

  -- With enough commands, and an allowance for all quotas, everything is as at CA26Q's desk.
  quotas-cover : (m : Nat) (cs : List (Command Q)) (d : D.Desk Q) (P : Nat) → length cs ≤ m → quotas cs ≤ P
               → mapped without-new (serve Q reserving m (says Q cs) (d with-pages P)) ≡ mapped as-there (D.serve Q reserving m (D.says Q cs) d)
  quotas-cover m       []       d P p c = refl
  quotas-cover (suc m) (c ∷ cs) d P p g with one-inside c d P | covered c d P (first-of (quota-of c) (quotas cs) P g)
  ... | same a i n w | (e , (o , f)) = trans (cong (mapped without-new) (serve-is m (λ _ → says Q cs) (serve-one c (d with-pages P)))) (trans (joined (cong₃ o (trans a (cong (λ c → R.replayed Q (serve-inner c d)) e)) (trans i (cong (λ c → R.read Q (serve-inner c d)) e))) rest)
      (cong (mapped as-there) (sym (inner-is m (λ _ → D.says Q cs) (serve-inner c d)))))
    where
    s = serve-one c (d with-pages P)
    cong₃ : {o o′ : Seen Q} {a a′ b b′ : Nat} → o ≡ o′ → a ≡ a′ → b ≡ b′ → _≡_ {A = Line′} (o , (a , b)) (o′ , (a′ , b′))
    cong₃ refl refl refl = refl
    joined : {x y : Line′} {xs ys : List Line′} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
    joined refl refl = refl
    is-next : (s : Desk Q) {d′ : D.Desk Q} {P′ : Nat} → desk-in s ≡ d′ → allowance-in s ≡ P′ → s ≡ (d′ with-pages P′)
    is-next (_ with-pages _) refl refl = refl
    left : quotas cs ≤ P - new s
    left = ≤-trans (quotas cs) (P - quota-of c) (P - new s) (rest-covered (quota-of c) (quotas cs) P g) (≤-minus (new s) (quota-of c) P f)
    rest : mapped without-new (serve Q reserving m (says Q cs) (next s)) ≡ mapped as-there (D.serve Q reserving m (D.says Q cs) (R.next Q (serve-inner c d)))
    rest = trans (cong (λ d → mapped without-new (serve Q reserving m (says Q cs) d)) (is-next (next s) (trans n (cong (λ c → R.next Q (serve-inner c d)) e)) w)) (quotas-cover m cs (R.next Q (serve-inner c d)) (P - new s) p left)

  ----------------------------------------------------------------------
  -- When a replay goes on

  data Decision : Seen Q → Set where
    comes-there : Decision (passed (D.told (G.passed there)))
    wrong-one   : Decision (passed (D.told (G.passed no-such-number)))

  will-decide : (n w : Nat) (d : Desk Q) {q : Query} {first T r : Nat} {h : Keeping} {x : SessionIn h Answer} → D.at Q n (open-now d) ≡ just (held q first T (replaying h r x)) → suc r ≤ w
              → Decision (sight (serve-one (tell n (work w)) d))
  will-decide n w (d with-pages P) i p = subst Decision (sym (fst (passes P (serve-inner (tell n (work w)) d)))) (by (R.will-decide Q n w d i p))
    where
    by : {o : D.Seen Q} → R.Decision Q o → Decision (passed o)
    by R.comes-there = comes-there
    by R.is-wrong    = wrong-one

  private
    not-about : (n P : Nat) (c : Command Q) → (R.About Q n c → ⊥) → R.About Q n (inside P c) → ⊥
    not-about n P (tell _ (page _))      a = a
    not-about n P (tell _ (work _))      a = a
    not-about n P (tell _ (move-to _))   a = a
    not-about n P (open-text _ _ _ _ _)  a = a
    not-about n P (text-of _)            a = a
    not-about n P (close _)              a = a

    all-untouched : (n m : Nat) (cs : List (Command Q)) (d : Desk Q) → R.Named Q n (desk-in d) → R.Others-only Q n cs → D.at Q n (open-now (after-all m (says Q cs) d)) ≡ D.at Q n (open-now d)
    all-untouched n m       []       d p a = refl
    all-untouched n zero    (c ∷ cs) d p a = refl
    all-untouched n (suc m) (c ∷ cs) (d with-pages P) p (a , b) =
      let e , f = subst (R.Same-at Q n d) (sym (Same-inside.same-desk (one-inside c d P))) (R.untouched Q n (inside P c) d p (not-about n P c a))
      in trans (all-untouched n m cs (next (serve-one c (d with-pages P))) f b) e

  -- Pages, moves and replays of others take nothing away from it.
  kept-for-it : (n m w : Nat) (cs : List (Command Q)) (d : Desk Q) {q : Query} {first T r : Nat} {h : Keeping} {x : SessionIn h Answer}
              → D.at Q n (open-now d) ≡ just (held q first T (replaying h r x)) → R.Named Q n (desk-in d) → R.Others-only Q n cs → suc r ≤ w
              → Decision (sight (serve-one (tell n (work w)) (after-all m (says Q cs) d)))
  kept-for-it n m w cs d i p a g = will-decide n w (after-all m (says Q cs) d) (trans (all-untouched n m cs d p a) i) g

  ----------------------------------------------------------------------
  -- When a page goes on

  private
    beyond : (T n : Nat) → (T + n) - T ≡ n
    beyond zero    n = refl
    beyond (suc T) n = beyond T n

    adds-made : (T C : Nat) {h : Keeping} (m : ReplyIn h Answer) → H.gone T (shown-of (turned h T C m)) ≡ transitions-in m
    adds-made T C (reply-in _ _ n) = beyond T n

    page-adds : (n : Nat) (r : Request) (d : Desk Q) {q : Query} {first T : Nat} {h : Keeping} {x : SessionIn h Answer} → D.at Q n (open-now d) ≡ just (held q first T (ready h x))
              → new (serve-one (tell n (page r)) d) ≡ transitions-in (more-counted-in h (cut-to (allowance-in d) r) x)
    page-adds n r (d with-pages P) {q} {first} {T} {h} {x} i = trans (snd (page-seen n r d P i)) (adds-made T (R.free-in Q d + 0) (more-counted-in h (cut-to P r) x))

    both-ones : (a b : Nat) → 1 ≤ a → 1 ≤ b → 1 ≤ smaller a b
    both-ones a b p q with a < b
    ... | true  = p
    ... | false = q

  progress : (n k q′ : Nat) (d : Desk Q) {q : Query} {first T : Nat} {h : Keeping} {x : SessionIn h Answer} → D.at Q n (open-now d) ≡ just (held q first T (ready h x)) → state-in h x ≡ cut
           → 1 ≤ k → 1 ≤ q′ → 1 ≤ allowance-in d → 1 ≤ new (serve-one (tell n (page (k answers-within q′))) d)
  progress n (suc k) q′ d {h = h} {x = x} i e a b c = subst (1 ≤_) (sym (page-adds n (suc k answers-within q′) d i)) (by (smaller q′ (allowance-in d)) (both-ones q′ (allowance-in d) b c))
    where
    by : (q : Nat) → 1 ≤ q → 1 ≤ transitions-in (more-counted-in h (suc k answers-within q) x)
    by (suc q) p = makes-one h k q x e

  record Could (k q′ P : Nat) (z : Standing Answer) : Set where
    field
      {store}      : Keeping
      {session-of} : SessionIn store Answer
      is-ready     : z ≡ ready store session-of
      not-over     : state-in store session-of ≡ cut
      wanted       : 1 ≤ k
      allowed      : 1 ≤ q′
      some-left    : 1 ≤ P

  progress-needs : (n k q′ : Nat) (d : Desk Q) {q : Query} {first T : Nat} (z : Standing Answer) → D.at Q n (open-now d) ≡ just (held q first T z)
                 → 1 ≤ new (serve-one (tell n (page (k answers-within q′))) d) → Could k q′ (allowance-in d) z
  progress-needs n k q′ (d with-pages P) {q} {first} {T} (replaying h r x) i p = ⊥-elim (subst (1 ≤_) (trans (snd (page-seen n (k answers-within q′) d P i)) (none (R.free-in Q d + suc r))) p)
    where
    none : (C : Nat) → H.gone T (shown-of (step tree first q (page (cut-to P (k answers-within q′))) (client T C (replaying h r x)))) ≡ 0
    none zero    = refl
    none (suc C) = refl
  progress-needs n k q′ (d with-pages P) refused i p = ⊥-elim (subst (1 ≤_) (snd (page-seen n (k answers-within q′) d P i)) p)
  progress-needs n k q′ d@(d′ with-pages P) (ready h x) i p = record { is-ready = refl ; not-over = goes (state-in h x) refl ; wanted = some k made ; allowed = ≤-trans 1 (smaller q′ P) q′ quota (fst (smaller-most q′ P)) ; some-left = ≤-trans 1 (smaller q′ P) P quota (snd (smaller-most q′ P)) }
    where
    made : 1 ≤ transitions-in (more-counted-in h (k answers-within smaller q′ P) x)
    made = subst (1 ≤_) (page-adds n (k answers-within q′) d i) p
    quota : 1 ≤ smaller q′ P
    quota = ≤-trans 1 (transitions-in (more-counted-in h (k answers-within smaller q′ P) x)) (smaller q′ P) made (within-quota h k (smaller q′ P) x)
    some : (k : Nat) → 1 ≤ transitions-in (more-counted-in h (k answers-within smaller q′ P) x) → 1 ≤ k
    some zero    p = subst (1 ≤_) (none-wanted h (smaller q′ P) x) p
    some (suc k) p = tt
    goes : (st : Status) → state-in h x ≡ st → state-in h x ≡ cut
    goes cut       e = e
    goes exhausted e = ⊥-elim (subst (1 ≤_) (none-left h k (smaller q′ P) x e) made)

  -- A page that is called short has used up the allowance, and would have needed more.
  short-means : (n : Nat) (r : Request) (d : D.Desk Q) (P : Nat) {q : Query} {first T T′ : Nat} {z : Standing Answer} {vs : List Answer} → D.at Q n (R.open-in Q d) ≡ just (held q first T z)
              → sight (serve-one (tell n (page r)) (d with-pages P)) ≡ out-of-pages vs T′ → HR.Short tree first q P (page r) T (R.free-in Q d + aside-for reserving z) z vs T′
  short-means n r d P {q} {first} {T} {z = z} i e = HR.step-short tree first q P (page r) T (R.free-in Q d + aside-for reserving z) z (by _ (trans (sym (fst (page-seen n r d P i))) e))
    where
    by : (o : H.Seen Answer) {vs : List Answer} {T : Nat} → called Q o ≡ out-of-pages vs T → o ≡ H.out-of-pages vs T
    by (H.out-of-pages _ _) e  = cong as-short e
      where
      as-short : Seen Q → H.Seen Answer
      as-short (out-of-pages vs T) = H.out-of-pages vs T
      as-short _                   = H.passed there
    by (H.passed _)         ()

  -- If the page as it was asked for makes no more than is left, it is that page.
  in-full : (n : Nat) (r : Request) (d : D.Desk Q) (P : Nat) {q : Query} {first T : Nat} {z : Standing Answer} → D.at Q n (R.open-in Q d) ≡ just (held q first T z)
          → let o = shown-of (step tree first q (page r) (client-for d T z)) in H.gone T o ≤ P → sight (serve-one (tell n (page r)) (d with-pages P)) ≡ passed (D.told (G.passed o))
  in-full n r d P {q} {first} {T} {z} i p = let a , b = HR.step-same tree first q P (page r) T (R.free-in Q d + aside-for reserving z) z p in
    trans (fst (page-seen n r d P i)) (trans (cong (λ m → called Q (H.judged (H.clipped P (page r)) (Request.wanted r) (shown-of m))) a) (cong (called Q) b))

  -- The answers of a page, whatever it is called.
  answers-of : Seen Q → Maybe (List Answer × Nat)
  answers-of (passed (D.told (G.passed (answered vs T _)))) = just (vs , T)
  answers-of (out-of-pages vs T)                            = just (vs , T)
  answers-of _                                              = nothing

  pages-right : (n : Nat) (r : Request) (d : D.Desk Q) (P : Nat) {q : Query} {first T : Nat} {z : Standing Answer} → R.AllRight Q (R.open-in Q d) → D.at Q n (R.open-in Q d) ≡ just (held q first T z)
              → {vs : List Answer} {T₁ : Nat} → answers-of (sight (serve-one (tell n (page r)) (d with-pages P))) ≡ just (vs , T₁)
              → (vs ≡ fst (more (cut-to P r) (left-after first (tree q) T))) × (T ≤ all-of-it first (tree q))
  pages-right n r d P {q} {first} {T} {z} f i {vs} {T₁} e = by (shown-of m) refl (trans (sym (cong answers-of (fst (page-seen n r d P i)))) e)
    where
    m = step tree first q (page (cut-to P r)) (client-for d T z)
    named : (a b : Bool) (ws : List Answer) (T : Nat) (st : Status) → answers-of (called Q (H.stopped a b ws T st)) ≡ just (ws , T)
    named true  true  ws T cut       = refl
    named true  true  ws T exhausted = refl
    named true  false ws T st        = refl
    named false b     ws T st        = refl
    fst-in : Maybe (List Answer × Nat) → List Answer
    fst-in (just (vs , _)) = vs
    fst-in nothing         = []
    by : (o : Shown Answer) → shown-of m ≡ o → answers-of (called Q (H.judged (H.clipped P (page r)) (Request.wanted r) o)) ≡ just (vs , T₁) → (vs ≡ fst (more (cut-to P r) (left-after first (tree q) T))) × (T ≤ all-of-it first (tree q))
    by (answered ws T₂ st) j e =
      let a , b = R.pages-right Q n (cut-to P r) d f i (trans (fst (R.as-alone Q n (page (cut-to P r)) d i)) (cong D.told (trans (through q first m) (cong G.passed j))))
      in trans (cong fst-in (trans (sym e) (named _ _ ws T₂ st))) a , b
    by there             j ()
    by (suspended _)     j ()
    by (out-of-credit _) j ()
    by no-such-number    j ()
