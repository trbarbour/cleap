{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35J, the theorems, for all questions, tickets, steps, keepers and commands. The owner inside goes exactly as CA34J's, so
-- its theorems stay true (2, 3). The last accepted command gets its answer again as often as it comes, whatever was refused in
-- between (4), and no other command does (5, 6). So a client on a line that loses answers fares like one on a good line (8).
module CA35J.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_==_)
open import Kics.Bag using (sym ; trans ; cong)
open import CA29J.Ask
open import CA30J.Exact using (same-means)
open import CA30J.Tied
open import CA31J.Batch
open import CA33J.Session
open import CA34J.Owner
import CA34J.Exact as Before
open import CA35J.Recovery

------------------------------------------------------------------------
-- 1. Numbers and acts

private
  own : (n : Nat) → (n == n) ≡ true
  own zero    = refl
  own (suc n) = own n

  later-differs : (n k : Nat) → (n == suc n + k) ≡ false
  later-differs zero    k = refl
  later-differs (suc n) k = later-differs n k

  same-number : (a b : Nat) → (a == b) ≡ true → a ≡ b
  same-number zero    zero    e = refl
  same-number (suc a) (suc b) e = cong suc (same-number a b e)
  same-number zero    (suc b) ()
  same-number (suc a) zero    ()

  never : (b : Bool) → (b && false) ≡ false
  never true  = refl
  never false = refl

  both-true : (a b : Bool) → (a && b) ≡ true → (a ≡ true) × (b ≡ true)
  both-true true  b e = refl , e
  both-true false b ()

  transport : {X : Set} (P : X → Set) {x y : X} → x ≡ y → P x → P y
  transport P refl p = p

  own-code : (c : Code) → same-code c c ≡ true
  own-code []       = refl
  own-code (a ∷ as) = trans (cong (λ b → same-if b as as) (own a)) (own-code as)

same-act-own : (a : Act) → same-act a a ≡ true
same-act-own (open-for c) = own-code c
same-act-own (units k)    = own k
same-act-own pause        = refl
same-act-own close        = refl

same-act-means : (a b : Act) → same-act a b ≡ true → a ≡ b
same-act-means (open-for c) (open-for d) e = cong open-for (same-means c d e)
same-act-means (units k)    (units j)    e = cong units (same-number k j e)
same-act-means pause        pause        e = refl
same-act-means close        close        e = refl
same-act-means (open-for c) (units j)    ()
same-act-means (open-for c) pause        ()
same-act-means (open-for c) close        ()
same-act-means (units k)    (open-for d) ()
same-act-means (units k)    pause        ()
same-act-means (units k)    close        ()
same-act-means pause        (open-for d) ()
same-act-means pause        (units j)    ()
same-act-means pause        close        ()
same-act-means close        (open-for d) ()
same-act-means close        (units j)    ()
same-act-means close        pause        ()

module Exactly {A : Set} (means : Code → Maybe (Question A)) where
  open Desk means
  open Sessions means
  open Owners means
  open Keepers means
  private module B = Before.Exactly means

  ----------------------------------------------------------------------
  -- 2. THE OWNER INSIDE IS CA34J'S. What is new here was accepted there with the same answer, and the rest was refused there.

  data Matches : Response → Answer → Set where
    accepted : (s : Said) → Matches (new s) (done s)
    repeat   : (s : Said) (w : Why) → Matches (again s) (refused w)
    not      : (w : Why) → Matches (declined w) (refused w)

  data All-match : List Response → List Answer → Set where
    []  : All-match [] []
    _∷_ : {r : Response} {a : Answer} {rs : List Response} {as : List Answer} → Matches r a → All-match rs as → All-match (r ∷ rs) (a ∷ as)

  recalls : (C : Command) (O : Owner) (m : Maybe Kept) (w : Why) → Matches (recalled C O m w) (refused w)
  recalls C O nothing           w = not w
  recalls C O (just (kept a s)) w = by (just-before? (via C) O && same-act a (act C))
    where
    by : (b : Bool) → Matches (repeated b s w) (refused w)
    by true  = repeat s w
    by false = not w

  AGREES : (step : Step) (C : Command) (K : Keeper) → Matches (fst (recover step C K)) (fst (serve step C (holder K))) × (holder (snd (recover step C K)) ≡ snd (serve step C (holder K)))
  AGREES step C K = by (B.FATE step C (holder K))
    where
    by : {p : Answer × Owner} → B.Fate C (holder K) p → Matches (fst (marked C K p)) (fst p) × (holder (snd (marked C K p)) ≡ snd p)
    by (B.kept w)      = recalls C (holder K) (last K) w , refl
    by (B.moved _ s _) = accepted s , refl

  ALL-AGREE : (step : Step) (Cs : List Command) (K : Keeper) → All-match (fst (delivered step Cs K)) (fst (threaded step Cs (holder K))) × (holder (snd (delivered step Cs K)) ≡ snd (threaded step Cs (holder K)))
  ALL-AGREE step []       K = [] , refl
  ALL-AGREE step (C ∷ Cs) K = by (snd (AGREES step C K)) (ALL-AGREE step Cs (snd (recover step C K)))
    where
    K′ = snd (recover step C K)
    by : {O : Owner} → holder K′ ≡ O → All-match (fst (delivered step Cs K′)) (fst (threaded step Cs (holder K′))) × (holder (snd (delivered step Cs K′)) ≡ snd (threaded step Cs (holder K′)))
       → All-match (fst (delivered step (C ∷ Cs) K)) (fst (serve step C (holder K)) ∷ fst (threaded step Cs O)) × (holder (snd (delivered step (C ∷ Cs) K)) ≡ snd (threaded step Cs O))
    by refl (m , e) = fst (AGREES step C K) ∷ m , e

  ----------------------------------------------------------------------
  -- 3. THE ACCEPTED HISTORY. Only new answers count. So it is the same one history of CA33J, and each accepted demand counts once.

  newly : List Response → List (Reply A)
  newly []                       = []
  newly (new (answered r _) ∷ rs) = r ∷ newly rs
  newly (new (open-now _) ∷ rs)   = newly rs
  newly (new (paused _) ∷ rs)     = newly rs
  newly (new closed ∷ rs)         = newly rs
  newly (again _ ∷ rs)            = newly rs
  newly (declined _ ∷ rs)         = newly rs

  how-many-new : List Response → Nat
  how-many-new []                = 0
  how-many-new (new _ ∷ rs)      = suc (how-many-new rs)
  how-many-new (again _ ∷ rs)    = how-many-new rs
  how-many-new (declined _ ∷ rs) = how-many-new rs

  newly-heard : {rs : List Response} {as : List Answer} → All-match rs as → newly rs ≡ B.heard as
  newly-heard []                            = refl
  newly-heard (accepted (open-now _) ∷ ms)   = newly-heard ms
  newly-heard (accepted (answered r _) ∷ ms) = cong (r ∷_) (newly-heard ms)
  newly-heard (accepted (paused _) ∷ ms)     = newly-heard ms
  newly-heard (accepted closed ∷ ms)         = newly-heard ms
  newly-heard (repeat _ _ ∷ ms)              = newly-heard ms
  newly-heard (not _ ∷ ms)                   = newly-heard ms

  new-counted : {rs : List Response} {as : List Answer} → All-match rs as → how-many-new rs ≡ B.count as
  new-counted []                = refl
  new-counted (accepted _ ∷ ms) = cong suc (new-counted ms)
  new-counted (repeat _ _ ∷ ms) = new-counted ms
  new-counted (not _ ∷ ms)      = new-counted ms

  HISTORY : (step : Step) (Cs : List Command) (n : Nat) (T : Ticket) (own : same-code (code T) (code T) ≡ true)
          → outcome (newly (fst (delivered step Cs (starting n T)))) (B.ended (holds (holder (snd (delivered step Cs (starting n T))))))
          ≡ follow step (B.behind (B.accepts step Cs (fresh n T))) (session {c = code T} T own)
  HISTORY step Cs n T own = trans (by (ALL-AGREE step Cs (starting n T))) (sym (B.while-waiting step Cs n 0 (session {c = code T} T own)))
    where
    p = threaded step Cs (fresh n T)
    by : {rs : List Response} {O : Owner} → All-match rs (fst p) × (O ≡ snd p) → outcome (newly rs) (B.ended (holds O)) ≡ B.what-came p
    by (m , refl) = cong (λ rs → outcome rs (B.ended (holds (snd p)))) (newly-heard m)

  TOTAL : (step : Step) → ({q : Question A} (k : Nat) (s : Saved q) → granted (step k s) ≡ granted s + k)
        → (Cs : List Command) (K : Keeper) (u : Nat) → B.Has u (holds (holder K)) → B.Has (u + B.asked-in (B.accepts step Cs (holder K))) (holds (holder (snd (delivered step Cs K))))
  TOTAL step law Cs K u h = transport (λ O → B.Has (u + B.asked-in (B.accepts step Cs (holder K))) (holds O)) (sym (snd (ALL-AGREE step Cs K))) (B.TOTAL step law Cs (holder K) u h)

  ----------------------------------------------------------------------
  -- 4. RECOVERY

  is-new? : Response → Bool
  is-new? (new _) = true
  is-new? _       = false

  -- What the same command gets the next time
  echo : Response → Response
  echo (new s)      = again s
  echo (again s)    = again s
  echo (declined w) = declined w

  private
    recalled-echo : (C : Command) (O : Owner) (m : Maybe Kept) (w : Why) → echo (recalled C O m w) ≡ recalled C O m w
    recalled-echo C O nothing           w = refl
    recalled-echo C O (just (kept a s)) w = by (just-before? (via C) O && same-act a (act C))
      where
      by : (b : Bool) → echo (repeated b s w) ≡ repeated b s w
      by true  = refl
      by false = refl

    -- A handle that was current is not so at a later turn.
    used-up : (h : Handle) (O : Owner) (t k : Nat) (H : Holding) → h ≡ current O → t ≡ suc (turn O) + k → current? h (owner (number O) t H) ≡ false
    used-up h O t k H refl refl = trans (cong ((number O == number O) &&_) (later-differs (turn O) k)) (never (number O == number O))

    before-it : (O : Owner) (H : Holding) → just-before? (current O) (owner (number O) (suc (turn O)) H) ≡ true
    before-it O H = trans (cong (_&& (turn O == turn O)) (own (number O))) (own (turn O))

    -- Two or more turns later it isn't the one just before either.
    long-gone : (h : Handle) (O : Owner) (t k : Nat) (H : Holding) → h ≡ current O → t ≡ suc (turn O) + suc k → just-before? h (owner (number O) t H) ≡ false
    long-gone h O t k H refl refl = trans (cong ((number O == number O) &&_) (trans (cong (turn O ==_) (moves (turn O) k)) (later-differs (turn O) k))) (never (number O == number O))
      where
      moves : (n k : Nat) → n + suc k ≡ suc n + k
      moves zero    k = refl
      moves (suc n) k = cong suc (moves n k)

  -- THE SAME COMMAND ONCE MORE, right after it: the same answer, and the keeper is equal to what it was. So also any number of times.
  AGAIN : (step : Step) (C : Command) (K : Keeper) → recover step C (snd (recover step C K)) ≡ (echo (fst (recover step C K)) , snd (recover step C K))
  AGAIN step C K = by (serve step C (holder K)) refl (B.FATE step C (holder K))
    where
    O = holder K
    by : (p : Answer × Owner) → serve step C O ≡ p → B.Fate C O p → recover step C (snd (marked C K p)) ≡ (echo (fst (marked C K p)) , snd (marked C K p))
    by .(refused w , O) e (B.kept w) = trans (cong (marked C K) e) (cong (_, K) (sym (recalled-echo C O (last K) w)))
    by .(done s , owner (number O) (suc (turn O)) H) e (B.moved c s H) =
      trans (cong (λ b → marked C K′ (serve-if b step (act C) (holder K′))) (used-up (via C) O _ 0 H c (cong suc (plus-nought (turn O)))))
        (cong (λ b → repeated b s (why-not H) , K′) (trans (cong (λ h → just-before? h (holder K′) && same-act (act C) (act C)) c)
          (trans (cong (_&& same-act (act C) (act C)) (before-it O H)) (same-act-own (act C)))))
      where
      K′ = keeper (owner (number O) (suc (turn O)) H) (just (kept (act C) s))
      plus-nought : (n : Nat) → n ≡ n + 0
      plus-nought zero    = refl
      plus-nought (suc n) = cong suc (plus-nought n)

  -- Commands of which none was accepted leave the keeper as it was.
  quiet : (step : Step) (Cs : List Command) (K : Keeper) → how-many-new (fst (delivered step Cs K)) ≡ 0 → snd (delivered step Cs K) ≡ K
  quiet step []       K e = refl
  quiet step (C ∷ Cs) K e = by (B.FATE step C (holder K)) e
    where
    rest : (r : Response) (rs : List Response) → is-new? r ≡ false → how-many-new (r ∷ rs) ≡ how-many-new rs
    rest (new _)      rs ()
    rest (again _)    rs _ = refl
    rest (declined _) rs _ = refl
    old : (m : Maybe Kept) (w : Why) → is-new? (recalled C (holder K) m w) ≡ false
    old nothing           w = refl
    old (just (kept a s)) w = go (just-before? (via C) (holder K) && same-act a (act C))
      where
      go : (b : Bool) → is-new? (repeated b s w) ≡ false
      go true  = refl
      go false = refl
    by : {p : Answer × Owner} → B.Fate C (holder K) p → how-many-new (fst (marked C K p) ∷ fst (delivered step Cs (snd (marked C K p)))) ≡ 0 → snd (delivered step Cs (snd (marked C K p))) ≡ K
    by (B.kept w)      e = quiet step Cs K (trans (sym (rest _ _ (old (last K) w))) e)
    by (B.moved _ _ _) ()

  -- C was accepted and its answer was lost. Whatever comes in between, as long as none of it is accepted, C gets that answer.
  RECOVERS : (step : Step) (C : Command) (K : Keeper) (s : Said) → fst (recover step C K) ≡ new s
           → (Cs : List Command) → let K′ = snd (recover step C K) in how-many-new (fst (delivered step Cs K′)) ≡ 0
           → recover step C (snd (delivered step Cs K′)) ≡ (again s , K′)
  RECOVERS step C K s e Cs none = trans (cong (recover step C) (quiet step Cs _ none)) (trans (AGAIN step C K) (cong (λ r → echo r , snd (recover step C K)) e))

  ----------------------------------------------------------------------
  -- 5. NOTHING ELSE GETS AN OLD ANSWER

  -- The answer that comes again is the one kept, the act is the same one, and the handle is the one just before.
  BACK : (step : Step) (C : Command) (K : Keeper) (s : Said) → fst (recover step C K) ≡ again s
       → (last K ≡ just (kept (act C) s)) × ((desk (via C) ≡ number (holder K)) × (suc (serial (via C)) ≡ turn (holder K)) × (snd (recover step C K) ≡ K))
  BACK step C K s = by (serve step C (holder K))
    where
    O = holder K
    inside : Response → Said
    inside (again r) = r
    inside _         = s
    found : (m : Maybe Kept) (w : Why) → recalled C O m w ≡ again s → (m ≡ just (kept (act C) s)) × (just-before? (via C) O ≡ true)
    found nothing           w ()
    found (just (kept a r)) w e = go (just-before? (via C) O && same-act a (act C)) refl e
      where
      go : (b : Bool) → (just-before? (via C) O && same-act a (act C)) ≡ b → repeated b r w ≡ again s → (just (kept a r) ≡ just (kept (act C) s)) × (just-before? (via C) O ≡ true)
      go true  h e = trans (cong (λ a → just (kept a r)) (same-act-means a (act C) (snd (both-true _ _ h)))) (cong (λ r → just (kept (act C) (inside r))) e) , fst (both-true _ _ h)
      go false h ()
    by : (p : Answer × Owner) → fst (marked C K p) ≡ again s → (last K ≡ just (kept (act C) s)) × ((desk (via C) ≡ number O) × (suc (serial (via C)) ≡ turn O) × (snd (marked C K p) ≡ K))
    by (done _    , _) ()
    by (refused w , _) e = fst f , (same-number _ _ (fst h) , same-number _ _ (snd h) , refl)
      where
      f = found (last K) w e
      h = both-true _ _ (snd f)

  private
    turned-down : (step : Step) (C : Command) (K : Keeper) (H : Holding) → holds (holder K) ≡ H → current? (via C) (holder K) ≡ false → (last K ≡ nothing → ⊥)
                → ((a : Act) (s : Said) → last K ≡ just (kept a s) → (just-before? (via C) (holder K) && same-act a (act C)) ≡ false) → recover step C K ≡ (declined (why-not H) , K)
    turned-down step C K H refl stale some no = trans (cong (λ b → marked C K (serve-if b step (act C) (holder K))) stale) (cong (_, K) (by (last K) refl))
      where
      by : (m : Maybe Kept) → last K ≡ m → recalled C (holder K) m (why-not (holds (holder K))) ≡ declined (why-not (holds (holder K)))
      by nothing           e = refl
      by (just (kept a s)) e = cong (λ b → repeated b s _) (no a s e)

  ----------------------------------------------------------------------
  -- 6. A CHANGED COMMAND and AN OLDER ONE are refused, and the keeper stays equal.

  CHANGED : (step : Step) (C : Command) (K : Keeper) (s : Said) → fst (recover step C K) ≡ new s
          → (b : Act) → (act C ≡ b → ⊥) → let K′ = snd (recover step C K) in recover step (command (via C) b) K′ ≡ (declined (why-not (holds (holder K′))) , K′)
  CHANGED step C K s = by (B.FATE step C (holder K))
    where
    O = holder K
    by : {p : Answer × Owner} → B.Fate C O p → fst (marked C K p) ≡ new s → (b : Act) → (act C ≡ b → ⊥)
       → recover step (command (via C) b) (snd (marked C K p)) ≡ (declined (why-not (holds (holder (snd (marked C K p))))) , snd (marked C K p))
    by (B.kept w) e = ⊥-elim (old (last K) e)
      where
      old : (m : Maybe Kept) → recalled C O m w ≡ new s → ⊥
      old nothing ()
      old (just (kept a r)) = go (just-before? (via C) O && same-act a (act C))
        where
        go : (b : Bool) → repeated b r w ≡ new s → ⊥
        go true  ()
        go false ()
    by (B.moved c r H) e b no = turned-down step (command (via C) b) K′ H refl (used-up (via C) O _ 0 H c (cong suc (plus-nought (turn O)))) (λ ()) differs
      where
      K′ = keeper (owner (number O) (suc (turn O)) H) (just (kept (act C) r))
      plus-nought : (n : Nat) → n ≡ n + 0
      plus-nought zero    = refl
      plus-nought (suc n) = cong suc (plus-nought n)
      differs : (a : Act) (s : Said) → last K′ ≡ just (kept a s) → (just-before? (via C) (holder K′) && same-act a b) ≡ false
      differs a s f = go (same-act a b) refl
        where
        act-of : Maybe Kept → Act
        act-of nothing  = a
        act-of (just x) = what x
        go : (d : Bool) → same-act a b ≡ d → (just-before? (via C) (holder K′) && same-act a b) ≡ false
        go true  e = ⊥-elim (no (trans (cong act-of f) (same-act-means a b e)))
        go false e = trans (cong (just-before? (via C) (holder K′) &&_) e) (never _)

  -- As soon as anything else was accepted after C, C is an older replay. One kept answer isn't enough for it.
  OLDER : (step : Step) (C : Command) (K : Keeper) (s : Said) → fst (recover step C K) ≡ new s
        → (Cs : List Command) (k : Nat) → let K′ = snd (recover step C K) in how-many-new (fst (delivered step Cs K′)) ≡ suc k
        → let K″ = snd (delivered step Cs K′) in recover step C K″ ≡ (declined (why-not (holds (holder K″))) , K″)
  OLDER step C K s = by (B.FATE step C (holder K))
    where
    O = holder K
    by : {p : Answer × Owner} → B.Fate C O p → fst (marked C K p) ≡ new s → (Cs : List Command) (k : Nat) → how-many-new (fst (delivered step Cs (snd (marked C K p)))) ≡ suc k
       → recover step C (snd (delivered step Cs (snd (marked C K p)))) ≡ (declined (why-not (holds (holder (snd (delivered step Cs (snd (marked C K p))))))) , snd (delivered step Cs (snd (marked C K p))))
    by (B.kept w) e = ⊥-elim (old (last K) e)
      where
      old : (m : Maybe Kept) → recalled C O m w ≡ new s → ⊥
      old nothing ()
      old (just (kept a r)) = go (just-before? (via C) O && same-act a (act C))
        where
        go : (b : Bool) → repeated b r w ≡ new s → ⊥
        go true  ()
        go false ()
    by (B.moved c r H) e Cs k some = turned (snd (delivered step Cs K′)) at-desk at-turn
      where
      K′ = keeper (owner (number O) (suc (turn O)) H) (just (kept (act C) r))
      agree = ALL-AGREE step Cs K′
      at-desk : number (holder (snd (delivered step Cs K′))) ≡ number O
      at-desk = trans (cong number (snd agree)) (fst (B.turns step Cs (holder K′)))
      at-turn : turn (holder (snd (delivered step Cs K′))) ≡ suc (turn O) + suc k
      at-turn = trans (cong turn (snd agree)) (trans (snd (B.turns step Cs (holder K′))) (cong (suc (turn O) +_) (trans (sym (new-counted (fst agree))) some)))
      turned : (L : Keeper) → number (holder L) ≡ number O → turn (holder L) ≡ suc (turn O) + suc k → recover step C L ≡ (declined (why-not (holds (holder L))) , L)
      turned (keeper (owner .(number O) t J) m) refl f =
        trans (cong (λ b → marked C L (serve-if b step (act C) (holder L))) (used-up (via C) O t (suc k) J c f)) (cong (_, L) (none m))
        where
        L = keeper (owner (number O) t J) m
        none : (m : Maybe Kept) → recalled C (holder L) m (why-not J) ≡ declined (why-not J)
        none nothing           = refl
        none (just (kept a s)) = cong (λ b → repeated (b && same-act a (act C)) s (why-not J)) (long-gone (via C) O t k J c f)

  ----------------------------------------------------------------------
  -- 7. THE HANDLE in an answer, new or not, is the current one. After closing there is none.

  Fits : Said → Owner → Set
  Fits (open-now h)   O = h ≡ current O
  Fits (answered _ h) O = h ≡ current O
  Fits (paused h)     O = h ≡ current O
  Fits closed         O = holds O ≡ over

  Right : Keeper → Set
  Right (keeper O nothing)           = ⊤
  Right (keeper O (just (kept _ s))) = Fits s O

  Good : Response → Owner → Set
  Good (new s)      O = Fits s O
  Good (again s)    O = Fits s O
  Good (declined _) O = ⊤

  HANDLES : (step : Step) (C : Command) (K : Keeper) → Right K → Good (fst (recover step C K)) (holder (snd (recover step C K))) × Right (snd (recover step C K))
  HANDLES step C K r = served (current? (via C) O)
    where
    O = holder K
    Fine : Answer × Owner → Set
    Fine p = Good (fst (marked C K p)) (holder (snd (marked C K p))) × Right (snd (marked C K p))
    twice : {s : Said} {P : Owner} → Fits s P → Fits s P × Fits s P
    twice f = f , f
    kept-one : (m : Maybe Kept) (w : Why) → Right (keeper O m) → Good (recalled C O m w) O
    kept-one nothing           w _ = tt
    kept-one (just (kept a s)) w f = go (just-before? (via C) O && same-act a (act C))
      where
      go : (b : Bool) → Good (repeated b s w) O
      go true  = f
      go false = tt
    old : (w : Why) → Fine (refused w , O)
    old w = kept-one (last K) w r , r
    opening : (d : Code) (m : Maybe (Session d)) → Fine (settled O (met-by m))
    opening d nothing  = old _
    opening d (just S) = refl , refl
    met-with : (a : Act) (H : Holding) → Fine (settled O (meet step a H))
    met-with (open-for d) over        = old _
    met-with (units _)    over        = old _
    met-with pause        over        = old _
    met-with close        over        = old _
    met-with (open-for d) (waiting T) = opening d (opened d T)
    met-with (units _)    (waiting T) = old _
    met-with pause        (waiting T) = old _
    met-with close        (waiting T) = refl , refl
    met-with (open-for _) (in-use S)  = old _
    met-with (units k)    (in-use S)  = refl , refl
    met-with pause        (in-use S)  = refl , refl
    met-with close        (in-use S)  = refl , refl
    served : (b : Bool) → Fine (serve-if b step (act C) O)
    served true  = met-with (act C) (holds O)
    served false = old _

  always-right : (step : Step) (Cs : List Command) (K : Keeper) → Right K → Right (snd (delivered step Cs K))
  always-right step []       K r = r
  always-right step (C ∷ Cs) K r = always-right step Cs _ (snd (HANDLES step C K r))

  ----------------------------------------------------------------------
  -- 8. LOST ANSWERS DON'T MATTER, to a sender who delivers a command again until its answer comes.

  -- However often: the same end, and the same to hear
  insisting : (step : Step) (n : Nat) (C : Command) (K : Keeper) → (heard-as (fst (insisted step n C K)) ≡ heard-as (fst (recover step C K))) × (snd (insisted step n C K) ≡ snd (recover step C K))
  insisting step zero    C K = refl , refl
  insisting step (suc n) C K = trans (fst later) (trans (cong (λ p → heard-as (fst p)) (AGAIN step C K)) (same (fst (recover step C K)))) , trans (snd later) (cong snd (AGAIN step C K))
    where
    later = insisting step n C (snd (recover step C K))
    same : (r : Response) → heard-as (echo r) ≡ heard-as r
    same (new _)      = refl
    same (again _)    = refl
    same (declined _) = refl

  -- A client on a line that loses answers ends like the same client on a good line.
  LOSSY : {X : Set} (u : X → Answer → X) (use : X → Answer → (X → X × Keeper) → X × Keeper) → ((x : X) (r : Answer) (k : X → X × Keeper) → use x r k ≡ k (u x r))
        → (lost : Nat → Nat) (step : Step) (i j : Nat) (P : Client) (x : X) (K : Keeper) → talk-over use lost step i P x K ≡ talk-over use (λ _ → 0) step j P x K
  LOSSY u use law lost step i j enough     x K = refl
  LOSSY u use law lost step i j (send C f) x K = by (insisted step (lost i) C K) (recover step C K) (fst (insisting step (lost i) C K)) (snd (insisting step (lost i) C K))
    where
    by : (p q : Response × Keeper) → heard-as (fst p) ≡ heard-as (fst q) → snd p ≡ snd q
       → use x (heard-as (fst p)) (λ x → talk-over use lost step (suc i) (f (heard-as (fst p))) x (snd p)) ≡ use x (heard-as (fst q)) (λ x → talk-over use (λ _ → 0) step (suc j) (f (heard-as (fst q))) x (snd q))
    by (r , L) (r′ , .L) e refl = trans (law x (heard-as r) _)
      (trans (cong (λ a → talk-over use lost step (suc i) (f a) (u x a) L) e)
        (trans (LOSSY u use law lost step (suc i) (suc j) (f (heard-as r′)) (u x (heard-as r′)) L) (sym (law x (heard-as r′) _))))
