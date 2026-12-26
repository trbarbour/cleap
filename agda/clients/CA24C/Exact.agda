{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24C, CA23C's result across CA11J's two stores. Let x be a session of one store and
-- y one of the same or the other, from any two searches whose answers have one type.
--
--   `alike`       the same notes for q transitions: no caller with that budget sees a
--                 difference, however it asks, decides or pays;
--   `told-apart`  the converse, by one fixed list of requests;
--   `search-difference`  no difference within q, or the least budget that shows one. Then a
--                 single request shows it, for as many answers as transitions, and with
--                 less no number of requests does;
--   `same-place`  after two histories of one search the notes agree for every q exactly if
--                 both histories made as many transitions.
--
-- Nothing is asked of the sessions: CA24C.Twins gives each one a session of the list.
module CA24C.Exact where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst; Discrete)
open import Kics.Runtime
open import Agda.Builtin.Nat using () renaming (_-_ to _∸_)
open import CA11F.Machine using (item)
open import CA14G.Machine using (module Keep)
open import CA11J.Rounds
open import CA11J.RoundsStores hiding (serve-on)
open import CA11J.RoundsStoresCertified using (Alike; more-alike; state-alike; serve-alike; opened-alike-in)
open import CA11J.RoundsCounted using (ReplyIn; reply-in; uncounted-in; transitions-in; more-counted-in)
open import CA13D.Arithmetic using (_-_)
open import CA17D.Same using (_≈ˢ_; alikeˢ; alike; advance-alike; opened-alike)
open import CA19J.Runs using (stepped; used-by; quotas; serve-is; spent)
open import CA20I.Counting using (more-counted; ask-counted; Stopped; _with-unspent_; unspent; transitions; counted-from)
open import CA20I.Exact using (same-count)
open import CA20J.Checkpoint using (to-the-last)
open import CA21A.Counting using (more-countedᶜ; ask-countedᶜ; Stoppedᶜ; _with-restᶜ_; restᶜ; counted-fromᶜ)
open import CA21A.Exact using (same-reply-in; same-count-in)
open import CA23C.Trace
open import CA23C.Exact as Listed using ()
open import CA24C.Observed
open import CA24C.Twins using (twin; twin-alike)
import CA17D.Machine as C

private variable
  A : Set

------------------------------------------------------------------------
-- One counted request, on a store and on the list beside it

private
  rest-alike : (k q : Nat) (s : C.Search A) (r : Keep.Search A) → s ≈ˢ r → restᶜ (ask-countedᶜ k q s) ≡ unspent (ask-counted k q r)
  rest-alike zero    q       s r e = refl
  rest-alike (suc k) zero    s r e = refl
  rest-alike (suc k) (suc q) (C.search′ g (C.state vs [] [])) (Keep.search′ .g (Keep.state .vs [] [])) (alikeˢ refl (alike refl _ _)) = refl
  rest-alike (suc k) (suc q) (C.search′ g (C.state vs [] ws@(_ ∷ _))) (Keep.search′ .g (Keep.state .vs [] us@(_ ∷ _))) (alikeˢ refl (alike refl p w)) =
    rest-alike (suc k) q _ _ (alikeˢ refl (alike refl (opened-alike g ws us w [] [] tt) tt))
  rest-alike (suc k) (suc q) (C.search′ g (C.state vs (C.item n τ t ∷ p) ws)) (Keep.search′ .g (Keep.state .vs (item .n δ .t ∷ h) us)) (alikeˢ refl (alike refl (refl , a , refl , e) w)) =
    rest-alike (Keep.still t k) q _ _ (alikeˢ refl (advance-alike vs ws us w n τ δ a t p h e))
  rest-alike (suc k) (suc q) (C.search′ _ (C.state _ [] []))      (Keep.search′ _ (Keep.state _ [] (_ ∷ _))) (alikeˢ _ (alike _ _ ()))
  rest-alike (suc k) (suc q) (C.search′ _ (C.state _ [] (_ ∷ _))) (Keep.search′ _ (Keep.state _ [] []))      (alikeˢ _ (alike _ _ ()))
  rest-alike (suc k) (suc q) (C.search′ _ (C.state _ [] _))       (Keep.search′ _ (Keep.state _ (_ ∷ _) _))  (alikeˢ _ (alike _ () _))
  rest-alike (suc k) (suc q) (C.search′ _ (C.state _ (_ ∷ _) _))  (Keep.search′ _ (Keep.state _ [] _))       (alikeˢ _ (alike _ () _))

  opaque
    unfolding more-countedᶜ more-counted

    count-alikeᶜ : (k q : Nat) (x : Sessionᶜ A) (y : Session A) → Alike compressed x y → transitions-in (more-countedᶜ (k answers-within q) x) ≡ transitions (more-counted (k answers-within q) y)
    count-alikeᶜ k q x@(sessionᶜ _ _) y@(session _ _) (p , w) = cong (q ∸_) (rest-alike k q (resumedᶜ x) (resumed y) (alikeˢ refl (alike refl p w)))

  count-alike : (h : Keeping) (r : Request) (x : SessionIn h A) (y : Session A) → Alike h x y → transitions-in (more-counted-in h r x) ≡ used-by r y
  count-alike list       r                    x .x refl = same-count-in list r x
  count-alike compressed r@(k answers-within q) x y  e    = trans (count-alikeᶜ k q x y e) (same-count r y)

  -- The reply on a store has the list's answers and cost, and leaves a session beside the list's.
  data Beside (h : Keeping) {A : Set} (r : Request) (y : Session A) : ReplyIn h A → Set where
    beside : {x′ : SessionIn h A} → Alike h x′ (snd (more r y)) → Beside h r y (reply-in (fst (more r y)) x′ (used-by r y))

  one-reply : (h : Keeping) (r : Request) (x : SessionIn h A) (y : Session A) → Alike h x y → Beside h r y (more-counted-in h r x)
  one-reply {A = A} h r x y e = by (more-counted-in h r x) (same-reply-in h r x) (count-alike h r x y e)
    where
    by : (m : ReplyIn h A) → uncounted-in m ≡ more-in h r x → transitions-in m ≡ used-by r y → Beside h r y m
    by (reply-in vs z .(used-by r y)) s refl = to vs z (trans (cong fst s) (fst (more-alike h r x y e))) (subst (λ m → Alike h (snd m) (snd (more r y))) (sym s) (snd (more-alike h r x y e)))
      where
      to : (vs : List A) (z : SessionIn h A) → vs ≡ fst (more r y) → Alike h z (snd (more r y)) → Beside h r y (reply-in vs z (used-by r y))
      to .(fst (more r y)) z refl a = beside a

------------------------------------------------------------------------
-- What a caller sees of a session is what it sees of the list's beside it

notes-alike : (h : Keeping) (q : Nat) (x : SessionIn h A) (y : Session A) → Alike h x y → notes h q x ≡ trace q y
notes-alike {A = A} h q x y e = trans (cong (λ st → notes-if h st q x) (state-alike h x y e)) (by (state-of y) q)
  where
  by : (st : Status) (q : Nat) → notes-if h st q x ≡ told st q y
  by exhausted q       = refl
  by cut       zero    = refl
  by cut       (suc q) = trans (on (more-in h (1 answers-within 1) x) (more (1 answers-within 1) y) (more-alike h (1 answers-within 1) x y e))
      (cong (λ m → add (fst m) (trace q (snd m))) (to-the-last 1 1 y tt))
    where
    on : (m : List A × SessionIn h A) (n : List A × Session A) → (fst m ≡ fst n) × Alike h (snd m) (snd n) → add (fst m) (notes h q (snd m)) ≡ add (fst n) (trace q (snd n))
    on (vs , x′) (.vs , y′) (refl , a) = cong (add vs) (notes-alike h q x′ y′ a)

replies-alike : (h : Keeping) (rs : List Request) (x : SessionIn h A) (y : Session A) → Alike h x y → replies-in h rs x ≡ replies rs y
replies-alike h []       x y e = refl
replies-alike {A = A} h (r ∷ rs) x y e = on (more-in h r x) (more r y) (more-alike h r x y e)
  where
  on : (m : List A × SessionIn h A) (n : List A × Session A) → (fst m ≡ fst n) × Alike h (snd m) (snd n)
     → _≡_ {A = List (Shown A)} ((fst m , state-in h (snd m)) ∷ replies-in h rs (snd m)) ((fst n , state-of (snd n)) ∷ replies rs (snd n))
  on (vs , x′) (.vs , y′) (refl , a) = trans (cong (λ st → (vs , st) ∷ replies-in h rs x′) (state-alike h x′ y′ a)) (cong ((vs , state-of y′) ∷_) (replies-alike h rs x′ y′ a))

watched-alike : (h : Keeping) (c : Charge) (b : Nat) (P : Plan A) (x : SessionIn h A) (y : Session A) → Alike h x y → watched-in h c b P x ≡ watched c b P y
watched-alike h c b stop                             x y e = refl
watched-alike {A = A} h c b (asks (k answers-within w) next) x y e = by (one-reply h r x y e)
  where
  v = least w b
  r = k answers-within v
  u = used-by r y
  go : ReplyIn h A → List (Reply A)
  go (reply-in vs z m) = reply vs (state-in h z) m ∷ watched-in h c (b - c v m) (next (reply vs (state-in h z) m)) z
  by : {m : ReplyIn h A} → Beside h r y m → go m ≡ reply (fst (more r y)) (state-of (snd (more r y))) u ∷ watched c (b - c v u) (next (reply (fst (more r y)) (state-of (snd (more r y))) u)) (snd (more r y))
  by (beside {x′} a) = trans (cong (λ st → reply (fst (more r y)) st u ∷ watched-in h c (b - c v u) (next (reply (fst (more r y)) st u)) x′) (state-alike h x′ (snd (more r y)) a))
    (cong (reply (fst (more r y)) (state-of (snd (more r y))) u ∷_) (watched-alike h c (b - c v u) (next _) x′ (snd (more r y)) a))

------------------------------------------------------------------------
-- One request for as many answers as transitions

private
  -- Notes of q transitions, or of the whole search.
  Fits : Nat → Trace A → Set
  Fits q       ended        = ⊤
  Fits zero    going        = ⊤
  Fits (suc q) going        = ⊥
  Fits zero    (silent _)   = ⊥
  Fits zero    (yields _ _) = ⊥
  Fits (suc q) (silent t)   = Fits q t
  Fits (suc q) (yields _ t) = Fits q t

  trace-fits : (q : Nat) (x : Session A) → Fits q (trace q x)
  trace-fits q x = by (state-of x) q
    where
    added : (q : Nat) (vs : List _) (t : Trace _) → Fits q t → Fits (suc q) (add vs t)
    added q []       t f = f
    added q (v ∷ vs) t f = f
    by : (st : Status) (q : Nat) → Fits q (told st q x)
    by exhausted q       = tt
    by cut       zero    = tt
    by cut       (suc q) = added q (fst (stepped 1 x)) (trace q (snd (stepped 1 x))) (trace-fits q (snd (stepped 1 x)))

  seen-in : Read A → Shown A
  seen-in r = found r , shows (rest r)

  -- The quota or the end stops it, and never the number of answers.
  read-page : (k q : Nat) (t : Trace A) → q ≤ k → Fits q t → seen-in (read k q t) ≡ page-of t
  read-page zero    zero    ended        p f = refl
  read-page zero    zero    going        p f = refl
  read-page (suc k) zero    ended        p f = refl
  read-page (suc k) zero    going        p f = refl
  read-page (suc k) (suc q) ended        p f = refl
  read-page (suc k) (suc q) (silent t)   p f = read-page (suc k) q t (≤-suc q k p) f
  read-page (suc k) (suc q) (yields v t) p f = cong (λ s → (v ∷ fst s) , snd s) (read-page k q t p f)

  page-is : (q : Nat) (x : Session A) → replies ((q answers-within q) ∷ []) x ≡ page-of (trace q x) ∷ []
  page-is q x = trans (Listed.replies-are q ((q answers-within q) ∷ []) x (subst (_≤ q) (sym (+0 q)) (≤-refl q))) (cong (_∷ []) (read-page q q (trace q x) (≤-refl q) (trace-fits q x)))
    where
    +0 : (m : Nat) → m + zero ≡ m
    +0 zero    = refl
    +0 (suc m) = cong suc (+0 m)

  -- The same up to the last transition.
  Before : Nat → Trace A → Trace A → Set
  Before zero    t u = ⊤
  Before (suc q) t u = up-to q t ≡ up-to q u

  behind : Trace A → Trace A
  behind (silent t)   = t
  behind (yields _ t) = t
  behind t            = t

  quiet? : Trace A → Status → Status → Status
  quiet? (silent _) a b = a
  quiet? _          a b = b

  over? : Trace A → Status → Status → Status
  over? ended a b = a
  over? _     a b = b

  differ : {B : Set} → exhausted ≡ cut → B
  differ ()

  tail : List A → List A
  tail []       = []
  tail (_ ∷ vs) = vs

  head-is : {v w : A} {vs ws : List A} → v ∷ vs ≡ w ∷ ws → v ≡ w
  head-is {v = v} e = cong (λ { [] → v ; (x ∷ _) → x }) e

  -- Then the page shows the last one: a longer list, another last answer, or the status.
  last-one : (q : Nat) (t u : Trace A) → Fits q t → Fits q u → Before q t u → page-of t ≡ page-of u → t ≡ u
  last-one zero    ended        ended        f g b e = refl
  last-one zero    ended        going        f g b e = differ (cong snd e)
  last-one zero    going        ended        f g b e = differ (sym (cong snd e))
  last-one zero    going        going        f g b e = refl
  last-one (suc q) ended        ended        f g b e = refl
  last-one (suc q) ended        (silent u)   f g b e = differ (trans (cong (λ t → over? t exhausted cut) (trans (sym (at-end q)) b)) (not-over q u))
    where
    at-end : (q : Nat) → up-to q (ended {A}) ≡ ended
    at-end zero    = refl
    at-end (suc q) = refl
    not-over : (q : Nat) (u : Trace A) → over? (up-to q (silent u)) exhausted cut ≡ cut
    not-over zero    u = refl
    not-over (suc q) u = refl
  last-one (suc q) ended        (yields w u) f g b ()
  last-one (suc q) (silent t)   ended        f g b e = sym (last-one (suc q) ended (silent t) g f (sym b) (sym e))
  last-one (suc q) (yields v t) ended        f g b ()
  last-one (suc q) (silent t)   (silent u)   f g b e = cong silent (last-one q t u f g (inner q b) e)
    where
    inner : (q : Nat) → up-to q (silent t) ≡ up-to q (silent u) → Before q t u
    inner zero    b = tt
    inner (suc q) b = cong behind b
  last-one (suc q) (yields v t) (yields w u) f g b e = pair (head-is (cong fst e)) (last-one q t u f g (inner q b) (cong (λ s → tail (fst s) , snd s) e))
    where
    pair : v ≡ w → t ≡ u → yields v t ≡ yields w u
    pair refl refl = refl
    inner : (q : Nat) → up-to q (yields v t) ≡ up-to q (yields w u) → Before q t u
    inner zero    b = tt
    inner (suc q) b = cong behind b
  last-one (suc zero)    (silent ended) (yields w u) f g b ()
  last-one (suc zero)    (silent going) (yields w u) f g b ()
  last-one (suc (suc q)) (silent t)   (yields w u) f g b e = differ (cong (λ t → quiet? t exhausted cut) b)
  last-one (suc zero)    (yields v t) (silent ended) f g b ()
  last-one (suc zero)    (yields v t) (silent going) f g b ()
  last-one (suc (suc q)) (yields v t) (silent u)   f g b e = differ (sym (cong (λ t → quiet? t exhausted cut) b))

  the-one : {a b : Shown A} → a ∷ [] ≡ b ∷ [] → a ≡ b
  the-one {a = a} e = cong (λ { [] → a ; (x ∷ _) → x }) e

------------------------------------------------------------------------
-- Any session of one store, and any of the same or the other

module _ (h h′ : Keeping) (x : SessionIn h A) (y : SessionIn h′ A) where

  private
    x₁ = twin h x
    y₁ = twin h′ y
    a₁ = twin-alike h x
    b₁ = twin-alike h′ y

  -- The same notes for q transitions: no caller with that budget sees a difference.
  no-difference : (q : Nat) → notes h q x ≡ notes h′ q y → (c : Charge) → Fair c → (P : Plan A) → watched-in h c q P x ≡ watched-in h′ c q P y
  no-difference q e c f P = trans (watched-alike h c q P x x₁ a₁) (trans (Listed.alike q x₁ y₁ (trans (sym (notes-alike h q x x₁ a₁)) (trans e (notes-alike h′ q y y₁ b₁))) c f P) (sym (watched-alike h′ c q P y y₁ b₁)))

  no-difference-lists : (q : Nat) → notes h q x ≡ notes h′ q y → (rs : List Request) → quotas rs ≤ q → replies-in h rs x ≡ replies-in h′ rs y
  no-difference-lists q e rs p = trans (replies-alike h rs x x₁ a₁) (trans (Listed.alike-lists q x₁ y₁ (trans (sym (notes-alike h q x x₁ a₁)) (trans e (notes-alike h′ q y y₁ b₁))) rs p) (sym (replies-alike h′ rs y y₁ b₁)))

  -- The same replies to one list, a look and then one transition at a time: the same notes.
  told-apart : (q : Nat) → replies-in h (steps q) x ≡ replies-in h′ (steps q) y → notes h q x ≡ notes h′ q y
  told-apart q e = trans (notes-alike h q x x₁ a₁) (trans (Listed.told-apart q x₁ y₁ (trans (sym (replies-alike h (steps q) x x₁ a₁)) (trans e (replies-alike h′ (steps q) y y₁ b₁)))) (sym (notes-alike h′ q y y₁ b₁)))

  -- The budget j shows a difference, with one request. With less, no caller sees any,
  -- however many requests it makes.
  record First-difference (q : Nat) : Set where
    field
      budget   : Nat
      within   : budget ≤ q
      one-page : replies-in h ((budget answers-within budget) ∷ []) x ≡ replies-in h′ ((budget answers-within budget) ∷ []) y → ⊥
      none-with-less : (i : Nat) → suc i ≤ budget → (c : Charge) → Fair c → (P : Plan A) → watched-in h c i P x ≡ watched-in h′ c i P y

  search-difference : Discrete A → (q : Nat) → (notes h q x ≡ notes h′ q y) ⊎ First-difference q
  search-difference d q = by (Listed.search-difference d q x₁ y₁)
    where
    by : (trace q x₁ ≡ trace q y₁) ⊎ Listed.First-difference q x₁ y₁ → (notes h q x ≡ notes h′ q y) ⊎ First-difference q
    by (inl e) = inl (trans (notes-alike h q x x₁ a₁) (trans e (sym (notes-alike h′ q y y₁ b₁))))
    by (inr (j , (p , (n , before)))) = inr record
      { budget = j ; within = p
      ; one-page = λ e → n (Listed.alike-lists j x₁ y₁ (last-one j (trace j x₁) (trace j y₁) (trace-fits j x₁) (trace-fits j y₁) (up-to-last j before)
          (the-one (trans (sym (page-is j x₁)) (trans (sym (replies-alike h _ x x₁ a₁)) (trans e (trans (replies-alike h′ _ y y₁ b₁) (page-is j y₁))))))) (steps j) (subst (_≤ j) (sym (Listed.steps-cost j)) (≤-refl j)))
      ; none-with-less = λ i l c f P → trans (watched-alike h c i P x x₁ a₁) (trans (Listed.alike i x₁ y₁ (earlier i j before l) c f P) (sym (watched-alike h′ c i P y y₁ b₁)))
      }
      where
      Earlier : Nat → Set
      Earlier j = (i : Nat) → suc i ≤ j → (rs : List Request) → quotas rs ≤ i → replies rs x₁ ≡ replies rs y₁
      earlier : (i j : Nat) → Earlier j → suc i ≤ j → trace i x₁ ≡ trace i y₁
      earlier i j before l = Listed.told-apart i x₁ y₁ (before i l (steps i) (subst (_≤ i) (sym (Listed.steps-cost i)) (≤-refl i)))
      up-to-last : (j : Nat) → Earlier j → Before j (trace j x₁) (trace j y₁)
      up-to-last zero    before = tt
      up-to-last (suc i) before = trans (Listed.up-to-is i (suc i) x₁ (≤-suc i i (≤-refl i))) (trans (earlier i (suc i) before (≤-refl i)) (sym (Listed.up-to-is i (suc i) y₁ (≤-suc i i (≤-refl i)))))

------------------------------------------------------------------------
-- One search, two histories, each on a store of its own

module _ (first : Nat) (t : Tree A) (h h′ : Keeping) (rs rs′ : List Request) where

  private
    x₀ = by-rounds first t

    after : (h : Keeping) → List Request → SessionIn h A
    after h rs = snd (serve-in h rs (by-rounds-in h first t))

    after-alike : (h : Keeping) (rs : List Request) → Alike h (after h rs) (snd (serve rs x₀))
    after-alike h rs = snd (serve-alike h rs _ _ (opened-alike-in h first t))

  same-place : spent rs x₀ ≡ spent rs′ x₀ → (q : Nat) → notes h q (after h rs) ≡ notes h′ q (after h′ rs′)
  same-place e q = trans (notes-alike h q _ _ (after-alike h rs)) (trans (cong (trace q) (trans (cong snd (serve-is rs x₀)) (trans (cong (λ T → snd (stepped T x₀)) e) (sym (cong snd (serve-is rs′ x₀))))))
    (sym (notes-alike h′ q _ _ (after-alike h′ rs′))))

  same-number : ((q : Nat) → notes h q (after h rs) ≡ notes h′ q (after h′ rs′)) → spent rs x₀ ≡ spent rs′ x₀
  same-number e = Listed.same-number first t rs rs′ λ q → trans (sym (notes-alike h q _ _ (after-alike h rs))) (trans (e q) (notes-alike h′ q _ _ (after-alike h′ rs′)))
