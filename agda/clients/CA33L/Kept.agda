{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33L, what stays true after each command of any history. The pool is as sound as
-- CA31L's and within the budget (`within`), and what is told is what CA31L tells, at any two
-- budgets (`as-in-CA31L`). Each wish that is remembered is about a version that its session
-- still has, and there are at most as many as sessions (`remembered`). When a version is given
-- back, the charge gets less, each session that had it wished so, and whoever has another
-- version keeps it (`Settled`). When the last session goes that keeps a version, what the
-- others still wish is given back at once (`last-one-goes`). With no sibling, a clear leaves
-- the same pool as CA32L's (`as-thrifty`).
--
-- The smaller index is handed out in place. The proof takes it for CA32L's clear in a pool in
-- which the first holder of the version stands once more, in front.
module CA33L.Kept where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_ ; _==_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (more)
open import CA14C.Program using (map)
open import CA14C.Project using () renaming (size to length)
open import CA28Q.Bounded using (Bounded ; evict)
open import CA29I.Fresh using (All ; map-found ; map-length ; Account ; account ; Seen ; seen ; expected ; expected-of ; clear-in ; Named ; taken-named)
open import CA29I.Pool using (among)
open import CA30K.Pool using (Question ; Live ; live ; taken ; Tagged ; tagged ; charge-of ; charge ; adds-to ; if-first ; referred ; is ; Keeping ; stays ; grows ; Command ; open-new ; fork ; lookup ; release ; clear)
open import CA30K.Charge using (==-self ; Alike ; Coherent ; Kept ; kept)
open import CA30K.Fresh using (entry ; entries-of ; taken-map)
open import CA31L.Kept as Before using (Found ; bare-found ; taken-bare ; Akin ; akin ; akin-flip ; Pairs ; Sound ; sound ; none-sound ; Asking ; asking ; Asks ; asking-sound ; found-asking ; module Longer ; Replies ; told-sound)
open import CA32L.Kept using (only-those-named ; back-sound)
open import CA32L.Thrift using (Clearing ; left ; frees ; clearing ; clearing-if ; keepers ; keeps ; given-back ; act ; together)
open import CA33L.Wishes
open import CA33L.Bound

private variable
  A E : Set

private
  two : {X Y Z : Set} (f : X → Y → Z) {a a′ : X} {b b′ : Y} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
  two f refl refl = refl

------------------------------------------------------------------------
-- 1. The first holder of a version, once more in front

holder-has : (j : Nat) (all : List (Member A)) (M : Member A) → holder j all ≡ just M → (M ∈ all) × (entry-of M ≡ just j)
holder-has {A} j (U ∷ Us) M h = by (entry-of U) refl h
  where
  Goal = (M ∈ (U ∷ Us)) × (entry-of M ≡ just j)
  later : holder j Us ≡ just M → Goal
  later h = inr (fst (holder-has j Us M h)) , snd (holder-has j Us M h)
  by : (e : Maybe Nat) → entry-of U ≡ e → holder-if (is j e) U (holder j Us) ≡ just M → Goal
  by nothing  e h = later h
  by (just i) e h = go (j == i) refl h
    where
    the-one : Maybe (Member A) → Member A
    the-one nothing  = U
    the-one (just V) = V
    go : (b : Bool) → (j == i) ≡ b → holder-if b U (holder j Us) ≡ just M → Goal
    go false _ h = later h
    go true  d h = inl (cong the-one h) , trans (cong entry-of (sym (cong the-one h))) (trans e (cong just (sym (CA30K.Charge.==-reads j i d))))

private
  one-of : {P : E → Set} {x : E} (xs : List E) → x ∈ xs → All P xs → P x
  one-of {P = P} (y ∷ ys) (inl e) (h , _)  = subst P e h
  one-of (y ∷ ys) (inr i) (_ , hs) = one-of ys i hs

  -- What holds between any two holds between one of them and all.
  one-to-all : {R : E → E → Set} → ((x : E) → R x x) → ((x y : E) → R x y → R y x) → {x : E} (xs : List E) → x ∈ xs → Pairs R xs → All (R x) xs
  one-to-all {R = R} same flip (y ∷ ys) (inl e) (h , hs) = subst (λ z → R z y) e (same y) , subst (λ z → All (R z) ys) e h
  one-to-all same flip {x} (y ∷ ys) (inr i) (h , hs) = flip y x (one-of ys i h) , one-to-all same flip ys i hs

  all-in : {F : Set} {P : F → Set} (g : E → F) (xs : List E) → All P (map g xs) → All (λ x → P (g x)) xs
  all-in g []       h        = tt
  all-in g (x ∷ xs) (h , hs) = h , all-in g xs hs

  coherent-pairs : (Ms : List (Member A)) → Coherent (bare Ms) → Pairs (λ M U → Alike (Member.session M) (Member.session U)) Ms
  coherent-pairs []       h        = tt
  coherent-pairs (M ∷ Ms) (h , hs) = all-in Member.session Ms h , coherent-pairs Ms hs

  referred-in : (j : Nat) (M : Member A) (Us : List (Member A)) → M ∈ Us → entry-of M ≡ just j → referred j (bare Us) ≡ true
  referred-in j M (U ∷ Us) (inl e) h = cong (_|| referred j (bare Us)) (trans (cong (λ V → is j (entry-of V)) e) (trans (cong (is j) h) (==-self j)))
  referred-in j M (U ∷ Us) (inr i) h = trans (cong (is j (entry-of U) ||_) (referred-in j M Us i h)) (or-true (is j (entry-of U)))
    where
    or-true : (b : Bool) → (b || true) ≡ true
    or-true true  = refl
    or-true false = refl

  -- Who is there already costs nothing.
  no-charge : (j : Nat) (M : Member A) (all : List (Member A)) → M ∈ all → entry-of M ≡ just j → charge (bare (M ∷ all)) ≡ charge (bare all)
  no-charge j M all i h = trans (cong (λ e → adds-to e (charge-of (Member.session M)) (bare all) + charge (bare all)) h) (cong (λ b → if-first b (charge-of (Member.session M)) + charge (bare all)) (referred-in j M all i h))

once-more : (s b x i j : Nat) (all : List (Member A)) (M : Member A) → Sound s b (commons s b x i all) → holder j all ≡ just M → Asking (suc s) b x i M all
once-more s b x i j all M (sound (kept _ f c e l) g k w) h = asking (one-of all i′ fs , fs) (one-to-all (λ _ _ _ _ → refl) (λ _ _ r n a d → sym (r n d a)) all i′ cs , cs)
  (subst (_≤ b) (sym (no-charge j M all i′ (snd (holder-has j all M h)))) e) (subst (_≤ s) (map-length Member.session all) l) (one-of all i′ gs , gs)
  (one-to-all (λ _ → akin (λ _ → refl) (λ _ _ _ → refl)) akin-flip all i′ k , k) (one-of all i′ w , w)
  where
  i′ = fst (holder-has j all M h)
  fs = all-in Member.session all f
  gs = all-in Member.session all g
  cs = coherent-pairs all c

private
  -- Without the one in front
  without-first : (s b x i : Nat) (U : Member A) (Us : List (Member A)) → length Us ≤ s → Sound (suc s) b (commons (suc s) b x i (U ∷ Us)) → Sound s b (commons s b x i Us)
  without-first s b x i U Us l (sound (kept _ (_ , f) (_ , c) e _) (_ , g) (_ , k) (_ , w)) =
    sound (kept (refl , refl) f c (≤-trans (charge (bare Us)) (charge (bare (U ∷ Us))) b (tail-less U Us) e) (subst (_≤ s) (sym (map-length Member.session Us)) l)) g k w
    where
    tail-less : (U : Member _) (Us : List (Member _)) → charge (bare Us) ≤ charge (bare (U ∷ Us))
    tail-less U Us = more (adds-to (entry-of U) (charge-of (Member.session U)) (bare Us)) (charge (bare Us))

------------------------------------------------------------------------
-- 2. A version is given back, or nothing changes.

-- Whoever has another version keeps it.
Others-same : (j : Nat) (g : Member A → Member A) → Set
Others-same j g = (U : Member _) (k : Nat) → entry-of U ≡ just k → (j == k) ≡ false → g U ≡ U

record Given-back (ws : List Wish) (j : Nat) (P : Commons A) (W : Wishing A) : Set where
  constructor gone
  open Commons P
  field
    less     : suc (charge (bare (Commons.members (Wishing.pool W)))) ≤ charge (bare members)
    part     : List Bool
    by-all   : agreed j ws ≡ just part
    asked    : All (λ U → entry-of U ≡ just j → Wished (called U) j part ws) members
    change   : Member A → Member A
    changed  : Commons.members (Wishing.pool W) ≡ map change members
    spared   : Others-same j change
    forgets  : Wishing.wishes W ≡ beyond j ws

record Settled (s b : Nat) (ws : List Wish) (j : Nat) (P : Commons A) (W : Wishing A) : Set where
  constructor settled
  field
    still-sound : Sound s b (Wishing.pool W)
    same-names  : entries-of (as-pool (Wishing.pool W)) ≡ entries-of (as-pool P)
    still-bound : Bound (Wishing.wishes W) (Commons.members (Wishing.pool W))
    outcome     : (W ≡ wishing ws P) ⊎ Given-back ws j P W

private
  zero-of : (k u u′ : Nat) → clearing k u u′ ≡ frees → k ≡ 0
  zero-of zero    u u′ e = refl
  zero-of (suc _) u u′ ()

module _ {A : Set} (s b x i : Nat) (ws : List Wish) (j : Nat) (all : List (Member A)) where

  private
    P : Commons A
    P = commons s b x i all

  unsettled : Sound s b P → Bound ws all → Settled s b ws j P (wishing ws P)
  unsettled Z B = settled Z refl B (inl refl)

  -- The clear itself, once it is known to be made
  freed : (ds : List Bool) (n : Nat) (q : Question A) (S : Bounded A (Question.width q)) (e : Maybe Nat) (f : Nat) → Sound s b P → Bound ws all
        → holder j all ≡ just (member (tagged (live n q S) e) f) → agreed j ws ≡ just ds
        → clearing (keepers (askers j ws) j all) (Bounded.used S) (Bounded.used (evict ds S)) ≡ frees
        → Settled s b ws j P (settled-as ws j frees q (evict ds S) f P)
  freed ds n q S e f Z B h a c with snd (holder-has j all _ h)
  ... | refl = settled sound-now (cong (account s x) (cong rest-of (snd (fst (snd was))))) (fewer (λ w → j == Wish.version w) (λ w d → holds-map (Wish.who w) (Wish.version w) g (λ U → untouched f (just j) q S′ i (Wish.version w) d U) all) B)
      (inr (gone less-now ds a (all-map (λ U m r → asker-wished (called U) j ds ws (agreed-inside j ws ds a) (m r)) all (only-those-named (askers j ws) j all (zero-of _ _ _ c))) g refl (λ U k r d → untouched f (just j) q S′ i k d U r) refl))
    where
    S′ = evict ds S
    g  = given f (just j) q S′ i
    was = back-sound (suc s) b x i (askers j ws) ds n q S j f all (once-more s b x i j all _ Z h) frees c
    M U : Member A
    M = member (tagged (live n q S) (just j)) f
    U = member (tagged (live n q S′) (just i)) f
    few : length (map g all) ≤ s
    few = subst (_≤ s) (trans (map-length Member.session all) (sym (map-length g all))) (Kept.few (Sound.as-one Z))
    sound-now : Sound s b (commons s b x (suc i) (map g all))
    sound-now = without-first s b x (suc i) U (map g all) few (fst was)
    rest-of : Account A → List (Nat × Question A)
    rest-of (account _ _ [])       = []
    rest-of (account _ _ (_ ∷ es)) = es
    tail-less : charge (bare (map g all)) ≤ charge (bare (U ∷ map g all))
    tail-less = more (adds-to (just i) (Bounded.used S′) (bare (map g all))) (charge (bare (map g all)))
    less-now : suc (charge (bare (map g all))) ≤ charge (bare all)
    less-now = by (snd (snd was))
      where
      by : (commons (suc s) b x (suc i) (U ∷ map g all) ≡ commons (suc s) b x i (M ∷ all)) ⊎ (suc (charge (bare (U ∷ map g all))) ≤ charge (bare (M ∷ all))) → suc (charge (bare (map g all))) ≤ charge (bare all)
      by (inl r) = ⊥-is (CA13D.Arithmetic.never i (subst (_≤ i) (sym (cong Commons.fresh-id r)) (Kics.Runtime.≤-refl i)))
        where
        ⊥-is : {X : Set} → ⊥ → X
        ⊥-is ()
      by (inr l) = subst (suc (charge (bare (map g all))) ≤_) (no-charge j M all (fst (holder-has j all M h)) refl) (≤-trans (suc (charge (bare (map g all)))) (suc (charge (bare (U ∷ map g all)))) (charge (bare (M ∷ all))) tail-less l)

  settle-sound : Sound s b P → Bound ws all → Settled s b ws j P (settle ws j P)
  settle-sound Z B = found (holder j all) refl
    where
    found : (r : Maybe (Member A)) → holder j all ≡ r → Settled s b ws j P (settled-for ws j r P)
    found nothing                                 _ = unsettled Z B
    found (just (member (tagged (live n q S) e) f)) h = part-of (agreed j ws) refl
      where
      part-of : (r : Maybe (List Bool)) → agreed j ws ≡ r → Settled s b ws j P (settled-by ws j r (member (tagged (live n q S) e) f) P)
      part-of nothing   _ = unsettled Z B
      part-of (just ds) a = by (clearing (keepers (askers j ws) j all) (Bounded.used S) (Bounded.used (evict ds S))) refl
        where
        by : (c : Clearing) → clearing (keepers (askers j ws) j all) (Bounded.used S) (Bounded.used (evict ds S)) ≡ c → Settled s b ws j P (settled-as ws j c q (evict ds S) f P)
        by left  _ = unsettled Z B
        by frees c = freed ds n q S e f Z B h a c

------------------------------------------------------------------------
-- 3. One command

record Fine-state (s b : Nat) (W : Wishing A) : Set where
  constructor fine-state
  field
    pool-sound : Sound s b (Wishing.pool W)
    all-bound  : Bound (Wishing.wishes W) (Commons.members (Wishing.pool W))

fine-none : (s b : Nat) → Fine-state {A} s b (no-wishes s b)
fine-none s b = fine-state (none-sound s b) (bound tt tt)

-- What is told, and the names and requests that are left, are the account's.
Says : Seen A × Account A → Answer A → Set
Says e (o , W) = (seen o ≡ fst e) × (entries-of (as-pool (Wishing.pool W)) ≡ snd e)

Is-named : Nat → Found A → Set
Is-named n nothing        = ⊤
Is-named n (just (M , _)) = (n == called M) ≡ true

found-named : (n : Nat) (all : List (Member A)) → Is-named n (taken called n all)
found-named n all = by (taken called n all) (taken-named called n all)
  where
  by : (r : Found _) → Named called n all r → Is-named n r
  by nothing  _ = tt
  by (just _) h = h

Bound-found : List Wish → Found A → Set
Bound-found ws nothing         = ⊤
Bound-found ws (just (M , Ms)) = Bound ws (M ∷ Ms)

found-bound : (n : Nat) (ws : List Wish) (all : List (Member A)) → Bound ws all → Bound-found ws (taken called n all)
found-bound n ws all B = by (taken called n all) (λ m k → holds-taken n m k all)
  where
  by : (r : Found _) → ((m k : Nat) → Holds m k all → Holds-found m k r) → Bound-found ws r
  by nothing  _ = tt
  by (just _) f = moved f B

-- Without the wish of the one that was found, the others are bound to the rest.
rest-bound : (n : Nat) (ws : List Wish) (M : Member A) (Ms : List (Member A)) → (n == called M) ≡ true → Bound ws (M ∷ Ms) → Bound (without n ws) Ms
rest-bound n ws M Ms c = fewer (λ w → n == Wish.who w) (λ w d → in-rest n (Wish.who w) (Wish.version w) M Ms c d)

more-there : (U : Member A) {ws : List Wish} {all : List (Member A)} → Bound ws all → Bound ws (U ∷ all)
more-there U = moved (λ m k → inr)

-- After a lookup, whichever wishes are dropped besides
looked-bound : (s b x i k n : Nat) (ws : List Wish) (M : Member A) (Ms : List (Member A)) → (n == called M) ≡ true → Bound ws (M ∷ Ms) → (c : Keeping)
             → let W = snd (after-lookup ws i n (just (M , Ms)) (looked-up-as s b x i k c (M , Ms))) in Bound (Wishing.wishes W) (Commons.members (Wishing.pool W))
looked-bound s b x i k n ws M@(member (tagged (live _ q S) e) f) Ms c B stays = by (i < i) e
  where
  B′ = rest-bound n ws M Ms c B
  by : (d : Bool) (e : Maybe Nat) → Bound (replaced-if d e (without n ws)) (M ∷ Ms)
  by false _        = more-there M B′
  by true  nothing  = more-there M B′
  by true  (just j) = more-there M (fewer (λ w → j == Wish.version w) (λ _ _ h → h) B′)
looked-bound {A} s b x i k n ws M@(member (tagged (live _ q S) e) f) Ms c B grows = subst (λ d → Bound (replaced-if d e (without n ws)) (new-one ∷ map (given f e q S′ i) Ms)) (sym (next-is i)) (by e)
  where
  B′ = rest-bound n ws M Ms c B
  S′ = snd (CA28Q.Bounded.request (CA30K.Pool.limited (Bounded.used S + CA30K.Pool.wants S k) S) k)
  new-one = member (tagged (live (called M) q S′) (just i)) f
  next-is : (i : Nat) → (i < suc i) ≡ true
  next-is zero    = refl
  next-is (suc i) = next-is i
  by : (e : Maybe Nat) → Bound (replaced-if true e (without n ws)) (new-one ∷ map (given f e q S′ i) Ms)
  by nothing  = more-there new-one (moved (λ m k → holds-map m k (given f nothing q S′ i) (untouched f nothing q S′ i k refl) Ms) B′)
  by (just j) = more-there new-one (fewer (λ w → j == Wish.version w) (λ w d → holds-map (Wish.who w) (Wish.version w) (given f (just j) q S′ i) (untouched f (just j) q S′ i (Wish.version w) d) Ms) B′)

-- What CA31L tells is told, and its pool is kept.
as-told : (ws : List Wish) (i n : Nat) (r : Found A) (t : Told A) → (fst (after-lookup ws i n r t) ≡ fst t) × (Wishing.pool (snd (after-lookup ws i n r t)) ≡ snd t)
as-told ws i n nothing  t = refl , refl
as-told ws i n (just _) t = refl , refl

module _ {A : Set} (s b : Nat) where

  private
    Goal : Command A → Commons A → Answer A → Set
    Goal c P r = Fine-state s b (snd r) × Says (expected-of c (entries-of (as-pool P))) r

    -- After a command whose own pool is sound, a version may be given back.
    then-settled : (e : Seen A × Account A) (o : _) (ws : List Wish) (j x i : Nat) (Ms : List (Member A)) → Sound s b (commons s b x i Ms) → Bound ws Ms
                 → (seen o ≡ fst e) × (entries-of (as-pool (commons s b x i Ms)) ≡ snd e) → Fine-state s b (settle ws j (commons s b x i Ms)) × Says e (o , settle ws j (commons s b x i Ms))
    then-settled e o ws j x i Ms Z B (h , h′) = fine-state (Settled.still-sound R) (Settled.still-bound R) , h , trans (Settled.same-names R) h′
      where R = settle-sound s b x i ws j Ms Z B

  step-sound : (c : Command A) (W : Wishing A) → Fine-state s b W → Goal c (Wishing.pool W) (step c W)
  step-sound (open-new q@(CA30K.Pool.question _ _ _ _ _)) (wishing ws P@(commons .s .b x i all)) (fine-state Z@(sound (kept (refl , refl) _ _ _ _) _ _ _) B) = fine-state (fst now) (by (length all < s)) , snd now
    where
    now = told-sound s b (open-new q) P Z
    by : (c : Bool) → Bound ws (Commons.members (snd (on-open s b x i c all q)))
    by true  = more-there _ B
    by false = B
  step-sound (fork n) (wishing ws P@(commons .s .b x i all)) (fine-state Z@(sound (kept (refl , refl) _ _ _ _) _ _ _) B) = fine-state (fst now) (by (length all < s) (taken called n all) (found-bound n ws all B)) , snd now
    where
    now = told-sound s b (fork n) P Z
    by : (c : Bool) (r : Found A) → Bound-found ws r → Bound ws (Commons.members (snd (on-fork s b x i c all r)))
    by true  nothing  _ = B
    by false nothing  _ = B
    by false (just _) _ = B
    by true  (just (member (tagged (live _ _ _) _) _ , _)) B = more-there _ B
  step-sound (lookup n k) (wishing ws P@(commons .s .b x i all)) (fine-state Z@(sound (kept (refl , refl) _ _ _ _) _ _ _) B) =
    fine-state (subst (Sound s b) (sym (snd same)) (fst now)) (by (taken called n all) (found-named n all) (found-bound n ws all B))
    , trans (cong seen (fst same)) (fst (snd now)) , trans (cong (λ P → entries-of (as-pool P)) (snd same)) (snd (snd now))
    where
    now  = told-sound s b (lookup n k) P Z
    same = as-told ws i n (taken called n all) (told (lookup n k) P)
    by : (r : Found A) → Is-named n r → Bound-found ws r → let W = snd (after-lookup ws i n r (on-lookup s b x i k all r)) in Bound (Wishing.wishes W) (Commons.members (Wishing.pool W))
    by nothing  _ _ = B
    by (just (M , Ms)) c B = looked-bound s b x i k n ws M Ms c B (growth (CA30K.Pool.wants (Live.held (Tagged.on (Member.session M))) k) (charge-of (Member.session M)) (charge (bare (others (Member.family M) (entry-of M) Ms))) b)
  step-sound (release n) (wishing ws P@(commons .s .b x i all)) (fine-state Z@(sound (kept (refl , refl) _ _ _ _) _ _ _) B) = by (taken called n all) (told-sound s b (release n) P Z) (found-named n all) (found-bound n ws all B)
    where
    e = expected-of (release n) (entries-of (as-pool P))
    by : (r : Found A) → Sound s b (snd (on-release s b x i all r)) × Replies e (on-release s b x i all r) → Is-named n r → Bound-found ws r → Goal (release n) P (on-leave ws s b x i n all r)
    by nothing         (Z′ , h) _ _ = fine-state Z′ B , h
    by (just (M , Ms)) (Z′ , h) c B = go (entry-of M)
      where
      go : (d : Maybe Nat) → Goal (release n) P (CA30K.Pool.released , settle-at (without n ws) d (commons s b x i Ms))
      go nothing  = fine-state Z′ (rest-bound n ws M Ms c B) , h
      go (just j) = then-settled e CA30K.Pool.released (without n ws) j x i Ms Z′ (rest-bound n ws M Ms c B) h
  step-sound (clear n bs) (wishing ws P@(commons .s .b x i all)) (fine-state Z@(sound (kept (refl , refl) _ _ _ _) _ _ _) B) =
    subst (λ r → Fine-state s b (snd (step (clear n bs) (wishing ws P))) × Says (clear-in s x (map entry (bare all)) r) (step (clear n bs) (wishing ws P)))
      (sym (trans (taken-map n (bare all)) (cong (map-found entry) (taken-bare n all)))) (by (taken called n all) (found-asking s b x i n all Z) (found-named n all) (found-bound n ws all B))
    where
    by : (r : Found A) → Asks s b x i r → Is-named n r → Bound-found ws r → Fine-state s b (snd (on-wish ws s b x i bs all r)) × Says (clear-in s x (map entry (bare all)) (map-found entry (bare-found r))) (on-wish ws s b x i bs all r)
    by nothing                                                _ _ _ = fine-state Z B , refl , refl
    by (just (M@(member (tagged (live m q S) nothing) f) , Ms))  Q c B = fine-state (asking-sound s b x i M Ms Q) B , refl , refl
    by (just (M@(member (tagged (live m q S) (just j)) f) , Ms)) Q _ B = then-settled _ CA30K.Pool.cleared (wish m j bs ∷ without m ws) j x i (M ∷ Ms) (asking-sound s b x i M Ms Q)
      (bound (inl (refl , refl) , Bound.held B″) (all-map (λ w → snd) (without m ws) (unless-all (λ w → m == Wish.who w) ws (Bound.held B)) , Bound.apart B″)) (refl , refl)
      where B″ = more-there M (rest-bound m ws M Ms (==-self m) B)

------------------------------------------------------------------------
-- 4. Any history

seen-by : List (Command A) → Wishing A → List (Seen A)
seen-by cs W = map (λ r → seen (fst r)) (steps cs W)

with-same : {B : Set} (ws : List Wish) (x : B) → with-wishes ws x ≡ x
with-same []       x = refl
with-same (_ ∷ ws) x = with-same ws x

steps-sound : (s b : Nat) (cs : List (Command A)) (W : Wishing A) → Fine-state s b W → All (λ r → Fine-state s b (snd r)) (steps cs W) × (seen-by cs W ≡ expected cs (entries-of (as-pool (Wishing.pool W))))
steps-sound s b []       W Z = tt , refl
steps-sound s b (c ∷ cs) W Z = subst (λ rs → All (λ r → Fine-state s b (snd r)) rs × (map (λ r → seen (fst r)) rs ≡ expected (c ∷ cs) (entries-of (as-pool (Wishing.pool W))))) (sym (with-same (Wishing.wishes (snd (step c W))) _))
  ((fst now , fst rest) , two _∷_ (fst (snd now)) (trans (snd rest) (cong (expected cs) (snd (snd now)))))
  where
  now  = step-sound s b c W Z
  rest = steps-sound s b cs (snd (step c W)) (fst now)

within : (s b : Nat) (cs : List (Command A)) → All (λ r → (charge (bare (Commons.members (Wishing.pool (snd r)))) ≤ b) × (length (Commons.members (Wishing.pool (snd r))) ≤ s)) (steps cs (no-wishes s b))
within s b cs = all-map (λ (_ , W) Z → Kept.enough (Sound.as-one (Fine-state.pool-sound Z)) , subst (_≤ s) (map-length Member.session (Commons.members (Wishing.pool W))) (Kept.few (Sound.as-one (Fine-state.pool-sound Z))))
  (steps cs (no-wishes s b)) (fst (steps-sound s b cs (no-wishes s b) (fine-none s b)))

-- The same words as in CA31L, at any two budgets
as-in-CA31L : (s b b′ : Nat) (cs : List (Command A)) → seen-by cs (no-wishes s b) ≡ Before.seen-in cs (none-yet s b′)
as-in-CA31L s b b′ cs = trans (snd (steps-sound s b cs (no-wishes s b) (fine-none s b))) (sym (Before.as-expected s b′ cs))

-- What is remembered: only wishes about versions that their sessions have, and no more than there are sessions
remembered : (s b : Nat) (cs : List (Command A)) → All (λ r → Bound (Wishing.wishes (snd r)) (Commons.members (Wishing.pool (snd r))) × (length (Wishing.wishes (snd r)) ≤ length (Commons.members (Wishing.pool (snd r))))) (steps cs (no-wishes s b))
remembered s b cs = all-map (λ (_ , W) Z → Fine-state.all-bound Z , few-wishes (Wishing.wishes W) (Commons.members (Wishing.pool W)) (Fine-state.all-bound Z)) (steps cs (no-wishes s b)) (fst (steps-sound s b cs (no-wishes s b) (fine-none s b)))
