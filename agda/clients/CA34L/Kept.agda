{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34L, any history of the pool with normal ways.
--   What is told is what CA31L tells for the same commands, at any two budgets
--     (`as-in-CA31L`), so no lookup is changed.
--   The budget holds, and there are no more wishes than sessions (`charge-within`,
--     `wishes-few`).
--   Every wish stays in its normal form for each index that has its version (`Each-normal`,
--     `step-normal`).
--   After every command: if all sessions with a version give up a place, it is gone
--     (`none-in-vain`). CA33S proves this for the part that its rule finds common, not for the
--     places.
--   When places are given back, each session with the version gives up each of them
--     (`none-needed`).
module CA34L.Kept where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_ ; _==_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (never)
open import CA14C.Program using (map)
open import CA14C.Project using () renaming (size to length)
open import CA27G.Index using (Session ; session)
open import CA28Q.Bounded using (Bounded ; bounded ; evict)
open import CA29I.Fresh using (All ; All-found ; taken-all ; seen ; Account ; account ; expected ; expected-of)
open import CA30K.Charge using (Under ; Kept ; kept)
open import CA30K.Pool using (Question ; live ; taken ; tagged ; Keeping ; stays ; grows ; wants ; limited ; charge ; Command ; open-new ; fork ; lookup ; release ; clear ; Outcome)
open import CA31L.Common using (Member ; member ; called ; entry-of ; bare ; Commons ; commons ; none-yet ; given ; given-if ; served)
import CA31L.Common as Shared
open import CA31L.Kept as Before using (Sound ; sound ; Asking ; found-asking)
open import CA32K.Agree using (meets)
open import CA29I.Pool using (among)
open import CA32L.Kept using (only-those-named)
open import CA32L.Thrift using (Clearing ; left ; frees ; clearing ; keepers)
open import CA32S.Agree using (Same)
open import CA33L.Bound using (_inside_ ; Holds ; Bound ; all-map ; unless-still ; Wished ; agreed-inside ; asker-wished)
open import CA33L.Kept as Wise using (Fine-state ; fine-state ; fine-none ; step-sound ; holder-has)
open import CA33L.Reclaim using (Has-places)
open import CA33L.Wishes using (Wish ; wish ; Wishing ; wishing ; no-wishes ; without ; askers ; agreed ; holder)
import CA33L.Wishes as Scan
open import CA33S.Accounting using (Under-name ; Nothing-left ; nothing-left-over ; holders ; wishing-now)
import CA33S.Agree as Counted
open import CA33S.Agree using (command-same ; at-first ; onward-is)
open import CA33S.Counted using (Shows ; part-at ; all-wishes)
open import CA33S.Settled using (Matched ; matched ; Follow)
open import CA33S.Shared using (Of-one ; one-to-path ; scan-reads ; same-agreed)
open import CA33S.Wished
open import CA34L.Normal
open import CA34L.Tidy

private variable
  A E : Set

private
  not-just : {X : Set} {e : E} → nothing ≡ just e → X
  not-just ()

  just-is : {x y : E} → just x ≡ just y → x ≡ y
  just-is {x = x} e = cong (λ { nothing → x ; (just y) → y }) e

  one-of : {P : E → Set} {x : E} (xs : List E) → x ∈ xs → All P xs → P x
  one-of {P = P} (y ∷ ys) (inl e) (h , _)  = subst P e h
  one-of (y ∷ ys) (inr i) (_ , hs) = one-of ys i hs

  all-in : {F : Set} {P : F → Set} (g : E → F) (xs : List E) → All P (map g xs) → All (λ x → P (g x)) xs
  all-in g []       h        = tt
  all-in g (x ∷ xs) (h , hs) = h , all-in g xs hs

  map-all : {F : Set} {P : F → Set} (g : E → F) (xs : List E) → All (λ x → P (g x)) xs → All P (map g xs)
  map-all g []       h        = tt
  map-all g (x ∷ xs) (h , hs) = h , map-all g xs hs

  everywhere : {P : E → Set} (xs : List E) → ((x : E) → P x) → All P xs
  everywhere []       h = tt
  everywhere (x ∷ xs) h = h x , everywhere xs h

------------------------------------------------------------------------
-- 1. Every wish is in normal form

Normal-at : Wish → Member A → Set
Normal-at w U = entry-of U ≡ just (Wish.version w) → normal-of U (Wish.part w) ≡ Wish.part w

Each-normal : Wishing A → Set
Each-normal (wishing ws P) = All (λ w → All (Normal-at w) (Commons.members P)) ws

private
  Not-new : Nat → Wish → Set
  Not-new i w = Wish.version w ≡ i → ⊥

  -- The next version has no wish.
  none-new-version : (i : Nat) (ws : List Wish) (all : List (Member A)) → All (λ U → Under i (Member.session U)) all → Bound ws all → All (Not-new i) ws
  none-new-version i ws all u B = all-map (λ w h e → no (subst (λ k → Holds (Wish.who w) k all) e h) all u) ws (Bound.held B)
    where
    no : {n : Nat} → Holds n i all → (Us : List (Member _)) → All (λ U → Under i (Member.session U)) Us → ⊥
    no h Us _ = go all u h
      where
      go : {n : Nat} (Us : List (Member _)) → All (λ U → Under i (Member.session U)) Us → Holds n i Us → ⊥
      go (U ∷ Us) (h , _)  (inl (_ , e)) = never i (h i e)
      go (U ∷ Us) (_ , hs) (inr r)       = go Us hs r

  under-all : {s b x i : Nat} {all : List (Member A)} → Sound s b (commons s b x i all) → All (λ U → Under i (Member.session U)) all
  under-all {all = all} Z = all-map (λ U h → fst (snd h)) all (all-in Member.session all (Kept.fine (Sound.as-one Z)))

  new-ones : {s b x i : Nat} (ws : List Wish) {all : List (Member A)} → Sound s b (commons s b x i all) → Bound ws all → All (Not-new i) ws
  new-ones ws {all} Z B = none-new-version _ ws all (under-all Z) B

  -- A handed out index has the next version.
  given-normal : (f : Nat) (e : Maybe Nat) (q : Question A) (S : Bounded A (Question.width q)) (i : Nat) (w : Wish) → Not-new i w → (Us : List (Member A)) → All (Normal-at w) Us → All (Normal-at w) (map (given f e q S i) Us)
  given-normal f e q S i w d Us h = map-all (given f e q S i) Us (all-map (λ U → by U (served f e U)) Us h)
    where
    by : (U : Member _) (c : Bool) → Normal-at w U → Normal-at w (given-if c f q S i U)
    by U true  _ p = ⊥-elim (d (sym (just-is p)))
    by U false h p = h p

  replaced-normal : {P : Wish → Set} (c : Bool) (e : Maybe Nat) (ws : List Wish) → All P ws → All P (Scan.replaced-if c e ws)
  replaced-normal true  (just j) ws h = unless-still (λ w → j == Wish.version w) ws h
  replaced-normal true  nothing  ws h = h
  replaced-normal false _        ws h = h

settle-normal : (s b x i : Nat) (ws : List Wish) (j : Nat) (all : List (Member A)) → All (Not-new i) ws → Each-normal (wishing ws (commons s b x i all)) → Each-normal (Scan.settle ws j (commons s b x i all))
settle-normal s b x i ws j all d h = at (holder j all)
  where
  P = commons s b x i all
  at : (r : Maybe (Member _)) → Each-normal (Scan.settled-for ws j r P)
  at nothing                                 = h
  at (just (member (tagged (live n q S) e) f)) = part (agreed j ws)
    where
    part : (r : Maybe (List Bool)) → Each-normal (Scan.settled-by ws j r (member (tagged (live n q S) e) f) P)
    part nothing   = h
    part (just ds) = by (clearing (keepers (askers j ws) j all) (Bounded.used S) (Bounded.used (evict ds S)))
      where
      by : (c : Clearing) → Each-normal (Scan.settled-as ws j c q (evict ds S) f P)
      by left  = h
      by frees = unless-still (λ w → j == Wish.version w) ws (given-each ws d h)
        where
        given-each : (vs : List Wish) → All (Not-new i) vs → All (λ w → All (Normal-at w) all) vs → All (λ w → All (Normal-at w) (map (given f (just j) q (evict ds S) i) all)) vs
        given-each []       _        _        = tt
        given-each (w ∷ vs) (g , gs) (k , ks) = given-normal f (just j) q (evict ds S) i w g all k , given-each vs gs ks

-- The way in a clear is normal for the session that asks.
Well : Command A → List (Member A) → Set
Well (clear n bs) all = All (λ U → normal-of U bs ≡ bs) (first (taken called n all))
  where
  first : Maybe (Member _ × List (Member _)) → List (Member _)
  first nothing        = []
  first (just (M , _)) = M ∷ []
Well (open-new _) _ = ⊤
Well (fork _)     _ = ⊤
Well (lookup _ _) _ = ⊤
Well (release _)  _ = ⊤

private
  First-well : List Bool → Maybe (Member A × List (Member A)) → Set
  First-well bs nothing        = ⊤
  First-well bs (just (M , _)) = normal-of M bs ≡ bs

  first-well : (n : Nat) (bs : List Bool) (all : List (Member A)) → Well (clear n bs) all → First-well bs (taken called n all)
  first-well n bs all h with taken called n all
  ... | nothing      = tt
  ... | just (M , _) = fst h

module _ {A : Set} (s b : Nat) where

  step-normal : (c : Command A) (W : Wishing A) → Fine-state s b W → Well c (Commons.members (Wishing.pool W)) → Each-normal W → Each-normal (snd (Scan.step c W))
  step-normal (open-new q@(CA30K.Pool.question _ _ _ _ _)) (wishing ws (commons s′ b′ x i all)) K _ h = by (length all < s′)
    where
    by : (c : Bool) → Each-normal (wishing ws (snd (Shared.on-open s′ b′ x i c all q)))
    by true  = all-map (λ w k → (λ e → not-just e) , k) ws h
    by false = h
  step-normal (fork n) (wishing ws (commons s′ b′ x i all)) K _ h = by (length all < s′) (taken called n all) (all-map (λ w → taken-all (Normal-at w) called n all) ws h)
    where
    by : (c : Bool) (r : Maybe (Member A × List (Member A))) → All (λ w → All-found (Normal-at w) r) ws → Each-normal (wishing ws (snd (Shared.on-fork s′ b′ x i c all r)))
    by true  nothing  _ = h
    by false nothing  _ = h
    by false (just _) _ = h
    by true  (just (member (tagged (live _ _ _) _) _ , _)) g = all-map (λ w (k , ks) → k , (k , ks)) ws g
  step-normal (lookup n k) (wishing ws (commons .s .b x i all)) (fine-state Z@(sound (kept (refl , refl) _ _ _ _) _ _ _) B) _ h =
    by (taken called n all) (all-map (λ w → taken-all (Normal-at w) called n all) ws h)
    where
    by : (r : Maybe (Member A × List (Member A))) → All (λ w → All-found (Normal-at w) r) ws → Each-normal (snd (Scan.after-lookup ws i n r (Shared.on-lookup s b x i k all r)))
    by nothing _ = h
    by (just (M@(member (tagged (live m q S) e) f) , Ms)) g = go (Shared.growth (wants S k) (Bounded.used S) (charge (bare (Shared.others f e Ms))) b)
      where
      fewer = unless-still (λ w → n == Wish.who w) ws
      go : (c : Keeping) → Each-normal (snd (Scan.after-lookup ws i n (just (M , Ms)) (Shared.looked-up-as s b x i k c (M , Ms))))
      go stays = replaced-normal (i < i) e (without n ws) (fewer g)
      go grows = replaced-normal (i < suc i) e (without n ws) (unless-still (λ w → n == Wish.who w) ws (each-wish ws (new-ones ws Z B) g))
        where
        S′ = snd (CA28Q.Bounded.request (limited (Bounded.used S + wants S k) S) k)
        each-wish : (vs : List Wish) → All (Not-new i) vs → All (λ w → All (Normal-at w) (M ∷ Ms)) vs → All (λ w → All (Normal-at w) (member (tagged (live m q S′) (just i)) f ∷ map (given f e q S′ i) Ms)) vs
        each-wish []       _        _              = tt
        each-wish (w ∷ vs) (d , ds) ((_ , h) , hs) = ((λ p → ⊥-elim (d (sym (just-is p)))) , given-normal f e q S′ i w d Ms h) , each-wish vs ds hs
  step-normal (release n) (wishing ws (commons .s .b x i all)) (fine-state Z@(sound (kept (refl , refl) _ _ _ _) _ _ _) B) _ h =
    by (taken called n all) (all-map (λ w → taken-all (Normal-at w) called n all) ws h)
    where
    by : (r : Maybe (Member A × List (Member A))) → All (λ w → All-found (Normal-at w) r) ws → Each-normal (snd (Scan.on-leave ws s b x i n all r))
    by nothing         _ = h
    by (just (M , Ms)) g = go (entry-of M)
      where
      rest : Each-normal (wishing (without n ws) (commons s b x i Ms))
      rest = unless-still (λ w → n == Wish.who w) ws (all-map (λ w → snd) ws g)
      go : (e : Maybe Nat) → Each-normal (Scan.settle-at (without n ws) e (commons s b x i Ms))
      go nothing  = rest
      go (just j) = settle-normal s b x i (without n ws) j Ms (unless-still (λ w → n == Wish.who w) ws (new-ones ws Z B)) rest
  step-normal (clear n bs) (wishing ws (commons .s .b x i all)) (fine-state Z@(sound (kept (refl , refl) _ _ _ _) _ _ _) B) v h =
    by (taken called n all) (all-map (λ w → taken-all (Normal-at w) called n all) ws h) (found-asking s b x i n all Z) (first-well n bs all v)
    where
    by : (r : Maybe (Member A × List (Member A))) → All (λ w → All-found (Normal-at w) r) ws → Before.Asks s b x i r → First-well bs r → Each-normal (snd (Scan.on-wish ws s b x i bs all r))
    by nothing                                                _ _ _ = h
    by (just (member (tagged (live m q S) nothing) f , Ms))   g _ _ = g
    by (just (M@(member (tagged (live m q S) (just j)) f) , Ms)) g Q o =
      settle-normal s b x i (wish m j bs ∷ without m ws) j (M ∷ Ms) (not-j , unless-still (λ w → m == Wish.who w) ws (new-ones ws Z B)) (((λ _ → o) , all-map same Ms (fst (Asking.alike Q))) , unless-still (λ w → m == Wish.who w) ws g)
      where
      not-j : j ≡ i → ⊥
      not-j e = never i (subst (λ k → suc k ≤ i) e (fst (snd (fst (Asking.fine Q))) j refl))
      -- Whoever has the version has the index.
      same : (U : Member A) → CA30K.Charge.Alike (Member.session M) (Member.session U) → Normal-at (wish m j bs) U
      same (member (tagged (live _ _ _) _) _) a p = subst (λ c → normal-in (Bounded.index (snd c)) bs ≡ bs) (a j refl p) o

------------------------------------------------------------------------
-- 2. The commands as they are written

private
  -- The map finds the session that the list finds.
  tidied-well : (s b : Nat) (c : Command A) (V : Heeding A) (L : Ledger) (Q : Wishing A) → Matched s b V L Q → Well (tidied c V) (Commons.members (Wishing.pool Q))
  tidied-well s b (open-new _) V L Q Z = tt
  tidied-well s b (fork _)     V L Q Z = tt
  tidied-well s b (lookup _ _) V L Q Z = tt
  tidied-well s b (release _)  V L Q Z = tt
  tidied-well s b (clear n bs) (heeding (grouped (named _ _ x _ _ T) _) _) L (wishing _ (commons _ _ _ _ all)) (matched _ _ Y _) with taken called n all | meets x n T all (snd (snd (Same.beside Y)))
  ... | nothing                                  | _ = tt
  ... | just (M@(member (tagged (live _ _ S) _) _) , _) | f = subst (λ r → normal-of M (normal-for r bs) ≡ normal-for r bs) (sym f) (again (Bounded.index S)) , tt
    where
    again : {m : Nat} (S : Session _ m) → normal-in S (normal-in S bs) ≡ normal-in S bs
    again {m} (session _ _ fs t) = normal-again m fs t bs

  -- What a clear tells doesn't depend on its way.
  same-expected : (c : Command A) (V : Heeding A) (e : Account A) → expected-of (tidied c V) e ≡ expected-of c e
  same-expected (open-new _) V                                               e = refl
  same-expected (fork _)     V                                               e = refl
  same-expected (lookup _ _) V                                               e = refl
  same-expected (release _)  V                                               e = refl
  same-expected (clear _ _)  V                                               e = refl

  written-same : (cs : List (Command A)) (V : Heeding A) (L : Ledger) (e : Account A) → expected (written cs V L) e ≡ expected cs e
  written-same []       V L e = refl
  written-same (c ∷ cs) V L e = trans (cong (λ r → fst r ∷ expected (written cs V′ L′) (snd r)) (same-expected c V e)) (cong (fst (expected-of c e) ∷_) (written-same cs V′ L′ (snd (expected-of c e))))
    where
    V′ = snd (fst (tidy-step c V L))
    L′ = snd (tidy-step c V L)

------------------------------------------------------------------------
-- 3. What is given up

-- This place is there in the member's index, and is there no more once this part is dropped.
has-place : Member A → List Bool → Bool
has-place (member (tagged (live _ _ S) _) _) as = in-session (Bounded.index S)
  where
  in-session : {m : Nat} → Session _ m → Bool
  in-session {m} (session _ _ fs t) = has m fs t as

without-part : List Bool → Member A → Member A
without-part bs (member (tagged (live n q S) e) f) = member (tagged (live n q (evict bs S)) e) f

Gives-up : Member A → (part place : List Bool) → Set
Gives-up M bs as = has-place (without-part bs M) as ≡ false

-- If all sessions with a version give up a place of its index, there is none.
None-in-vain : Said A → Set
None-in-vain {A} r = (j n : Nat) (M : Member A) → Under-name n r ≡ just M → entry-of M ≡ just j → holders j r ≡ Asks.many (wishing-now j r) → (as : List Bool) → has-place M as ≡ true
                   → ((p : Path) (bs : List Bool) → find (Asks.parts (wishing-now j r)) p ≡ just bs → Gives-up M bs as) → ⊥

private
  Parts-normal : Nat → List Wish → Member A → Set
  Parts-normal j ws M = (bs : List Bool) → Of-one j ws bs → normal-of M bs ≡ bs

  parts-normal : (j : Nat) (ws : List Wish) (M : Member A) → All (λ w → Normal-at w M) ws → entry-of M ≡ just j → Parts-normal j ws M
  parts-normal j []                 M _        e bs ()
  parts-normal j (wish n i cs ∷ ws) M (h , hs) e bs (inl (d , r)) = subst (λ xs → normal-of M xs ≡ xs) (sym r) (h (trans e (cong just (CA30K.Charge.==-reads j i d))))
  parts-normal j (wish n i cs ∷ ws) M (h , hs) e bs (inr o)       = parts-normal j ws M hs e bs o

  -- In one state, from what CA33S proves of it
  in-vain : (s b : Nat) (r : Said A) (o : Outcome A) (Q : Wishing A) → Follow s b r (o , Q) → Fine-state s b Q → Each-normal Q → Nothing-left r → None-in-vain r
  in-vain {A} s b ((_ , heeding (grouped (named _ _ x i m T) F) W) , L) o (wishing ws (commons s″ b″ x′ i′ all)) (_ , matched t Z E H) K N spent j n M f h c as p g = by M there p (given-by M g) normals left-M
    where
    stand = snd (snd (Same.beside E))
    B = Fine-state.all-bound K
    there : M ∈ all
    there = found-in (taken called n all) (meets x n T all stand) (taken-all (_∈ all) called n all (self all))
      where
      self : (xs : List (Member A)) → All (_∈ xs) xs
      self []       = tt
      self (y ∷ ys) = inl refl , all-map (λ _ → inr) ys (self ys)
      found-in : (r : Maybe (Member A × List (Member A))) → CA32K.Agree.Meets n T r → All-found (_∈ all) r → M ∈ all
      found-in nothing        e _       = not-just (trans (sym e) f)
      found-in (just (V , _)) e (u , _) = subst (_∈ all) (just-is (trans (sym e) f)) u
    left-M : (ds : List Bool) → agreed-in (Asks.parts (asks-of j W)) ≡ just ds → Has-places ds M → ⊥
    left-M ds a = spent j n M ds f h c a
    normals = parts-normal j ws M (all-map (λ w → one-of all there) ws N) h
    agree : agreed-in (Asks.parts (asks-of j W)) ≡ agreed j ws
    agree = same-agreed j ws (Asks.parts (asks-of j W)) (Bound.apart B) (Shows.parts-same H j)
    given-by : (M : Member A) → ((q : Path) (bs : List Bool) → find (Asks.parts (asks-of j W)) q ≡ just bs → Gives-up M bs as) → (bs : List Bool) → Of-one j ws bs → Gives-up M bs as
    given-by M g bs o = go (one-to-path j ws (Bound.apart B) bs o)
      where
      go : Σ Path (λ q → part-at j q ws ≡ just bs) → Gives-up M bs as
      go (q , e) = g q bs (trans (Shows.parts-same H j q) e)
    honest : All (λ U → CA30K.Charge.Honest (Member.session U)) all
    honest = all-map (λ U → fst) all (all-in Member.session all (Kept.fine (Sound.as-one (Fine-state.pool-sound K))))
    by : (U : Member A) → U ∈ all → has-place U as ≡ true → ((bs : List Bool) → Of-one j ws bs → Gives-up U bs as) → Parts-normal j ws U
       → ((ds : List Bool) → agreed-in (Asks.parts (asks-of j W)) ≡ just ds → Has-places ds U → ⊥) → ⊥
    by U@(member (tagged (live _ q (bounded _ cs _ u (session vs _ fs t))) _) _) i p g n l = go (all-give (Question.width q) fs vs cs t (Of-one j ws) (agreed j ws) (scan-reads j ws) n as p g)
      where
      go : Σ (List Bool) (λ ds → (agreed j ws ≡ just ds) × Gives (Question.width q) fs vs cs t ds as) → ⊥
      go (ds , (a , d)) = l ds (trans agree a) (subst (suc _ ≤_) (sym (fst (one-of all i honest))) (counts-less (Question.width q) fs vs cs t ds as p d))

------------------------------------------------------------------------
-- 4. When places are given back

-- Session n wished to give up this place of version j.
Gave-up : (n j : Nat) → Member A → (place : List Bool) → List Wish → Set
Gave-up n j U as []       = ⊥
Gave-up n j U as (w ∷ ws) = ((Wish.who w ≡ n) × ((Wish.version w ≡ j) × Gives-up U (Wish.part w) as)) ⊎ Gave-up n j U as ws

-- If a place of U isn't in U′, then U gave it up.
Spared : Nat → List Wish → Member A → Member A → Set
Spared j ws U U′ = (as : List Bool) → has-place U as ≡ true → has-place U′ as ≡ false → Gave-up (called U) j U as ws

private
  still-there : {j : Nat} {ws : List Wish} (U : Member A) → Spared j ws U U
  still-there U as p g = not-just (cong (λ { true → nothing ; false → just tt }) (trans (sym p) g))

  gave : (n j : Nat) (U : Member A) (ds as : List Bool) → has-place U as ≡ true → Gives-up U ds as → (ws : List Wish) → Wished n j ds ws → Gave-up n j U as ws
  gave n j U ds as p g (w ∷ ws) (inr o)             = inr (gave n j U ds as p g ws o)
  gave n j (member (tagged (live _ q (bounded _ cs _ _ (session vs _ fs t))) _) _) ds as p g (w ∷ ws) (inl (a , (d , i))) = inl (a , (d , inside-gives (Question.width q) fs vs cs t ds (Wish.part w) i as p g))

  -- Who has no version has no places.
  no-places : (x i : Nat) (U : Member A) → CA30K.Charge.Fine x i (Member.session U) → entry-of U ≡ nothing → (as : List Bool) → has-place U as ≡ true → ⊥
  no-places x i (member (tagged (live _ q (bounded _ cs _ u (session vs _ fs t))) nothing) _) ((h , z) , _) _ as p =
    subst (suc (Amount-of []) ≤_) (trans (sym h) z) (counts-less (Question.width q) fs vs cs t [] as p (goes (Question.width q) fs vs cs t [] as (as , refl)))
    where
    Amount-of : List Bool → Nat
    Amount-of bs = CA28Q.Bounded.places-in (Question.width q) fs (CA28Q.Bounded.dropped (Question.width q) fs vs bs cs t)
  no-places x i (member (tagged S (just j)) _) _ e as p = not-just (sym e)

  served-by : (f j : Nat) (U : Member A) → served f (just j) U ≡ true → (entry-of U ≡ nothing) ⊎ (entry-of U ≡ just j)
  served-by f j (member (tagged _ nothing) g)  _ = inl refl
  served-by f j (member (tagged _ (just i)) g) h = inr (cong just (sym (CA30K.Charge.==-reads j i (kin (f == g) h))))
    where
    kin : (a : Bool) {b : Bool} → Shared.if-kin a b ≡ true → b ≡ true
    kin true  h = h
    kin false ()

none-needed : (s b x i : Nat) (ws : List Wish) (j : Nat) (all : List (Member A)) → Sound s b (commons s b x i all)
            → Σ (Member A → Member A) (λ g → (Commons.members (Wishing.pool (Scan.settle ws j (commons s b x i all))) ≡ map g all) × All (λ U → Spared j ws U (g U)) all)
none-needed {A} s b x i ws j all Z = at (holder j all) refl
  where
  P = commons s b x i all
  Goal : Wishing A → Set
  Goal W = Σ (Member A → Member A) (λ g → (Commons.members (Wishing.pool W) ≡ map g all) × All (λ U → Spared j ws U (g U)) all)
  unchanged : Goal (wishing ws P)
  unchanged = (λ U → U) , (sym (same all) , everywhere all (λ U → still-there U))
    where
    same : (Us : List (Member A)) → map (λ U → U) Us ≡ Us
    same []       = refl
    same (U ∷ Us) = cong (U ∷_) (same Us)
  at : (r : Maybe (Member A)) → holder j all ≡ r → Goal (Scan.settled-for ws j r P)
  at nothing                                     _ = unchanged
  at (just M@(member (tagged (live n q S) e) f)) h = part (agreed j ws) refl
    where
    part : (r : Maybe (List Bool)) → agreed j ws ≡ r → Goal (Scan.settled-by ws j r M P)
    part nothing   _ = unchanged
    part (just ds) a = by (clearing (keepers (askers j ws) j all) (Bounded.used S) (Bounded.used (evict ds S))) refl
      where
      S′ = evict ds S
      zero-of : (k u u′ : Nat) → clearing k u u′ ≡ frees → k ≡ 0
      zero-of zero    u u′ e = refl
      zero-of (suc _) u u′ ()
      by : (c : Clearing) → clearing (keepers (askers j ws) j all) (Bounded.used S) (Bounded.used S′) ≡ c → Goal (Scan.settled-as ws j c q S′ f P)
      by left  _ = unchanged
      by frees c = given f (just j) q S′ i , (refl , all-both (Commons.members P) fine (only-those-named (askers j ws) j all (zero-of _ _ _ c)) (fst (Asking.alike front)))
        where
        front : Asking (suc s) b x i M all
        front = Wise.once-more s b x i j all M Z h
        fine = snd (Asking.fine front)
        -- One session, by whether it is handed the smaller index
        one : (U : Member A) → CA30K.Charge.Fine x i (Member.session U) → (entry-of U ≡ just j → among (called U) (askers j ws) ≡ true) → CA30K.Charge.Alike (Member.session M) (Member.session U)
            → (c : Bool) → served f (just j) U ≡ c → Spared j ws U (given-if c f q S′ i U)
        one U F w L false _ = still-there U
        one U@(member (tagged (live m q₁ S₁) d) g) F w L true  v = λ as p g → go as p g (served-by f j U v)
          where
          go : (as : List Bool) → has-place U as ≡ true → has-place (member (tagged (live m q S′) (just i)) f) as ≡ false → (d ≡ nothing) ⊎ (d ≡ just j) → Gave-up m j U as ws
          go as p g (inl z) = ⊥-elim (no-places x i U F z as p)
          go as p g (inr z) = gave m j U ds as p (same-index (L j (snd (holder-has j all M h)) z)) ws (asker-wished m j ds ws (agreed-inside j ws ds a) (w z))
            where
            same-index : (q , S) ≡ (q₁ , S₁) → has-place (member (tagged (live m q₁ (evict ds S₁)) d) f) as ≡ false
            same-index e = subst (λ c → has-place (member (tagged (live m (fst c) (evict ds (snd c))) d) f) as ≡ false) e g
        all-both : (Us : List (Member A)) → All (λ U → CA30K.Charge.Fine x i (Member.session U)) Us → All (λ U → entry-of U ≡ just j → among (called U) (askers j ws) ≡ true) Us → All (λ U → CA30K.Charge.Alike (Member.session M) (Member.session U)) Us
                 → All (λ U → Spared j ws U (given f (just j) q S′ i U)) Us
        all-both []       _        _        _        = tt
        all-both (U ∷ Us) (F , Fs) (w , vs) (L , Ls) = one U F w L (served f (just j) U) refl , all-both Us Fs vs Ls

------------------------------------------------------------------------
-- 5. Any history

private
  each-state : (s b : Nat) (cs : List (Command A)) (V : Heeding A) (L : Ledger) (Q : Wishing A) → Matched s b V L Q → Fine-state s b Q → Each-normal Q
             → All Nothing-left (wished (written cs V L) V L) → All None-in-vain (wished (written cs V L) V L)
  each-state s b []       V L Q Z K N h = tt
  each-state s b (c ∷ cs) V L Q Z K N h = subst (All None-in-vain) (sym split)
    (in-vain s b r (fst u) (snd u) now fine normals (fst h′) , each-state s b cs (snd (fst r)) (snd r) (snd u) (snd now) fine normals (snd h′))
    where
    r = tidy-step c V L
    u = Scan.step (tidied c V) Q
    split = onward-is (wished (written cs (snd (fst r)) (snd r))) r
    h′ = subst (All Nothing-left) split h
    now = command-same s b (tidied c V) V L Q Z K
    fine = fst (step-sound s b (tidied c V) Q K)
    normals = step-normal s b (tidied c V) Q K (tidied-well s b c V L Q Z) N

module _ {A : Set} (s b : Nat) (cs : List (Command A)) where

  private
    cs′ : List (Command A)
    cs′ = written cs (nobody-asks s b) no-entries
    R : List (Said A)
    R = tidy cs (nobody-asks s b) no-entries
    here : {X : Said A → Set} → All X (wished cs′ (nobody-asks s b) no-entries) → All X R
    here {X} = subst (All X) (sym (as-written cs (nobody-asks s b) no-entries))

  -- Each lookup gets the same answer as in CA31L, and each fork, opening and refusal is the
  -- same, whatever the two budgets are.
  as-in-CA31L : (b′ : Nat) → map (λ r → seen (fst (fst r))) R ≡ Before.seen-in cs (none-yet s b′)
  as-in-CA31L b′ = trans (cong (map (λ r → seen (fst (fst r)))) (as-written cs (nobody-asks s b) no-entries))
    (trans (Counted.as-in-CA31L s b cs′ b′) (trans (Before.as-expected s b′ cs′) (trans (written-same cs (nobody-asks s b) no-entries (account s 0 [])) (sym (Before.as-expected s b′ cs)))))

  charge-within : All (λ r → Ledger.charged (snd r) ≤ b) R
  charge-within = here (Counted.charge-within s b cs′)

  wishes-few : All (λ r → all-wishes (Heeding.wishes (snd (fst r))) ≤ Named.count (Grouped.pool (Heeding.state (snd (fst r))))) R
  wishes-few = here (Counted.wishes-few s b cs′)

  none-in-vain : All None-in-vain R
  none-in-vain = here (each-state s b cs (nobody-asks s b) no-entries (no-wishes s b) (at-first s b) (fine-none s b) tt (nothing-left-over s b cs′))
