{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33S, the accounting. After each command of any history, however forks, lookups that
-- replace an index, clears and releases follow each other:
--
--   each session with a version keeps it or is counted among its wishes (`accounted`);
--   if all of them wish, what their parts have in common has no places (`nothing-left-over`).
--
-- So places that nobody keeps never wait for a later command. They go with the last wish or
-- the last release, whichever comes later. CA33L proves this for a single release. Here it
-- holds at every point, so no order of commands leaves a version behind.
module CA33S.Accounting where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_ ; _==_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA13D.Arithmetic using (never)
open import CA14C.Program using (map)
open import CA14C.Project using () renaming (size to length)
open import CA28Q.Bounded using (Bounded ; evict ; request)
open import CA29I.Fresh using (All ; All-found ; taken-all)
open import CA29I.Pool using (among ; taken-if)
open import CA30K.Pool using (Question ; question ; Live ; live ; limited ; wants ; taken ; beside ; Tagged ; tagged ; charge ; charge-of ; Keeping ; stays ; grows ; Command ; open-new ; fork ; lookup ; release ; clear)
open import CA30K.Charge using (==-self ; ==-reads ; content ; Alike ; Coherent ; Kept ; Fine)
open import CA31L.Common using (Member ; member ; called ; entry-of ; bare ; Commons ; commons ; given ; given-if ; served ; if-kin ; no-other ; growth)
import CA31L.Common as Shared
open import CA31L.Kept using (Sound ; sound ; Akin ; akin ; Pairs ; asking-sound ; found-asking ; told-sound)
open import CA31S.Counted using (no-rows)
open import CA32K.Agree using (Stands ; Taken ; taken-is ; serves-itself ; Beside)
open import CA32L.Kept using (only-those-named)
open import CA32L.Thrift using (keepers)
open import CA32S.Agree using (Same)
open import CA33L.Bound using (Holds ; Of ; Bound ; bound ; all-map ; agreed-inside ; asker-wished ; untouched)
open import CA33L.Kept using (Fine-state ; fine-state ; fine-none ; step-sound ; found-named ; found-bound ; rest-bound ; more-there ; Is-named ; Bound-found ; Given-back ; Settled ; holder-has)
open import CA33L.Reclaim using (Has-places ; given-back-when)
open import CA33L.Wishes using (Wish ; wish ; Wishing ; wishing ; no-wishes ; without ; beyond ; kept-unless ; askers ; askers-if ; agreed ; agreed-if ; holder ; holder-if)
import CA33L.Wishes as Scan
open import CA33S.Agree
open import CA33S.Counted using (number ; Shows)
open import CA33S.Settled
open import CA33S.Shared using (same-agreed)
open import CA33S.Wished

private variable
  A E : Set

private
  clash : {X : Set} → false ≡ true → X
  clash ()

  not-just : {X : Set} {e : E} → nothing ≡ just e → X
  not-just ()

  just-is : {x y : E} → just x ≡ just y → x ≡ y
  just-is {x = x} e = cong (λ { nothing → x ; (just y) → y }) e

  all-of : {P : E → Set} (xs : List E) → ((x : E) → x ∈ xs → P x) → All P xs
  all-of []       h = tt
  all-of (x ∷ xs) h = h x (inl refl) , all-of xs (λ y i → h y (inr i))

  one-of : {P : E → Set} {x : E} (xs : List E) → x ∈ xs → All P xs → P x
  one-of {P = P} (y ∷ ys) (inl e) (h , _)  = subst P e h
  one-of (y ∷ ys) (inr i) (_ , hs) = one-of ys i hs

  in-map : {F : Set} (g : E → F) (xs : List E) (y : F) → y ∈ map g xs → Σ E (λ x → (x ∈ xs) × (g x ≡ y))
  in-map g (x ∷ xs) y (inl e) = x , (inl refl , e)
  in-map g (x ∷ xs) y (inr i) = by (in-map g xs y i)
    where
    by : Σ _ (λ z → (z ∈ xs) × (g z ≡ y)) → Σ _ (λ z → (z ∈ (x ∷ xs)) × (g z ≡ y))
    by (z , (j , e)) = z , (inr j , e)

  map-in : {F : Set} (g : E → F) (xs : List E) (x : E) → x ∈ xs → g x ∈ map g xs
  map-in g (y ∷ ys) x (inl e) = inl (cong g e)
  map-in g (y ∷ ys) x (inr i) = inr (map-in g ys x i)

  -- Taking one to the front loses none.
  In-found : Member A → Maybe (Member A × List (Member A)) → Set
  In-found U nothing         = ⊤
  In-found U (just (M , Ms)) = U ∈ (M ∷ Ms)

  taken-in : (n : Nat) (U : Member A) (all : List (Member A)) → U ∈ all → In-found U (taken called n all)
  taken-in {A} n U (V ∷ Vs) i = by (n == called V) i
    where
    behind : (r : Maybe (Member A × List (Member A))) → (V ≡ U) ⊎ In-found U r → In-found U (beside V r)
    behind nothing         _             = tt
    behind (just (M , Ms)) (inl e)       = inr (inl e)
    behind (just (M , Ms)) (inr (inl e)) = inl e
    behind (just (M , Ms)) (inr (inr i)) = inr (inr i)
    by : (b : Bool) → U ∈ (V ∷ Vs) → In-found U (taken-if b called n V Vs)
    by true  i       = i
    by false (inl e) = behind (taken called n Vs) (inl e)
    by false (inr i) = behind (taken called n Vs) (inr (taken-in n U Vs i))

------------------------------------------------------------------------
-- 1. Nothing is left over.

Asks-it : Nat → List Wish → Member A → Set
Asks-it k ws U = entry-of U ≡ just k → among (called U) (askers k ws) ≡ true

-- If all sessions with version k wish, their common part has no places.
Spent-at : List Wish → List (Member A) → Nat → Set
Spent-at {A} ws all k = (M : Member A) → M ∈ all → entry-of M ≡ just k → All (Asks-it k ws) all → (ds : List Bool) → agreed k ws ≡ just ds → Has-places ds M → ⊥

Spent : Wishing A → Set
Spent (wishing ws P) = (k : Nat) → Spent-at ws (Commons.members P) k

private
  -- What a command does that doesn't touch version k
  carry : (ws ws′ : List Wish) (all all′ : List (Member A)) (k : Nat) → ((U : Member A) → entry-of U ≡ just k → U ∈ all′ → U ∈ all) → ((U : Member A) → entry-of U ≡ just k → U ∈ all → U ∈ all′)
        → askers k ws′ ≡ askers k ws → agreed k ws′ ≡ agreed k ws → Spent-at ws all k → Spent-at ws′ all′ k
  carry ws ws′ all all′ k old new a g h M i e w ds d =
    h M (old M e i) e (all-of all (λ U j f → trans (cong (among (called U)) (sym a)) (one-of {P = Asks-it k ws′} all′ (new U f j) w f))) ds (trans (sym g) d)

  one-keeps : (ws : List Wish) (all : List (Member A)) (k : Nat) (U : Member A) → U ∈ all → entry-of U ≡ just k → among (called U) (askers k ws) ≡ false → Spent-at ws all k
  one-keeps ws all k U i e f M _ _ w ds _ _ = clash (trans (sym f) (one-of {P = Asks-it k ws} all i w e))

  -- Who is among those that ask has the version.
  asker-holds : (n k : Nat) (ws : List Wish) (all : List (Member A)) → All (Of all) ws → among n (askers k ws) ≡ true → Holds n k all
  asker-holds n k (wish m i bs ∷ ws) all (h , hs) a = by (k == i) refl a
    where
    by : (b : Bool) → (k == i) ≡ b → among n (askers-if b m (askers k ws)) ≡ true → Holds n k all
    by false _ a = asker-holds n k ws all hs a
    by true  d a = or (n == m) refl a
      where
      or : (c : Bool) → (n == m) ≡ c → (c || among n (askers k ws)) ≡ true → Holds n k all
      or true  e _ = subst (λ l → Holds n l all) (sym (==-reads k i d)) (subst (λ l → Holds l i all) (sym (==-reads n m e)) h)
      or false _ a = asker-holds n k ws all hs a

  holds-in : (n k : Nat) (all : List (Member A)) → Holds n k all → Σ (Member A) (λ U → (U ∈ all) × ((called U ≡ n) × (entry-of U ≡ just k)))
  holds-in n k (U ∷ Us) (inl h) = U , (inl refl , h)
  holds-in n k (U ∷ Us) (inr h) = by (holds-in n k Us h)
    where
    by : Σ _ (λ V → (V ∈ Us) × ((called V ≡ n) × (entry-of V ≡ just k))) → Σ _ (λ V → (V ∈ (U ∷ Us)) × ((called V ≡ n) × (entry-of V ≡ just k)))
    by (V , (i , h)) = V , (inr i , h)

  -- What n asked for doesn't concern version k, if n has another one.
  Not-about : Nat → Nat → List Wish → Set
  Not-about n k ws = All (λ w → (n == Wish.who w) ≡ true → (k == Wish.version w) ≡ false) ws

  unless-same : (n k : Nat) (ws : List Wish) → Not-about n k ws → (askers k (without n ws) ≡ askers k ws) × (agreed k (without n ws) ≡ agreed k ws)
  unless-same n k []                 _        = refl , refl
  unless-same n k (wish m i bs ∷ ws) (h , hs) = by (n == m) refl
    where
    rest = unless-same n k ws hs
    by : (b : Bool) → (n == m) ≡ b → let vs = kept-unless b (wish m i bs) (without n ws) in (askers k vs ≡ askers k (wish m i bs ∷ ws)) × (agreed k vs ≡ agreed k (wish m i bs ∷ ws))
    by false _ = cong (askers-if (k == i) m) (fst rest) , cong (agreed-if (k == i) bs) (snd rest)
    by true  e = trans (fst rest) (sym (cong (λ b → askers-if b m (askers k ws)) (h e))) , trans (snd rest) (sym (cong (λ b → agreed-if b bs (agreed k ws)) (h e)))

  beyond-same : (j k : Nat) (ws : List Wish) → (j ≡ k → ⊥) → (askers k (beyond j ws) ≡ askers k ws) × (agreed k (beyond j ws) ≡ agreed k ws)
  beyond-same j k []                 d = refl , refl
  beyond-same j k (wish m i bs ∷ ws) d = by (j == i) refl
    where
    rest = beyond-same j k ws d
    by : (b : Bool) → (j == i) ≡ b → let vs = kept-unless b (wish m i bs) (beyond j ws) in (askers k vs ≡ askers k (wish m i bs ∷ ws)) × (agreed k vs ≡ agreed k (wish m i bs ∷ ws))
    by false _ = cong (askers-if (k == i) m) (fst rest) , cong (agreed-if (k == i) bs) (snd rest)
    by true  e = trans (fst rest) (sym (cong (λ b → askers-if b m (askers k ws)) off)) , trans (snd rest) (sym (cong (λ b → agreed-if b bs (agreed k ws)) off))
      where
      off : (k == i) ≡ false
      off = no (k == i) refl
        where
        no : (b : Bool) → (k == i) ≡ b → b ≡ false
        no true  q = ⊥-elim (d (trans (==-reads j i e) (sym (==-reads k i q))))
        no false _ = refl

  -- n itself isn't among them any more.
  not-asking : (n k : Nat) (ws : List Wish) → among n (askers k (without n ws)) ≡ false
  not-asking n k []                 = refl
  not-asking n k (wish m i bs ∷ ws) = by (n == m) refl
    where
    by : (b : Bool) → (n == m) ≡ b → among n (askers k (kept-unless b (wish m i bs) (without n ws))) ≡ false
    by true  _ = not-asking n k ws
    by false e = go (k == i)
      where
      go : (b : Bool) → among n (askers-if b m (askers k (without n ws))) ≡ false
      go true  = trans (cong (_|| among n (askers k (without n ws))) e) (not-asking n k ws)
      go false = not-asking n k ws

  is-it : (e : Maybe Nat) (k : Nat) → (e ≡ just k) ⊎ (e ≡ just k → ⊥)
  is-it nothing  k = inr (λ ())
  is-it (just j) k = by (j == k) refl
    where
    by : (b : Bool) → (j == k) ≡ b → (just j ≡ just k) ⊎ (just j ≡ just k → ⊥)
    by true  h = inl (cong just (==-reads j k h))
    by false h = inr (λ q → clash (trans (sym h) (trans (cong (_== k) (just-is q)) (==-self k))))

------------------------------------------------------------------------
-- 2. An index is handed out.

private
  -- What holds for all sessions, for one of the members
  in-bare : {P : Tagged A → Set} (Us : List (Member A)) (U : Member A) → U ∈ Us → All P (bare Us) → P (Member.session U)
  in-bare {P = P} (V ∷ Vs) U (inl q) (h , _)  = subst (λ W → P (Member.session W)) q h
  in-bare         (V ∷ Vs) U (inr l) (_ , hs) = in-bare Vs U l hs

  -- A version that somebody has is older than the next one, and so is a name.
  under-of : (s b x i : Nat) (all : List (Member A)) → Sound s b (commons s b x i all) → (U : Member A) (k : Nat) → U ∈ all → entry-of U ≡ just k → suc k ≤ i
  under-of s b x i all Y U k j = fst (snd (in-bare {P = Fine x i} all U j (Kept.fine (Sound.as-one Y)))) k

  below : (s b x i : Nat) (all : List (Member A)) → Sound s b (commons s b x i all) → (U : Member A) → U ∈ all → suc (called U) ≤ x
  below s b x i all Y U j = snd (snd (in-bare {P = Fine x i} all U j (Kept.fine (Sound.as-one Y))))

  kin-of : (all : List (Member A)) → Pairs Akin all → (M U : Member A) (j : Nat) → M ∈ all → U ∈ all → entry-of M ≡ just j → entry-of U ≡ just j → Member.family M ≡ Member.family U
  kin-of (V ∷ Vs) (h , hs) M U j (inl p) (inl q) a b = cong Member.family (trans (sym p) q)
  kin-of (V ∷ Vs) (h , hs) M U j (inl p) (inr q) a b = Akin.one-family (subst (λ W → Akin W U) p (one-of Vs q h)) j a b
  kin-of (V ∷ Vs) (h , hs) M U j (inr p) (inl q) a b = sym (Akin.one-family (subst (λ W → Akin W M) q (one-of Vs p h)) j b a)
  kin-of (V ∷ Vs) (h , hs) M U j (inr p) (inr q) a b = kin-of Vs hs M U j p q a b

  alike-of : (all : List (Member A)) → Coherent (bare all) → (M U : Member A) (j : Nat) → M ∈ all → U ∈ all → entry-of M ≡ just j → entry-of U ≡ just j → content (Member.session M) ≡ content (Member.session U)
  alike-of (V ∷ Vs) (h , hs) M U j (inl p) (inl q) a b = cong (λ W → content (Member.session W)) (trans (sym p) q)
  alike-of (V ∷ Vs) (h , hs) M U j (inl p) (inr q) a b = subst (λ W → Alike (Member.session W) (Member.session U)) p (in-bare {P = Alike (Member.session V)} Vs U q h) j a b
  alike-of (V ∷ Vs) (h , hs) M U j (inr p) (inl q) a b = sym (subst (λ W → Alike (Member.session W) (Member.session M)) q (in-bare {P = Alike (Member.session V)} Vs M p h) j b a)
  alike-of (V ∷ Vs) (h , hs) M U j (inr p) (inr q) a b = alike-of Vs hs M U j p q a b

-- M gets a new version i, and with it those of its family that had M's old one, or none. If
-- nothing was left over at the other versions, nothing is at all.
handed-spent : (s b x i : Nat) (ws : List Wish) (all : List (Member A)) (M : Member A) (q : Question A) (S : Bounded A (Question.width q)) → Sound s b (commons s b x i all) → Bound ws all → M ∈ all
             → ((k : Nat) → (entry-of M ≡ just k → ⊥) → Spent-at ws all k) → (k : Nat) → Spent-at (Scan.replaced-if true (entry-of M) ws) (map (given (Member.family M) (entry-of M) q S i) all) k
handed-spent {A} s b x i ws all M q S Y B M-in old k = by (is-it (entry-of M) k) (is-it (just i) k)
  where
  f = Member.family M
  e = entry-of M
  g = given f e q S i
  ws′ = Scan.replaced-if true e ws
  served-is : (U : Member A) → served f e U ≡ true → g U ≡ member (tagged (live (called U) q S) (just i)) f
  served-is U h = cong (λ c → given-if c f q S i U) h
  M-gets : g M ≡ member (tagged (live (called M) q S) (just i)) f
  M-gets = served-is M (serves-itself (Member.session M) f)
  -- Of a session with version k after it, either it was served, or it is as before.
  before : (U : Member A) → entry-of U ≡ just k → U ∈ map g all → (just i ≡ just k) ⊎ Σ (Member A) (λ V → (V ∈ all) × ((V ≡ U) × (served f e V ≡ false)))
  before U h l = from (in-map g all U l)
    where
    from : Σ (Member A) (λ V → (V ∈ all) × (g V ≡ U)) → (just i ≡ just k) ⊎ Σ (Member A) (λ V → (V ∈ all) × ((V ≡ U) × (served f e V ≡ false)))
    from (V , (v , r)) = go (served f e V) refl
      where
      go : (c : Bool) → served f e V ≡ c → (just i ≡ just k) ⊎ Σ (Member A) (λ V → (V ∈ all) × ((V ≡ U) × (served f e V ≡ false)))
      go true  c = inl (trans (cong entry-of (trans (sym (served-is V c)) r)) h)
      go false c = inr (V , (v , (trans (sym (cong (λ d → given-if d f q S i V) c)) r , c)))
  wishes-same : (e ≡ just k → ⊥) → (askers k ws′ ≡ askers k ws) × (agreed k ws′ ≡ agreed k ws)
  wishes-same d = go e d
    where
    go : (e : Maybe Nat) → (e ≡ just k → ⊥) → (askers k (Scan.replaced-if true e ws) ≡ askers k ws) × (agreed k (Scan.replaced-if true e ws) ≡ agreed k ws)
    go nothing  d = refl , refl
    go (just j) d = beyond-same j k ws (λ p → d (cong just p))
  by : (e ≡ just k) ⊎ (e ≡ just k → ⊥) → (just i ≡ just k) ⊎ (just i ≡ just k → ⊥) → Spent-at ws′ (map g all) k
  -- The new version: M has it and doesn't wish.
  by (inl a) (inl c) = ⊥-elim (never i (under-of s b x i all Y M i M-in (trans a (sym c))))
  by (inr d) (inl c) = one-keeps ws′ (map g all) k (g M) (map-in g all M M-in) (trans (cong entry-of M-gets) c) (trans (cong (among (called (g M))) (fst (wishes-same d))) (no-asker (among (called (g M)) (askers k ws)) refl))
    where
    no-asker : (b : Bool) → among (called (g M)) (askers k ws) ≡ b → b ≡ false
    no-asker false _ = refl
    no-asker true  a = from (holds-in (called (g M)) k all (asker-holds (called (g M)) k ws all (Bound.held B) a))
      where
      from : Σ (Member A) (λ U → (U ∈ all) × ((called U ≡ called (g M)) × (entry-of U ≡ just k))) → true ≡ false
      from (U , (u , (_ , h))) = ⊥-elim (never i (under-of s b x i all Y U i u (trans h (sym c))))
  -- The old version: nobody has it any more.
  by (inl a) (inr c) = λ N n h _ _ _ _ → from (before N h n) h
    where
    from : {N : Member A} → (just i ≡ just k) ⊎ Σ (Member A) (λ V → (V ∈ all) × ((V ≡ N) × (served f e V ≡ false))) → entry-of N ≡ just k → ⊥
    from (inl p)                          h = c p
    from (inr (V , (v , (refl , off)))) h = clash (trans (sym off) on)
      where
      on : served f e V ≡ true
      on = trans (cong (λ l → if-kin (f == l) (no-other e (entry-of V))) (sym (kin-of all (Sound.kin Y) M V k M-in v a h)))
        (trans (cong (λ c → if-kin c (no-other e (entry-of V))) (==-self f)) (trans (cong (λ (p , r) → no-other p r) (pair a h)) (==-self k)))
        where
        pair : {p r p′ r′ : Maybe Nat} → p ≡ p′ → r ≡ r′ → _≡_ {A = Maybe Nat × Maybe Nat} (p , r) (p′ , r′)
        pair refl refl = refl
  -- Any other version
  by (inr d) (inr c) = carry ws ws′ all (map g all) k (λ U h u → from (before U h u)) (λ U h u → subst (_∈ map g all) (same-one U h) (map-in g all U u)) (fst (wishes-same d)) (snd (wishes-same d)) (old k d)
    where
    from : {U : Member A} → (just i ≡ just k) ⊎ Σ (Member A) (λ V → (V ∈ all) × ((V ≡ U) × (served f e V ≡ false))) → U ∈ all
    from (inl p)                     = ⊥-elim (c p)
    from (inr (V , (v , (refl , _)))) = v
    same-one : (U : Member A) → entry-of U ≡ just k → g U ≡ U
    same-one U h = untouched f e q S i k (other e d) U h
      where
      other : (e : Maybe Nat) → (e ≡ just k → ⊥) → no-other e (just k) ≡ false
      other nothing  _ = refl
      other (just j) d = no (j == k) refl
        where
        no : (b : Bool) → (j == k) ≡ b → b ≡ false
        no true  q = ⊥-elim (d (cong just (==-reads j k q)))
        no false _ = refl

------------------------------------------------------------------------
-- 3. A version is settled.

private
  -- If somebody has the version, there is a first one.
  first-holder : (j : Nat) (Us : List (Member A)) (M : Member A) → M ∈ Us → entry-of M ≡ just j → Σ (Member A) (λ N → holder j Us ≡ just N)
  first-holder {A} j (U ∷ Us) M i h = by (CA30K.Pool.is j (entry-of U)) refl i
    where
    by : (c : Bool) → CA30K.Pool.is j (entry-of U) ≡ c → M ∈ (U ∷ Us) → Σ (Member A) (λ N → holder-if c U (holder j Us) ≡ just N)
    by true  _ _       = U , refl
    by false c (inr l) = first-holder j Us M l h
    by false c (inl p) = clash (trans (sym c) (trans (cong (λ V → CA30K.Pool.is j (entry-of V)) p) (trans (cong (CA30K.Pool.is j) h) (==-self j))))

settle-spent : (s b x i : Nat) (ws : List Wish) (j : Nat) (all : List (Member A)) → Sound s b (commons s b x i all) → Bound ws all → ((k : Nat) → (just j ≡ just k → ⊥) → Spent-at ws all k)
             → Spent (Scan.settle ws j (commons s b x i all))
settle-spent {A} s b x i ws j all Y B old = found (holder j all) refl
  where
  P : Commons A
  P = commons s b x i all
  -- If settling changed nothing, nothing was left over.
  put-off : Scan.settle ws j P ≡ wishing ws P → Spent (wishing ws P)
  put-off same k = by (is-it (just j) k)
    where
    by : (just j ≡ just k) ⊎ (just j ≡ just k → ⊥) → Spent-at ws all k
    by (inr d) = old k d
    by (inl e) = subst (Spent-at ws all) (just-is e) at-j
      where
      at-j : Spent-at ws all j
      at-j M m h w ds a places = go (holder j all) refl
        where
        go : (r : Maybe (Member A)) → holder j all ≡ r → ⊥
        go nothing  o = not-just (trans (sym o) (snd (first-holder j all M m h)))
        go (just N) o = never (charge (bare all)) (subst (λ V → suc (charge (bare (Commons.members (Wishing.pool V)))) ≤ charge (bare all)) same (Given-back.less gone))
          where
          has = holder-has j all N o
          -- The first holder has the same places as M.
          its : Has-places ds N
          its = subst (λ (q , S) → suc (Bounded.used (evict ds S)) ≤ Bounded.used S) (alike-of all (Kept.alike (Sound.as-one Y)) M N j m (fst has) h (snd has)) places
          gone : Given-back ws j P (Scan.settle ws j P)
          gone = given-back-when s b x i ws j all Y B N o ds a (all-map (λ U a′ e → asker-wished (called U) j ds ws (agreed-inside j ws ds a) (a′ e)) all w) its
  found : (r : Maybe (Member A)) → holder j all ≡ r → Spent (Scan.settle ws j P)
  found nothing o = subst Spent (sym is) (put-off is)
    where
    is : Scan.settle ws j P ≡ wishing ws P
    is = cong (λ r → Scan.settled-for ws j r P) o
  found (just N@(member (tagged (live n q S) e) f)) o = part-by (agreed j ws) refl
    where
    has = holder-has j all N o
    part-by : (r : Maybe (List Bool)) → agreed j ws ≡ r → Spent (Scan.settle ws j P)
    part-by nothing a = subst Spent (sym is) (put-off is)
      where
      is : Scan.settle ws j P ≡ wishing ws P
      is = trans (cong (λ r → Scan.settled-for ws j r P) o) (cong (λ r → Scan.settled-by ws j r N P) a)
    part-by (just ds) a = by (clearing (keepers (askers j ws) j all) (Bounded.used S) (Bounded.used (evict ds S))) refl
      where
      by : (c : Clearing) → clearing (keepers (askers j ws) j all) (Bounded.used S) (Bounded.used (evict ds S)) ≡ c → Spent (Scan.settle ws j P)
      is : (c : Clearing) → clearing (keepers (askers j ws) j all) (Bounded.used S) (Bounded.used (evict ds S)) ≡ c → Scan.settle ws j P ≡ Scan.settled-as ws j c q (evict ds S) f P
      is c h = trans (cong (λ r → Scan.settled-for ws j r P) o) (trans (cong (λ r → Scan.settled-by ws j r N P) a) (cong (λ c → Scan.settled-as ws j c q (evict ds S) f P) h))
      by left  h = subst Spent (sym (is left h)) (put-off (is left h))
      by frees h = subst Spent (sym (is frees h)) (λ k → subst (λ d → Spent-at (Scan.replaced-if true d ws) (map (given f d q (evict ds S) i) all) k) (snd has)
        (handed-spent s b x i ws all N q (evict ds S) Y B (fst has) (λ k d → old k (λ p → d (trans (snd has) p))) k))

------------------------------------------------------------------------
-- 4. Each command

private
  Asks-found : (s b x i : Nat) → Maybe (Member A × List (Member A)) → Set
  Asks-found = CA31L.Kept.Asks

module _ {A : Set} (s b x i : Nat) (T : Index (Member A)) (ws : List Wish) (all : List (Member A)) (stand : Stands x T all) (Y : Sound s b (commons s b x i all)) (B : Bound ws all) (now : Spent (wishing ws (commons s b x i all))) where

  private
    Found : Set
    Found = Maybe (Member A × List (Member A))

    -- The one that was found stands in front, and what it wished is forgotten.
    module In-front (n : Nat) (M : Member A) (Ms : List (Member A)) (r : taken called n all ≡ just (M , Ms)) (f : find T (path n) ≡ just M) where

      to : (U : Member A) → U ∈ all → U ∈ (M ∷ Ms)
      to U u = subst (In-found U) r (taken-in n U all u)

      from : (U : Member A) → U ∈ (M ∷ Ms) → U ∈ all
      from U u = one-of (M ∷ Ms) u (subst (All-found (_∈ all)) r (taken-all (_∈ all) called n all (all-of all (λ _ u → u))))

      apart-from : (k : Nat) → (entry-of M ≡ just k → ⊥) → Not-about n k ws
      apart-from k d = all-map (λ w h a → no w h a (k == Wish.version w) refl) ws (Bound.held B)
        where
        no : (w : Wish) → Of all w → (n == Wish.who w) ≡ true → (c : Bool) → (k == Wish.version w) ≡ c → c ≡ false
        no w h a false _ = refl
        no w h a true  c = ⊥-elim (d (trans (its-version n (Wish.version w) T all M (Stands.there stand) f (subst (λ m → Holds m (Wish.version w) all) (sym (==-reads n (Wish.who w) a)) h)) (cong just (sym (==-reads k (Wish.version w) c)))))

      others-spent : (k : Nat) → (entry-of M ≡ just k → ⊥) → Spent-at (without n ws) (M ∷ Ms) k
      others-spent k d = carry ws (without n ws) all (M ∷ Ms) k (λ U _ → from U) (λ U _ → to U) (fst same) (snd same) (now k)
        where same = unless-same n k ws (apart-from k d)

      -- It is itself no asker.
      own-spent : (k : Nat) → (n == called M) ≡ true → entry-of M ≡ just k → Spent-at (without n ws) (M ∷ Ms) k
      own-spent k c h = one-keeps (without n ws) (M ∷ Ms) k M (inl refl) h (subst (λ m → among m (askers k (without n ws)) ≡ false) (==-reads n (called M) c) (not-asking n k ws))

  open-spent : (c : Bool) (q : Question A) → Spent (wishing ws (snd (Shared.on-open s b x i c all q)))
  open-spent false q                      = now
  open-spent true  q@(question w vs f δ r) = λ k → carry ws ws all (_ ∷ all) k (λ { U h (inl refl) → not-just h ; U h (inr u) → u }) (λ U _ u → inr u) refl refl (now k)

  fork-spent : (n : Nat) (c : Bool) (r : Found) → taken called n all ≡ r → Taken s b x i T all no-rows stand n r → Spent (wishing ws (snd (Shared.on-fork s b x i c all r)))
  fork-spent n true  nothing  _ _ = now
  fork-spent n false nothing  _ _ = now
  fork-spent n false (just _) _ _ = now
  fork-spent n true  (just (M@(member (tagged (live m q S) e) f) , Ms)) r (g , _) = λ k → by k (is-it e k)
    where
    open In-front n M Ms r g
    N : Member A
    N = member (tagged (live x q S) e) f
    by : (k : Nat) → (e ≡ just k) ⊎ (e ≡ just k → ⊥) → Spent-at ws (N ∷ M ∷ Ms) k
    by k (inr d) = carry ws ws all (N ∷ M ∷ Ms) k (λ { U h (inl refl) → ⊥-elim (d h) ; U h (inr u) → from U u }) (λ U _ u → inr (to U u)) refl refl (now k)
    by k (inl h) = one-keeps ws (N ∷ M ∷ Ms) k N (inl refl) h (no-asker (among x (askers k ws)) refl)
      where
      no-asker : (c : Bool) → among x (askers k ws) ≡ c → c ≡ false
      no-asker false _ = refl
      no-asker true  a = go (holds-in x k all (asker-holds x k ws all (Bound.held B) a))
        where
        go : Σ (Member A) (λ U → (U ∈ all) × ((called U ≡ x) × (entry-of U ≡ just k))) → true ≡ false
        go (U , (u , (p , _))) = ⊥-elim (never x (subst (λ m → suc m ≤ x) p (below s b x i all Y U u)))

  lookup-spent : (n k : Nat) (r : Found) → taken called n all ≡ r → Taken s b x i T all no-rows stand n r → Is-named n r → Bound-found ws r → Asks-found s b x i r
               → Spent (snd (Scan.after-lookup ws i n r (Shared.on-lookup s b x i k all r)))
  lookup-spent n k nothing         _ _       _ _  _ = now
  lookup-spent n k (just (M@(member (tagged (live m q S) e) f) , Ms)) r (g , _) c B′ Q = by (growth (wants S k) (Bounded.used S) (charge (bare (Shared.others f e Ms))) b)
    where
    open In-front n M Ms r g
    ws′ = without n ws
    Y′ : Sound s b (commons s b x i (M ∷ Ms))
    Y′ = asking-sound s b x i M Ms Q
    next-is : (i : Nat) → (i < suc i) ≡ true
    next-is zero    = refl
    next-is (suc i) = next-is i
    not-less : (i : Nat) → (i < i) ≡ false
    not-less zero    = refl
    not-less (suc i) = not-less i
    by : (d : Keeping) → Spent (snd (Scan.after-lookup ws i n (just (M , Ms)) (Shared.looked-up-as s b x i k d (M , Ms))))
    by stays = λ l → subst (λ d → Spent-at (Scan.replaced-if d e ws′) (M ∷ Ms) l) (sym (not-less i)) (at l (is-it e l))
      where
      at : (l : Nat) → (e ≡ just l) ⊎ (e ≡ just l → ⊥) → Spent-at ws′ (M ∷ Ms) l
      at l (inl h) = own-spent l c h
      at l (inr d) = others-spent l d
    by grows = λ l → subst (λ d → Spent-at (Scan.replaced-if d e ws′) (new-one ∷ map h Ms) l) (sym (next-is i))
      (subst (λ N → Spent-at (Scan.replaced-if true e ws′) (N ∷ map h Ms) l) (cong (λ d → given-if d f q S′ i M) (serves-itself (Member.session M) f))
        (handed-spent s b x i ws′ (M ∷ Ms) M q S′ Y′ (more-there M (rest-bound n ws M Ms c B′)) (inl refl) others-spent l))
      where
      S′ = snd (request (limited (Bounded.used S + wants S k) S) k)
      h  = given f e q S′ i
      new-one : Member A
      new-one = member (tagged (live m q S′) (just i)) f

  release-spent : (n : Nat) (r : Found) → taken called n all ≡ r → Taken s b x i T all no-rows stand n r → Is-named n r → Bound-found ws r → Sound s b (snd (Shared.on-release s b x i all r))
                → Spent (snd (Scan.on-leave ws s b x i n all r))
  release-spent n nothing  _ _ _ _ _ = now
  release-spent n (just (M@(member (tagged S e) f) , Ms)) r (g , _) c B′ Y′ = by e refl
    where
    open In-front n M Ms r g
    -- At any other version the one that goes makes no difference.
    rest-spent : (k : Nat) → (e ≡ just k → ⊥) → Spent-at (without n ws) Ms k
    rest-spent k d = carry (without n ws) (without n ws) (M ∷ Ms) Ms k (λ U _ u → inr u) (λ { U h (inl refl) → ⊥-elim (d h) ; U h (inr u) → u }) refl refl (others-spent k d)
    by : (e′ : Maybe Nat) → e ≡ e′ → Spent (Scan.settle-at (without n ws) e′ (commons s b x i Ms))
    by nothing  h = λ k → rest-spent k (λ p → not-just (trans (sym h) p))
    by (just j) h = settle-spent s b x i (without n ws) j Ms Y′ (rest-bound n ws M Ms c B′) (λ k d → rest-spent k (λ p → d (trans (sym h) p)))

  clear-spent : (n : Nat) (bs : List Bool) (r : Found) → taken called n all ≡ r → Taken s b x i T all no-rows stand n r → Is-named n r → Bound-found ws r → Asks-found s b x i r → Spent (snd (Scan.on-wish ws s b x i bs all r))
  clear-spent n bs nothing _ _ _ _ _ = now
  clear-spent n bs (just (M@(member (tagged (live m q S) nothing) f) , Ms))  r (g , _) c B′ Q = λ k → carry ws ws all (M ∷ Ms) k (λ U _ → from U) (λ U _ → to U) refl refl (now k)
    where open In-front n M Ms r g
  clear-spent n bs (just (M@(member (tagged (live m q S) (just j)) f) , Ms)) r (g , _) c B′ Q =
    subst (λ y → Spent (Scan.settle (wish y j bs ∷ without y ws) j (commons s b x i (M ∷ Ms)))) (==-reads n m c)
      (settle-spent s b x i (wish n j bs ∷ without n ws) j (M ∷ Ms) (asking-sound s b x i M Ms Q) now-bound (λ k d → subst₂ k d (others-spent k d)))
    where
    open In-front n M Ms r g
    rest = rest-bound n ws M Ms c B′
    now-bound : Bound (wish n j bs ∷ without n ws) (M ∷ Ms)
    now-bound = bound (inl (sym (==-reads n m c) , refl) , all-map (λ _ → inr) (without n ws) (Bound.held rest))
      (all-map (λ w → snd) (without n ws) (CA33L.Bound.unless-all (λ w → n == Wish.who w) ws (Bound.held B)) , Bound.apart rest)
    subst₂ : (k : Nat) → (just j ≡ just k → ⊥) → Spent-at (without n ws) (M ∷ Ms) k → Spent-at (wish n j bs ∷ without n ws) (M ∷ Ms) k
    subst₂ k d = carry (without n ws) (wish n j bs ∷ without n ws) (M ∷ Ms) (M ∷ Ms) k (λ _ _ u → u) (λ _ _ u → u) (cong (λ c → askers-if c n (askers k (without n ws))) off) (cong (λ c → agreed-if c bs (agreed k (without n ws))) off)
      where
      off : (k == j) ≡ false
      off = no (k == j) refl
        where
        no : (c : Bool) → (k == j) ≡ c → c ≡ false
        no false _ = refl
        no true  p = ⊥-elim (d (cong just (sym (==-reads k j p))))

step-spent : (s b : Nat) (c : Command A) (V : Heeding A) (L : Ledger) (Q : Wishing A) → Matched s b V L Q → Fine-state s b Q → Spent Q → Spent (snd (Scan.step c Q))
step-spent {A} s b c (heeding (grouped (named _ _ x i m T) F) W) L (wishing ws (commons s″ b″ x′ i′ all)) (matched t _ E _) K now = by (fst (Same.beside E)) (Kept.limits (Sound.as-one (Fine-state.pool-sound K)))
  where
  P = commons s″ b″ x′ i′ all
  by : _ → (s″ ≡ s) × (b″ ≡ b) → Spent (snd (Scan.step c (wishing ws P)))
  by (_ , (_ , (refl , _))) (refl , refl) = each-one c
    where
    stand = snd (snd (Same.beside E))
    Y = Fine-state.pool-sound K
    B = Fine-state.all-bound K
    is = λ n → taken-is s b x i′ T all no-rows stand n
    each-one : (c : Command A) → Spent (snd (Scan.step c (wishing ws P)))
    each-one (open-new q)  = open-spent s b x i′ T ws all stand Y B now (length all < s) q
    each-one (fork n)     = fork-spent s b x i′ T ws all stand Y B now n (length all < s) (taken called n all) refl (is n)
    each-one (lookup n k) = lookup-spent s b x i′ T ws all stand Y B now n k (taken called n all) refl (is n) (found-named n all) (found-bound n ws all B) (found-asking s b x i′ n all Y)
    each-one (release n)  = release-spent s b x i′ T ws all stand Y B now n (taken called n all) refl (is n) (found-named n all) (found-bound n ws all B) (fst (told-sound s b (release n) P Y))
    each-one (clear n bs) = clear-spent s b x i′ T ws all stand Y B now n bs (taken called n all) refl (is n) (found-named n all) (found-bound n ws all B) (found-asking s b x i′ n all Y)

------------------------------------------------------------------------
-- 5. Any history, read from the maps

-- So many sessions have version j, and so many wishes are about it.
holders : Nat → Said A → Nat
holders j (_ , L) = holders-by j L

wishing-now : Nat → Said A → Asks
wishing-now j ((_ , V) , _) = asks-of j (Heeding.wishes V)

Under-name : Nat → Said A → Maybe (Member A)
Under-name n ((_ , V) , _) = find (Named.sessions (Grouped.pool (Heeding.state V))) (path n)

-- If as many wish as have the version, the common part of a session's index has no places.
Nothing-left : Said A → Set
Nothing-left {A} r = (j n : Nat) (M : Member A) (ds : List Bool) → Under-name n r ≡ just M → entry-of M ≡ just j → holders j r ≡ Asks.many (wishing-now j r) → agreed-in (Asks.parts (wishing-now j r)) ≡ just ds → Has-places ds M → ⊥

private
  less-all : (a : Nat) → a - a ≡ 0
  less-all zero    = refl
  less-all (suc a) = less-all a

  read-spent : (s b : Nat) (r : Said A) (o : _) (Q : Wishing A) → Follow s b r (o , Q) → Fine-state s b Q → Spent Q → Nothing-left r
  read-spent {A} s b ((_ , heeding (grouped (named _ _ x i m T) F) W) , L) o (wishing ws (commons s″ b″ x′ i′ all)) (_ , matched t Z E H) K now j n M ds f h c a =
    by (fst (Same.beside E)) (Kept.limits (Sound.as-one (Fine-state.pool-sound K)))
    where
    by : _ → (s″ ≡ s) × (b″ ≡ b) → Has-places ds M → ⊥
    by (refl , (refl , (refl , refl))) (refl , refl) = now j M there h (only-those-named (askers j ws) j all none) ds (trans (sym (same-agreed j ws (Asks.parts (asks-of j W)) (Bound.apart B) (Shows.parts-same H j))) a)
      where
      B = Fine-state.all-bound K
      stand = snd (snd (Same.beside E))
      none : keepers (askers j ws) j all ≡ 0
      none = trans (sym (keepers-left s b x i m T F L t all W ws j Z E B H)) (trans (cong (_- number j ws) (trans c (Shows.many-same H j))) (less-all (number j ws)))
      there : M ∈ all
      there = go (taken called n all) (taken-is s b x i T all t stand n) (taken-all (_∈ all) called n all (all-of all (λ _ u → u)))
        where
        go : (r : Maybe (Member A × List (Member A))) → Taken s b x i T all t stand n r → All-found (_∈ all) r → M ∈ all
        go nothing        (e , _) _       = not-just (trans (sym e) f)
        go (just (N , _)) (e , _) (u , _) = subst (_∈ all) (just-is (trans (sym e) f)) u

module _ {A : Set} (s b : Nat) (cs : List (Command A)) where

  private
    R : List (Said A)
    R = wished cs (nobody-asks s b) no-entries
    H = Scan.steps cs (no-wishes {A} s b)

    spent-all : (cs : List (Command A)) (V : Heeding A) (L : Ledger) (Q : Wishing A) → Matched s b V L Q → Fine-state s b Q → Spent Q → All Nothing-left (wished cs V L)
    spent-all []       V L Q Z K E = tt
    spent-all (c ∷ cs) V L Q Z K E = subst (All Nothing-left) (sym (onward-is (wished cs) (by-wish c V L)))
      (read-spent s b (by-wish c V L) (fst (Scan.step c Q)) (snd (Scan.step c Q)) now fine next , spent-all cs (snd (fst (by-wish c V L))) (snd (by-wish c V L)) (snd (Scan.step c Q)) (snd now) fine next)
      where
      now  = command-same s b c V L Q Z K
      fine = fst (step-sound s b c Q K)
      next = step-spent s b c V L Q Z K E

  -- Whatever all sessions with a version give up is gone, after every command.
  nothing-left-over : All Nothing-left R
  nothing-left-over = spent-all cs (nobody-asks s b) no-entries (no-wishes s b) (at-first s b) (fine-none s b) (λ k M ())

  -- The row of each version counts those that keep it, whom the scan finds, and the wishes.
  accounted : Beside-each s b (λ r u → (j : Nat) → holders j r ≡ keepers (askers j (Wishing.wishes (snd u))) j (Commons.members (Wishing.pool (snd u))) + Asks.many (wishing-now j r)) R H
  accounted = from-along s b (λ r u h K j → count r u h K j) R H (alongside s b cs)
    where
    count : (r : Said A) (u : _) → Follow s b r u → Fine-state s b (snd u) → (j : Nat) → holders j r ≡ keepers (askers j (Wishing.wishes (snd u))) j (Commons.members (Wishing.pool (snd u))) + Asks.many (wishing-now j r)
    count ((_ , heeding (grouped (named _ _ x i m T) F) W) , L) (_ , wishing ws (commons s″ b″ x′ i′ all)) (_ , matched t Z E H) K j = by (fst (Same.beside E)) (Kept.limits (Sound.as-one (Fine-state.pool-sound K)))
      where
      by : _ → (s″ ≡ s) × (b″ ≡ b) → holders-by j L ≡ keepers (askers j ws) j all + Asks.many (asks-of j W)
      by (refl , (refl , (refl , refl))) (refl , refl) = trans (each-counted s b x i m T F L t all W ws j Z E (Fine-state.all-bound K) H) (cong (keepers (askers j ws) j all +_) (sym (Shows.many-same H j)))
