{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32L, what stays true after each act of any history, also if CA31L's own clears are
-- among them. The entries, each counted once, have at most as many places as the budget
-- (`within`). What is told is what CA31L tells, at any two budgets (`as-in-CA31L`). A clear by
-- several either changes nothing or makes the charge less (`gives-back`), and takes an index
-- only from sessions that were named (`only-those-named`). Without CA31L's own clears, a family
-- always has one index (`united`).
module CA32L.Kept where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_ ; _==_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (_≤ᵇ_ ; Means ; tested ; +-comm ; +-assoc ; +-mono)
open import CA14C.Program using (map)
open import CA14C.Project using () renaming (size to length)
open import CA28Q.Bounded using (Bounded ; bounded ; evict ; places)
open import CA27G.Index using (session)
open import CA29I.Fresh using (All ; All-found ; taken-all ; map-found ; map-length ; Account ; account ; Seen ; seen ; expected ; expected-of ; clear-in ; evict-good)
open import CA29I.Pool using (among)
open import CA30K.Pool using (Question ; Live ; live ; taken ; Tagged ; tagged ; charge-of ; charge ; adds-to ; if-first ; referred ; is ; Command ; open-new ; fork ; lookup ; release ; clear ; cleared)
open import CA30K.Charge using (==-self ; ==-reads ; ==-flip ; content ; Alike ; Kept ; kept ; Reordered ; Splits ; taken-splits)
open import CA30K.Fresh using (entry ; entries-of ; taken-map)
open import CA31L.Kept as Before using (Found ; bare-found ; taken-bare ; Akin ; Uniform ; uniform-flip ; Pairs ; Pairs-found ; taken-pairs ; Sound ; sound ; none-sound ; Asking ; Asks ; asking ; asking-sound ; found-asking ; module Longer ; Replies ; told-sound ; Not-clear ; told-uniform)
open import CA32L.Thrift

private variable
  A E F : Set

private
  two : {X Y Z : Set} (f : X → Y → Z) {a a′ : X} {b b′ : Y} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
  two f refl refl = refl

  all-map : {P Q : E → Set} → ({x : E} → P x → Q x) → (xs : List E) → All P xs → All Q xs
  all-map f []       h        = tt
  all-map f (x ∷ xs) (h , hs) = f h , all-map f xs hs

  all-both : {P Q R : E → Set} → ((x : E) → P x → Q x → R x) → (xs : List E) → All P xs → All Q xs → All R xs
  all-both f []       h        g        = tt
  all-both f (x ∷ xs) (h , hs) (g , gs) = f x h g , all-both f xs hs gs

------------------------------------------------------------------------
-- 1. The charge of a family's index: its places, and what the others have

-- Whoever has this entry is of this family, and has so many places.
Has-same : (family entry places : Nat) → Member A → Set
Has-same f j u U = entry-of U ≡ just j → (f ≡ Member.family U) × (charge-of (Member.session U) ≡ u)

shared-charge : (f j u : Nat) (Us : List (Member A)) → All (Has-same f j u) Us
              → (adds-to (just j) u (bare Us) + charge (bare Us) ≡ u + charge (bare (others f (just j) Us)))
              × ((k : Nat) → (k == j) ≡ false → referred k (bare Us) ≡ referred k (bare (others f (just j) Us)))
shared-charge f j u []       h        = refl , λ k d → refl
shared-charge f j u (U ∷ Us) (h , hs) = by (entry-of U) refl
  where
  rest = shared-charge f j u Us hs
  Bs = bare Us
  Os = bare (others f (just j) Us)
  c  = charge-of (Member.session U)
  swap : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
  swap a b c = trans (sym (+-assoc a b c)) (trans (cong (_+ c) (+-comm a b)) (+-assoc b a c))
  Is : Maybe Nat → List (Member _) → Set
  Is e Ws = (if-first (is j e || referred j Bs) u + (adds-to e c Bs + charge Bs) ≡ u + charge (bare Ws))
          × ((k : Nat) → (k == j) ≡ false → (is k e || referred k Bs) ≡ referred k (bare Ws))
  -- What is served, by its entry
  its : Maybe Nat → Bool
  its e = if-kin (f == Member.family U) (no-other (just j) e)
  with-entry : (e : Maybe Nat) → entry-of U ≡ e → Is e (others-if (its e) U (others f (just j) Us)) → Is (entry-of U) (others f (just j) (U ∷ Us))
  with-entry e q h = subst (λ d → Is d (others-if (its d) U (others f (just j) Us))) (sym q) h
  none : (b : Bool) → entry-of U ≡ nothing → Is nothing (others-if (if-kin b true) U (others f (just j) Us))
  none true  q = rest
  none false q = trans (fst rest) (cong (λ d → u + (adds-to d c Os + charge Os)) (sym q)) , λ k d → trans (snd rest k d) (cong (λ e → is k e || referred k Os) (sym q))
  same : entry-of U ≡ just j → Is (just j) (others-if (its (just j)) U (others f (just j) Us))
  same q = subst (λ b → Is (just j) (others-if b U (others f (just j) Us))) (sym served-is)
    (trans (two (λ b v → if-first (b || referred j Bs) u + (if-first (referred j Bs) v + charge Bs)) (==-self j) (snd (h q))) (fst rest)
    , λ k d → trans (cong (_|| referred k Bs) d) (snd rest k d))
    where
    served-is : its (just j) ≡ true
    served-is = trans (cong (λ g → if-kin (f == g) (j == j)) (sym (fst (h q)))) (trans (cong (λ b → if-kin b (j == j)) (==-self f)) (==-self j))
  other : (i : Nat) → (j == i) ≡ false → entry-of U ≡ just i → Is (just i) (others-if (its (just i)) U (others f (just j) Us))
  other i d q = subst (λ b → Is (just i) (others-if b U (others f (just j) Us))) (sym (trans (cong (if-kin (f == Member.family U)) d) (no-kin (f == Member.family U))))
    ( trans (cong (λ b → if-first (b || referred j Bs) u + (if-first (referred i Bs) c + charge Bs)) d)
        (trans (swap (if-first (referred j Bs) u) (if-first (referred i Bs) c) (charge Bs))
          (trans (two _+_ (cong (λ b → if-first b c) (snd rest i (trans (==-flip i j) d))) (fst rest))
            (trans (swap (if-first (referred i Os) c) u (charge Os)) (cong (λ e → u + (adds-to e c Os + charge Os)) (sym q)))))
    , λ k n → trans (cong ((k == i) ||_) (snd rest k n)) (cong (λ e → is k e || referred k Os) (sym q)))
    where
    no-kin : (b : Bool) → if-kin b false ≡ false
    no-kin true  = refl
    no-kin false = refl
  by : (e : Maybe Nat) → entry-of U ≡ e → Is (entry-of U) (others f (just j) (U ∷ Us))
  by nothing  q = with-entry nothing q (none (f == Member.family U) q)
  by (just i) q = with-entry (just i) q (go (j == i) refl)
    where
    go : (b : Bool) → (j == i) ≡ b → Is (just i) (others-if (its (just i)) U (others f (just j) Us))
    go true  d with ==-reads j i d
    ... | refl = same q
    go false d = other i d q

------------------------------------------------------------------------
-- 2. When a clear is made

private
  frees-when : (k u u′ : Nat) → clearing k u u′ ≡ frees → (k ≡ 0) × (suc u′ ≤ u)
  frees-when zero    u u′ e = refl , by (suc u′ ≤ᵇ u) e (tested (suc u′) u)
    where
    by : (b : Bool) → clearing-if b ≡ frees → Means (suc u′) u b → suc u′ ≤ u
    by true  _ h = h
    by false ()
  frees-when (suc _) u u′ ()

  both-zero : (a b : Nat) → a + b ≡ 0 → (a ≡ 0) × (b ≡ 0)
  both-zero zero    b h = refl , h
  both-zero (suc _) b ()

-- If nobody keeps the index, each session that had it was named.
only-those-named : (ns : List Nat) (j : Nat) (Us : List (Member A)) → keepers ns j Us ≡ 0 → All (λ U → entry-of U ≡ just j → among (called U) ns ≡ true) Us
only-those-named ns j []       z = tt
only-those-named ns j (U ∷ Us) z = (λ q → by (among (called U) ns) refl (trans (sym (cong (λ b → keeps-if b (among (called U) ns)) (trans (cong (is j) q) (==-self j)))) (fst (both-zero (keeps ns j U) _ z))))
  , only-those-named ns j Us (snd (both-zero (keeps ns j U) _ z))
  where
  by : (b : Bool) → among (called U) ns ≡ b → keeps-if true (among (called U) ns) ≡ 0 → among (called U) ns ≡ true
  by true  h _ = h
  by false h g with trans (sym (cong (keeps-if true) h)) g
  ... | ()

------------------------------------------------------------------------
-- 3. A clear by several

module _ {A : Set} (s b x i : Nat) (ns : List Nat) (bs : List Bool) (n : Nat) (q : Question A) (S : Bounded A (Question.width q)) (j f : Nat) (Ms : List (Member A)) where

  private
    S′ = evict bs S
    M : Member A
    M = member (tagged (live n q S) (just j)) f
    module L = Longer s b x i n q S (just j) f Ms S′
    honest : {m : Nat} (bs : List Bool) (S : Bounded A m) → Bounded.used (evict bs S) ≡ places (Bounded.index (evict bs S))
    honest bs (bounded _ _ _ _ (session _ _ _ _)) = refl

  -- What the pool is charged before
  charged-before : Asking s b x i M Ms → charge (bare (M ∷ Ms)) ≡ Bounded.used S + charge (bare (others f (just j) Ms))
  charged-before Q = fst (shared-charge f j (Bounded.used S) Ms (all-both (λ U a k e → Akin.one-family k j refl e , same-places (Member.session U) (a j refl e)) Ms (fst (Asking.alike Q)) (fst (Asking.kin Q))))
    where
    same-places : (T : Tagged A) → (q , S) ≡ content T → charge-of T ≡ Bounded.used S
    same-places (tagged (live _ _ _) _) h = cong (λ c → Bounded.used (snd c)) (sym h)

  private
    module Freed (Q : Asking s b x i M Ms) (less : suc (Bounded.used S′) ≤ Bounded.used S) where
      o = charge (bare (others f (just j) Ms))
      fewer : suc (Bounded.used S′ + o) ≤ charge (bare (M ∷ Ms))
      fewer = subst (suc (Bounded.used S′ + o) ≤_) (sym (charged-before Q)) (+-mono (suc (Bounded.used S′)) (Bounded.used S) o o less (≤-refl o))
      fits : (Bounded.used S′ + o) ≤ b
      fits = ≤-trans (Bounded.used S′ + o) (suc (Bounded.used S′ + o)) b (next-is (Bounded.used S′ + o)) (≤-trans (suc (Bounded.used S′ + o)) (charge (bare (M ∷ Ms))) b fewer (Asking.enough Q))
        where
        next-is : (m : Nat) → m ≤ suc m
        next-is m = Kics.Runtime.≤-suc m m (≤-refl m)
      right = evict-good q bs S (fst (Asking.good Q))
      next = L.now-asking Q (honest bs S) right fits
      same-names = L.same-entries Q (honest bs S) right fits
      charged-after : charge (bare (L.new-one ∷ map L.g Ms)) ≡ Bounded.used S′ + o
      charged-after = fst (Before.given-charge f (just j) q S′ i Ms (all-map (λ F → fst (snd F)) Ms (snd (Asking.fine Q))))

  Outcome-of : Told A → Set
  Outcome-of r = Sound s b (snd r) × Replies (Seen.cleared , account s x (map entry (bare (M ∷ Ms)))) r
               × ((snd r ≡ commons s b x i (M ∷ Ms)) ⊎ (suc (charge (bare (Commons.members (snd r)))) ≤ charge (bare (M ∷ Ms))))

  back-sound : Asking s b x i M Ms → (c : Clearing) → clearing (keepers ns j Ms) (Bounded.used S) (Bounded.used S′) ≡ c → Outcome-of (given-back s b x i c n q S S′ f j Ms)
  back-sound Q left  _ = asking-sound s b x i M Ms Q , (refl , refl) , inl refl
  back-sound Q frees e = asking-sound s b x (suc i) L.new-one (map L.g Ms) next , (refl , cong (λ es → account s x ((n , q) ∷ es)) same-names) , inr (subst (λ c → suc c ≤ charge (bare (M ∷ Ms))) (sym charged-after) fewer)
    where open Freed Q (snd (frees-when (keepers ns j Ms) (Bounded.used S) (Bounded.used S′) e))

  back-uniform : (c : Clearing) → Pairs Uniform (M ∷ Ms) → Pairs Uniform (Commons.members (snd (given-back s b x i c n q S S′ f j Ms)))
  back-uniform left  h        = h
  back-uniform frees (h , hs) = subst (Pairs Uniform) L.as-given (pairs-map (M ∷ Ms) ((λ _ → refl , refl) , h) (h , hs))
    where
    pairs-map : (Us : List (Member A)) → All (Uniform M) Us → Pairs Uniform Us → Pairs Uniform (map L.g Us)
    pairs-map []       _        _        = tt
    pairs-map (U ∷ Us) (u , us) (r , rs) = row Us us r , pairs-map Us us rs
      where
      row : (Vs : List (Member A)) → All (Uniform M) Vs → All (Uniform U) Vs → All (Uniform (L.g U)) (map L.g Vs)
      row []       _        _        = tt
      row (V ∷ Vs) (v , vs) (a , as) = L.given-uniform U V u v a , row Vs vs as

------------------------------------------------------------------------
-- 4. One act

-- A clear by several leaves the charge as it is, or makes it less.
Not-more : Act A → Commons A → Told A → Set
Not-more (each _)         P r = ⊤
Not-more (together _ _ _) P r = (charge (bare (Commons.members (snd r))) ≡ charge (bare (Commons.members P))) ⊎ (suc (charge (bare (Commons.members (snd r)))) ≤ charge (bare (Commons.members P)))

act-sound : (s b : Nat) (a : Act A) (P : Commons A) → Sound s b P → Sound s b (snd (act a P)) × Replies (expected-of (as-command a) (entries-of (as-pool P))) (act a P) × Not-more a P (act a P)
act-sound s b (each c) P Z = fst now , snd now , tt
  where now = told-sound s b c P Z
act-sound {A} s b (together n ns bs) (commons .s .b x i all) Z@(sound (kept (refl , refl) _ c _ _) _ _ _) =
  subst (λ r → Sound s b (snd (act (together n ns bs) P)) × Replies (clear-in s x (map entry (bare all)) r) (act (together n ns bs) P) × Not-more (together n ns bs) P (act (together n ns bs) P))
    (sym (trans (taken-map n (bare all)) (cong (map-found entry) (taken-bare n all)))) (go (taken called n all) (found-asking s b x i n all Z) (subst (Splits (bare all)) (taken-bare n all) (taken-splits n (bare all) c)))
  where
  P = commons s b x i all
  Goal : Found A → Set
  Goal r = Sound s b (snd (on-together s b x i ns bs all r)) × Replies (clear-in s x (map entry (bare all)) (map-found entry (bare-found r))) (on-together s b x i ns bs all r)
         × Not-more (together n ns bs) P (on-together s b x i ns bs all r)
  go : (r : Found A) → Asks s b x i r → Splits (bare all) (bare-found r) → Goal r
  go nothing                                               _ _ = Z , (refl , refl) , inl refl
  go (just (M@(member (tagged (live m q S) nothing) f) , Ms))  Q R = asking-sound s b x i M Ms Q , (refl , refl) , inl (sym (Reordered.charged R))
  go (just (M@(member (tagged (live m q S) (just j)) f) , Ms)) Q R = fst was , fst (snd was) , less (snd (snd was))
    where
    r = on-together s b x i ns bs all (just (M , Ms))
    was = back-sound s b x i ns bs m q S j f Ms Q (clearing (keepers ns j Ms) (Bounded.used S) (Bounded.used (evict bs S))) refl
    less : (snd r ≡ commons s b x i (M ∷ Ms)) ⊎ (suc (charge (bare (Commons.members (snd r)))) ≤ charge (bare (M ∷ Ms))) → Not-more (together n ns bs) P r
    less (inl e) = inl (trans (cong (λ P → charge (bare (Commons.members P))) e) (sym (Reordered.charged R)))
    less (inr l) = inr (subst (suc (charge (bare (Commons.members (snd r)))) ≤_) (sym (Reordered.charged R)) l)

-- Nobody goes apart.
Not-alone : Act A → Set
Not-alone (each c)         = Not-clear c
Not-alone (together _ _ _) = ⊤

act-uniform : (s b : Nat) (a : Act A) → Not-alone a → (P : Commons A) → Sound s b P → Pairs Uniform (Commons.members P) → Pairs Uniform (Commons.members (snd (act a P)))
act-uniform s b (each c) no P Z H = told-uniform s b c no P Z H
act-uniform {A} s b (together n ns bs) _ (commons .s .b x i all) (sound (kept (refl , refl) _ _ _ _) _ _ _) H = go (taken called n all) (taken-pairs Uniform uniform-flip called n all H)
  where
  go : (r : Found A) → Pairs-found Uniform r → Pairs Uniform (Commons.members (snd (on-together s b x i ns bs all r)))
  go nothing                                               _ = H
  go (just (member (tagged (live m q S) nothing) f , Ms))  h = h
  go (just (member (tagged (live m q S) (just j)) f , Ms)) h = back-uniform s b x i ns bs m q S j f Ms (clearing (keepers ns j Ms) (Bounded.used S) (Bounded.used (evict bs S))) h

------------------------------------------------------------------------
-- 5. Any history

seen-by : List (Act A) → Commons A → List (Seen A)
seen-by as P = map (λ r → seen (fst r)) (acts as P)

acts-sound : (s b : Nat) (as : List (Act A)) (P : Commons A) → Sound s b P → All (λ r → Sound s b (snd r)) (acts as P) × (seen-by as P ≡ expected (map as-command as) (entries-of (as-pool P)))
acts-sound s b []       P Z = tt , refl
acts-sound s b (a ∷ as) P Z = (fst now , fst rest) , two _∷_ (fst (fst (snd now))) (trans (snd rest) (cong (expected (map as-command as)) (snd (fst (snd now)))))
  where
  now  = act-sound s b a P Z
  rest = acts-sound s b as (snd (act a P)) (fst now)

within : (s b : Nat) (as : List (Act A)) → All (λ r → (charge (bare (Commons.members (snd r))) ≤ b) × (length (Commons.members (snd r)) ≤ s)) (acts as (none-yet s b))
within s b as = all-map (λ {r} Z → Kept.enough (Sound.as-one Z) , subst (_≤ s) (map-length Member.session (Commons.members (snd r))) (Kept.few (Sound.as-one Z))) (acts as (none-yet s b)) (fst (acts-sound s b as (none-yet s b) (none-sound s b)))

-- The same words as CA31L's pool, at any two budgets, whoever is named beside
as-in-CA31L : (s b b′ : Nat) (as : List (Act A)) → seen-by as (none-yet s b) ≡ Before.seen-in (map as-command as) (none-yet s b′)
as-in-CA31L s b b′ as = trans (snd (acts-sound s b as (none-yet s b) (none-sound s b))) (sym (Before.as-expected s b′ (map as-command as)))

-- A history whose clears are thrifty, beside the same history in CA31L
thrifty-same : (s b b′ : Nat) (cs : List (Command A)) → seen-by (map thrifty cs) (none-yet s b) ≡ Before.seen-in cs (none-yet s b′)
thrifty-same s b b′ cs = trans (as-in-CA31L s b b′ (map thrifty cs)) (cong (λ ds → Before.seen-in ds (none-yet s b′)) (back cs))
  where
  one : (c : Command _) → as-command (thrifty c) ≡ c
  one (open-new _) = refl
  one (fork _)     = refl
  one (lookup _ _) = refl
  one (release _)  = refl
  one (clear _ _)  = refl
  back : (cs : List (Command _)) → map as-command (map thrifty cs) ≡ cs
  back []       = refl
  back (c ∷ cs) = two _∷_ (one c) (back cs)

gives-back : (s b n : Nat) (ns : List Nat) (bs : List Bool) (P : Commons A) → Sound s b P → Not-more (together n ns bs) P (act (together n ns bs) P)
gives-back s b n ns bs P Z = snd (snd (act-sound s b (together n ns bs) P Z))

united : (s b : Nat) (as : List (Act A)) → All Not-alone as → All (λ r → Pairs Uniform (Commons.members (snd r))) (acts as (none-yet s b))
united {A} s b as no = go as no (none-yet s b) (none-sound s b) tt
  where
  go : (as : List (Act A)) → All Not-alone as → (P : Commons A) → Sound s b P → Pairs Uniform (Commons.members P) → All (λ r → Pairs Uniform (Commons.members (snd r))) (acts as P)
  go []       no        P Z H = tt
  go (a ∷ as) (n , no) P Z H = now , go as no (snd (act a P)) (fst (act-sound s b a P Z)) now
    where now = act-uniform s b a n P Z H
