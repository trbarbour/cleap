{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34T, the theorems. Whatever is done with the states, each number gets what it gets from CA33T's text and
-- its list of places (3), and so its own result first and then what the search has after it (4). No place is
-- in the text twice (1). For every text, whoever wrote it, the reply is CA33I's for the same places and
-- then the references, and one that leads nowhere refuses the text (5). No text is read by this step and by CA33I or CA32I (6).
module CA34T.Right where

open import Agda.Builtin.Nat using (_==_)
open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (Decisions ; mapMaybe ; sameID)
open import CA14C.Program using (Keys ; map ; same-bit)
open import CA15E.Assignments using (same-key ; key-itself)
open import CA19B.Plan using (Plan ; Route)
open import CA22B.Text using (Symbol ; read ; write ; read-back) renaming (same-number to numbers-same)
open import CA29G.Route using (solved)
open import CA31I.Place using (Place ; place ; back ; same-given)
open import CA31T.Index using (Index ; made)
open import CA32H.Levels using (root)
open import CA32I.Codec using (put)
open import CA32I.Right using (plan-itself) renaming (only-its-text to one-only)
import CA32I.Saved as One
open One using (Code ; meaning ; Here ; same-plan)
open import CA32T.Reader using (Reply)
open import CA33I.Right using (Comes-back ; own)
import CA33I.Together as Several
open Several using (Bundle ; bundle ; header ; Header ; version ; head ; Spot ; Unfit ; present ; untyped ; stands)
open import CA33N.Equal using (sound)
open import CA33T.Many using (Rule ; Written ; write-rows ; places ; selected ; placed-at) renaming (text to text-of)
open import CA33T.Right using (entry ; First-and-rest ; row ; place-of ; selected-exact ; states ; state-from ; Found ; Each-finds ; many-rows)
open import CA34N.Restore using (same-run) renaming (opened to opened-before)
open import CA34N.Right using (same-opened ; same-run-is)
open import CA34T.Once

private
  only-right : {A B : Set} {x y : B} → _≡_ {A = A ⊎ B} (inr x) (inr y) → x ≡ y
  only-right {x = x} e = cong (λ { (inl _) → x ; (inr z) → z }) e

  map-map : {A B C : Set} (g : B → C) (h : A → B) (xs : List A) → map g (map h xs) ≡ map (λ x → g (h x)) xs
  map-map g h []       = refl
  map-map g h (x ∷ xs) = cong (g (h x) ∷_) (map-map g h xs)

  one-later : (i n : Nat) → i + suc n ≡ suc (i + n)
  one-later zero    n = refl
  one-later (suc i) n = cong suc (one-later i n)

  no-more : (i : Nat) → i + 0 ≡ i
  no-more zero    = refl
  no-more (suc i) = cong suc (no-more i)

at-map : {A B : Set} (h : A → B) (xs : List A) (i : Nat) → at (map h xs) i ≡ mapMaybe h (at xs i)
at-map h []       i       = refl
at-map h (x ∷ xs) zero    = refl
at-map h (x ∷ xs) (suc i) = at-map h xs i

------------------------------------------------------------------------
-- 1. EACH PLACE ONCE

module _ {P : Set} (same : P → P → Bool) where

  Different : List P → Set
  Different []       = ⊤
  Different (d ∷ ds) = (d ∈ ds → ⊥) × Different ds

  module _ (only : (x y : P) → same x y ≡ true → x ≡ y) (self : (x : P) → same x x ≡ true) where

    private
      clash : {X : Set} → true ≡ false → X
      clash ()

      left : (x a : P) (ds : List P) → a ∈ ds → same x a ≡ false → a ∈ without same x ds
      left x a (d ∷ ds) i no = by (same x d) refl i
        where
        by : (b : Bool) → same x d ≡ b → a ∈ (d ∷ ds) → a ∈ without same x (d ∷ ds)
        by true  e (inl h) = clash (trans (sym e) (trans (cong (same x) h) no))
        by true  e (inr i) rewrite e = left x a ds i no
        by false e (inl h) rewrite e = inl h
        by false e (inr i) rewrite e = inr (left x a ds i no)

      was-there : (x a : P) (ds : List P) → a ∈ without same x ds → (a ∈ ds) × (x ≡ a → ⊥)
      was-there x a (d ∷ ds) i = by (same x d) refl i
        where
        by : (b : Bool) → same x d ≡ b → a ∈ without same x (d ∷ ds) → (a ∈ (d ∷ ds)) × (x ≡ a → ⊥)
        by true  e i rewrite e = inr (fst (was-there x a ds i)) , snd (was-there x a ds i)
        by false e i rewrite e = go i
          where
          go : (d ≡ a) ⊎ (a ∈ without same x ds) → (a ∈ (d ∷ ds)) × (x ≡ a → ⊥)
          go (inl h) = inl h , λ q → clash (trans (sym (self x)) (trans (cong (same x) (trans q (sym h))) e))
          go (inr i) = inr (fst (was-there x a ds i)) , snd (was-there x a ds i)

    -- All that were there, and no others
    still-there : (xs : List P) (x : P) → x ∈ xs → x ∈ distinct same xs
    still-there (d ∷ xs) x (inl e) = inl e
    still-there (d ∷ xs) x (inr i) = by (same d x) refl
      where
      by : (b : Bool) → same d x ≡ b → x ∈ distinct same (d ∷ xs)
      by true  e = inl (only d x e)
      by false e = inr (left d x (distinct same xs) (still-there xs x i) e)

    no-others : (xs : List P) (x : P) → x ∈ distinct same xs → x ∈ xs
    no-others (d ∷ xs) x (inl e) = inl e
    no-others (d ∷ xs) x (inr i) = inr (no-others xs x (fst (was-there d x (distinct same xs) i)))

    each-once : (xs : List P) → Different (distinct same xs)
    each-once []       = tt
    each-once (x ∷ xs) = (λ i → snd (was-there x x (distinct same xs) i) refl) , fewer (distinct same xs) (each-once xs)
      where
      fewer : (ds : List P) → Different ds → Different (without same x ds)
      fewer []       _        = tt
      fewer (d ∷ ds) (n , ns) = by (same x d) refl
        where
        by : (b : Bool) → same x d ≡ b → Different (without same x (d ∷ ds))
        by true  e rewrite e = fewer ds ns
        by false e rewrite e = (λ i → n (fst (was-there x d ds i))) , fewer ds ns

    ----------------------------------------------------------------------
    -- 2. EACH REFERENCE LEADS TO ITS PLACE

    points : (ds : List P) (n : Nat) (x : P) → x ∈ ds → Σ Nat λ i → (position same n ds x ≡ just (i + n)) × (at ds i ≡ just x)
    points (d ∷ ds) n x i = by (same x d) refl
      where
      rest : same x d ≡ false → x ∈ (d ∷ ds) → x ∈ ds
      rest e (inl h) = clash (trans (sym (self x)) (trans (cong (same x) (sym h)) e))
      rest e (inr j) = j
      by : (b : Bool) → same x d ≡ b → Σ Nat λ i → (position same n (d ∷ ds) x ≡ just (i + n)) × (at (d ∷ ds) i ≡ just x)
      by true  e rewrite e = 0 , (refl , cong just (sym (only x d e)))
      by false e rewrite e = later (points ds (suc n) x (rest e i))
        where
        later : (Σ Nat λ i → (position same (suc n) ds x ≡ just (i + suc n)) × (at ds i ≡ just x)) → Σ Nat λ i → (position same (suc n) ds x ≡ just (i + n)) × (at (d ∷ ds) i ≡ just x)
        later (i , (q , a)) = suc i , (trans q (cong just (one-later i n)) , a)

    all-found : {B : Set} (h : P → B) (ds : List P) (xs : List (Maybe P)) → ((x : P) → x ∈ present xs → x ∈ ds)
              → resolved (map h ds) (references-of same ds xs) ≡ inr (map (mapMaybe h) xs)
    all-found h ds []             _   = refl
    all-found h ds (nothing ∷ xs) all = cong (joined nothing) (all-found h ds xs all)
    all-found h ds (just x ∷ xs)  all = by (position same 0 ds x) (points ds 0 x (all x (inl refl)))
      where
      later = all-found h ds xs λ x i → all x (inr i)
      by : (r : Reference) → (Σ Nat λ i → (r ≡ just (i + 0)) × (at ds i ≡ just x)) → resolved (map h ds) (r ∷ references-of same ds xs) ≡ inr (just (h x) ∷ map (mapMaybe h) xs)
      by _ (i , (refl , a)) = trans (cong (λ z → followed (i + 0) z (resolved (map h ds) (references-of same ds xs))) there) (cong (joined (just (h x))) later)
        where
        there : at (map h ds) (i + 0) ≡ just (h x)
        there = trans (at-map h ds (i + 0)) (cong (mapMaybe h) (trans (cong (at ds) (no-more i)) a))

-- Two places are found the same just when they are.
private
  both-true : (a b : Bool) → (a && b) ≡ true → (a ≡ true) × (b ≡ true)
  both-true true true _ = refl , refl

  same-route : (π ρ : Route) → same-given π ρ ≡ true → π ≡ ρ
  same-route []            []            _ = refl
  same-route ((i , b) ∷ π) ((j , c) ∷ ρ) e = three (bits b c (fst E)) (same-key i j (fst F)) (same-route π ρ (snd F))
    where
    E = both-true (same-bit b c) (sameID i j && same-given π ρ) e
    F = both-true (sameID i j) (same-given π ρ) (snd E)
    three : b ≡ c → i ≡ j → π ≡ ρ → ((i , b) ∷ π) ≡ ((j , c) ∷ ρ)
    three refl refl refl = refl
    bits : (b c : Bool) → same-bit b c ≡ true → b ≡ c
    bits false false _ = refl
    bits true  true  _ = refl

  route-itself : (π : Route) → same-given π π ≡ true
  route-itself []            = refl
  route-itself ((i , b) ∷ π) = trans (cong (_&& (sameID i i && same-given π π)) (bit b)) (trans (cong (_&& same-given π π) (key-itself i)) (route-itself π))
    where
    bit : (b : Bool) → same-bit b b ≡ true
    bit false = refl
    bit true  = refl

module _ {A : Set} {f : Nat} {δ : Decisions} {p : Plan A} where

  same-place-only : (x y : Place f δ p) → same-place x y ≡ true → x ≡ y
  same-place-only (place π bs) (place ρ cs) e = two (same-route π ρ (snd F)) (same-key bs cs (fst E))
    where
    E = both-true (sameID bs cs) (sameID (signs π) (signs ρ) && same-given π ρ) e
    F = both-true (sameID (signs π) (signs ρ)) (same-given π ρ) (snd E)
    two : π ≡ ρ → bs ≡ cs → _≡_ {A = Place f δ p} (place π bs) (place ρ cs)
    two refl refl = refl

  place-itself : (x : Place f δ p) → same-place x x ≡ true
  place-itself (place π bs) = trans (cong (_&& (sameID (signs π) (signs π) && same-given π π)) (key-itself bs)) (trans (cong (_&& same-given π π) (key-itself (signs π))) (route-itself π))

  -- So no two places in a text of this step are the same.
  places-once : (xs : List (Maybe (Place f δ p))) → Different same-place (distinct same-place (present xs))
  places-once xs = each-once same-place same-place-only place-itself (present xs)

------------------------------------------------------------------------

module _ (c : Code) (f : Nat) (δ : Decisions) where

  private
    p = meaning c

  module _ {B : Set} (g : Maybe (Here c f δ) → B) where

    -- For any value: with a version's number in it, Agda would write and read the text here.
    private
      read-again : (s : Shared) → seen c f δ g (encode s) ≡ known c f δ g (just s)
      read-again s = cong (known c f δ g) (decoded s)

      theirs-again : (b : Bundle) (is : List Reference) → behind c f δ g (Several.known c f δ (just b)) is ≡ behind c f δ g (Several.opened c f δ (Several.encode b)) is
      theirs-again b is = cong (λ x → behind c f δ g (Several.known c f δ x) is) (sym (Several.decoded b))

    -- A text of this step, and what CA33I says to its places alone. All refusals of CA33I are here.
    judged : (d : Code) (h : Nat) (ε : Decisions) (zs : List Spot) (is : List Reference)
           → seen c f δ g (encode (bundle (header this-version d h ε) zs , is))
           ≡ behind c f δ g (Several.opened c f δ (Several.encode (bundle (header Several.this-version d h ε) zs))) is
    judged d h ε zs is = trans (read-again (bundle (header this-version d h ε) zs , is))
      (trans (cong (λ b → behind c f δ g (Several.compared c f δ true (same-plan c d) b zs) is) (same-run-is f δ h ε))
        (theirs-again (bundle (header Several.this-version d h ε) zs) is))

    -- What a text of this step gives back for each position, whatever places it was made of
    read-places : (xs : List (Maybe (Place f δ p))) → seen c f δ g (encode (as-shared c f δ xs)) ≡ inr (map (mapMaybe λ x → g (back f δ p x)) xs)
    read-places xs = trans (judged c f δ (map (untyped c f δ) ds) (references-of same-place ds xs))
      (trans (cong (λ o → behind c f δ g o (references-of same-place ds xs)) (own c f δ ds))
        (trans (cong (λ hs → resolved hs (references-of same-place ds xs)) (map-map g (back f δ p) ds))
          (all-found same-place same-place-only place-itself (λ x → g (back f δ p x)) ds xs (still-there same-place same-place-only place-itself (present xs)))))
      where
      ds = distinct same-place (present xs)

  module _ (m : Nat) (ws : Keys m) where

    private
      I = made m ws δ p

    written-by-numbers : (r : Rule) (ks : List Nat) → write-once c f δ m ws r ks ≡ encode (as-shared c f δ (map (place-of c f δ m ws) ks))
    written-by-numbers r ks = cong (λ xs → encode (as-shared c f δ xs))
      (trans (cong (map (placed-at c f δ m ws I)) (selected-exact c f δ m ws r ks)) (map-map (placed-at c f δ m ws I) (row c f δ m ws) ks))

    -- As in CA33T, how rows are selected leaves no trace.
    same-text : (r r′ : Rule) (ks : List Nat) → write-once c f δ m ws r ks ≡ write-once c f δ m ws r′ ks
    same-text r r′ ks = trans (written-by-numbers r ks) (sym (written-by-numbers r′ ks))

    module _ {B : Set} (g : Maybe (Here c f δ) → B) where

      ------------------------------------------------------------------
      -- 3. AS CA33T

      -- What a number gets, by its row alone
      gets : Maybe (Reply c f δ m ws) → Maybe B
      gets = mapMaybe λ w → g (state-from c f δ m ws (just w))

      private
        by-row : (ks : List Nat) → map (mapMaybe λ x → g (back f δ p x)) (map (place-of c f δ m ws) ks) ≡ map (λ k → gets (row c f δ m ws k)) ks
        by-row []       = refl
        by-row (k ∷ ks) = trans (cong (_∷ _) (one (row c f δ m ws k))) (cong (gets (row c f δ m ws k) ∷_) (by-row ks))
          where
          one : (x : Maybe (Reply c f δ m ws)) → mapMaybe (λ x → g (back f δ p x)) (placed-at c f δ m ws I x) ≡ gets x
          one nothing  = refl
          one (just _) = refl

      read-by-numbers : (r : Rule) (ks : List Nat) → seen c f δ g (write-once c f δ m ws r ks) ≡ inr (map (λ k → gets (row c f δ m ws k)) ks)
      read-by-numbers r ks = trans (cong (seen c f δ g) (written-by-numbers r ks)) (trans (read-places g (map (place-of c f δ m ws) ks)) (cong inr (by-row ks)))

      -- CA33T's text is opened, by CA34N's way too, and its list of places followed.
      by-places : List (Maybe (Here c f δ)) → List (Maybe Nat) → List (Maybe B)
      by-places hs = map (mapMaybe λ i → g (entry hs i))

      as-original : (r r′ : Rule) (ks : List Nat)
                  → Σ (List (Maybe (Here c f δ))) λ hs → (opened-before c f δ (text-of (write-rows c f δ m ws r′ ks)) ≡ inr hs)
                                                       × (seen c f δ g (write-once c f δ m ws r ks) ≡ inr (by-places hs (places (write-rows c f δ m ws r′ ks))))
      as-original r r′ ks = states c f δ m ws ks
                          , (trans (same-opened c f δ (text-of (write-rows c f δ m ws r′ ks))) (fst (many-rows c f δ m ws r′ ks))
                          , trans (read-by-numbers r ks) (cong inr (sym (all ks (places (write-rows c f δ m ws r′ ks)) (snd (many-rows c f δ m ws r′ ks))))))
        where
        hs = states c f δ m ws ks
        one : (x : Maybe (Reply c f δ m ws)) (i : Maybe Nat) → Found c f δ m ws hs x i → mapMaybe (λ i → g (entry hs i)) i ≡ gets x
        one nothing  nothing  _       = refl
        one (just w) (just i) (e , _) = cong (λ h → just (g h)) e
        all : (ks : List Nat) (is : List (Maybe Nat)) → Each-finds c f δ m ws hs ks is → by-places hs is ≡ map (λ k → gets (row c f δ m ws k)) ks
        all []       []       _       = refl
        all (k ∷ ks) (i ∷ is) (a , b) = trans (cong (_∷ by-places hs is) (one (row c f δ m ws k) i a)) (cong (gets (row c f δ m ws k) ∷_) (all ks is b))

    --------------------------------------------------------------------
    -- 4. THE FIRST ROW AND WHAT IS BEHIND IT

    -- Nothing without a row. Otherwise the state shows the row's result and goes on as the search.
    Has : Maybe (Reply c f δ m ws) → Maybe (Maybe (Here c f δ)) → Set
    Has nothing  nothing  = ⊤
    Has (just w) (just h) = Comes-back c f δ m ws w h
    Has _        _        = ⊥

    Each-has : List Nat → List (Maybe (Maybe (Here c f δ))) → Set
    Each-has []       []       = ⊤
    Each-has (k ∷ ks) (y ∷ ys) = Has (row c f δ m ws k) y × Each-has ks ys
    Each-has _        _        = ⊥

    rows-and-rest : (r : Rule) (ks : List Nat) → Σ (List (Maybe (Maybe (Here c f δ)))) λ ys → (opened c f δ (write-once c f δ m ws r ks) ≡ inr ys) × Each-has ks ys
    rows-and-rest r ks = map (λ k → gets (λ h → h) (row c f δ m ws k)) ks , (read-by-numbers (λ h → h) r ks , all ks)
      where
      one : (k : Nat) → Has (row c f δ m ws k) (gets (λ h → h) (row c f δ m ws k))
      one k = by (row c f δ m ws k) refl
        where
        alone = snd (many-rows c f δ m ws r (k ∷ []))
        by : (x : Maybe (Reply c f δ m ws)) → row c f δ m ws k ≡ x → Has x (gets (λ h → h) x)
        by nothing  _ = tt
        by (just w) e = found (places (write-rows c f δ m ws r (k ∷ []))) alone
          where
          found : (is : List (Maybe Nat)) → Each-finds c f δ m ws (states c f δ m ws (k ∷ [])) (k ∷ []) is → Comes-back c f δ m ws w (state-from c f δ m ws (just w))
          found (i ∷ _) (a , _) = go i (subst (λ x → Found c f δ m ws (states c f δ m ws (k ∷ [])) x i) e a)
            where
            go : (i : Maybe Nat) → Found c f δ m ws (states c f δ m ws (k ∷ [])) (just w) i → Comes-back c f δ m ws w (state-from c f δ m ws (just w))
            go (just i) (h , b) = subst (Comes-back c f δ m ws w) h b
      all : (ks : List Nat) → Each-has ks (map (λ k → gets (λ h → h) (row c f δ m ws k)) ks)
      all []       = tt
      all (k ∷ ks) = one k , all ks

------------------------------------------------------------------------
-- 5. REFERENCES IN ANY TEXT

module _ {A : Set} where

  -- An accepted list has a miss for a miss, and for a reference what stands there.
  Follows : List A → List Reference → List (Maybe A) → Set
  Follows xs []             []             = ⊤
  Follows xs (nothing ∷ is) (nothing ∷ ys) = Follows xs is ys
  Follows xs (just i ∷ is)  (just y ∷ ys)  = (at xs i ≡ just y) × Follows xs is ys
  Follows xs _              _              = ⊥

  Leads-nowhere : List A → Refusal ⊎ List (Maybe A) → Set
  Leads-nowhere xs (inl (dangling i)) = at xs i ≡ nothing
  Leads-nowhere xs _                  = ⊥

  Judges : List A → List Reference → Refusal ⊎ List (Maybe A) → Set
  Judges xs is (inr ys) = Follows xs is ys
  Judges xs is r        = Leads-nowhere xs r

  judges : (xs : List A) (is : List Reference) → Judges xs is (resolved xs is)
  judges xs []             = tt
  judges xs (nothing ∷ is) = by (resolved xs is) (judges xs is)
    where
    by : (r : Refusal ⊎ List (Maybe A)) → Judges xs is r → Judges xs (nothing ∷ is) (joined nothing r)
    by (inl _) h = h
    by (inr _) h = h
  judges xs (just i ∷ is)  = by (at xs i) refl (resolved xs is) (judges xs is)
    where
    by : (x : Maybe A) → at xs i ≡ x → (r : Refusal ⊎ List (Maybe A)) → Judges xs is r → Judges xs (just i ∷ is) (followed i x r)
    by nothing  e _       _ = e
    by (just _) _ (inl _) h = h
    by (just _) e (inr _) h = e , h

  -- One reference to no place is enough.
  no-dangling : (xs : List A) (is : List Reference) (i : Nat) → just i ∈ is → at xs i ≡ nothing → Leads-nowhere xs (resolved xs is)
  no-dangling xs is i m no = by (resolved xs is) (judges xs is)
    where
    never : (is : List Reference) (ys : List (Maybe A)) → just i ∈ is → Follows xs is ys → ⊥
    never (nothing ∷ _)  []             _          ()
    never (just _ ∷ _)   []             _          ()
    never (nothing ∷ _)  (just _ ∷ _)   _          ()
    never (just _ ∷ _)   (nothing ∷ _)  _          ()
    never (nothing ∷ is) (nothing ∷ ys) (inr m)    h       = never is ys m h
    never (just j ∷ is)  (just y ∷ ys)  (inr m)    (_ , h) = never is ys m h
    never (just j ∷ is)  (just y ∷ ys)  (inl e)    (h , _) = clash (trans (sym no) (trans (cong (at xs) (sym (inside e))) h))
      where
      inside : {a b : Nat} → just a ≡ just b → a ≡ b
      inside {a} e = cong (λ { (just x) → x ; nothing → a }) e
      clash : nothing ≡ just y → ⊥
      clash ()
    by : (r : Refusal ⊎ List (Maybe A)) → Judges xs is r → Leads-nowhere xs r
    by (inl (dangling _)) h = h
    by (inr ys)           h = never is ys m h

-- With the request's own header, a text with such a reference is refused.
Dangles : {X : Set} → Refusal ⊎ X → Set
Dangles (inl (dangling _)) = ⊤
Dangles _                  = ⊥

dangling-refused : (c : Code) (f : Nat) (δ : Decisions) {B : Set} (g : Maybe (Here c f δ) → B) (xs : List (Place f δ (meaning c))) (is : List Reference) (i : Nat)
                 → just i ∈ is → at xs i ≡ nothing → Dangles (seen c f δ g (encode (bundle (header this-version c f δ) (map (untyped c f δ) xs) , is)))
dangling-refused c f δ {B} g xs is i m no = subst Dangles (sym (trans (judged c f δ g c f δ (map (untyped c f δ) xs) is) (follow _ (own c f δ xs)))) (so (resolved hs is) (no-dangling hs is i m nowhere))
  where
  hs = map g (map (back f δ (meaning c)) xs)
  follow : (o : Unfit ⊎ List (Maybe (Here c f δ))) → o ≡ inr (map (back f δ (meaning c)) xs) → behind c f δ g o is ≡ resolved hs is
  follow _ e = cong (λ o → behind c f δ g o is) e
  nowhere : at hs i ≡ nothing
  nowhere = trans (at-map g (map (back f δ (meaning c)) xs) i) (cong (mapMaybe g) (trans (at-map (back f δ (meaning c)) xs i) (cong (mapMaybe (back f δ (meaning c))) no)))
  so : (r : Refusal ⊎ List (Maybe B)) → Leads-nowhere hs r → Dangles r
  so (inl (dangling _)) _ = tt

------------------------------------------------------------------------
-- 6. NO TEXT IS READ BY TWO STEPS

private
  first : List Nat → Nat
  first []      = 0
  first (n ∷ _) = n

  first-of : (ns : List Nat) (t : List Symbol) → t ≡ write ns → first (read t) ≡ first ns
  first-of ns t e = cong first (trans (cong read e) (read-back ns))

module _ (c : Code) (f : Nat) (δ : Decisions) where

  -- An accepted text begins with the number of its own version.
  begins : {B : Set} (g : Maybe (Here c f δ) → B) (t : List Symbol) (ys : List (Maybe B)) → seen c f δ g t ≡ inr ys → first (read t) ≡ this-version
  begins g t ys = by (decode t) refl
    where
    by : (x : Maybe Shared) → decode t ≡ x → known c f δ g x ≡ inr ys → first (read t) ≡ this-version
    by nothing                                         _ ()
    by (just (bundle (header v d fuel ε) zs , is)) e = go (v == this-version) refl
      where
      go : (b : Bool) → (v == this-version) ≡ b → behind c f δ g (Several.compared c f δ b (same-plan c d) (same-run f δ fuel ε) zs) is ≡ inr ys → first (read t) ≡ this-version
      go false _ ()
      go true  h _ = trans (first-of (put format s []) t (trans (only-its-text s t e) (spelled s))) (sound v this-version h)
        where
        s = bundle (header v d fuel ε) zs , is

  begins-before : (t : List Symbol) (hs : List (Maybe (Here c f δ))) → Several.opened c f δ t ≡ inr hs → first (read t) ≡ Several.this-version
  begins-before t hs = by (Several.decode t) refl
    where
    by : (x : Maybe Bundle) → Several.decode t ≡ x → Several.known c f δ x ≡ inr hs → first (read t) ≡ Several.this-version
    by nothing                             _ ()
    by (just (bundle (header v d fuel ε) zs)) e = go (v == Several.this-version) refl
      where
      go : (u : Bool) → (v == Several.this-version) ≡ u → Several.compared c f δ u (same-plan c d) (Several.same-run c f δ fuel ε) zs ≡ inr hs → first (read t) ≡ Several.this-version
      go false _ ()
      go true  h _ = trans (first-of (put Several.format b []) t (Several.only-its-text b t e)) (sound v Several.this-version h)
        where
        b = bundle (header v d fuel ε) zs

  begins-alone : (t : List Symbol) (s : Here c f δ) → One.restore c f δ t ≡ inr s → first (read t) ≡ One.this-version
  begins-alone t s = by (One.decode t) refl
    where
    by : (x : Maybe One.Saved) → One.decode t ≡ x → One.known c f δ x ≡ inr s → first (read t) ≡ One.this-version
    by nothing                  _ ()
    by (just (One.saved v d z)) e = go (v == One.this-version) refl
      where
      go : (b : Bool) → (v == One.this-version) ≡ b → One.compared c f δ b (same-plan c d) z ≡ inr s → first (read t) ≡ One.this-version
      go false _ ()
      go true  h _ = trans (first-of (put One.format (One.saved v d z) []) t (one-only (One.saved v d z) t e)) (sound v One.this-version h)

  not-several : {B : Set} (g : Maybe (Here c f δ) → B) (t : List Symbol) (ys : List (Maybe B)) (hs : List (Maybe (Here c f δ))) → seen c f δ g t ≡ inr ys → Several.opened c f δ t ≡ inr hs → ⊥
  not-several g t ys hs a b = differ (trans (sym (begins g t ys a)) (begins-before t hs b))
    where
    differ : this-version ≡ Several.this-version → ⊥
    differ ()

  not-single : {B : Set} (g : Maybe (Here c f δ) → B) (t : List Symbol) (ys : List (Maybe B)) (s : Here c f δ) → seen c f δ g t ≡ inr ys → One.restore c f δ t ≡ inr s → ⊥
  not-single g t ys s a b = differ (trans (sym (begins g t ys a)) (begins-alone t s b))
    where
    differ : this-version ≡ One.this-version → ⊥
    differ ()
