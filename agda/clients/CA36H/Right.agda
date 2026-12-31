{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36H, the theorems for any ledger, any solves and any members of a family that each show finitely many things.
--
-- * What was carried fits the ledger after every solve (`stands-still`) and after every look, of either kind (`look-stands`).
-- * After a look it has a number just when the fresh test has one, and it is the same number (`same-count`).
-- * After a sweep the pairs or triples that are kept are exactly those that the fresh test misses (`same-missing`).
module CA36H.Right where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (choose ; smaller ; +-zero ; +-assoc ; +-comm)
open import CA13H.Language using (Var ; _⇔_)
open import CA15C.Finite using (size)
open import CA28P.Lists using (Listing)
open import CA29D.Exact using () renaming (module General to Pairs)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; pair ; triple ; module Solve)
open import CA31D.Right using () renaming (module Tight to Two)
open import CA31E.Resume using (unasked ; answered)
open import CA32P.Escape using (answer ; known)
open import CA32P.Right using (module Finish)
open import CA33D.Classes using (is-zero ; Reading ; reading ; amount ; missing ; read ; one-more-read)
open import CA33D.Right using (total ; module Decides)
open import CA33F.Tail using (every)
open import CA34H.Cliques using (near ; apart ; groups ; ends ; below ; fours-in)
open import CA34H.Right using (module Certain)
open import CA35D.Triples
open import CA35D.Right using (Picked ; later ; still-first ; triple-read ; only-if ; named-if ; fewer-named ; from-below ; module Covering)
open import CA35H.Right using (module Around‴)
open import CA36H.Carried

private variable
  A B : Set
  d m n : Nat

private
  differ : true ≡ false → A
  differ ()

  both-ways : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
  both-ways zero    zero    _ _ = refl
  both-ways zero    (suc b) _ ()
  both-ways (suc a) zero    ()
  both-ways (suc a) (suc b) p q = cong suc (both-ways a b p q)

  not-below-zero : (a : Nat) → (a < 0) ≡ false
  not-below-zero a = refl

  is-none : (a : Nat) → is-zero a ≡ true → a ≡ 0
  is-none zero    _ = refl
  is-none (suc a) ()

  is-some : (a : Nat) → (a ≡ 0 → ⊥) → is-zero a ≡ false
  is-some zero    h = ⊥-elim (h refl)
  is-some (suc a) _ = refl

  not-none : (a : Nat) → is-zero a ≡ false → a ≡ 0 → ⊥
  not-none zero    () _
  not-none (suc a) _  ()

  in-++ : (xs ys : List A) {a : A} → a ∈ (xs ++ ys) → (a ∈ xs) ⊎ (a ∈ ys)
  in-++ []       ys p       = inr p
  in-++ (x ∷ xs) ys (inl e) = inl (inl e)
  in-++ (x ∷ xs) ys (inr p) = by (in-++ xs ys p)
    where
    by : (_ ∈ xs) ⊎ (_ ∈ ys) → (_ ∈ (x ∷ xs)) ⊎ (_ ∈ ys)
    by (inl q) = inl (inr q)
    by (inr q) = inr q

  nothing-in : (xs : List A) → ((a : A) → a ∈ xs → ⊥) → xs ≡ []
  nothing-in []       h = refl
  nothing-in (x ∷ xs) h = ⊥-elim (h x (inl refl))

------------------------------------------------------------------------
-- 1. Groups of the same neighbours

Alike-on : Ledger n → Ledger n → List (Var n) → Set
Alike-on {n} t t′ ms = (m i : Var n) → Picked (i ∷ m ∷ []) ms → apart t m i ≡ apart t′ m i

private
  first-of : (m : Var n) (ms : List (Var n)) → m ∈ ms → Picked (m ∷ []) ms
  first-of m (k ∷ ms) (inl e) = inl (e , tt)
  first-of m (k ∷ ms) (inr p) = inr (first-of m ms p)

  near-in : (t : Ledger n) (i : Var n) (ks ms : List (Var n)) → Picked ks (near t i ms) → Picked ks ms
  near-in t i []       ms       h = tt
  near-in t i (k ∷ ks) []       ()
  near-in t i (k ∷ ks) (m ∷ ms) h = by (apart t m i) h
    where
    by : (b : Bool) → Picked (k ∷ ks) (choose b (near t i ms) (m ∷ near t i ms)) → Picked (k ∷ ks) (m ∷ ms)
    by true  h             = inr (near-in t i (k ∷ ks) ms h)
    by false (inl (e , h)) = inl (e , near-in t i ks ms h)
    by false (inr h)       = inr (near-in t i (k ∷ ks) ms h)

  same-near : (t t′ : Ledger n) (i : Var n) (ms : List (Var n)) → ((m : Var n) → m ∈ ms → apart t m i ≡ apart t′ m i) → near t i ms ≡ near t′ i ms
  same-near t t′ i []       h = refl
  same-near t t′ i (m ∷ ms) h = trans (cong (λ b → choose b (near t i ms) (m ∷ near t i ms)) (h m (inl refl)))
                                      (cong (λ ns → choose (apart t′ m i) ns (m ∷ ns)) (same-near t t′ i ms (λ m p → h m (inr p))))

  same-groups : (t t′ : Ledger n) (d : Nat) (ms : List (Var n)) → Alike-on t t′ ms → groups t d ms ≡ groups t′ d ms
  same-groups t t′ zero    ms       h = refl
  same-groups t t′ (suc d) []       h = refl
  same-groups t t′ (suc d) (i ∷ ms) h = two (trans (same-groups t t′ d (near t i ms) (λ m k o → h m k (inr (near-in t i (k ∷ m ∷ []) ms o))))
                                                   (cong (groups t′ d) (same-near t t′ i ms (λ m p → h m i (inl (refl , first-of m ms p))))))
                                            (same-groups t t′ (suc d) ms (λ m k o → h m k (inr o)))
    where
    two : {x y : Groups d (Var _)} {xs ys : Groups (suc d) (Var _)} → x ≡ y → xs ≡ ys → _≡_ {A = Groups (suc d) (Var _)} ((i , x) ∷ xs) ((i , y) ∷ ys)
    two refl refl = refl

------------------------------------------------------------------------

module Around⁗ {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
               (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
               (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Two d Shows listed meet meet-exact number number-right using (Sound ; solved-sound)
  open Pairs d Shows listed meet meet-exact number number-right using (Some)
  open Finish d Shows listed meet meet-exact number number-right using (known-right)
  open Decides d Shows listed meet meet-exact number number-right using (read-right)
  open Certain d Shows listed meet meet-exact number number-right using (apart-empty)
  open Covering d Shows listed meet meet-exact number number-right using (pair-enough)
  open Around‴ d Shows listed meet meet-exact number number-right using (settled-still)

  -- `s` is what the members `ms` have one by one. For the whole family it is `all-singles`, but nothing here needs that.
  module _ {n : Nat} (xs : Family X n) (us : List A) (U : Listing d (Some xs) us) (s : Nat) (ms : List (Var n)) where
    private
      N      = each number xs
      asked  = answer meet number xs
      solved = Solve.solved meet number xs N

    Settled : Ledger n → Question n → Set
    Settled t q = unasked N t q ≡ false

    ------------------------------------------------------------------
    -- 2. What is left of a list, and the sum of what was passed

    Sifted : Ledger n → (base : Nat) → (whole rest : List (Question n)) → Nat → Set
    Sifted t b []       qs v = (qs ≡ []) × (v ≡ b)
    Sifted t b (p ∷ ps) qs v = (Σ (List (Question n)) λ rs → (qs ≡ p ∷ rs) × Sifted t b ps rs v)
                             ⊎ (Settled t p × Σ Nat λ w → (v ≡ w + asked p) × Sifted t b ps qs w)

    All-settled : Ledger n → List (Question n) → Set
    All-settled t ps = (q : Question n) → q ∈ ps → Settled t q

    private
      nothing-passed : (t : Ledger n) (b : Nat) (ps : List (Question n)) → Sifted t b ps ps b
      nothing-passed t b []       = refl , refl
      nothing-passed t b (p ∷ ps) = inl (ps , (refl , nothing-passed t b ps))

      swap : (a b c : Nat) → (a + b) + c ≡ (a + c) + b
      swap a b c = trans (+-assoc a b c) (trans (cong (a +_) (+-comm b c)) (sym (+-assoc a c b)))

      passes : (t : Ledger n) (b : Nat) (ps qs : List (Question n)) (q : Question n) (v : Nat) → Settled t q → Sifted t b ps (q ∷ qs) v → Sifted t b ps qs (v + asked q)
      passes t b []       qs q v u (() , _)
      passes t b (p ∷ ps) qs q v u (inl (rs , (e , h))) = inr (subst (Settled t) (cong first e) u , v , cong (λ q → v + asked q) (cong first e) , subst (λ rs → Sifted t b ps rs v) (sym (cong others e)) h)
        where
        first : List (Question n) → Question n
        first []      = q
        first (r ∷ _) = r
        others : List (Question n) → List (Question n)
        others []       = []
        others (_ ∷ rs) = rs
      passes t b (p ∷ ps) qs q v u (inr (z , w , e , h)) = inr (z , w + asked q , trans (cong (_+ asked q) e) (swap w (asked p) (asked q)) , passes t b ps qs q w u h)

      sifted-end : (t : Ledger n) (b : Nat) (ps : List (Question n)) (v : Nat) → Sifted t b ps [] v → All-settled t ps × (v ≡ b + total asked ps)
      sifted-end t b []       v (_ , e)               = (λ _ ()) , trans e (sym (+-zero b))
      sifted-end t b (p ∷ ps) v (inl (_ , (() , _)))
      sifted-end t b (p ∷ ps) v (inr (u , w , e , h)) = let us , f = sifted-end t b ps w h in
        (λ { q (inl z) → subst (Settled t) z u ; q (inr k) → us q k }) , trans e (trans (cong (_+ asked p) f) (+-assoc b (total asked ps) (asked p)))

      sifted-map : (t t′ : Ledger n) → ((q : Question n) → Settled t q → Settled t′ q) → (b : Nat) (ps qs : List (Question n)) (v : Nat) → Sifted t b ps qs v → Sifted t′ b ps qs v
      sifted-map t t′ g b []       qs v h                     = h
      sifted-map t t′ g b (p ∷ ps) qs v (inl (rs , (e , h)))  = inl (rs , (e , sifted-map t t′ g b ps rs v h))
      sifted-map t t′ g b (p ∷ ps) qs v (inr (u , w , e , h)) = inr (g p u , w , e , sifted-map t t′ g b ps qs w h)

      -- Those without an answer are the same.
      sifted-missing : (t : Ledger n) (b : Nat) (ps qs : List (Question n)) (v : Nat) → Sifted t b ps qs v → missing (read N t qs) ≡ missing (read N t ps)
      sifted-missing t b []       qs v (e , _)               = cong (λ qs → missing (read N t qs)) e
      sifted-missing t b (p ∷ ps) qs v (inl (rs , (e , h)))  = trans (cong (λ qs → missing (read N t qs)) e) (by (unasked N t p) (read N t rs) (read N t ps) (sifted-missing t b ps rs v h))
        where
        by : (c : Bool) (R P : Reading n) → missing R ≡ missing P → missing (one-more-read N t p R c) ≡ missing (one-more-read N t p P c)
        by true  R P e = cong (p ∷_) e
        by false R P e = e
      sifted-missing t b (p ∷ ps) qs v (inr (u , w , _ , h)) = trans (sifted-missing t b ps qs w h) (sym (cong (λ c → missing (one-more-read N t p (read N t ps) c)) u))

    -- After a look the first question that is left has no answer.
    First-open : Ledger n → List (Question n) → Set
    First-open t []      = ⊤
    First-open t (q ∷ _) = unasked N t q ≡ true

    private
      module Passing (t : Ledger n) (z : Sound xs t) (b : Nat) (ps : List (Question n)) where

        Good : Reading n → Set
        Good (reading v qs) = Sifted t b ps qs v × First-open t qs

        mutual

          skip-good : (v : Nat) (qs : List (Question n)) → Sifted t b ps qs v → Good (skip N t v qs)
          skip-good v []       h = h , tt
          skip-good v (q ∷ qs) h = skip-if-good v q qs (unasked N t q) refl h

          skip-if-good : (v : Nat) (q : Question n) (qs : List (Question n)) (c : Bool) → unasked N t q ≡ c → Sifted t b ps (q ∷ qs) v → Good (skip-if N t v q qs c)
          skip-if-good v q qs true  u h = h , u
          skip-if-good v q qs false u h = skip-good (v + known N t q) qs (subst (λ a → Sifted t b ps qs (v + a)) (sym (known-right xs t q z u)) (passes t b ps qs q v u h))

      module _ (t : Ledger n) (z : Sound xs t) where

        first-missing : (qs : List (Question n)) → First-open t (missing (read N t qs))
        first-missing []       = tt
        first-missing (q ∷ qs) = by (unasked N t q) refl
          where
          by : (c : Bool) → unasked N t q ≡ c → First-open t (missing (one-more-read N t q (read N t qs) c))
          by true  u = u
          by false _ = first-missing qs

        sift-on : (b : Nat) (ps qs : List (Question n)) (v : Nat) → Sifted t b ps qs v → Sifted t b ps (missing (read N t qs)) (v + amount (read N t qs))
        sift-on b []       qs v (e , f) = cong (λ qs → missing (read N t qs)) e , trans (cong (λ qs → v + amount (read N t qs)) e) (trans (+-zero v) f)
        sift-on b (p ∷ ps) qs v (inl (rs , (e , h))) = subst (λ qs → Sifted t b (p ∷ ps) (missing (read N t qs)) (v + amount (read N t qs))) (sym e) (by (unasked N t p) refl)
          where
          R  = read N t rs
          on = sift-on b ps rs v h
          by : (c : Bool) → unasked N t p ≡ c → Sifted t b (p ∷ ps) (missing (one-more-read N t p R c)) (v + amount (one-more-read N t p R c))
          by true  u = inl (missing R , (refl , on))
          by false u = inr (u , v + amount R , trans (sym (+-assoc v (amount R) (known N t p))) (cong ((v + amount R) +_) (known-right xs t p z u)) , on)
        sift-on b (p ∷ ps) qs v (inr (u , w , e , h)) = inr (u , w + amount (read N t qs) , trans (cong (_+ amount (read N t qs)) e) (swap w (asked p) (amount (read N t qs))) , sift-on b ps qs w h)

        pass-good : (how : How) (b : Nat) (ps qs : List (Question n)) (v : Nat) → Sifted t b ps qs v → Passing.Good t z b ps (pass N t how v qs)
        pass-good glance b ps qs v h = Passing.skip-good t z b ps v qs h
        pass-good sweep  b ps qs v h = sift-on b ps qs v h , first-missing qs

    ------------------------------------------------------------------
    -- 3. Four members

    -- Three of them share nothing.
    Refuted : Four n → Set
    Refuted f = Σ (Question n) λ q → (q ∈ triples-of f) × (asked q ≡ 0)

    -- Each three of them share something.
    Really : Four n → Set
    Really f = (q : Question n) → q ∈ triples-of f → asked q ≡ 0 → ⊥

    Undecided : Ledger n → Four n → Set
    Undecided t f = Σ (Question n) λ q → (q ∈ triples-of f) × (unasked N t q ≡ true)

    private
      module Judging (t : Ledger n) (z : Sound xs t) where

        About : List (Question n) → Judged → Set
        About qs covered   = Σ (Question n) λ q → (q ∈ qs) × (asked q ≡ 0)
        About qs too-close = (q : Question n) → q ∈ qs → asked q ≡ 0 → ⊥
        About qs open-yet  = Σ (Question n) λ q → (q ∈ qs) × (unasked N t q ≡ true)

        About-one : Question n → Mark → Set
        About-one q nothing-shared   = asked q ≡ 0
        About-one q something-shared = asked q ≡ 0 → ⊥
        About-one q unknown          = unasked N t q ≡ true

        mark-right : (q : Question n) → About-one q (mark N t q)
        mark-right q = by (unasked N t q) refl (is-zero (known N t q)) refl
          where
          by : (c : Bool) → unasked N t q ≡ c → (e : Bool) → is-zero (known N t q) ≡ e → About-one q (choose c unknown (mark-if N t e))
          by true  u _     _ = u
          by false u true  e = trans (sym (known-right xs t q z u)) (is-none _ e)
          by false u false e = λ h → not-none _ e (trans (known-right xs t q z u) h)

        further : (q : Question n) (qs : List (Question n)) (j : Judged) → (asked q ≡ 0 → ⊥) → About qs j → About (q ∷ qs) j
        further q qs covered   no (p , m , e) = p , inr m , e
        further q qs open-yet  no (p , m , e) = p , inr m , e
        further q qs too-close no h           = λ { p (inl e) f → no (subst (λ p → asked p ≡ 0) (sym e) f) ; p (inr m) f → h p m f }

        -- Once something is open, it ends as covered or open.
        judged-open : (all qs : List (Question n)) → About all open-yet → ((q : Question n) → q ∈ qs → q ∈ all) → About all (judged N t open-yet qs)
        judged-open all []       o _ = o
        judged-open all (q ∷ qs) o g = by (mark N t q) (mark-right q)
          where
          rest = judged-open all qs o (λ p m → g p (inr m))
          by : (m : Mark) → About-one q m → About all (judged-with N t open-yet qs m)
          by nothing-shared   e = q , g q (inl refl) , e
          by something-shared _ = rest
          by unknown          _ = rest

        judged-right : (qs : List (Question n)) → About qs (judged N t too-close qs)
        judged-right []       = λ _ ()
        judged-right (q ∷ qs) = by (mark N t q) (mark-right q)
          where
          by : (m : Mark) → About-one q m → About (q ∷ qs) (judged-with N t too-close qs m)
          by nothing-shared   e = q , inl refl , e
          by something-shared h = further q qs (judged N t too-close qs) h (judged-right qs)
          by unknown          u = judged-open (q ∷ qs) qs (q , inl refl , u) (λ p m → inr m)

    In-order : Four n → Set
    In-order (four m k j i) = Picked (i ∷ j ∷ k ∷ m ∷ []) ms

    -- The groups `all` are refuted or left, and those that are left stand among the members.
    Sieved : (all left : List (Four n)) → Set
    Sieved all fs = ((f : Four n) → f ∈ all → (f ∈ fs) ⊎ Refuted f) × ((f : Four n) → f ∈ fs → In-order f)

    -- After a look the first group that is left can't be decided yet.
    First-undecided : Ledger n → List (Four n) → Set
    First-undecided t []      = ⊤
    First-undecided t (f ∷ _) = Undecided t f

    private
      module Settling (t : Ledger n) (z : Sound xs t) where
        open Judging t z

        From : List (Four n) → Fours n → Set
        From fs (blocked g) = (g ∈ fs) × Really g
        From fs (left gs)   = ((f : Four n) → f ∈ fs → (f ∈ gs) ⊎ Refuted f) × (((g : Four n) → g ∈ gs → g ∈ fs) × First-undecided t gs)

        -- One more in front that is refuted
        without : (f : Four n) (fs : List (Four n)) (r : Fours n) → Refuted f → From fs r → From (f ∷ fs) r
        without f fs (blocked g) h (m , a)     = inr m , a
        without f fs (left gs)   h (a , b , c) = (λ { g (inl e) → inr (subst Refuted e h) ; g (inr m) → a g m }) , (λ g m → inr (b g m)) , c

        with-one : (f : Four n) (fs : List (Four n)) (r : Fours n) → Undecided t f → From fs r → From (f ∷ fs) (and-also N t f r)
        with-one f fs (blocked g) o (m , a)     = inr m , a
        with-one f fs (left gs)   o (a , b , c) = (λ { g (inl e) → inl (inl e) ; g (inr m) → pushed (a g m) }) , (λ { g (inl e) → inl e ; g (inr m) → inr (b g m) }) , o
          where
          pushed : {g : Four n} → (g ∈ gs) ⊎ Refuted g → (g ∈ (f ∷ gs)) ⊎ Refuted g
          pushed (inl m) = inl (inr m)
          pushed (inr h) = inr h

        mutual

          settle-good : (how : How) (fs : List (Four n)) → From fs (settle N t how fs)
          settle-good how []       = (λ _ ()) , (λ _ ()) , tt
          settle-good how (f ∷ fs) = settle-by-good how f fs (judge N t f) (judged-right (triples-of f))

          settle-by-good : (how : How) (f : Four n) (fs : List (Four n)) (j : Judged) → About (triples-of f) j → From (f ∷ fs) (settle-by N t how f fs j)
          settle-by-good how    f fs covered   h = without f fs (settle N t how fs) h (settle-good how fs)
          settle-by-good how    f fs too-close h = inl refl , h
          settle-by-good glance f fs open-yet  o = (λ g m → inl m) , (λ g m → m) , o
          settle-by-good sweep  f fs open-yet  o = with-one f fs (settle N t sweep fs) o (settle-good sweep fs)

    ------------------------------------------------------------------
    -- 4. What was carried fits the ledger.

    private
      all-pairs = pairs-of ms

      G : Ledger n → Groups 4 (Var n)
      G t = groups t 4 ms

    Pairs-known : Ledger n → Nat → Set
    Pairs-known t off = All-settled t (pairs-of ms) × (off ≡ total asked (pairs-of ms))

    Stands : Ledger n → Carried n → Set
    Stands t (pairing ms′ off on qs) = (ms′ ≡ ms) × ((on ≡ s) × Sifted t 0 (pairs-of ms) qs off)
    Stands t (adding off on qs fs)   = Pairs-known t off × (Sifted t s (triples-in (groups t 4 ms)) qs on × Sieved (fours-in (groups t 4 ms)) fs)
    Stands t (counted u)             = Σ Nat λ off → Σ Nat λ on → (u ≡ on - off) × (Pairs-known t off × (Sifted t s (triples-in (groups t 4 ms)) [] on × Sieved (fours-in (groups t 4 ms)) []))
    Stands t (never f)               = In-order f × Really f

    -- What a look at this ledger leaves
    Looked : Ledger n → Carried n → Set
    Looked t (pairing _ _ _ [])        = ⊥
    Looked t (pairing _ _ _ qs@(_ ∷ _)) = First-open t qs
    Looked t (adding _ _ [] [])        = ⊥
    Looked t (adding _ _ qs fs)        = First-open t qs × First-undecided t fs
    Looked t (counted _)               = ⊤
    Looked t (never _)                 = ⊤

    -- Before the first look it fits any ledger.
    untouched-stands : (t : Ledger n) → Stands t (untouched-of s ms)
    untouched-stands t = refl , refl , nothing-passed t 0 (pairs-of ms)

    private
      from-ends : (t : Ledger n) {d : Nat} (f : Var n → B) (ks : List (Var n)) {b : B} → b ∈ ends f (groups t (suc d) ks) → Σ (Var n) λ m → Picked (m ∷ []) ks × (f m ≡ b)
      from-ends t f (k ∷ ks) (inl e) = k , inl (refl , tt) , e
      from-ends t f (k ∷ ks) (inr p) = let m , o , e = from-ends t f ks p in m , inr o , e

      four-in-order : (t : Ledger n) (f : Four n) → f ∈ fours-in (G t) → In-order f
      four-in-order t f p =
        let i , is , hi , p₁ = from-below t _ ms p
            j , js , hj , p₂ = from-below t _ is p₁
            k , ks , hk , p₃ = from-below t _ js p₂
            m , q , e        = from-ends t (λ m → four m k j i) ks p₃
        in subst In-order e (hi _ (hj _ (hk _ q)))

      all-sieved : (t : Ledger n) → Sieved (fours-in (G t)) (fours-in (G t))
      all-sieved t = (λ f m → inl m) , four-in-order t

      module Looks (t : Ledger n) (z : Sound xs t) (how : How) where
        open Settling t z

        Fine : Carried n → Set
        Fine c = Stands t c × Looked t c

        summed-fine : (off : Nat) (fs : List (Four n)) (r : Fours n) (R : Reading n) → Pairs-known t off → Sieved (fours-in (G t)) fs → From fs r →
                      Passing.Good t z s (triples-in (G t)) R → Fine (summed N t off r R)
        summed-fine off fs (blocked f)     _                    p (_ , o) (m , a)     _       = (o f m , a) , tt
        summed-fine off fs (left [])       (reading on [])      p g       (a , _)     (h , _) = (off , on , refl , p , h , (λ f m → by (fst g f m)) , λ _ ()) , tt
          where
          by : {f : Four n} → (f ∈ fs) ⊎ Refuted f → (f ∈ []) ⊎ Refuted f
          by {f} (inl m) = a f m
          by (inr h)     = inr h
        summed-fine off fs (left [])       (reading on (q ∷ qs)) p g      (a , _)     (h , u) = (p , h , (λ f m → by (fst g f m)) , λ _ ()) , (u , tt)
          where
          by : {f : Four n} → (f ∈ fs) ⊎ Refuted f → (f ∈ []) ⊎ Refuted f
          by {f} (inl m) = a f m
          by (inr h)     = inr h
        summed-fine off fs (left (f ∷ gs)) (reading on qs)      p g       (a , b , o) (h , u) = (p , h , (λ f m → by (fst g f m)) , λ g′ m → snd g g′ (b g′ m)) , open-too qs u
          where
          by : {g : Four n} → (g ∈ fs) ⊎ Refuted g → (g ∈ (f ∷ gs)) ⊎ Refuted g
          by {g} (inl m) = a g m
          by (inr h)     = inr h
          open-too : (qs : List (Question n)) → First-open t qs → Looked t (adding off on qs (f ∷ gs))
          open-too []      u = u , o
          open-too (_ ∷ _) u = u , o

        look-fine : (c : Carried n) → Stands t c → Fine (looked N t how c)
        look-fine (pairing ms′ off on qs) (e , f , h) = subst (λ ms′ → Fine (paired N t how ms′ on (pass N t how off qs))) (sym e) (by (pass N t how off qs) (pass-good t z how 0 (pairs-of ms) qs off h))
          where
          by : (R : Reading n) → Passing.Good t z 0 (pairs-of ms) R → Fine (paired N t how ms on R)
          by (reading off (q ∷ qs)) (h , u) = (refl , f , h) , u
          by (reading off [])       (h , _) = summed-fine off (fours-in (G t)) _ _ (sifted-end t 0 (pairs-of ms) off h) (all-sieved t) (settle-good how (fours-in (G t)))
            (pass-good t z how s (triples-in (G t)) (triples-in (G t)) on (subst (Sifted t s (triples-in (G t)) (triples-in (G t))) (sym f) (nothing-passed t s (triples-in (G t)))))
        look-fine (adding off on qs fs) (p , h , g)   = summed-fine off fs _ _ p g (settle-good how fs) (pass-good t z how s (triples-in (G t)) qs on h)
        look-fine (counted u)            h             = h , tt
        look-fine (never f)              h             = h , tt

    look-stands : (t : Ledger n) → Sound xs t → (how : How) (c : Carried n) → Stands t c → Stands t (looked N t how c)
    look-stands t z how c h = fst (Looks.look-fine t z how c h)

    look-looked : (t : Ledger n) → Sound xs t → (how : How) (c : Carried n) → Stands t c → Looked t (looked N t how c)
    look-looked t z how c h = snd (Looks.look-fine t z how c h)

    ------------------------------------------------------------------
    -- 5. A solve changes nothing of that.

    private
      not-less : (a b : Nat) → (a < b) ≡ false → b ≤ a
      not-less a       zero    e = tt
      not-less zero    (suc b) ()
      not-less (suc a) (suc b) e = not-less a b e

      isn't-less : (a b : Nat) → b ≤ a → (a < b) ≡ false
      isn't-less a       zero    _ = refl
      isn't-less zero    (suc b) ()
      isn't-less (suc a) (suc b) p = isn't-less a b p

      -- A pair with an answer: both its numbers are that.
      settled-high : (t : Ledger n) → Sound xs t → (a b : Var n) → Settled t (pair a b) → high (look t a b) ≡ asked (pair a b)
      settled-high t z a b u = both-ways _ _ (subst (high (look t a b) ≤_) (known-right xs t (pair a b) z u) (not-less (low (look t a b)) (high (look t a b)) (plainly (low (look t a b) < high (look t a b)) u))) (fst (snd (fst z a b)))
        where
        plainly : (c : Bool) → choose c true false ≡ false → c ≡ false
        plainly true  ()
        plainly false _ = refl

      pair-with : (i m : Var n) (ks : List (Var n)) (rest : List (Question n)) → m ∈ ks → pair m i ∈ (every (λ m → pair m i) ks ++ rest)
      pair-with i m (k ∷ ks) rest (inl e) = inl (cong (λ k → pair k i) e)
      pair-with i m (k ∷ ks) rest (inr p) = inr (pair-with i m ks rest p)

      in-rest : (ps qs : List (Question n)) (q : Question n) → q ∈ qs → q ∈ (ps ++ qs)
      in-rest []       qs q m = m
      in-rest (p ∷ ps) qs q m = inr (in-rest ps qs q m)

      stands-in : (m : Var n) (ks : List (Var n)) → Picked (m ∷ []) ks → m ∈ ks
      stands-in m (k ∷ ks) (inl (e , _)) = inl e
      stands-in m (k ∷ ks) (inr p)       = inr (stands-in m ks p)

      pair-in : (m i : Var n) (ks : List (Var n)) → Picked (i ∷ m ∷ []) ks → pair m i ∈ pairs-of ks
      pair-in m i (k ∷ ks) (inl (e , p)) = subst (λ k → pair m i ∈ (every (λ m → pair m k) ks ++ pairs-of ks)) (sym e) (pair-with i m ks (pairs-of ks) (stands-in m ks p))
      pair-in m i (k ∷ ks) (inr p)       = in-rest (every (λ m → pair m k) ks) (pairs-of ks) (pair m i) (pair-in m i ks p)

      groups-still : (t : Ledger n) → Sound xs t → (p : Question n) → All-settled t (pairs-of ms) → G t ≡ G (solved t p)
      groups-still t z p h = same-groups t (solved t p) 4 ms λ m i o → cong is-zero (trans (settled-high t z m i (h _ (pair-in m i ms o)))
        (sym (settled-high (solved t p) (solved-sound xs t p z) m i (settled-still xs us U t z p (pair m i) (h _ (pair-in m i ms o))))))

    stands-still : (t : Ledger n) → Sound xs t → (p : Question n) (c : Carried n) → Stands t c → Stands (solved t p) c
    stands-still t z p = by
      where
      t′ = solved t p

      sifted : (b : Nat) (ps qs : List (Question n)) (v : Nat) → Sifted t b ps qs v → Sifted t′ b ps qs v
      sifted = sifted-map t t′ (λ q → settled-still xs us U t z p q)

      pairs-still : {off : Nat} → Pairs-known t off → Pairs-known t′ off
      pairs-still (h , e) = (λ q m → settled-still xs us U t z p q (h q m)) , e

      the-rest : (qs : List (Question n)) (on : Nat) (fs : List (Four n)) → All-settled t (pairs-of ms) → Sifted t s (triples-in (G t)) qs on × Sieved (fours-in (G t)) fs →
                 Sifted t′ s (triples-in (G t′)) qs on × Sieved (fours-in (G t′)) fs
      the-rest qs on fs h (a , b) = subst (λ g → Sifted t′ s (triples-in g) qs on × Sieved (fours-in g) fs) (groups-still t z p h) (sifted s (triples-in (G t)) qs on a , b)

      by : (c : Carried n) → Stands t c → Stands t′ c
      by (pairing _ off on qs) (e , f , h)           = e , f , sifted 0 (pairs-of ms) qs off h
      by (adding off on qs fs) (h , r)               = pairs-still h , the-rest qs on fs (fst h) r
      by (counted u)           (off , on , e , h , r) = off , on , e , pairs-still h , the-rest [] on [] (fst h) r
      by (never f)             h                     = h

    ------------------------------------------------------------------
    -- 6. The fresh test

    made-afresh : Ledger n → Verdict n
    made-afresh t = verdict-of s ms N t

    private
      module Fresh (t : Ledger n) (z : Sound xs t) where
        F = uncovered-in N t (G t)
        P = read N t (pairs-in (G t))
        R = read N t (triples-in (G t))

        -- Two that are apart count nothing, and nothing is missing of them. So it is the same to read all pairs.
        same-read : (k : Nat) (ks : List (Var n)) → read N t (pairs-in (groups t (suc (suc k)) ks)) ≡ read N t (pairs-of ks)
        same-read k []     = refl
        same-read k (i ∷ ks) = with-one-more ks
          where
          apart-pair : (m : Var n) (Q : Reading n) → apart t m i ≡ true → one-more-read N t (pair m i) Q (unasked N t (pair m i)) ≡ Q
          apart-pair m Q@(reading v qs) e = trans (cong (one-more-read N t (pair m i) Q) (cong (λ c → choose c true false) (trans (cong (low (look t m i) <_) (is-none _ e)) (not-below-zero (low (look t m i))))))
            (cong (λ a → reading a qs) (trans (cong (v +_) nothing-certain) (+-zero v)))
            where
            nothing-certain : low (look t m i) ≡ 0
            nothing-certain = both-ways _ 0 (subst (low (look t m i) ≤_) (apart-empty xs t z m i e) (fst (fst z m i))) tt
          with-one-more : (js : List (Var n)) → read N t (ends (λ m → pair m i) (groups t (suc k) (near t i js)) ++ pairs-in (groups t (suc (suc k)) ks)) ≡ read N t (every (λ m → pair m i) js ++ pairs-of ks)
          with-one-more []       = same-read k ks
          with-one-more (m ∷ js) = by (apart t m i) refl
            where
            by : (c : Bool) → apart t m i ≡ c → read N t (ends (λ m → pair m i) (groups t (suc k) (choose c (near t i js) (m ∷ near t i js))) ++ pairs-in (groups t (suc (suc k)) ks))
                                                ≡ one-more-read N t (pair m i) (read N t (every (λ m → pair m i) js ++ pairs-of ks)) (unasked N t (pair m i))
            by true  e = trans (with-one-more js) (sym (apart-pair m _ e))
            by false _ = cong (λ Q → one-more-read N t (pair m i) Q (unasked N t (pair m i))) (with-one-more js)

        P-is : P ≡ read N t (pairs-of ms)
        P-is = same-read 2 ms

        all-missing : (qs : List (Question n)) → All-settled t qs → missing (read N t qs) ≡ []
        all-missing []       h = refl
        all-missing (q ∷ qs) h = trans (cong (λ c → missing (one-more-read N t q (read N t qs) c)) (h q (inl refl))) (all-missing qs (λ q m → h q (inr m)))

        none-missing : (qs : List (Question n)) → missing (read N t qs) ≡ [] → All-settled t qs
        none-missing []       e q ()
        none-missing (p ∷ qs) e q m = by (unasked N t p) refl e m
          where
          by : (c : Bool) → unasked N t p ≡ c → missing (one-more-read N t p (read N t qs) c) ≡ [] → q ∈ (p ∷ qs) → Settled t q
          by true  _ ()
          by false u e (inl f) = subst (Settled t) f u
          by false _ e (inr m) = none-missing qs e q m

        head-missing : (q : Question n) (qs : List (Question n)) → unasked N t q ≡ true → missing (read N t (q ∷ qs)) ≡ [] → ⊥
        head-missing q qs u e = no (trans (sym (cong (λ c → missing (one-more-read N t q (read N t qs) c)) u)) e)
          where
          no : {q : Question n} {qs : List (Question n)} → q ∷ qs ≡ [] → ⊥
          no ()

        -- Without a number: one of the three lists isn't empty.
        no-number : (F ≡ [] → missing P ≡ [] → missing R ≡ [] → ⊥) → nothing ≡ count-of (decided s F P R)
        no-number = by F P R
          where
          by : (F : List (Four n)) (P R : Reading n) → (F ≡ [] → missing P ≡ [] → missing R ≡ [] → ⊥) → nothing ≡ count-of (decided s F P R)
          by (_ ∷ _) _                   _                   h = refl
          by []      (reading _ (_ ∷ _)) (reading _ _)       h = refl
          by []      (reading _ [])      (reading _ (_ ∷ _)) h = refl
          by []      (reading _ [])      (reading _ [])      h = ⊥-elim (h refl refl refl)

        a-number : F ≡ [] → missing P ≡ [] → missing R ≡ [] → just ((s + amount R) - amount P) ≡ count-of (decided s F P R)
        a-number = by F P R
          where
          by : (F : List (Four n)) (P R : Reading n) → F ≡ [] → missing P ≡ [] → missing R ≡ [] → just ((s + amount R) - amount P) ≡ count-of (decided s F P R)
          by _ (reading _ _) (reading _ _) refl refl refl = refl

        -- With an answer to each triple of neighbours, any three members have an answer.
        zero-triple : (a b c : Var n) → (apart t a b ≡ true) ⊎ ((apart t a c ≡ true) ⊎ (apart t b c ≡ true)) → Settled t (triple a b c)
        zero-triple a b c h = by h
          where
          ab = high (look t a b)
          bc = high (look t b c)
          ac = high (look t a c)
          no-room : smaller ab (smaller bc ac) ≡ 0 → Settled t (triple a b c)
          no-room e = cong (λ r → choose (certain N t a b c < r) (choose (answered t (triple a b c)) false true) false) e
          of-none : (y : Nat) → smaller 0 y ≡ 0
          of-none zero    = refl
          of-none (suc y) = refl
          with-none : (x : Nat) → smaller x 0 ≡ 0
          with-none zero    = refl
          with-none (suc x) = refl
          by : _ → Settled t (triple a b c)
          by (inl e)       = no-room (trans (cong (λ x → smaller x (smaller bc ac)) (is-none ab e)) (of-none (smaller bc ac)))
          by (inr (inl e)) = no-room (trans (cong (λ x → smaller ab (smaller bc x)) (is-none ac e)) (trans (cong (smaller ab) (with-none bc)) (with-none ab)))
          by (inr (inr e)) = no-room (trans (cong (λ x → smaller ab (smaller x ac)) (is-none bc e)) (trans (cong (smaller ab) (of-none ac)) (with-none ab)))

        any-triple : All-settled t (triples-in (G t)) → (i j k : Var n) → Picked (i ∷ j ∷ k ∷ []) ms → Settled t (triple k j i)
        any-triple h i j k o = by (apart t j i) refl (apart t k i) refl (apart t k j) refl
          where
          by : (a : Bool) → apart t j i ≡ a → (b : Bool) → apart t k i ≡ b → (c : Bool) → apart t k j ≡ c → Settled t (triple k j i)
          by true  e _     _ _     _ = zero-triple k j i (inr (inr e))
          by false _ true  e _     _ = zero-triple k j i (inr (inl e))
          by false _ false _ true  e = zero-triple k j i (inl e)
          by false a false b false c = h _ (triple-read t i j k ms (a , b) c o)

        of-four : (f : Four n) → In-order f → All-settled t (triples-in (G t)) → All-settled t (triples-of f)
        of-four (four m k j i) o h = by
          where
          without-m : Picked (i ∷ j ∷ k ∷ []) ms
          without-m = still-first (j ∷ k ∷ m ∷ []) (j ∷ k ∷ []) ms (λ ls → still-first (k ∷ m ∷ []) (k ∷ []) ls (λ ls → still-first (m ∷ []) [] ls (λ _ _ → tt))) o
          by : All-settled t (triples-of (four m k j i))
          by _ (inl e)                   = subst (Settled t) e (any-triple h i j k without-m)
          by _ (inr (inl e))             = subst (Settled t) e (any-triple h i j m (still-first (j ∷ k ∷ m ∷ []) (j ∷ m ∷ []) ms (λ ls → still-first (k ∷ m ∷ []) (m ∷ []) ls (later (m ∷ []))) o))
          by _ (inr (inr (inl e)))       = subst (Settled t) e (any-triple h i k m (still-first (j ∷ k ∷ m ∷ []) (k ∷ m ∷ []) ms (later (k ∷ m ∷ [])) o))
          by _ (inr (inr (inr (inl e)))) = subst (Settled t) e (any-triple h j k m (later (j ∷ k ∷ m ∷ []) ms o))
          by _ (inr (inr (inr (inr ()))))

        shares : (q : Question n) → Settled t q → (asked q ≡ 0 → ⊥) → some-in N t q ≡ true
        shares q u no = trans (cong (λ c → choose c false (choose (is-zero (known N t q)) false true)) u)
          (cong (λ c → choose c false true) (is-some (known N t q) (λ e → no (trans (sym (known-right xs t q z u)) e))))

        -- What some four members share something of, and what the ledger calls apart, can't be together.
        not-apart : (a b : Var n) → (apart t a b ≡ true → ⊥) → apart t a b ≡ false
        not-apart a b no = by (apart t a b) no
          where
          by : (c : Bool) → (c ≡ true → ⊥) → c ≡ false
          by true  no = ⊥-elim (no refl)
          by false _  = refl

        -- Four of which each three share something: once all triples have answers, the fresh test names them.
        then-named : (f : Four n) → In-order f → Really f → All-settled t (triples-in (G t)) → f ∈ F
        then-named f@(four m k j i) o h a = named-if t N i j k m ms
            (not-apart j i (λ e → h _ (inl refl) (pair-enough xs t z k j i (inr (inr e)))) , not-apart k i (λ e → h _ (inl refl) (pair-enough xs t z k j i (inr (inl e)))) , not-apart m i (λ e → h _ (inr (inl refl)) (pair-enough xs t z m j i (inr (inl e)))))
            (not-apart k j (λ e → h _ (inl refl) (pair-enough xs t z k j i (inl e))) , not-apart m j (λ e → h _ (inr (inl refl)) (pair-enough xs t z m j i (inl e))))
            (not-apart m k (λ e → h _ (inr (inr (inl refl))) (pair-enough xs t z m k i (inl e))))
            (one (inl refl) , one (inr (inl refl)) , one (inr (inr (inl refl))) , one (inr (inr (inr (inl refl))))) o
          where
          one : {q : Question n} → q ∈ triples-of f → some-in N t q ≡ true
          one {q} p = shares q (of-four f o a q p) (h q p)

        -- Known to share something: they do.
        really : (q : Question n) → some-in N t q ≡ true → asked q ≡ 0 → ⊥
        really q e f = by (unasked N t q) refl e
          where
          by : (c : Bool) → unasked N t q ≡ c → choose c false (choose (is-zero (known N t q)) false true) ≡ true → ⊥
          by true  _ ()
          by false u g = differ (trans (sym g) (cong (λ a → choose (is-zero a) false true) (trans (known-right xs t q z u) f)))

        -- If each group is refuted, none is named.
        none-named : Sieved (fours-in (G t)) [] → F ≡ []
        none-named (g , _) = nothing-in F λ f m → by f m (g f (fewer-named N t (G t) f m))
          where
          by : (f : Four n) → f ∈ F → (f ∈ []) ⊎ Refuted f → ⊥
          by f                m (inl ())
          by f@(four m k j i) p (inr (q , at , e)) = let _ , a , b , c , d = only-if t N ms f p in go (a , b , c , d) at
            where
            go : _ × (_ × (_ × _)) → q ∈ triples-of f → ⊥
            go (a , b , c , d) (inl r)                   = really q (subst (λ q → some-in N t q ≡ true) r a) e
            go (a , b , c , d) (inr (inl r))             = really q (subst (λ q → some-in N t q ≡ true) r b) e
            go (a , b , c , d) (inr (inr (inl r)))       = really q (subst (λ q → some-in N t q ≡ true) r c) e
            go (a , b , c , d) (inr (inr (inr (inl r)))) = really q (subst (λ q → some-in N t q ≡ true) r d) e
            go _               (inr (inr (inr (inr ()))))

        P-missing : missing P ≡ missing (read N t (pairs-of ms))
        P-missing = cong missing P-is

        agrees : (c : Carried n) → Stands t c → Looked t c → number-of c ≡ count-of (decided s F P R)
        agrees (pairing _ off on [])         _           ()
        agrees (pairing _ off on (q ∷ qs))   (_ , _ , h) u = no-number λ _ p _ → head-missing q qs u (trans (sifted-missing t 0 (pairs-of ms) (q ∷ qs) off h) (trans (sym P-missing) p))
        agrees (adding off on [] [])         _           ()
        agrees (adding off on (q ∷ qs) fs)   (_ , h , _) (u , _) = no-number λ _ _ r → head-missing q qs u (trans (sifted-missing t s (triples-in (G t)) (q ∷ qs) on h) r)
        agrees (adding off on [] (f ∷ fs))   (_ , h , _ , o) (_ , q , m , u) = ⊥-elim (differ (trans (sym u) (of-four f (o f (inl refl)) (fst (sifted-end t s (triples-in (G t)) on h)) q m)))
        agrees (never f)                     (o , h)     _ = no-number λ e _ r → none (subst (f ∈_) e (then-named f o h (none-missing (triples-in (G t)) r)))
          where
          none : f ∈ [] → ⊥
          none ()
        agrees (counted u) (off , on , e , (a , b) , h , g) _ = trans (cong just (trans e (two (trans on-is (cong (s +_) (sym amount-R))) (trans b (sym amount-P))))) (a-number (none-named g) p r)
          where
          two : {a b c d : Nat} → a ≡ c → b ≡ d → a - b ≡ c - d
          two refl refl = refl
          known-all = sifted-end t s (triples-in (G t)) on h
          on-is = snd known-all
          p = trans P-missing (all-missing (pairs-of ms) a)
          r = all-missing (triples-in (G t)) (fst known-all)
          amount-R : amount R ≡ total asked (triples-in (G t))
          amount-R = read-right xs t z (triples-in (G t)) r
          amount-P : amount P ≡ total asked (pairs-of ms)
          amount-P = trans (cong amount P-is) (read-right xs t z (pairs-of ms) (all-missing (pairs-of ms) a))

    -- After a look of either kind, both have the same number, or neither has one.
    same-count : (t : Ledger n) → Sound xs t → (how : How) (c : Carried n) → Stands t c → number-of (looked N t how c) ≡ count-of (made-afresh t)
    same-count t z how c h = Fresh.agrees t z (looked N t how c) (look-stands t z how c h) (look-looked t z how c h)

    -- And a look at the same ledger again changes nothing in that.
    again-same : (t : Ledger n) → Sound xs t → (how how′ : How) (c : Carried n) → Stands t c → number-of (looked N t how′ (looked N t how c)) ≡ number-of (looked N t how c)
    again-same t z how how′ c h = trans (same-count t z how′ (looked N t how c) (look-stands t z how c h)) (sym (same-count t z how c h))

    ------------------------------------------------------------------
    -- 7. After a sweep, what is left is what the fresh test misses: in the same order, and so as many.

    Exact : Ledger n → Carried n → Set
    Exact t (pairing _ _ _ qs) = qs ≡ missing (read N t (pairs-in (groups t 4 ms)))
    Exact t (adding _ _ qs _)  = qs ≡ missing (read N t (triples-in (groups t 4 ms)))
    Exact t (counted _)        = ⊤
    Exact t (never _)          = ⊤

    same-missing : (t : Ledger n) → Sound xs t → (c : Carried n) → Stands t c → Exact t (looked N t sweep c)
    same-missing t z = by
      where
      T = triples-in (G t)

      from-sum : (off : Nat) (r : Fours n) (R : Reading n) → missing R ≡ missing (read N t T) → Exact t (summed N t off r R)
      from-sum off (blocked _)    R                      e = tt
      from-sum off (left [])      (reading on [])        e = tt
      from-sum off (left [])      (reading on (q ∷ qs))  e = e
      from-sum off (left (_ ∷ _)) (reading on qs)        e = e

      from-pairs : (on : Nat) (R : Reading n) → missing R ≡ missing (read N t (pairs-in (G t))) → Exact t (paired N t sweep ms on R)
      from-pairs on (reading off (q ∷ qs)) e = e
      from-pairs on (reading off [])       _ = from-sum off (settle N t sweep (fours-in (G t))) (pass N t sweep on T) refl

      by : (c : Carried n) → Stands t c → Exact t (looked N t sweep c)
      by (pairing ms′ off on qs) (e , _ , h) = subst (λ ms′ → Exact t (paired N t sweep ms′ on (pass N t sweep off qs))) (sym e)
        (from-pairs on _ (trans (sifted-missing t 0 (pairs-of ms) qs off h) (sym (Fresh.P-missing t z))))
      by (adding off on qs fs)   (_ , h , _) = from-sum off (settle N t sweep fs) _ (sifted-missing t s T qs on h)
      by (counted _)             _           = tt
      by (never _)               _           = tt
