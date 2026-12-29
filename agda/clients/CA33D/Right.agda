{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33D, the theorems, for members that each show finitely many things, and then for CA27F's blocks.
--
-- * If the verdict for a sound ledger is a number, it is that of the union. The classes need no premise:
--   the verdict has checked them.
-- * If the members of each class are known to be apart, and the ledger has an answer to each question
--   that is needed, the verdict is a number.
-- * So the limits stay safe if the verdict replaces them, for CA32R's client after any parts too.

module CA33D.Right where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (Discrete ; yes ; no ; unique ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (choose ; +-zero ; +-comm ; +-assoc ; never)
open import CA13H.Language using (Val ; Var ; _⇔_)
open import CA15C.Finite using (Once ; size ; val-discrete)
open import CA23S.Lists using (no-longer)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Lists using (Listing)
open import CA29D.Exact using (member? ; one-more) renaming (module General to Pairs)
open import CA29D.Forest using (Family ; at ; module Sums)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each ; everyone)
open import CA30E.Orders using (at-each ; at-everyone)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; pair ; triple ; module Solve)
open import CA31D.Right using () renaming (module Tight to Two)
open import CA31E.Once using (Alike ; not-again)
open import CA31E.Resume using (unasked)
open import CA31E.Splits using (sum)
open import CA31F.Right using (module Kept)
open import CA31P.Hints using (Hints)
open import CA31R.Splits
open import CA31R.Tight using (Step ; asked-in)
open import CA32D.Many using (Choice)
open import CA32E.Apart using (Way)
open import CA32E.Ready using (with-zeros)
open import CA32E.Right using (Empty ; AllHave ; zeros ; zeros-empty) renaming (module Around to Zero)
open import CA32P.Escape using (known ; answer)
open import CA32P.Four using () renaming (module General to Numbers)
open import CA32P.Right using (module Finish)
open import CA32R.Combined
open import CA32R.Right using (union-around)
open import CA33D.Classes
open import CA33D.Fourth renaming (module General to Fourth)

private variable
  m n : Nat

------------------------------------------------------------------------
-- 1. Four members have three classes, so two of them have one.

private
  classes : List Class
  classes = first ∷ second ∷ third ∷ []

  is-class : (c : Class) → c ∈ classes
  is-class first  = inl refl
  is-class second = inr (inl refl)
  is-class third  = inr (inr (inl refl))

  one-class-self : (c e : Class) → c ≡ e → one-class c e ≡ true
  one-class-self first  _ refl = refl
  one-class-self second _ refl = refl
  one-class-self third  _ refl = refl

  class-discrete : Discrete Class
  class-discrete first  first  = yes refl
  class-discrete first  second = no λ ()
  class-discrete first  third  = no λ ()
  class-discrete second first  = no λ ()
  class-discrete second second = yes refl
  class-discrete second third  = no λ ()
  class-discrete third  first  = no λ ()
  class-discrete third  second = no λ ()
  class-discrete third  third  = yes refl

  two-agree : (c e g h : Class) → Repeated c e g h
  two-agree c e g h = by (member? class-discrete c (e ∷ g ∷ h ∷ [])) (member? class-discrete e (g ∷ h ∷ [])) (member? class-discrete g (h ∷ []))
    where
    by : _ → _ → _ → Repeated c e g h
    by (inl (inl p))             _                   _             = inl (sym p)
    by (inl (inr (inl p)))       _                   _             = inr (inl (sym p))
    by (inl (inr (inr (inl p)))) _                   _             = inr (inr (inl (sym p)))
    by (inr _)                   (inl (inl p))       _             = inr (inr (inr (inl (sym p))))
    by (inr _)                   (inl (inr (inl p))) _             = inr (inr (inr (inr (inl (sym p)))))
    by (inr _)                   (inr _)             (inl (inl p)) = inr (inr (inr (inr (inr (sym p)))))
    by (inr k)                   (inr l)             (inr m)       = ⊥-elim (never 3 (no-longer four classes all-different (λ c _ → is-class c)))
      where
      four : List Class
      four = c ∷ e ∷ g ∷ h ∷ []
      all-different : Once four
      all-different = one-more class-discrete c (e ∷ g ∷ h ∷ []) k (one-more class-discrete e (g ∷ h ∷ []) l (one-more class-discrete g (h ∷ []) m λ { a (inl refl) (inl q) → cong inl (unique class-discrete refl q) }))

  if-choose : {A : Set} (P : A → Set) (b : Bool) {x y : A} → (b ≡ true → P x) → (b ≡ false → P y) → P (choose b x y)
  if-choose P true  f g = f refl
  if-choose P false f g = g refl

  no-more : (a : Nat) → a ≤ 0 → a ≡ 0
  no-more zero    _ = refl
  no-more (suc a) ()

  is-none : (a : Nat) → is-zero a ≡ true → a ≡ 0
  is-none zero    _ = refl
  is-none (suc a) ()

  nil-++ : {A : Set} (xs ys : List A) → xs ++ ys ≡ [] → (xs ≡ []) × (ys ≡ [])
  nil-++ []       ys e = refl , e
  nil-++ (x ∷ xs) ys ()

  taken-back : (u m k : Nat) → u + m ≡ k → (k - m) ≡ u
  taken-back u zero    k       e = trans (sym e) (+-zero u)
  taken-back u (suc m) zero    e = ⊥-elim (no-suc (trans (sym (+-comm u (suc m))) e))
    where
    no-suc : {a : Nat} → suc a ≡ 0 → ⊥
    no-suc ()
  taken-back u (suc m) (suc k) e = taken-back u m k (down (trans (sym (trans (+-comm u (suc m)) (cong suc (+-comm m u)))) e))
    where
    down : {a b : Nat} → suc a ≡ suc b → a ≡ b
    down = cong λ { zero → zero ; (suc a) → a }

  same-family : {Y : Set} (xs ys : Family Y n) → ((i : Var n) → at xs i ≡ at ys i) → xs ≡ ys
  same-family {n = zero}  _        _        h = refl
  same-family {n = suc n} (xs , x) (ys , y) h = pairwise (same-family xs ys (λ i → h (inr i))) (h (inl tt))
    where
    pairwise : {xs ys : Family _ n} {x y : _} → xs ≡ ys → x ≡ y → (xs , x) ≡ (ys , y)
    pairwise refl refl = refl

  alike-self : (q : Question n) → Alike q q
  alike-self (pair _ _)     = inl refl
  alike-self (triple _ _ _) = inl refl

-- The sum of the answers to a list of questions
total : (Question n → Nat) → List (Question n) → Nat
total f []       = 0
total f (q ∷ qs) = total f qs + f q

private
  total-++ : (f : Question n → Nat) (qs rs : List (Question n)) → total f (qs ++ rs) ≡ total f rs + total f qs
  total-++ f []       rs = sym (+-zero (total f rs))
  total-++ f (q ∷ qs) rs = trans (cong (_+ f q) (total-++ f qs rs)) (+-assoc (total f rs) (total f qs) (f q))

------------------------------------------------------------------------

module Decides {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
               (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
               (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Sums meet number using (singles ; pairs ; with-each ; met-with)
  open Pairs d Shows listed meet meet-exact number number-right using (Some)
  open Kept d Shows listed meet meet-exact number number-right using (fewer)
  open Numbers d Shows listed meet meet-exact number number-right using (same-number)
  open Two d Shows listed meet meet-exact number number-right using (Sound ; solved-sound)
  open Zero d Shows listed meet meet-exact number number-right using (zeros-sound)
  open Finish d Shows listed meet meet-exact number number-right using (Inside ; known-right)
  open Fourth d Shows listed meet meet-exact number number-right using (triples ; Three ; exact)

  private
    into : (x y : X) (v : A) → Shows x v → Shows y v → Shows (meet x y) v
    into x y v p q = snd (meet-exact x y v) (p , q)

    out : (x y : X) (v : A) → Shows (meet x y) v → Shows x v × Shows y v
    out x y v = fst (meet-exact x y v)

    -- What lies inside something empty is empty.
    inside-empty : (x y : X) → ((v : A) → Shows x v → Shows y v) → number y ≡ 0 → number x ≡ 0
    inside-empty x y h e = no-more (number x) (subst (number x ≤_) e (fewer x y h))

    shows-nothing : (x : X) → number x ≡ 0 → (v : A) → Shows x v → ⊥
    shows-nothing x e v p = none (fst (listed x)) (trans (number-right x (fst (listed x)) (snd (listed x))) e) (snd (snd (snd (listed x)) v) p)
      where
      none : (xs : List A) → size xs ≡ 0 → v ∈ xs → ⊥
      none []       _  ()
      none (x ∷ xs) () _

    nothing-with : (xs : Family X m) (y : X) → number y ≡ 0 → with-each xs y ≡ 0
    nothing-with {zero}  _        y e = refl
    nothing-with {suc m} (xs , x) y e = trans (cong (with-each xs y +_) (inside-empty (meet x y) y (λ v p → snd (out x y v p)) e)) (trans (+-zero (with-each xs y)) (nothing-with xs y e))

    both : {a b c e : Nat} → a ≡ b → c ≡ e → a + c ≡ b + e
    both refl refl = refl

  module _ {n : Nat} (xs : Family X n) where
    private
      N     = each number xs
      asked = answer meet number xs

      member : Named n → X
      member (a , _) = at xs a

      members : Family (Named n) m → Family X m
      members = each member

    ------------------------------------------------------------------
    -- 2. Classes whose members are apart

    ApartWith : Family (Named n) m → Named n → Set
    ApartWith {zero}  _        _ = ⊤
    ApartWith {suc m} (ms , i) j = (one-class (snd i) (snd j) ≡ true → number (meet (member i) (member j)) ≡ 0) × ApartWith ms j

    Apart : Family (Named n) m → Set
    Apart {zero}  _        = ⊤
    Apart {suc m} (ms , i) = ApartWith ms i × Apart ms

    private
      apart-with : (ms : Family (Named n) m) (j : Named n) (i : Var m) → ApartWith ms j → one-class (snd (at ms i)) (snd j) ≡ true → number (meet (member (at ms i)) (member j)) ≡ 0
      apart-with {suc m} (ms , _) j (inl _) (h , _) e = h e
      apart-with {suc m} (ms , _) j (inr i) (_ , h) e = apart-with ms j i h e

      -- Two of one class that both show something are the same one.
      only-one : (ms : Family (Named n) m) → Apart ms → (v : A) (i j : Var m) → snd (at ms i) ≡ snd (at ms j) → Shows (member (at ms i)) v → Shows (member (at ms j)) v → i ≡ j
      only-one {suc m} (ms , k) (h , hs) v (inl _) (inl _) e p q = refl
      only-one {suc m} (ms , k) (h , hs) v (inl _) (inr j) e p q = ⊥-elim (shows-nothing _ (apart-with ms k j h (one-class-self _ _ (sym e))) v (into (member (at ms j)) (member k) v q p))
      only-one {suc m} (ms , k) (h , hs) v (inr i) (inl _) e p q = ⊥-elim (shows-nothing _ (apart-with ms k i h (one-class-self _ _ e)) v (into (member (at ms i)) (member k) v p q))
      only-one {suc m} (ms , k) (h , hs) v (inr i) (inr j) e p q = cong inr (only-one ms hs v i j e p q)

    apart-three : (ms : Family (Named n) m) → Apart ms → (v : A) → Three (members ms) v
    apart-three ms h v i j k l p q r s = by (two-agree (class i) (class j) (class k) (class l))
      where
      class : Var _ → Class
      class i = snd (at ms i)
      same : (i j : Var _) → class i ≡ class j → Shows (at (members ms) i) v → Shows (at (members ms) j) v → i ≡ j
      same i j e p q = only-one ms h v i j e (subst (λ x → Shows x v) (at-each member ms i) p) (subst (λ x → Shows x v) (at-each member ms j) q)
      by : Repeated (class i) (class j) (class k) (class l) → Repeated i j k l
      by (inl e)                         = inl (same i j e p q)
      by (inr (inl e))                   = inr (inl (same i k e p r))
      by (inr (inr (inl e)))             = inr (inr (inl (same i l e p s)))
      by (inr (inr (inr (inl e))))       = inr (inr (inr (inl (same j k e q r))))
      by (inr (inr (inr (inr (inl e))))) = inr (inr (inr (inr (inl (same j l e q s)))))
      by (inr (inr (inr (inr (inr e))))) = inr (inr (inr (inr (inr (same k l e r s)))))

    ------------------------------------------------------------------
    -- 3. The questions that are needed have the whole sums. All others have the answer 0.

    partners-total : (ms : Family (Named n) m) (j : Named n) → ApartWith ms j → total asked (partners ms j) ≡ with-each (members ms) (member j)
    partners-total {zero}  _        j h        = refl
    partners-total {suc m} (ms , i) j (e , es) = if-choose (λ qs → total asked qs ≡ with-each (members ms) (member j) + number (meet (member i) (member j))) (one-class (snd i) (snd j))
      (λ s → trans (partners-total ms j es) (sym (trans (cong (with-each (members ms) (member j) +_) (e s)) (+-zero _))))
      (λ _ → cong (_+ asked (pair (fst i) (fst j))) (partners-total ms j es))

    pairs-total : (ms : Family (Named n) m) → Apart ms → total asked (needed-pairs ms) ≡ pairs (members ms)
    pairs-total {zero}  _        h        = refl
    pairs-total {suc m} (ms , i) (h , hs) = trans (total-++ asked (partners ms i) (needed-pairs ms)) (both (pairs-total ms hs) (partners-total ms i h))

    thirds-total : (ms : Family (Named n) m) (i j : Named n) → ApartWith ms i → ApartWith ms j →
                   total asked (thirds-for ms i j) ≡ with-each (met-with (members ms) (member j)) (meet (member i) (member j))
    thirds-total {zero}  _        i j g        h        = refl
    thirds-total {suc m} (ms , k) i j (g , gs) (h , hs) =
      if-choose Right (one-class (snd k) (snd i)) (λ s → left-out (meet z x) (g s) (λ v p → let a , b = parts v p in into z x v (fst a) (fst b)))
        (λ _ → if-choose Right (one-class (snd k) (snd j)) (λ s → left-out (meet z y) (h s) (λ v p → fst (out (meet z y) (meet x y) v p)))
          (λ _ → both rest (same-number (meet (meet z x) y) three λ v → (λ p → let a , c = out (meet z x) y v p ; a , b = out z x v a in into (meet z y) (meet x y) v (into z y v a c) (into x y v b c))
                                                             , λ p → let (a , c) , (b , _) = parts v p in into (meet z x) y v (into z x v a b) c)))
      where
      z     = member k
      x     = member i
      y     = member j
      three = meet (meet z y) (meet x y)
      S     = with-each (met-with (members ms) y) (meet x y)
      Right : List (Question n) → Set
      Right qs = total asked qs ≡ S + number three
      rest  = thirds-total ms i j gs hs
      parts : (v : A) → Shows three v → (Shows z v × Shows y v) × (Shows x v × Shows y v)
      parts v p = let a , b = out (meet z y) (meet x y) v p in out z y v a , out x y v b
      left-out : (w : X) → number w ≡ 0 → ((v : A) → Shows three v → Shows w v) → Right (thirds-for ms i j)
      left-out w e f = trans rest (sym (trans (cong (S +_) (inside-empty three w f e)) (+-zero S)))

    with-total : (ms : Family (Named n) m) (j : Named n) → Apart ms → ApartWith ms j → total asked (triples-with ms j) ≡ pairs (met-with (members ms) (member j))
    with-total {zero}  _        j g        h        = refl
    with-total {suc m} (ms , i) j (g , gs) (h , hs) =
      if-choose (λ qs → total asked qs ≡ P + W) (one-class (snd i) (snd j))
        (λ s → trans rest (sym (trans (cong (P +_) (nothing-with (met-with (members ms) (member j)) (meet (member i) (member j)) (h s))) (+-zero P))))
        (λ _ → trans (total-++ asked (thirds-for ms i j) (triples-with ms j)) (both rest (thirds-total ms i j g hs)))
      where
      P    = pairs (met-with (members ms) (member j))
      W    = with-each (met-with (members ms) (member j)) (meet (member i) (member j))
      rest = with-total ms j gs hs

    triples-total : (ms : Family (Named n) m) → Apart ms → total asked (needed-triples ms) ≡ triples (members ms)
    triples-total {zero}  _        h        = refl
    triples-total {suc m} (ms , i) (h , hs) = trans (total-++ asked (triples-with ms i) (needed-triples ms)) (both (triples-total ms hs) (with-total ms i hs h))

    ------------------------------------------------------------------
    -- 4. What is read off a sound ledger

    module _ (t : Ledger n) (s : Sound xs t) where

      unproved-apart : (ms : Family (Named n) m) → unproved t ms ≡ [] → Apart ms
      unproved-apart {zero}  _        e = tt
      unproved-apart {suc m} (ms , j) e = from ms (fst parts) , unproved-apart ms (snd parts)
        where
        parts = nil-++ (shares-with t ms j) (unproved t ms) e
        from : {k : Nat} (ms : Family (Named n) k) → shares-with t ms j ≡ [] → ApartWith ms j
        from {zero}  _        e = tt
        from {suc m} (ms , i) e = by (one-class (snd i) (snd j)) (is-zero (high (look t (fst i) (fst j)))) refl e
          where
          by : (c z : Bool) → is-zero (high (look t (fst i) (fst j))) ≡ z →
               choose c (choose z (shares-with t ms j) ((fst i , fst j) ∷ shares-with t ms j)) (shares-with t ms j) ≡ [] →
               (c ≡ true → number (meet (member i) (member j)) ≡ 0) × ApartWith ms j
          by true  true  u e = (λ _ → no-more _ (subst (number (meet (member i) (member j)) ≤_) (is-none _ u) (fst (snd (fst s (fst i) (fst j)))))) , from ms e
          by true  false u ()
          by false _     u e = (λ ()) , from ms e

      read-right : (qs : List (Question n)) → missing (read N t qs) ≡ [] → amount (read N t qs) ≡ total asked qs
      read-right []       e = refl
      read-right (q ∷ qs) e = by (unasked N t q) refl e
        where
        by : (b : Bool) → unasked N t q ≡ b → missing (one-more-read N t q (read N t qs) b) ≡ [] → amount (one-more-read N t q (read N t qs) b) ≡ total asked qs + asked q
        by true  u ()
        by false u e = both (read-right qs e) (known-right xs t q s u)

    -- With an answer to each of them nothing is missing.
    all-read : (t : Ledger n) (qs : List (Question n)) → AllHave meet number xs N t qs → missing (read N t qs) ≡ []
    all-read t []       h        = refl
    all-read t (q ∷ qs) (h , hs) = by (unasked N t q) refl
      where
      by : (b : Bool) → unasked N t q ≡ b → missing (one-more-read N t q (read N t qs) b) ≡ []
      by true  u = ⊥-elim (not-again meet number xs N t q q u h (alike-self q))
      by false u = all-read t qs hs

    ------------------------------------------------------------------
    -- 5. The verdict

    private
      members-named : (is : Family (Var n) m) (cs : Family Class m) → members (named is cs) ≡ each (at xs) is
      members-named {zero}  _        _        = refl
      members-named {suc m} (is , i) (cs , c) = cong (_, at xs i) (members-named is cs)

      everyone-is : (cs : Family Class n) → members (with-classes cs) ≡ xs
      everyone-is cs = trans (members-named (everyone n) cs) (same-family (each (at xs) (everyone n)) xs λ i → trans (at-each (at xs) (everyone n) i) (cong (at xs) (at-everyone n i)))

      singles-are : (ys : Family X m) → all-singles (each number ys) ≡ singles ys
      singles-are {zero}  _        = refl
      singles-are {suc m} (ys , y) = cong (_+ number y) (singles-are ys)

    decided-is : (s : Nat) (ps : List (Two-of n)) (p r : Reading n) (u : Nat) → decided s ps p r ≡ number-is u →
                 (ps ≡ []) × ((missing p ≡ []) × ((missing r ≡ []) × ((s + amount r) - amount p ≡ u)))
    decided-is s []       (reading p [])      (reading r [])      u e = refl , refl , refl , cong (λ { (number-is v) → v ; _ → u }) e
    decided-is s []       (reading p [])      (reading r (_ ∷ _)) u ()
    decided-is s []       (reading p (_ ∷ _)) _                   u ()
    decided-is s (_ ∷ _)  _                   _                   u ()

    -- For classes that are right, the two sums are those of the theorem.
    whole : (cs : Family Class n) → Apart (with-classes cs) → (us : List A) → Listing d (Some xs) us →
            size us + total asked (needed-pairs (with-classes cs)) ≡ singles xs + total asked (needed-triples (with-classes cs))
    whole cs h us U = trans (cong (size us +_) (trans (pairs-total ms h) (cong pairs (everyone-is cs))))
      (trans (snd (exact xs us U) (λ v → subst (λ ys → Three ys v) (everyone-is cs) (apart-three ms h v)))
        (cong (singles xs +_) (sym (trans (triples-total ms h) (cong triples (everyone-is cs))))))
      where ms = with-classes cs

    module _ (cs : Family Class n) (t : Ledger n) (s : Sound xs t) (us : List A) (U : Listing d (Some xs) us) where
      private
        ms = with-classes cs
        P  = read N t (needed-pairs ms)
        R  = read N t (needed-triples ms)

      verdict-right : (u : Nat) → verdict cs N t ≡ number-is u → size us ≡ u
      verdict-right u e = by (decided-is (all-singles N) (unproved t ms) P R u e)
        where
        by : _ → size us ≡ u
        by (e , p , r , o) = trans (sym (taken-back (size us) (amount P) (all-singles N + amount R)
          (trans (cong (size us +_) (read-right t s (needed-pairs ms) p)) (trans (whole cs (unproved-apart t s ms e) us U) (sym (both (singles-are xs) (read-right t s (needed-triples ms) r))))))) o

      -- Limits that were safe are still safe.
      closed-inside : (k : Limits) → Inside k (size us) → Inside (closed-by (verdict cs N t) k) (size us)
      closed-inside k h = by (verdict cs N t) refl
        where
        by : (v : Verdict n) → verdict cs N t ≡ v → Inside (closed-by v k) (size us)
        by (number-is u)  e = subst (λ w → Inside (from-to w w) (size us)) (verdict-right u e) (≤-refl (size us) , ≤-refl (size us))
        by (together _ _) _ = h
        by (lacking _ _)  _ = h

    -- Nothing more is needed than what the verdict asks for.
    enough : (cs : Family Class n) (t : Ledger n) → unproved t (with-classes cs) ≡ [] →
             AllHave meet number xs N t (needed-pairs (with-classes cs)) → AllHave meet number xs N t (needed-triples (with-classes cs)) →
             Σ Nat λ u → verdict cs N t ≡ number-is u
    enough cs t e p r = by (unproved t ms) (read N t (needed-pairs ms)) (read N t (needed-triples ms)) e (all-read t (needed-pairs ms) p) (all-read t (needed-triples ms) r)
      where
      ms = with-classes cs
      by : (ps : List (Two-of n)) (P R : Reading n) → ps ≡ [] → missing P ≡ [] → missing R ≡ [] → Σ Nat λ u → decided (all-singles N) ps P R ≡ number-is u
      by _ (reading p _) (reading r _) refl refl refl = _ , refl

    ------------------------------------------------------------------
    -- 6. The ledger of CA32R's client is sound after any parts.

    module _ (zs : Hints n) (e : Empty meet number xs N zs) (which : Choice n) (steps : List Step) (period : Maybe Nat) where
      private
        module C = Combined which meet number xs N steps period

      ledger-after : List Nat → Ledger n
      ledger-after as = C.ledger-of (fst (C.add-all as (C.start zs , 0)))

      sound-after : (as : List Nat) → Sound xs (ledger-after as)
      sound-after as = subst (λ w → Sound xs (C.ledger-of (fst w))) (sym (parts-don't-matter (unasked N) (many-bounds which N) (asked-in N) (one-then-many which N) period solved as (C.start zs)))
        (resume-keeps solved (λ t _ q _ h → solved-sound xs t q h) (sum as) (C.start zs) (next-keeps steps t₀ (many-bounds which N t₀) (zeros-sound xs zs e)))
        where
        t₀ = with-zeros zs (fresh N)
        solved = Solve.solved meet number xs N
        open Keeps (unasked N) (many-bounds which N) (asked-in N) (one-then-many which N) period (λ t _ → Sound xs t) (λ _ _ h → h)

------------------------------------------------------------------------
-- 7. CA27F's blocks

module _ {j n : Nat} (which : Choice n) (way : Way j) (as : Family (Block j) n) (tried : Hints n) (steps : List Step) (period : Maybe Nat) where
  private
    module V = Decides (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right
    zs = zeros way as tried
    e  = zeros-empty way as tried

  -- What CA32R's client knows after these parts
  known-after : List Nat → Ledger n
  known-after = V.ledger-after as zs e which steps period

  module _ (cs : Family Class n) (parts : List Nat) (us : List (Val j)) (U : Lists (D.Some as) us) where

    union-is : (u : Nat) → verdict cs (each tuples as) (known-after parts) ≡ number-is u → size us ≡ u
    union-is = V.verdict-right as cs (known-after parts) (V.sound-after as zs e which steps period parts) us U

    -- CA32R's own limits, and then the verdict
    union-closed : let k = closed-by (verdict cs (each tuples as) (known-after parts)) (after-parts which way tried steps period parts as) in (lowest k ≤ size us) × (size us ≤ highest k)
    union-closed = V.closed-inside as cs (known-after parts) (V.sound-after as zs e which steps period parts) us U _ (union-around which way as tried steps period us U parts)
