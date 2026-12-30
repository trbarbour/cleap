{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34H: whenever CA33D's verdict is a number for some classes, this step's verdict is a number for the same ledger. No
-- class is given to it. Of four neighbours two have the same class, and CA33D has checked that such two are apart. And
-- neighbours have different classes, so CA33D has read each question that is read here.

module CA34H.Covers where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (Val ; Var)
open import CA15C.Finite using (size)
open import CA27F.Exact using (Lists)
open import CA27F.Union using (Block ; tuples)
open import CA29D.Forest using (Family ; at)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each ; everyone)
open import CA30E.Orders using (at-everyone)
open import CA30R.Ledger using (Ledger ; look ; high)
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31E.Resume using (unasked)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA32E.Apart using (Way)
open import CA33D.Classes renaming (Verdict to Verdict³ ; number-is to number-is³ ; verdict to verdict³ ; decided to decided³) hiding (together ; lacking ; closed-by)
import CA33D.Classes as Classes
import CA33D.Right as Classes-right
open import CA34H.Cliques
open import CA34H.Right using (in-near ; from-ends ; union-is)

private variable
  A : Set
  d m n : Nat

private
  ++-either : (xs ys : List A) (a : A) → a ∈ (xs ++ ys) → (a ∈ xs) ⊎ (a ∈ ys)
  ++-either []       ys a m       = inr m
  ++-either (x ∷ xs) ys a (inl e) = inl (inl e)
  ++-either (x ∷ xs) ys a (inr m) = by (++-either xs ys a m)
    where
    by : (a ∈ xs) ⊎ (a ∈ ys) → (a ∈ (x ∷ xs)) ⊎ (a ∈ ys)
    by (inl k) = inl (inr k)
    by (inr k) = inr k

  nil-++ : (xs ys : List A) → xs ++ ys ≡ [] → (xs ≡ []) × (ys ≡ [])
  nil-++ []       ys e = refl , e
  nil-++ (x ∷ xs) ys ()

  true-or-not : (b : Bool) → (b ≡ true) ⊎ (b ≡ false)
  true-or-not true  = inl refl
  true-or-not false = inr refl

  not-both : {b : Bool} → b ≡ true → b ≡ false → ⊥
  not-both refl ()

------------------------------------------------------------------------
-- 1. The questions are among those that CA33D reads.

module _ (t : Ledger n) where

  private
    old : Family (Named n) m → List (Var n)
    old ms = names (each fst ms)

    -- An earlier one of the same class is apart from the new one, so a neighbour has another class.
    differ : (ms : Family (Named n) m) (j : Named n) (a : Var n) (c : Class) → shares-with t {m = suc m} (ms , (a , c)) j ≡ [] → apart t a (fst j) ≡ false → one-class c (snd j) ≡ false
    differ ms j a c e u = by (one-class c (snd j)) (apart t a (fst j)) refl u e
      where
      by : (b z : Bool) → apart t a (fst j) ≡ z → z ≡ false → choose b (choose z (shares-with t ms j) ((a , fst j) ∷ shares-with t ms j)) (shares-with t ms j) ≡ [] → b ≡ false
      by false _     _ _ _ = refl
      by true  true  _ () _
      by true  false _ _ ()

    fewer : (ms : Family (Named n) m) (j i : Named n) → shares-with t {m = suc m} (ms , i) j ≡ [] → shares-with t ms j ≡ []
    fewer ms j i e = by (one-class (snd i) (snd j)) (is-zero (high (look t (fst i) (fst j)))) e
      where
      by : (b z : Bool) → choose b (choose z (shares-with t ms j) ((fst i , fst j) ∷ shares-with t ms j)) (shares-with t ms j) ≡ [] → shares-with t ms j ≡ []
      by false _     e = e
      by true  true  e = e
      by true  false ()

    if-false : {x y : List A} (b : Bool) (a : A) → b ≡ false → a ∈ y → a ∈ choose b x y
    if-false false a _ m = m
    if-false true  a ()

    either-way : {x y : List A} (b : Bool) (a : A) → a ∈ x → a ∈ y → a ∈ choose b x y
    either-way true  a m k = m
    either-way false a m k = k

    ∈-right : (xs : List A) {ys : List A} (a : A) → a ∈ ys → a ∈ (xs ++ ys)
    ∈-right []       a m = m
    ∈-right (x ∷ xs) a m = inr (∈-right xs a m)

  in-partners : (ms : Family (Named n) m) (j : Named n) → shares-with t ms j ≡ [] → (a : Var n) → a ∈ old ms → apart t a (fst j) ≡ false → pair a (fst j) ∈ partners ms j
  in-partners {zero}  _              j e a ()
  in-partners {suc m} (ms , (b , c)) j e a (inl w)    u =
    if-false (one-class c (snd j)) _ (differ ms j b c e (subst (λ a → apart t a (fst j) ≡ false) (sym w) u)) (inl (cong (λ a → pair a (fst j)) w))
  in-partners {suc m} (ms , (b , c)) j e a (inr k)    u = either-way (one-class c (snd j)) _ rest (inr rest)
    where rest = in-partners ms j (fewer ms j (b , c) e) a k u

  pairs-covered : (ms : Family (Named n) m) → unproved t ms ≡ [] → (q : Question n) → q ∈ pairs-in (groups t (suc (suc d)) (old ms)) → q ∈ needed-pairs ms
  pairs-covered {zero}      _        e q ()
  pairs-covered {suc m} {d} (ms , i) e q p = by (++-either (ends (λ m → pair m (fst i)) (groups t (suc d) (near t (fst i) (old ms)))) _ q p)
    where
    parts = nil-++ (shares-with t ms i) (unproved t ms) e
    by : _ → q ∈ (partners ms i ++ needed-pairs ms)
    by (inl k) = let a , l , w = from-ends t {d = d} (λ m → pair m (fst i)) (near t (fst i) (old ms)) q k
                     o , u = in-near t (fst i) (old ms) a l
                 in ∈-++ˡ (partners ms i) (subst (_∈ partners ms i) w (in-partners ms i (fst parts) a o u))
    by (inr k) = ∈-right (partners ms i) q (pairs-covered {d = d} ms (snd parts) q k)

  private
    in-thirds : (ms : Family (Named n) m) (j i : Named n) → shares-with t ms j ≡ [] → shares-with t ms i ≡ [] → (a : Var n) → a ∈ old ms → apart t a (fst j) ≡ false → apart t a (fst i) ≡ false →
                triple a (fst j) (fst i) ∈ thirds-for ms j i
    in-thirds {zero}  _              j i e f a ()
    in-thirds {suc m} (ms , (b , c)) j i e f a (inl w)    u v =
      if-false (one-class c (snd j)) _ (differ ms j b c e (subst (λ a → apart t a (fst j) ≡ false) (sym w) u))
        (if-false (one-class c (snd i)) _ (differ ms i b c f (subst (λ a → apart t a (fst i) ≡ false) (sym w) v)) (inl (cong (λ a → triple a (fst j) (fst i)) w)))
    in-thirds {suc m} (ms , (b , c)) j i e f a (inr k)    u v = either-way (one-class c (snd j)) _ rest (either-way (one-class c (snd i)) _ rest (inr rest))
      where rest = in-thirds ms j i (fewer ms j (b , c) e) (fewer ms i (b , c) f) a k u v

    in-with : (ms : Family (Named n) m) (i : Named n) → unproved t ms ≡ [] → shares-with t ms i ≡ [] → (q : Question n) →
              q ∈ below (λ j → ends (λ k → triple k j (fst i))) (groups t (suc (suc d)) (near t (fst i) (old ms))) → q ∈ triples-with ms i
    in-with {zero}      _              i e f q ()
    in-with {suc m} {d} (ms , (j , c)) i e f q = by (apart t j (fst i)) refl
      where
      parts = nil-++ (shares-with t ms (j , c)) (unproved t ms) e
      L = near t (fst i) (old ms)
      rest : q ∈ below (λ j → ends (λ k → triple k j (fst i))) (groups t (suc (suc d)) L) → q ∈ triples-with ms i
      rest = in-with {d = d} ms i (snd parts) (fewer ms i (j , c) f) q
      later : q ∈ triples-with ms i → q ∈ triples-with {m = suc m} (ms , (j , c)) i
      later k = either-way (one-class c (snd i)) q k (∈-right (thirds-for ms (j , c) i) q k)
      by : (b : Bool) → apart t j (fst i) ≡ b → q ∈ below (λ j → ends (λ k → triple k j (fst i))) (groups t (suc (suc d)) (choose b L (j ∷ L))) → q ∈ triples-with {m = suc m} (ms , (j , c)) i
      by true  _ p = later (rest p)
      by false u p = here (++-either (ends (λ k → triple k j (fst i)) (groups t (suc d) (near t j L))) _ q p)
        where
        here : _ → q ∈ triples-with {m = suc m} (ms , (j , c)) i
        here (inr k) = later (rest k)
        here (inl k) = let a , l , w = from-ends t {d = d} (λ k → triple k j (fst i)) (near t j L) q k
                           o , v = in-near t j L a l
                           r , x = in-near t (fst i) (old ms) a o
                       in if-false (one-class c (snd i)) q (differ ms i j c f u) (∈-++ˡ (thirds-for ms (j , c) i)
                            (subst (_∈ thirds-for ms (j , c) i) w (in-thirds ms (j , c) i (fst parts) (fewer ms i (j , c) f) a r v x)))

  triples-covered : (ms : Family (Named n) m) → unproved t ms ≡ [] → (q : Question n) → q ∈ triples-in (groups t (suc (suc (suc d))) (old ms)) → q ∈ needed-triples ms
  triples-covered {zero}      _        e q ()
  triples-covered {suc m} {d} (ms , i) e q p = by (++-either (below (λ j → ends (λ k → triple k j (fst i))) (groups t (suc (suc d)) (near t (fst i) (old ms)))) _ q p)
    where
    parts = nil-++ (shares-with t ms i) (unproved t ms) e
    by : _ → q ∈ (triples-with ms i ++ needed-triples ms)
    by (inl k) = ∈-++ˡ (triples-with ms i) (in-with {d = d} ms i (snd parts) (fst parts) q k)
    by (inr k) = ∈-right (triples-with ms i) q (triples-covered {d = d} ms (snd parts) q k)

  ------------------------------------------------------------------------
  -- 2. No four neighbours

  module _ (class : Var n → Class) where

    -- Two of the list with one class are apart.
    Sorted : List (Var n) → Set
    Sorted []       = ⊤
    Sorted (i ∷ ms) = ((m : Var n) → m ∈ ms → one-class (class m) (class i) ≡ true → apart t m i ≡ true) × Sorted ms

    private
      Not-of : List Class → List (Var n) → Set
      Not-of cs ms = (m : Var n) → m ∈ ms → (c : Class) → c ∈ cs → one-class (class m) c ≡ false

      sorted-near : (i : Var n) (ms : List (Var n)) → Sorted ms → Sorted (near t i ms)
      sorted-near i []       _       = tt
      sorted-near i (m ∷ ms) (h , s) = by (apart t m i)
        where
        by : (b : Bool) → Sorted (choose b (near t i ms) (m ∷ near t i ms))
        by true  = sorted-near i ms s
        by false = (λ k p → h k (fst (in-near t i ms k p))) , sorted-near i ms s

      -- Further inside a group there is one class less.
      not-near : (cs : List Class) (i : Var n) (ms : List (Var n)) → Sorted (i ∷ ms) → Not-of cs ms → Not-of (class i ∷ cs) (near t i ms)
      not-near cs i ms (h , _) g m p c (inr k)    = g m (fst (in-near t i ms m p)) c k
      not-near cs i ms (h , _) g m p c (inl refl) = by (true-or-not (one-class (class m) (class i)))
        where
        q = in-near t i ms m p
        by : _ → one-class (class m) (class i) ≡ false
        by (inl z) = ⊥-elim (not-both (h m (fst q) z) (snd q))
        by (inr z) = z

      -- Three classes that differ leave none for a fourth member.
      none-left : (a b c x : Class) → one-class b a ≡ false → one-class c a ≡ false → one-class c b ≡ false → one-class x a ≡ false → one-class x b ≡ false → one-class x c ≡ false → ⊥
      none-left first  first  _      _      () _ _ _ _ _
      none-left first  second first  _      _ () _ _ _ _
      none-left first  second second _      _ _ () _ _ _
      none-left first  second third  first  _ _ _ () _ _
      none-left first  second third  second _ _ _ _ () _
      none-left first  second third  third  _ _ _ _ _ ()
      none-left first  third  first  _      _ () _ _ _ _
      none-left first  third  third  _      _ _ () _ _ _
      none-left first  third  second first  _ _ _ () _ _
      none-left first  third  second second _ _ _ _ _ ()
      none-left first  third  second third  _ _ _ _ () _
      none-left second second _      _      () _ _ _ _ _
      none-left second first  second _      _ () _ _ _ _
      none-left second first  first  _      _ _ () _ _ _
      none-left second first  third  first  _ _ _ _ () _
      none-left second first  third  second _ _ _ () _ _
      none-left second first  third  third  _ _ _ _ _ ()
      none-left second third  second _      _ () _ _ _ _
      none-left second third  third  _      _ _ () _ _ _
      none-left second third  first  first  _ _ _ _ _ ()
      none-left second third  first  second _ _ _ () _ _
      none-left second third  first  third  _ _ _ _ () _
      none-left third  third  _      _      () _ _ _ _ _
      none-left third  first  third  _      _ () _ _ _ _
      none-left third  first  first  _      _ _ () _ _ _
      none-left third  first  second first  _ _ _ _ () _
      none-left third  first  second second _ _ _ _ _ ()
      none-left third  first  second third  _ _ _ () _ _
      none-left third  second third  _      _ () _ _ _ _
      none-left third  second second _      _ _ () _ _ _
      none-left third  second first  first  _ _ _ _ _ ()
      none-left third  second first  second _ _ _ _ () _
      none-left third  second first  third  _ _ _ () _ _

      both-none : {xs ys : List A} → xs ≡ [] → ys ≡ [] → xs ++ ys ≡ []
      both-none refl refl = refl

    no-four : (ms : List (Var n)) → Sorted ms → fours-in (groups t 4 ms) ≡ []
    no-four []       _         = refl
    no-four (i ∷ ms) s@(_ , r) = both-none (three (near t i ms) (sorted-near i ms r) (not-near [] i ms s (λ _ _ _ ()))) (no-four ms r)
      where
      a = class i
      three : (ms : List (Var n)) → Sorted ms → Not-of (a ∷ []) ms → below (λ j → below (λ k → ends (λ m → four m k j i))) (groups t 3 ms) ≡ []
      three []       _         _ = refl
      three (j ∷ ms) s@(_ , r) g = both-none (two (near t j ms) (sorted-near j ms r) (not-near (a ∷ []) j ms s (λ m k → g m (inr k)))) (three ms r (λ m k → g m (inr k)))
        where
        b = class j
        two : (ms : List (Var n)) → Sorted ms → Not-of (b ∷ a ∷ []) ms → below (λ k → ends (λ m → four m k j i)) (groups t 2 ms) ≡ []
        two []       _         _ = refl
        two (k ∷ ms) s@(_ , r) h = both-none (one (near t k ms) (not-near (b ∷ a ∷ []) k ms s (λ m l → h m (inr l)))) (two ms r (λ m l → h m (inr l)))
          where
          one : (ms : List (Var n)) → Not-of (class k ∷ b ∷ a ∷ []) ms → ends (λ m → four m k j i) (groups t 1 ms) ≡ []
          one []      _ = refl
          one (m ∷ _) f = ⊥-elim (none-left a b (class k) (class m) (g j (inl refl) a (inl refl)) (h k (inl refl) a (inr (inl refl))) (h k (inl refl) b (inl refl))
                                   (f m (inl refl) a (inr (inr (inl refl)))) (f m (inl refl) b (inr (inl refl))) (f m (inl refl) (class k) (inl refl)))

  ------------------------------------------------------------------------
  -- 3. The names with their classes

  private
    Has-class : (Var n → Class) → Family (Named n) m → Set
    Has-class {m = zero}  class _              = ⊤
    Has-class {m = suc m} class (ms , (a , c)) = Has-class class ms × (c ≡ class a)

    sorted : (class : Var n → Class) (ms : Family (Named n) m) → Has-class class ms → unproved t ms ≡ [] → Sorted class (old ms)
    sorted {zero}  class _              _        _ = tt
    sorted {suc m} class (ms , (i , c)) (h , e) u = apart-there ms h (fst parts) , sorted class ms h (snd parts)
      where
      parts = nil-++ (shares-with t ms (i , c)) (unproved t ms) u
      apart-there : {m : Nat} (ms : Family (Named n) m) → Has-class class ms → shares-with t ms (i , c) ≡ [] → (a : Var n) → a ∈ old ms → one-class (class a) (class i) ≡ true → apart t a i ≡ true
      apart-there {zero}  _              _       w a ()
      apart-there {suc m} (ms , (b , f)) (h , g) w a (inr k)    o = apart-there ms h (fewer ms (i , c) (b , f) w) a k o
      apart-there {suc m} (ms , (b , f)) (h , g) w a (inl v)    o = subst (λ a → apart t a i ≡ true) v (by (true-or-not (apart t b i)))
        where
        by : _ → apart t b i ≡ true
        by (inl z) = z
        by (inr z) = ⊥-elim (not-both (trans (two g e) (subst (λ a → one-class (class a) (class i) ≡ true) (sym v) o)) (differ ms (i , c) b f w z))
          where
          two : {c c′ e e′ : Class} → c ≡ c′ → e ≡ e′ → one-class c e ≡ one-class c′ e′
          two refl refl = refl

  module _ (cs : Family Class n) where

    private
      firsts : (is : Family (Var n) m) (es : Family Class m) → each fst (named is es) ≡ is
      firsts {zero}  _        _        = refl
      firsts {suc m} (is , i) (es , e) = cong (_, i) (firsts is es)

      classes-fit : (is : Family (Var n) m) (es : Family Class m) → ((k : Var m) → at es k ≡ at cs (at is k)) → Has-class (at cs) (named is es)
      classes-fit {zero}  _        _        h = tt
      classes-fit {suc m} (is , i) (es , e) h = classes-fit is es (λ k → h (inr k)) , h (inl tt)

      ms = with-classes cs
      same-names : old ms ≡ names (everyone n)
      same-names = cong names (firsts (everyone n) cs)

    accepted : unproved t ms ≡ [] → fours-in (all-groups t) ≡ []
    accepted e = subst (λ is → fours-in (groups t 4 is) ≡ []) same-names
      (no-four (at cs) (old ms) (sorted (at cs) ms (classes-fit (everyone n) cs λ k → cong (at cs) (sym (at-everyone n k))) e))

    ----------------------------------------------------------------------
    -- 4. A number from CA33D's test, so a number from this one

    module _ (ns : Family Nat n) where

      private
        none-asked : (qs : List (Question n)) → missing (read ns t qs) ≡ [] → (q : Question n) → q ∈ qs → unasked ns t q ≡ false
        none-asked []       e q ()
        none-asked (p ∷ qs) e q m = by (unasked ns t p) refl e m
          where
          by : (b : Bool) → unasked ns t p ≡ b → missing (one-more-read ns t p (read ns t qs) b) ≡ [] → q ∈ (p ∷ qs) → unasked ns t q ≡ false
          by true  _ ()
          by false u e (inl w)    = subst (λ q → unasked ns t q ≡ false) w u
          by false _ e (inr k)    = none-asked qs e q k

        none-missing : (qs : List (Question n)) → ((q : Question n) → q ∈ qs → unasked ns t q ≡ false) → missing (read ns t qs) ≡ []
        none-missing []       h = refl
        none-missing (q ∷ qs) h = by (unasked ns t q) (h q (inl refl))
          where
          by : (b : Bool) → b ≡ false → missing (one-more-read ns t q (read ns t qs) b) ≡ []
          by false _ = none-missing qs (λ p k → h p (inr k))
          by true  ()

        parts-of : (s : Nat) (ps : List (Two-of n)) (p r : Reading n) (u : Nat) → decided³ s ps p r ≡ number-is³ u → (ps ≡ []) × ((missing p ≡ []) × (missing r ≡ []))
        parts-of s []       (reading p [])      (reading r [])      u e = refl , refl , refl
        parts-of s []       (reading p [])      (reading r (_ ∷ _)) u ()
        parts-of s []       (reading p (_ ∷ _)) _                   u ()
        parts-of s (_ ∷ _)  _                   _                   u ()

      covers : (u : Nat) → verdict³ cs ns t ≡ number-is³ u → Σ Nat λ v → verdict ns t ≡ number-is v
      covers u e = by (parts-of (all-singles ns) (unproved t ms) (read ns t (needed-pairs ms)) (read ns t (needed-triples ms)) u e)
        where
        in-names : {B : Set} (f : Groups 4 (Var n) → List B) {b : B} → b ∈ f (all-groups t) → b ∈ f (groups t 4 (old ms))
        in-names f {b} = subst (λ is → b ∈ f (groups t 4 is)) (sym same-names)
        by : _ → Σ Nat λ v → verdict ns t ≡ number-is v
        by (a , p , r) = number (fours-in (all-groups t)) (read ns t (pairs-in (all-groups t))) (read ns t (triples-in (all-groups t))) (accepted a)
          (none-missing _ λ q k → none-asked (needed-pairs ms) p q (pairs-covered {d = 2} ms a q (in-names pairs-in k)))
          (none-missing _ λ q k → none-asked (needed-triples ms) r q (triples-covered {d = 1} ms a q (in-names triples-in k)))
          where
          number : (fs : List (Four n)) (P R : Reading n) → fs ≡ [] → missing P ≡ [] → missing R ≡ [] → Σ Nat λ v → decided (all-singles ns) fs P R ≡ number-is v
          number _ (reading p _) (reading r _) refl refl refl = _ , refl

------------------------------------------------------------------------
-- 5. For blocks it is the same number, that of the union.

module _ {j n : Nat} (which : Choice n) (way : Way j) (as : Family (Block j) n) (tried : Hints n) (steps : List Step) (period : Maybe Nat)
         (cs : Family Class n) (parts : List Nat) (us : List (Val j)) (U : Lists (D.Some as) us) where
  private
    T = Classes-right.known-after which way as tried steps period parts

  same-number : (u : Nat) → verdict³ cs (each tuples as) T ≡ number-is³ u → verdict (each tuples as) T ≡ number-is u
  same-number u e = by (covers T cs (each tuples as) u e)
    where
    by : (Σ Nat λ v → verdict (each tuples as) T ≡ number-is v) → verdict (each tuples as) T ≡ number-is u
    by (v , f) = trans f (cong number-is (trans (sym (union-is which way as tried steps period parts us U v f)) (Classes-right.union-is which way as tried steps period cs parts us U u e)))
