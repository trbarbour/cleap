{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35R, the theorems.
--
-- * If the verdict with any certificate and a sound ledger is a number, it is the number of the union.
-- * If four different blocks share a tuple, no certificate and no sound ledger ever give a number.
-- * What `prepare` makes is right: with its certificate no four are left. If it names four and a tuple, all four show it.
-- * So with answers to the needed questions, there is a number exactly if no tuple is in four blocks.
-- * Where CA35D has a number, this is the same one.
module CA35R.Right where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA13D.Arithmetic using (choose ; +-zero ; +-comm)
open import CA13H.Language using (Val ; Var ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Lists using (Listing)
open import CA29D.Exact using () renaming (module General to Pairs)
open import CA29D.Forest using (Family ; at ; module Sums)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each ; everyone)
open import CA30E.Orders using (at-each ; at-everyone)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31D.Right using () renaming (module Tight to Two)
open import CA31E.Resume using (unasked)
open import CA32E.Right using (AllHave)
open import CA32P.Escape using (answer ; known)
open import CA32P.Right using (module Finish)
open import CA33D.Classes using (is-zero ; Reading ; reading ; amount ; missing ; read ; one-more-read ; all-singles)
open import CA33D.Fourth renaming (module General to Fourth)
open import CA33D.Right using (module Decides)
open import CA34H.Cliques using (apart ; names)
open import CA34H.Right using (module Certain)
open import CA35D.Right using (Picked ; All-in ; later ; still-first ; triple-read ; named-if)
import CA35D.Triples as Old
open import CA35E.Cycle using (Certificate ; empty ; shows ; decide ; refutes ; same-var) renaming (Verdict to Decision)
open import CA35E.Right using (refuted ; empty-right ; shows-right)
open import CA35R.Quadruples

private variable
  A : Set
  j m n : Nat

private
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

  both : {a b c e : Nat} → a ≡ b → c ≡ e → a + c ≡ b + e
  both refl refl = refl

  same-family : (xs ys : Family A n) → ((i : Var n) → at xs i ≡ at ys i) → xs ≡ ys
  same-family {n = zero}  _        _        h = refl
  same-family {n = suc n} (xs , x) (ys , y) h = pairwise (same-family xs ys (λ i → h (inr i))) (h (inl tt))
    where
    pairwise : {xs ys : Family _ n} {x y : _} → xs ≡ ys → x ≡ y → (xs , x) ≡ (ys , y)
    pairwise refl refl = refl

  not-in-none : {a : A} → a ∈ [] → ⊥
  not-in-none ()

  -- Four that are named come first. Without them the other answers are as they are.
  decided-is : (w : Nat) (fs : List (Four n)) (p r : Reading n) (u : Nat) → decided w fs p r ≡ number-is u →
               (fs ≡ []) × ((missing p ≡ []) × ((missing r ≡ []) × ((w + amount r) - amount p ≡ u)))
  decided-is w []       (reading p [])      (reading r [])      u e = refl , refl , refl , cong (λ { (number-is v) → v ; _ → u }) e
  decided-is w []       (reading p [])      (reading r (_ ∷ _)) u ()
  decided-is w []       (reading p (_ ∷ _)) _                   u ()
  decided-is w (_ ∷ _)  _                   _                   u ()

------------------------------------------------------------------------
-- Any way to leave out some of the four that are named, if it leaves out only those that share nothing

module Leaving {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
               (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
               (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Sums meet number using (singles)
  open Pairs d Shows listed meet meet-exact number number-right using (Some)
  open Two d Shows listed meet meet-exact number number-right using (Sound)
  open Finish d Shows listed meet meet-exact number number-right using (Inside ; known-right)
  open Fourth d Shows listed meet meet-exact number number-right using (Thin ; thin-exact)
  open Decides d Shows listed meet meet-exact number number-right using (read-right ; all-read)
  open Certain d Shows listed meet meet-exact number number-right using (Few ; few-thin ; apart-empty ; pairs-total ; triples-total)

  private
    into : (x y : X) (v : A) → Shows x v → Shows y v → Shows (meet x y) v
    into x y v p q = snd (meet-exact x y v) (p , q)

    shows-nothing : (x : X) → number x ≡ 0 → (v : A) → Shows x v → ⊥
    shows-nothing x e v p = none (fst (listed x)) (trans (number-right x (fst (listed x)) (snd (listed x))) e) (snd (snd (snd (listed x)) v) p)
      where
      none : (xs : List A) → size xs ≡ 0 → v ∈ xs → ⊥
      none []       _  ()
      none (x ∷ xs) () _

  module _ {n : Nat} (xs : Family X n) where
    private
      N     = each number xs
      asked = answer meet number xs
      ms    = names (everyone n)

    In-four : Four n → A → Set
    In-four (four a b c e) v = Shows (at xs a) v × (Shows (at xs b) v × (Shows (at xs c) v × Shows (at xs e) v))

    -- No tuple is in four different members.
    No-four : Set
    No-four = (i j k m : Var n) → Picked (i ∷ j ∷ k ∷ m ∷ []) ms → (v : A) → In-four (four m k j i) v → ⊥

    -- Each of the four that are named is still there, or shares nothing.
    Honest : (List (Four n) → List (Four n)) → Set
    Honest left = (fs : List (Four n)) (f : Four n) → f ∈ fs → (f ∈ left fs) ⊎ ((v : A) → In-four f v → ⊥)

    private
      few-from : (k : Nat) (ms : List (Var n)) (v : A) → ((is : List (Var n)) → size is ≡ k → Picked is ms → All-in (λ i → Shows (at xs i) v) is → ⊥) → Few xs k ms v
      few-from zero    ms       v h = h [] refl tt tt
      few-from (suc k) []       v h = tt
      few-from (suc k) (i ∷ ms) v h = (λ s → few-from k ms v λ is e p a → h (i ∷ is) (cong suc e) (inl (refl , p)) (s , a)) , few-from (suc k) ms v older
        where
        older : (is : List (Var n)) → size is ≡ suc k → Picked is ms → All-in (λ i → Shows (at xs i) v) is → ⊥
        older []       ()
        older (j ∷ is) e p a = h (j ∷ is) e (inr p) a

      everyone-is : each (at xs) (everyone n) ≡ xs
      everyone-is = same-family (each (at xs) (everyone n)) xs λ i → trans (at-each (at xs) (everyone n) i) (cong (at xs) (at-everyone n i))

    all-thin : No-four → (v : A) → Thin xs v
    all-thin h v = subst (λ ys → Thin ys v) everyone-is (few-thin xs (everyone n) v (few-from 4 ms v four-of))
      where
      four-of : (is : List (Var n)) → size is ≡ 4 → Picked is ms → All-in (λ i → Shows (at xs i) v) is → ⊥
      four-of (i ∷ j ∷ k ∷ m ∷ []) _ p (si , sj , sk , sm , _) = h i j k m p v (sm , sk , sj , si)
      four-of [] ()
      four-of (_ ∷ []) ()
      four-of (_ ∷ _ ∷ []) ()
      four-of (_ ∷ _ ∷ _ ∷ []) ()
      four-of (_ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _) ()

    module _ (t : Ledger n) (s : Sound xs t) where
      private
        G = all-groups t
        P = read N t (pairs-in G)
        R = read N t (triples-in G)

        near-if : (a b : Var n) (v : A) → Shows (at xs a) v → Shows (at xs b) v → apart t a b ≡ false
        near-if a b v p q = by (apart t a b) refl
          where
          by : (c : Bool) → apart t a b ≡ c → c ≡ false
          by false _ = refl
          by true  z = ⊥-elim (shows-nothing _ (apart-empty xs t s a b z) v (into (at xs a) (at xs b) v p q))

        answered-in : (qs : List (Question n)) → missing (read N t qs) ≡ [] → (q : Question n) → q ∈ qs → unasked N t q ≡ false
        answered-in []       e q ()
        answered-in (p ∷ qs) e q k = by (unasked N t p) refl e k
          where
          by : (b : Bool) → unasked N t p ≡ b → missing (one-more-read N t p (read N t qs) b) ≡ [] → q ∈ (p ∷ qs) → unasked N t q ≡ false
          by true  _ ()
          by false u e (inl h) = subst (λ p → unasked N t p ≡ false) h u
          by false _ e (inr h) = answered-in qs e q h

        some-if : (a b c : Var n) (v : A) → Shows (at xs a) v → Shows (at xs b) v → Shows (at xs c) v → unasked N t (triple a b c) ≡ false → Old.some-in N t (triple a b c) ≡ true
        some-if a b c v p q r u = trans (cong (λ x → choose x false (choose (is-zero (known N t (triple a b c))) false true)) u) (by (known N t (triple a b c)) (known-right xs t (triple a b c) s u))
          where
          by : (k : Nat) → k ≡ asked (triple a b c) → choose (is-zero k) false true ≡ true
          by zero    e = ⊥-elim (shows-nothing _ (sym e) v (into _ (at xs c) v (into (at xs a) (at xs b) v p q) r))
          by (suc _) e = refl

      -- Four that share a tuple are always named, once the triples have answers.
      always-named : missing R ≡ [] → (i j k m : Var n) → Picked (i ∷ j ∷ k ∷ m ∷ []) ms → (v : A) → In-four (four m k j i) v → four m k j i ∈ uncovered-in N t G
      always-named r i j k m p v (sm , sk , sj , si) = named-if t N i j k m ms (ji , ki , mi) (kj , mj) mk
        ( some-if k j i v sk sj si (answered (triple k j i) (triple-read t i j k ms (ji , ki) kj (still-first _ _ ms without-m p)))
        , some-if m j i v sm sj si (answered (triple m j i) (triple-read t i j m ms (ji , mi) mj (still-first _ _ ms without-k p)))
        , some-if m k i v sm sk si (answered (triple m k i) (triple-read t i k m ms (ki , mi) mk (still-first _ _ ms (later (k ∷ m ∷ [])) p)))
        , some-if m k j v sm sk sj (answered (triple m k j) (triple-read t j k m ms (kj , mj) mk (later (j ∷ k ∷ m ∷ []) ms p)))) p
        where
        answered = answered-in (triples-in G) r
        ji = near-if j i v sj si
        ki = near-if k i v sk si
        mi = near-if m i v sm si
        kj = near-if k j v sk sj
        mj = near-if m j v sm sj
        mk = near-if m k v sm sk
        without-k : (ks : List (Var n)) → Picked (j ∷ k ∷ m ∷ []) ks → Picked (j ∷ m ∷ []) ks
        without-k ks = still-first (k ∷ m ∷ []) (m ∷ []) ks (later (m ∷ []))
        without-m : (ks : List (Var n)) → Picked (j ∷ k ∷ m ∷ []) ks → Picked (j ∷ k ∷ []) ks
        without-m ks = still-first (k ∷ m ∷ []) (k ∷ []) ks λ ls → still-first (m ∷ []) [] ls (λ _ _ → tt)

      module _ (left : List (Four n) → List (Four n)) (honest : Honest left) where

        number-means : (u : Nat) → verdict-with left N t ≡ number-is u → No-four
        number-means u e i j k m p v h = by (honest (uncovered-in N t G) (four m k j i) (always-named r i j k m p v h))
          where
          none-left = fst (decided-is (all-singles N) (left (uncovered-in N t G)) P R u e)
          r = fst (snd (snd (decided-is (all-singles N) (left (uncovered-in N t G)) P R u e)))
          by : (four m k j i ∈ left (uncovered-in N t G)) ⊎ ((v : A) → In-four (four m k j i) v → ⊥) → ⊥
          by (inl q) = not-in-none {a = four m k j i} (subst (four m k j i ∈_) none-left q)
          by (inr z) = z v h

        module _ (us : List A) (U : Listing d (Some xs) us) where

          with-right : (u : Nat) → verdict-with left N t ≡ number-is u → size us ≡ u
          with-right u e = by (decided-is (all-singles N) (left (uncovered-in N t G)) P R u e)
            where
            singles-are : (ys : Family X m) → all-singles (each number ys) ≡ singles ys
            singles-are {zero}  _        = refl
            singles-are {suc m} (ys , y) = cong (_+ number y) (singles-are ys)
            by : _ → size us ≡ u
            by (_ , p , r , o) = trans (sym (taken-back (size us) (amount P) (all-singles N + amount R)
              (trans (cong (size us +_) (trans (read-right xs t s (pairs-in G) p) (pairs-total xs t s)))
                (trans (thin-exact xs us U (all-thin (number-means u e))) (sym (both (singles-are xs) (trans (read-right xs t s (triples-in G) r) (triples-total xs t s)))))))) o

          with-inside : (k : Limits) → Inside k (size us) → Inside (closed-by (verdict-with left N t) k) (size us)
          with-inside k h = by (verdict-with left N t) refl
            where
            by : (v : Verdict n) → verdict-with left N t ≡ v → Inside (closed-by v k) (size us)
            by (number-is u)   e = subst (λ w → Inside (from-to w w) (size us)) (with-right u e) (≤-refl (size us) , ≤-refl (size us))
            by (uncovered _ _) _ = h
            by (lacking _ _)   _ = h

      -- If none are left and the questions have answers, there is a number.
      with-enough : (left : List (Four n) → List (Four n)) → left (uncovered-in N t G) ≡ [] → AllHave meet number xs N t (pairs-in G) → AllHave meet number xs N t (triples-in G) → Σ Nat λ u → verdict-with left N t ≡ number-is u
      with-enough left e p r = by (left (uncovered-in N t G)) P R e (all-read xs t _ p) (all-read xs t _ r)
        where
        by : (fs : List (Four n)) (P R : Reading n) → fs ≡ [] → missing P ≡ [] → missing R ≡ [] → Σ Nat λ u → decided (all-singles N) fs P R ≡ number-is u
        by []      (reading _ []) (reading _ []) _  _  _ = _ , refl
        by []      (reading _ (_ ∷ _)) _              _ () _
        by []      (reading _ []) (reading _ (_ ∷ _)) _ _ ()
        by (f ∷ _) _             _             () _    _

------------------------------------------------------------------------
-- CA27F's blocks with the certificates

private
  -- What comes of a choice, by cases
  chosen : {B : Set} (b : Bool) (P : B → Set) {x y : B} → (b ≡ true → P x) → (b ≡ false → P y) → P (choose b x y)
  chosen true  P p q = p refl
  chosen false P p q = q refl

  same-var-itself : (n : Nat) (a : Var n) → same-var n a a ≡ true
  same-var-itself (suc n) (inl _) = refl
  same-var-itself (suc n) (inr a) = same-var-itself n a

  same-four-itself : (f : Four n) → same-four f f ≡ true
  same-four-itself {n} (four a b c e) rewrite same-var-itself n a | same-var-itself n b | same-var-itself n c = same-var-itself n e

module _ {j n : Nat} (as : Family (Block j) n) where
  private
    module L = Leaving (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right
    module T = Two (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right
    module F = Finish (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right
    N = each tuples as

  -- The four blocks all show this tuple.
  In-all : Four n → Val j → Set
  In-all = L.In-four as

  Nowhere-four : Set
  Nowhere-four = L.No-four as

  private
    joined : (f : Four n) (v : Val j) → Shows (together as f) v ⇔ In-all f v
    joined (four a b c e) v = (λ p → let q , z = fst (joint-exact _ _ v) p ; r , y = fst (joint-exact _ _ v) q ; w , x = fst (joint-exact _ _ v) r in w , x , y , z)
      , λ { (w , x , y , z) → snd (joint-exact _ _ v) (snd (joint-exact _ _ v) (snd (joint-exact _ _ v) (w , x) , y) , z) }

  -- An accepted certificate: the four share nothing.
  excused : (f : Four n) (c : Certificate) → refutes (together as f) c ≡ true → (v : Val j) → In-all f v → ⊥
  excused f c e v h = refuted (together as f) c e v (snd (joined f v) h)

  private
    honest : (es : List (Entry n)) → L.Honest as (unexcused as es)
    honest es []       f ()
    honest es (g ∷ fs) f = by (ahead g es)
      where
      Kept : List (Four n) → Set
      Kept gs = (f ∈ gs) ⊎ ((v : Val j) → In-all f v → ⊥)
      further : {gs : List (Four n)} → Kept gs → Kept (g ∷ gs)
      further (inl q) = inl (inr q)
      further (inr z) = inr z
      by : (a : Maybe (Certificate × List (Entry n))) → f ∈ (g ∷ fs) → Kept (unexcused-by as g fs es a)
      by nothing         (inl e) = inl (inl e)
      by nothing         (inr p) = further (honest es fs f p)
      by (just (c , ds)) (inl e) = chosen (refutes (together as g) c) Kept (λ y → inr (subst (λ g → (v : Val j) → In-all g v → ⊥) e (excused g c y))) (λ _ → inl (inl e))
      by (just (c , ds)) (inr p) = chosen (refutes (together as g) c) Kept (λ _ → honest ds fs f p) (λ _ → further (honest ds fs f p))

  module _ (es : List (Entry n)) (t : Ledger n) (s : T.Sound as t) where

    number-shows : (u : Nat) → verdict as es N t ≡ number-is u → Nowhere-four
    number-shows = L.number-means as t s (unexcused as es) (honest es)

    -- Four different blocks with a tuple in common: no certificate gives a number.
    still-blocked : (i j k m : Var n) → Picked (i ∷ j ∷ k ∷ m ∷ []) (names (everyone n)) → (v : Val _) → In-all (four m k j i) v → (u : Nat) → verdict as es N t ≡ number-is u → ⊥
    still-blocked i j k m p v h u e = number-shows u e i j k m p v h

    module _ (us : List (Val j)) (U : Lists (D.Some as) us) where

      verdict-right : (u : Nat) → verdict as es N t ≡ number-is u → size us ≡ u
      verdict-right = L.with-right as t s (unexcused as es) (honest es) us U

      closed-inside : (k : Limits) → F.Inside k (size us) → F.Inside (closed-by (verdict as es N t) k) (size us)
      closed-inside = L.with-inside as t s (unexcused as es) (honest es) us U

  -- Where CA35D has a number, it is this one, with any certificate and for any ledger.
  suffices : (es : List (Entry n)) (t : Ledger n) (u : Nat) → Old.verdict N t ≡ number-is u → verdict as es N t ≡ number-is u
  suffices es t u e = trans (cong (λ fs → decided (all-singles N) (unexcused as es fs) P R) none)
    (trans (cong (λ fs → decided (all-singles N) fs P R) (sym none)) e)
    where
    P = read N t (pairs-in (all-groups t))
    R = read N t (triples-in (all-groups t))
    none = fst (decided-is (all-singles N) (uncovered-in N t (all-groups t)) P R u e)

  ----------------------------------------------------------------------
  -- What `make` makes

  Right-made : List (Four n) → Made as → Set
  Right-made fs (certificate es) = unexcused as es fs ≡ []
  Right-made fs (all-four f v)   = (f ∈ fs) × In-all f v

  private
    first-entry : (f : Four n) (c : Certificate) (es : List (Entry n)) (fs : List (Four n)) → refutes (together as f) c ≡ true → unexcused as ((f , c) ∷ es) (f ∷ fs) ≡ unexcused as es fs
    first-entry f c es fs e rewrite same-four-itself f | e = refl

  make-right : (fs : List (Four n)) → Right-made fs (make as fs)
  make-right []       = refl
  make-right (f ∷ fs) = by (decide (together as f)) refl
    where
    by : (d : Decision j) → decide (together as f) ≡ d → Right-made (f ∷ fs) (make as (f ∷ fs))
    by (shows v) e rewrite e = inl refl , fst (joined f v) (shows-right (together as f) v e)
    by (empty c) e rewrite e = then-the-rest (make as fs) (make-right fs)
      where
      then-the-rest : (r : Made as) → Right-made fs r → Right-made (f ∷ fs) (with-entry as (f , c) r)
      then-the-rest (certificate es) h       = trans (first-entry f c es fs (empty-right (together as f) c e)) h
      then-the-rest (all-four g v)   (p , h) = inr p , h

  -- With answers to the questions that are needed, the certificate gives a number.
  prepared : (t : Ledger n) (s : T.Sound as t) (es : List (Entry n)) → prepare as N t ≡ certificate es →
             AllHave joint tuples as N t (pairs-in (all-groups t)) → AllHave joint tuples as N t (triples-in (all-groups t)) → Σ Nat λ u → verdict as es N t ≡ number-is u
  prepared t s es e = L.with-enough as t s (unexcused as es) (subst (Right-made (uncovered-in N t (all-groups t))) e (make-right _))

  -- If there is none, these four show this tuple.
  shared-by-four : (t : Ledger n) (f : Four n) (v : Val j) → prepare as N t ≡ all-four f v → (f ∈ uncovered-in N t (all-groups t)) × In-all f v
  shared-by-four t f v e = subst (Right-made (uncovered-in N t (all-groups t))) e (make-right _)
