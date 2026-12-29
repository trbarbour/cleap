{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33R, the theorems, for members that each show finitely many things, and then for CA27F's blocks.
-- They hold for every choice of earlier members, all rounds, any parts and any classes.
--
-- * The number is between the limits, and a number of the certificate is that of the union. A certificate
--   is refused only for classes that are wrong. The classes are no premise for safety.
-- * Once the certificate has a number, the limits meet.
-- * If the classes are right and solves are left over, the number is known. If they are wrong, then
--   either the number is known or the certificate names two members of a class that share something.
-- * It doesn't matter how the solves are divided, and more of them only narrow the limits.
-- * With the same solves this client is never behind CA33F's.

module CA33R.Right where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA13D.Arithmetic using (choose ; smaller-greatest ; +-zero ; +-comm ; +-assoc ; _≤ᵇ_)
open import CA13H.Language using (Val ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Lists using (Listing)
open import CA29D.Exact using () renaming (module General to Pairs)
open import CA29D.Forest using (Family ; at ; module Sums)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Right using (module Enclosed)
open import CA30R.Spend using (Question ; pair)
open import CA31D.Right using () renaming (module Tight to Two)
open import CA31E.Resume using (unasked ; meets)
open import CA31E.Splits using (sum ; _⊒_)
open import CA31P.Hints using (Hints)
open import CA31R.Client using (narrower)
open import CA31R.Splits
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA32D.Right using (module Upper)
open import CA32E.Apart using (Way)
open import CA32E.Ready using (with-zeros)
open import CA32E.Right using (Empty ; zeros ; zeros-empty) renaming (module Around to Zero)
open import CA32P.Escape using (answer ; known ; exactly)
open import CA32P.Right using (module Finish)
open import CA33D.Classes using (Class ; one-class ; Named ; needed-pairs ; needed-triples ; all-singles ; with-classes)
open import CA33D.Right using (total ; module Decides)
open import CA33F.Right using (learns ; module Around)
open import CA33F.Tail using (Known ; ledger ; Asked ; question ; worth ; every ; module Answer ; bounds-of ; in-round ; one-then-tail ; module Dropping) renaming (known to with-ledger)
open import CA33R.Certificate

private variable
  j m n : Nat

private
  larger-least : (a b z : Nat) → a ≤ z → b ≤ z → larger a b ≤ z
  larger-least a b z p q = by (a ≤ᵇ b)
    where
    by : (d : Bool) → choose d b a ≤ z
    by true  = q
    by false = p

  differ : {A : Set} → true ≡ false → A
  differ ()

  taken-back : (u m k : Nat) → u + m ≡ k → u ≡ (k - m)
  taken-back u zero    k       e = trans (sym (+-zero u)) e
  taken-back u (suc m) zero    e = no-suc (trans (sym (+-comm u (suc m))) e)
    where
    no-suc : {A : Set} {a : Nat} → suc a ≡ 0 → A
    no-suc ()
  taken-back u (suc m) (suc k) e = taken-back u m k (down (trans (sym (trans (+-comm u (suc m)) (cong suc (+-comm m u)))) e))
    where
    down : {a b : Nat} → suc a ≡ suc b → a ≡ b
    down = cong λ { zero → zero ; (suc a) → a }

------------------------------------------------------------------------
-- 1. The list of what is needed, and the answers to it

module Sum (asked : Question n → Nat) where

  taken-off added : Part → Nat → Nat
  taken-off empty _ = 0
  taken-off less  v = v
  taken-off more  _ = 0
  added empty _ = 0
  added less  _ = 0
  added more  v = v

  still-off still-on : List (Need n) → Nat
  still-off []             = 0
  still-off ((p , q) ∷ ws) = still-off ws + taken-off p (asked q)
  still-on []              = 0
  still-on ((p , q) ∷ ws)  = still-on ws + added p (asked q)

  EmptyIf : Part → Nat → Set
  EmptyIf empty v = v ≡ 0
  EmptyIf less  _ = ⊤
  EmptyIf more  _ = ⊤

  AllEmpty : List (Need n) → Set
  AllEmpty []             = ⊤
  AllEmpty ((p , q) ∷ ws) = EmptyIf p (asked q) × AllEmpty ws

  AllZero : List (Question n) → Set
  AllZero []       = ⊤
  AllZero (q ∷ qs) = (asked q ≡ 0) × AllZero qs

  private
    -- The three parts of the list, for a sum of one kind
    module Three (f : Part → Nat → Nat) (still : List (Need n) → Nat) (none : still [] ≡ 0) (one : (p : Part) (q : Question n) (ws : List (Need n)) → still ((p , q) ∷ ws) ≡ still ws + f p (asked q)) where

      adds : (p : Part) → ((v : Nat) → f p v ≡ v) → (qs : List (Question n)) (ws : List (Need n)) → still (every (p ,_) qs ++ ws) ≡ still ws + total asked qs
      adds p h []       ws = sym (+-zero (still ws))
      adds p h (q ∷ qs) ws = trans (one p q _) (trans (cong (_+ f p (asked q)) (adds p h qs ws)) (trans (+-assoc (still ws) (total asked qs) _) (cong (λ v → still ws + (total asked qs + v)) (h (asked q)))))

      skips : (p : Part) → ((v : Nat) → f p v ≡ 0) → (qs : List (Question n)) (ws : List (Need n)) → still (every (p ,_) qs ++ ws) ≡ still ws
      skips p h []       ws = refl
      skips p h (q ∷ qs) ws = trans (one p q _) (trans (cong (still (every (p ,_) qs ++ ws) +_) (h (asked q))) (trans (+-zero _) (skips p h qs ws)))

      ends-with : (p : Part) → ((v : Nat) → f p v ≡ v) → (qs : List (Question n)) → still (every (p ,_) qs) ≡ total asked qs
      ends-with p h []       = none
      ends-with p h (q ∷ qs) = trans (one p q _) (trans (cong (_+ f p (asked q)) (ends-with p h qs)) (cong (total asked qs +_) (h (asked q))))

      ends-without : (p : Part) → ((v : Nat) → f p v ≡ 0) → (qs : List (Question n)) → still (every (p ,_) qs) ≡ 0
      ends-without p h []       = none
      ends-without p h (q ∷ qs) = trans (one p q _) (trans (cong (still (every (p ,_) qs) +_) (h (asked q))) (trans (+-zero _) (ends-without p h qs)))

    module Off = Three taken-off still-off refl (λ _ _ _ → refl)
    module On  = Three added still-on refl (λ _ _ _ → refl)

  module _ (es ps ts : List (Question n)) where
    private
      ws : List (Need n)
      ws = every (empty ,_) es ++ (every (less ,_) ps ++ every (more ,_) ts)

    off-is : still-off ws ≡ total asked ps
    off-is = trans one (trans two three)
      where
      one : still-off ws ≡ still-off (every (less ,_) ps ++ every (more ,_) ts)
      one = Off.skips empty (λ _ → refl) es (every (less ,_) ps ++ every (more ,_) ts)
      two : still-off (every (less ,_) ps ++ every (more ,_) ts) ≡ still-off (every (more ,_) ts) + total asked ps
      two = Off.adds less (λ _ → refl) ps (every (more ,_) ts)
      three : still-off (every (more ,_) ts) + total asked ps ≡ total asked ps
      three = cong (_+ total asked ps) (Off.ends-without more (λ _ → refl) ts)

    on-is : still-on ws ≡ total asked ts
    on-is = trans one (trans two (On.ends-with more (λ _ → refl) ts))
      where
      one : still-on ws ≡ still-on (every (less ,_) ps ++ every (more ,_) ts)
      one = On.skips empty (λ _ → refl) es (every (less ,_) ps ++ every (more ,_) ts)
      two : still-on (every (less ,_) ps ++ every (more ,_) ts) ≡ still-on (every (more ,_) ts)
      two = On.skips less (λ _ → refl) ps (every (more ,_) ts)

    private
      rest-fine : (p : Part) → ((v : Nat) → EmptyIf p v) → (qs : List (Question n)) (ws : List (Need n)) → AllEmpty ws → AllEmpty (every (p ,_) qs ++ ws)
      rest-fine p h []       ws e = e
      rest-fine p h (q ∷ qs) ws e = h (asked q) , rest-fine p h qs ws e

      last-fine : (qs : List (Question n)) → AllEmpty (every (more ,_) qs)
      last-fine []       = tt
      last-fine (q ∷ qs) = tt , last-fine qs

    empties-are : AllEmpty ws ⇔ AllZero es
    empties-are = to es , from es
      where
      others : List (Need n)
      others = every (less ,_) ps ++ every (more ,_) ts
      to : (es : List (Question n)) → AllEmpty (every (empty ,_) es ++ others) → AllZero es
      to []       _        = tt
      to (e ∷ es) (h , hs) = h , to es hs
      from : (es : List (Question n)) → AllZero es → AllEmpty (every (empty ,_) es ++ others)
      from []       _        = rest-fine less (λ _ → tt) ps _ (last-fine ts)
      from (e ∷ es) (h , hs) = h , from es hs

  zero-++ : (qs rs : List (Question n)) → AllZero (qs ++ rs) ⇔ (AllZero qs × AllZero rs)
  zero-++ []       rs = (λ h → tt , h) , snd
  zero-++ (q ∷ qs) rs = (λ { (h , hs) → let a , b = fst (zero-++ qs rs) hs in (h , a) , b }) , λ { ((h , a) , b) → h , snd (zero-++ qs rs) (a , b) }

------------------------------------------------------------------------
-- 2. The certificate for a sound ledger

module Around′ {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
               (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
               (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Sums meet number using (singles)
  open Two d Shows listed meet meet-exact number number-right using (Sound ; solved-sound)
  open Pairs d Shows listed meet meet-exact number number-right using (Some)
  open Enclosed d Shows listed meet meet-exact number number-right using (limits-meet)
  open Upper d Shows listed meet meet-exact number number-right using (many-enclosed)
  open Zero d Shows listed meet meet-exact number number-right using (zeros-sound)
  open Finish d Shows listed meet meet-exact number number-right using (Inside ; known-right)
  open Decides d Shows listed meet meet-exact number number-right using (Apart ; ApartWith ; whole)

  module _ {n : Nat} (xs : Family X n) (us : List A) (U : Listing d (Some xs) us) (cs : Family Class n) where
    private
      N     = each number xs
      ms    = with-classes cs
      asked = answer meet number xs
    open Sum asked

    -- The classes are right: any two members of a class are apart.
    RightClasses : Set
    RightClasses = Apart xs ms

    private
      singles-are : (ys : Family X m) → all-singles (each number ys) ≡ singles ys
      singles-are {zero}  _        = refl
      singles-are {suc m} (ys , y) = cong (_+ number y) (singles-are ys)

      apart-with : (ks : Family (Named n) m) (i : Named n) → AllZero (partners-in ks i) ⇔ ApartWith xs ks i
      apart-with {zero}  _              i       = (λ _ → tt) , λ _ → tt
      apart-with {suc m} (ks , (a , c)) (b , e) = by (one-class c e)
        where
        rest = apart-with ks (b , e)
        by : (s : Bool) → AllZero (choose s (pair a b ∷ partners-in ks (b , e)) (partners-in ks (b , e))) ⇔ ((s ≡ true → asked (pair a b) ≡ 0) × ApartWith xs ks (b , e))
        by true  = (λ { (h , hs) → (λ _ → h) , fst rest hs }) , λ { (h , hs) → h refl , snd rest hs }
        by false = (λ hs → (λ ()) , fst rest hs) , λ { (_ , hs) → snd rest hs }

      apart-is : (ks : Family (Named n) m) → AllZero (class-pairs ks) ⇔ Apart xs ks
      apart-is {zero}  _        = (λ _ → tt) , λ _ → tt
      apart-is {suc m} (ks , i) = (λ h → let a , b = fst both h in fst (apart-with ks i) a , fst (apart-is ks) b) , λ { (a , b) → snd both (snd (apart-with ks i) a , snd (apart-is ks) b) }
        where
        both = zero-++ (partners-in ks i) (class-pairs ks)

      -- All pairs, and all singles and triples
      P S : Nat
      P = total asked (needed-pairs ms)
      S = all-singles N + total asked (needed-triples ms)

    record Holds (off on : Nat) (ws : List (Need n)) : Set where
      constructor holds
      field
        off-right : off + still-off ws ≡ P
        on-right  : on + still-on ws ≡ S
        if-empty  : AllEmpty ws ⇔ RightClasses

    Truth : Certificate n → Set
    Truth (going off on w ws) = Holds off on (w ∷ ws)
    Truth (counted u)         = size us ≡ u
    Truth (refused q)         = ((asked q ≡ 0) → ⊥) × (RightClasses → ⊥)

    private
      first-holds : Holds 0 (all-singles N) (needs cs)
      first-holds = holds (off-is es ps ts) (cong (all-singles N +_) (on-is es ps ts))
        ((λ h → fst (apart-is ms) (fst (empties-are es ps ts) h)) , λ h → snd (empties-are es ps ts) (snd (apart-is ms) h))
        where
        es = class-pairs ms
        ps = needed-pairs ms
        ts = needed-triples ms

      over : (a r v z : Nat) → a + (r + v) ≡ z → (a + v) + r ≡ z
      over a r v z e = trans (+-assoc a v r) (trans (cong (a +_) (+-comm v r)) e)

      gone : (a r z : Nat) → a + (r + 0) ≡ z → a + r ≡ z
      gone a r z e = trans (cong (a +_) (sym (+-zero r))) e

      module _ (t : Ledger n) (s : Sound xs t) where
        mutual

          pass-true : (off on : Nat) (ws : List (Need n)) → Holds off on ws → Truth (pass N t off on ws)
          pass-true off on []             (holds f g (h , _)) = taken-back (size us) off on (trans (cong (size us +_) (trans (sym (+-zero off)) f))
            (trans (whole xs cs (h tt) us U) (trans (cong (_+ total asked (needed-triples ms)) (sym (singles-are xs))) (trans (sym g) (+-zero on)))))
          pass-true off on ((p , q) ∷ ws) h = pass-if-true off on p q ws (unasked N t q) refl h

          pass-if-true : (off on : Nat) (p : Part) (q : Question n) (ws : List (Need n)) (b : Bool) → unasked N t q ≡ b → Holds off on ((p , q) ∷ ws) → Truth (pass-if N t off on p q ws b)
          pass-if-true off on p q ws true  o h = h
          pass-if-true off on p q ws false o h = take-true off on p q ws (known N t q) (known-right xs t q s o) h

          take-true : (off on : Nat) (p : Part) (q : Question n) (ws : List (Need n)) (v : Nat) → v ≡ asked q → Holds off on ((p , q) ∷ ws) → Truth (take N t off on p q ws v)
          take-true off on empty q ws zero    e (holds f g (h , h′)) = pass-true off on ws (holds (gone off _ P f) (gone on _ S g) ((λ r → h (sym e , r)) , λ r → snd (h′ r)))
          take-true off on less  q ws zero    e (holds f g (h , h′)) = pass-true off on ws (holds (gone off _ P (subst (λ v → off + (still-off ws + v) ≡ P) (sym e) f)) (gone on _ S g) ((λ r → h (tt , r)) , λ r → snd (h′ r)))
          take-true off on more  q ws zero    e (holds f g (h , h′)) = pass-true off on ws (holds (gone off _ P f) (gone on _ S (subst (λ v → on + (still-on ws + v) ≡ S) (sym e) g)) ((λ r → h (tt , r)) , λ r → snd (h′ r)))
          take-true off on empty q ws (suc v) e (holds f g (h , h′)) = (λ z → no-suc (trans e z)) , λ r → no-suc (trans e (fst (h′ r)))
            where
            no-suc : {a : Nat} → suc a ≡ 0 → ⊥
            no-suc ()
          take-true off on less  q ws (suc v) e (holds f g (h , h′)) = pass-true (off + suc v) on ws (holds (over off _ (suc v) P (subst (λ v → off + (still-off ws + v) ≡ P) (sym e) f)) (gone on _ S g) ((λ r → h (tt , r)) , λ r → snd (h′ r)))
          take-true off on more  q ws (suc v) e (holds f g (h , h′)) = pass-true off (on + suc v) ws (holds (gone off _ P f) (over on _ (suc v) S (subst (λ v → on + (still-on ws + v) ≡ S) (sym e) g)) ((λ r → h (tt , r)) , λ r → snd (h′ r)))

    certificate-true : (t : Ledger n) → Sound xs t → Truth (certificate N t cs)
    certificate-true t s = pass-true t s 0 (all-singles N) (needs cs) first-holds

    up-to-date-true : (t : Ledger n) → Sound xs t → (c : Certificate n) → Truth c → Truth (up-to-date N t c)
    up-to-date-true t s (going off on w ws) h = pass-true t s off on (w ∷ ws) h
    up-to-date-true t s (counted u)         h = h
    up-to-date-true t s (refused q)         h = h

    -- A certificate that waits, waits for something that is worth a solve.
    Waits : Ledger n → Certificate n → Set
    Waits t (going _ _ w _) = unasked N t (snd w) ≡ true
    Waits t (counted _)     = ⊤
    Waits t (refused _)     = ⊤

    module _ (t : Ledger n) where
      private
        mutual

          pass-waits : (off on : Nat) (ws : List (Need n)) → Waits t (pass N t off on ws)
          pass-waits off on []             = tt
          pass-waits off on ((p , q) ∷ ws) = pass-if-waits off on p q ws (unasked N t q) refl

          pass-if-waits : (off on : Nat) (p : Part) (q : Question n) (ws : List (Need n)) (b : Bool) → unasked N t q ≡ b → Waits t (pass-if N t off on p q ws b)
          pass-if-waits off on p q ws true  o = o
          pass-if-waits off on p q ws false o = take-waits off on p q ws (known N t q)

          take-waits : (off on : Nat) (p : Part) (q : Question n) (ws : List (Need n)) (v : Nat) → Waits t (take N t off on p q ws v)
          take-waits off on empty q ws zero    = pass-waits off on ws
          take-waits off on less  q ws zero    = pass-waits off on ws
          take-waits off on more  q ws zero    = pass-waits off on ws
          take-waits off on empty q ws (suc _) = tt
          take-waits off on less  q ws (suc v) = pass-waits (off + suc v) on ws
          take-waits off on more  q ws (suc v) = pass-waits off (on + suc v) ws

      certificate-waits : Waits t (certificate N t cs)
      certificate-waits = pass-waits 0 (all-singles N) (needs cs)

      up-to-date-waits : (c : Certificate n) → Waits t (up-to-date N t c)
      up-to-date-waits (going off on w ws) = pass-waits off on (w ∷ ws)
      up-to-date-waits (counted _)         = tt
      up-to-date-waits (refused _)         = tt

    --------------------------------------------------------------------
    -- 3. The client

    module _ (zs : Hints n) (e : Empty meet number xs N zs) (steps : List Step) (period : Maybe Nat) (which : Choice n) (group : Nat) where
      private
        module C = Stopping which group meet number xs N steps period cs
        module F = Dropping which group meet number xs N steps period
        t₀ = with-zeros zs (fresh N)
        s₀ = zeros-sound xs zs e

        ask     = C.ask-with
        reads   = C.bounds-with
        rounds  = C.questions-with
        sources = C.last-with
        learn   = C.solve-with

        Good : (Known n × Certificate n) → Limits → Set
        Good (t , c) k = (Sound xs (ledger t) × (Truth c × Waits (ledger t) c)) × Inside k (size us)

        within : (t : Known n) (c : Certificate n) → Sound xs (ledger t) → Truth c → Inside (reads (t , c)) (size us)
        within t (going _ _ _ _) s h = many-enclosed xs which (ledger t) s (planned (ledger t)) us U
        within t (counted u)     s h = subst (λ v → Inside (exactly v) (size us)) h (≤-refl (size us) , ≤-refl (size us))
        within t (refused _)     s h = many-enclosed xs which (ledger t) s (planned (ledger t)) us U

        checked : (s : Known n × Certificate n) (k : Limits) → Good s k → Good s (narrower k (reads s))
        checked (t , c) k (g@(s , h , _) , l , m) = g , larger-least (lowest k) (lowest (reads (t , c))) (size us) l (fst i) , smaller-greatest (highest k) (highest (reads (t , c))) (size us) m (snd i)
          where
          i = within t c s h

        after-answer : (s : Known n × Certificate n) (k : Limits) (q : Asked n) → ask s q ≡ true → Good s k → Good (learn s q) k
        after-answer (t , c) k q _ ((s , h , _) , i) = (s′ , up-to-date-true (ledger t′) s′ c h , up-to-date-waits (ledger t′) c) , i
          where
          t′ = Answer.learn meet number xs N t q
          s′ = subst (Sound xs) (sym (learns meet number xs N t q)) (solved-sound xs (ledger t) (question q) s)

        open Keeps ask reads rounds sources period Good checked

        good : (a : Nat) → Good (C.ledger-of (fst (C.resume a (C.start zs)))) (C.best (fst (C.resume a (C.start zs))))
        good a = resume-keeps learn after-answer a (C.start zs) (next-keeps steps (with-ledger t₀ 0 0 , certificate N t₀ cs) (reads (with-ledger t₀ 0 0 , certificate N t₀ cs))
          ((s₀ , certificate-true t₀ s₀ , certificate-waits t₀) , within (with-ledger t₀ 0 0) (certificate N t₀ cs) s₀ (certificate-true t₀ s₀)))

        total-of : (as : List Nat) → C.add-all as (C.start zs , 0) ≡ C.resume (sum as) (C.start zs)
        total-of as = parts-don't-matter ask reads rounds sources period learn as (C.start zs)

      after : List Nat → C.Client × Nat
      after as = C.add-all as (C.start zs , 0)

      limits-after : List Nat → Limits
      limits-after as = C.best (fst (after as))

      certificate-after : List Nat → Certificate n
      certificate-after as = C.certificate-now (fst (after as))

      private
        -- What holds after so many solves at once, holds after the parts.
        by-parts : (P : C.Client × Nat → Set) (as : List Nat) → P (C.resume (sum as) (C.start zs)) → P (after as)
        by-parts P as = subst P (sym (total-of as))

      around : (as : List Nat) → Inside (limits-after as) (size us)
      around as = by-parts (λ w → Inside (C.best (fst w)) (size us)) as (snd (good (sum as)))

      known-number : (as : List Nat) → highest (limits-after as) ≤ lowest (limits-after as) → size us ≡ highest (limits-after as)
      known-number as = limits-meet xs (limits-after as) us (around as)

      -- A number of the certificate is that of the union, and it is refused only for classes that are wrong.
      certificate-right : (as : List Nat) → Truth (certificate-after as)
      certificate-right as = by-parts (λ w → Truth (C.certificate-now (fst w))) as (fst (snd (fst (good (sum as)))))

      -- As soon as it has a number the limits meet. So the client is done, and takes no more solves.
      stops-then : (as : List Nat) {u : Nat} → certificate-after as ≡ counted u → meets (limits-after as) ≡ true
      stops-then as h = by-parts (λ w → C.Stops (fst w)) as (C.stops (sum as) (C.start zs) (C.opened-stops steps (with-ledger t₀ 0 0) (certificate N t₀ cs))) (cong number-of h)

      no-more-solves : (as : List Nat) → meets (limits-after as) ≡ true → (a : Nat) → C.resume a (fst (after as)) ≡ (fst (after as) , a)
      no-more-solves as = done-if-known ask reads rounds sources period learn (fst (after as))

      private
        IsDone : C.Client → Set
        IsDone (C.done _ _)                = ⊤
        IsDone (C.waiting _ _ _ _ _ _ _ _) = ⊥

        done-if-any : (a l : Nat) (c : C.Client) → snd (C.resume a c) ≡ suc l → IsDone (fst (C.resume a c))
        done-if-any a       l (C.done _ _)                 h = tt
        done-if-any zero    l (C.waiting _ _ _ _ _ _ _ _)  ()
        done-if-any (suc a) l (C.waiting s k d q qs rs u _) h = done-if-any a l (C.onward rs qs (learn s q) k d u) h

        Ends : C.Client → Set
        Ends c = (meets (C.best c) ≡ true) ⊎ Σ (Question n) λ q → C.certificate-now c ≡ refused q

        ends : (c : C.Client) → IsDone c → C.Finished c → Waits (C.ledger-now c) (C.certificate-now c) → Ends c
        ends (C.done (t , going _ _ _ _) _) _ (inl m)             w = inl m
        ends (C.done (t , going _ _ _ _) _) _ (inr (_ , (f , _))) w = differ (trans (sym w) f)
        ends (C.done (t , counted _) _)     _ (inl m)             w = inl m
        ends (C.done (t , counted _) _)     _ (inr (() , _))
        ends (C.done (t , refused q) _)     _ _                   w = inr (q , refl)
        ends (C.waiting _ _ _ _ _ _ _ _)    ()

      -- If solves are left over, the number is known, or else two members of a class aren't apart.
      known-or-refused : (as : List Nat) (l : Nat) → snd (after as) ≡ suc l → (meets (limits-after as) ≡ true) ⊎ Σ (Question n) λ q → certificate-after as ≡ refused q
      known-or-refused as l = by-parts (λ w → snd w ≡ suc l → Ends (fst w)) as λ h →
        ends (fst (C.resume (sum as) (C.start zs))) (done-if-any (sum as) l (C.start zs) h) (C.finished steps (with-ledger t₀ 0 0) (certificate N t₀ cs) (sum as)) (snd (snd (fst (good (sum as)))))

      -- So with the right classes the number is known.
      right-classes-known : RightClasses → (as : List Nat) (l : Nat) → snd (after as) ≡ suc l → meets (limits-after as) ≡ true
      right-classes-known r as l h = by (known-or-refused as l h)
        where
        by : _ ⊎ _ → meets (limits-after as) ≡ true
        by (inl m)       = m
        by (inr (q , f)) = ⊥-elim (snd (subst Truth f (certificate-right as)) r)

      -- The whole client is the same after any parts with the same sum, with what is left.
      any-parts : (as bs : List Nat) → sum as ≡ sum bs → after as ≡ after bs
      any-parts as bs = same-total ask reads rounds sources period learn as bs (C.start zs)

      ever-narrower : (a b : Nat) → C.best (fst (C.resume a (C.start zs))) ⊒ C.best (fst (C.resume (a + b) (C.start zs)))
      ever-narrower a b = subst (λ w → C.best (fst (C.resume a (C.start zs))) ⊒ C.best (fst w)) (sym (two-parts ask reads rounds sources period learn a b (C.start zs)))
        (nested ask reads rounds sources period learn (snd (C.resume a (C.start zs)) + b) (fst (C.resume a (C.start zs))))

      module Without = Around d Shows listed meet meet-exact number number-right

      -- CA33F's client after the same parts
      not-behind : (as : List Nat) → Without.limits-after xs us U zs e steps period which group as ⊒ limits-after as
      not-behind as = by-parts (λ w → Without.limits-after xs us U zs e steps period which group as ⊒ C.best (fst w)) as
        (subst (λ w → F.best (fst w) ⊒ C.best (fst (C.resume (sum as) (C.start zs)))) (sym same)
          (C.never-behind steps (with-ledger t₀ 0 0) (certificate N t₀ cs) (sum as) (size us)
            (subst (λ w → Inside (F.best (fst w)) (size us)) same (Without.around xs us U zs e steps period which group as)) (snd (good (sum as)))))
        where
        same : F.add-all as (F.start zs , 0) ≡ F.resume (sum as) (F.start zs)
        same = parts-don't-matter (worth N) (bounds-of which group N) (in-round which group N) (one-then-tail which group N) period (Answer.learn meet number xs N) as (F.start zs)

------------------------------------------------------------------------
-- 4. CA27F's blocks

module _ (which : Choice n) (group : Nat) (way : Way j) (as : Family (Block j) n) (tried : Hints n) (steps : List Step) (period : Maybe Nat) (cs : Family Class n)
         (us : List (Val j)) (U : Lists (D.Some as) us) (parts : List Nat) where
  private
    module A = Around′ (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right
    zs = zeros way as tried
    e  = zeros-empty way as tried
    k  = after-parts which group way tried steps period cs parts as

  union-around : (lowest k ≤ size us) × (size us ≤ highest k)
  union-around = A.around as us U cs zs e steps period which group parts

  union-known : highest k ≤ lowest k → size us ≡ highest k
  union-known = A.known-number as us U cs zs e steps period which group parts

  -- With classes that are right, and a solve left over
  union-known-then : A.RightClasses as us U cs → (l : Nat) → snd (A.after as us U cs zs e steps period which group parts) ≡ suc l → meets k ≡ true
  union-known-then r = A.right-classes-known as us U cs zs e steps period which group r parts
