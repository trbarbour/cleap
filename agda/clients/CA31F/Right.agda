{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31F, the theorems. A sweep keeps CA30R's right ledgers right, for any list of tries. So
-- the number is between the limits for every rule and every number of solves. A sweep only
-- narrows the cells. When the last test finds nothing to do, the ledger is closed under the
-- rule. A triple needs no rule of its own. Without a sweep the run is CA30R's.
module CA31F.Right where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_ ; _-_)
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; Means ; tested ; smaller ; smaller-greatest ; smaller-fits ; reflexive ; +-comm)
open import CA13H.Language using (Val ; Var ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA23S.Lists using (no-longer)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Lists using (Listing)
open import CA29D.Exact using (nothing-missing) renaming (module General to Pairs)
open import CA29D.Forest using (Family ; at)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each ; named ; up)
open import CA30E.Orders using (at-each)
open import CA30R.Ledger
open import CA30R.Right using (change-keeps ; module Enclosed)
open import CA30R.Spend hiding (module Blocks)
open import CA31F.Sweep

private variable
  n : Nat

private
  larger-least : (a b z : Nat) → a ≤ z → b ≤ z → larger a b ≤ z
  larger-least a b z p q = by (a ≤ᵇ b)
    where
    by : (d : Bool) → choose d b a ≤ z
    by true  = q
    by false = p

  larger-fits : (a b : Nat) → (a ≤ larger a b) × (b ≤ larger a b)
  larger-fits a b = by (a ≤ᵇ b) (tested a b)
    where
    by : (d : Bool) → Means a b d → (a ≤ choose d b a) × (b ≤ choose d b a)
    by true  p = p , ≤-refl b
    by false p = ≤-refl a , ≤-trans b (suc b) a (above b) p
      where
      above : (b : Nat) → b ≤ suc b
      above zero    = tt
      above (suc b) = above b

  is-at-most : (a b : Nat) → (a ≤ᵇ b) ≡ true → a ≤ b
  is-at-most a b e = subst (Means a b) e (tested a b)

  isn't-less : (a b : Nat) → (a < b) ≡ false → b ≤ a
  isn't-less a       zero    e = tt
  isn't-less zero    (suc b) ()
  isn't-less (suc a) (suc b) e = isn't-less a b e

  true-false : {A : Set} → true ≡ false → A
  true-false ()

------------------------------------------------------------------------
-- 1. What the four changes of a cell keep, the whole change keeps.

at-together : {X Y Z : Set} (f : X → Y → Z) (xs : Family X n) (ys : Family Y n) (i : Var n) → at (together f xs ys) i ≡ f (at xs i) (at ys i)
at-together {suc n} f (xs , x) (ys , y) (inl _) = refl
at-together {suc n} f (xs , x) (ys , y) (inr i) = at-together f xs ys i

module _ (Q : Var n → Var n → Cell n → Set) (x y : Var n)
         (raise-row : (z : Var n) (c c′ : Cell n) → Q z x c → Q z y c′ → Q z y (raised c c′)) (lower-row : (z : Var n) (c c′ : Cell n) → Q z y c → Q z x c′ → Q z x (lowered c c′))
         (raise-column : (z : Var n) (c c′ : Cell n) → Q x z c → Q y z c′ → Q y z (raised c c′)) (lower-column : (z : Var n) (c c′ : Cell n) → Q y z c → Q x z c′ → Q x z (lowered c c′)) where

  passed-on-keeps : (t : Ledger n) → ((i j : Var n) → Q i j (look t i j)) → (i j : Var n) → Q i j (look (passed-on x y t) i j)
  passed-on-keeps t h = columns
    where
    In-row : Var n → Family (Cell n) n → Set
    In-row i row = (j : Var n) → Q i j (at row j)
    t₁ = each (within-row x y) t
    t₂ = change (together raised (at t₁ x)) t₁ y
    row : (i : Var n) (r : Family (Cell n) n) → In-row i r → In-row i (within-row x y r)
    row i r h = change-keeps (Q i) (lowered (at r y)) r₁ x h₁ (lower-row i (at r y) (at r₁ x) (h y) (h₁ x))
      where
      r₁ = change (raised (at r x)) r y
      h₁ = change-keeps (Q i) (raised (at r x)) r y h (raise-row i (at r x) (at r y) (h x) (h y))
    rows : (i : Var n) → In-row i (at t₁ i)
    rows i = subst (In-row i) (sym (at-each (within-row x y) t i)) (row i (at t i) (h i))
    filled : (i : Var n) → In-row i (at t₂ i)
    filled = change-keeps In-row (together raised (at t₁ x)) t₁ y rows λ z → subst (Q y z) (sym (at-together raised (at t₁ x) (at t₁ y) z)) (raise-column z (look t₁ x z) (look t₁ y z) (rows x z) (rows y z))
    columns : (i : Var n) → In-row i (at (passed-on x y t) i)
    columns = change-keeps In-row (together lowered (at t₁ y)) t₂ x filled λ z → subst (Q x z) (sym (at-together lowered (at t₁ y) (at t₂ x) z)) (lower-column z (look t₁ y z) (look t₂ x z) (rows y z) (filled x z))

-- What a try keeps, all sweeps keep.
module Sweeps (ns : Family Nat n) (Q : Ledger n → Set) (tried : (x y : Var n) (t : Ledger n) → useful ns t x y ≡ true → Q t → Q (passed-on x y t)) where

  try-keeps : (e : Var n × Var n) (t : Ledger n) → Q t → Q (try ns e t)
  try-keeps (x , y) t h = by (useful ns t x y) refl
    where
    by : (b : Bool) → useful ns t x y ≡ b → Q (choose b (passed-on x y t) t)
    by true  u = tried x y t u h
    by false u = h

  tries-keep : (es : List (Var n × Var n)) (t : Ledger n) → Q t → Q (tries ns es t)
  tries-keep []       t h = h
  tries-keep (e ∷ es) t h = tries-keep es (try ns e t) (try-keeps e t h)

  until-calm-keeps : (k : Nat) (t : Ledger n) → Q t → Q (until-calm k ns t)
  until-calm-keeps zero    t h = h
  until-calm-keeps (suc k) t h = by (calm ns (everywhere n) t)
    where
    by : (b : Bool) → Q (choose b t (until-calm k ns (tries ns (everywhere n) t)))
    by true  = h
    by false = until-calm-keeps k (tries ns (everywhere n) t) (tries-keep (everywhere n) t h)

  swept-keeps : (rule : Rule) (a b : Var n) (t : Ledger n) → Q t → Q (swept rule ns a b t)
  swept-keeps no-sweep       a b t h = h
  swept-keeps near-sweep     a b t h = tries-keep (near a b) t h
  swept-keeps (full-sweep k) a b t h = until-calm-keeps k t h

------------------------------------------------------------------------
-- 2. A sweep only narrows the cells.

Narrower : Ledger n → Ledger n → Set
Narrower {n} t t′ = (i j : Var n) → (low (look t i j) ≤ low (look t′ i j)) × (high (look t′ i j) ≤ high (look t i j))

narrows : (ns : Family Nat n) (rule : Rule) (a b : Var n) (t : Ledger n) → Narrower t (swept rule ns a b t)
narrows {n} ns rule a b t = Sweeps.swept-keeps ns (Narrower t) (λ x y t′ _ → passed-on-keeps Q x y (λ z → raise) (λ z → lower) (λ z → raise) (λ z → lower) t′) rule a b t (λ i j → ≤-refl (low (look t i j)) , ≤-refl (high (look t i j)))
  where
  Q : Var n → Var n → Cell n → Set
  Q i j c = (low (look t i j) ≤ low c) × (high c ≤ high (look t i j))
  raise : {i j : Var n} {P : Cell n → Set} (c c′ : Cell n) → P c → Q i j c′ → Q i j (raised c c′)
  raise {i} {j} c c′ _ (l , h) = ≤-trans (low (look t i j)) (low c′) (larger (low c) (low c′)) l (snd (larger-fits (low c) (low c′))) , h
  lower : {i j : Var n} {P : Cell n → Set} (c c′ : Cell n) → P c → Q i j c′ → Q i j (lowered c c′)
  lower {i} {j} c c′ _ (l , h) = l , ≤-trans (smaller (high c) (high c′)) (high c′) (high (look t i j)) (snd (smaller-fits (high c) (high c′) (smaller (high c) (high c′)) (≤-refl (smaller (high c) (high c′))))) h

------------------------------------------------------------------------
-- 3. If there is nothing left to do for all pairs, the ledger is closed under the rule.

private
  in-up : (is : List (Var n)) (i : Var n) → i ∈ is → inr i ∈ up is
  in-up (j ∷ is) i (inl e) = inl (cong inr e)
  in-up (j ∷ is) i (inr m) = inr (in-up is i m)

  in-named : {n : Nat} (i : Var n) → i ∈ named n
  in-named {suc n} (inl tt) = inl refl
  in-named {suc n} (inr i)  = inr (in-up (named n) i (in-named i))

  later : (x : Var n) (ys : List (Var n)) (es : List (Var n × Var n)) (e : Var n × Var n) → e ∈ es → e ∈ with-each x ys es
  later x []       es e m = m
  later x (y ∷ ys) es e m = inr (later x ys es e m)

  in-with-each : (x : Var n) (ys : List (Var n)) (es : List (Var n × Var n)) (y : Var n) → y ∈ ys → (x , y) ∈ with-each x ys es
  in-with-each x (y′ ∷ ys) es y (inl e) = inl (cong (x ,_) e)
  in-with-each x (y′ ∷ ys) es y (inr m) = inr (in-with-each x ys es y m)

  in-each-with : (xs ys : List (Var n)) (x y : Var n) → x ∈ xs → y ∈ ys → (x , y) ∈ each-with xs ys
  in-each-with (x′ ∷ xs) ys x y (inl e) k = subst (λ x → (x , y) ∈ with-each x′ ys (each-with xs ys)) e (in-with-each x′ ys (each-with xs ys) y k)
  in-each-with (x′ ∷ xs) ys x y (inr m) k = later x′ ys (each-with xs ys) (x , y) (in-each-with xs ys x y m k)

  choose-false : (b c : Bool) → choose b true c ≡ false → (b ≡ false) × (c ≡ false)
  choose-false true  c ()
  choose-false false c e = refl , e

  none-of : (bs : Family Bool n) → some bs ≡ false → (i : Var n) → at bs i ≡ false
  none-of {zero}  _        _ ()
  none-of {suc n} (bs , b) e (inl _) = fst (choose-false b (some bs) e)
  none-of {suc n} (bs , b) e (inr i) = none-of bs (snd (choose-false b (some bs) e)) i

  calm-each : (ns : Family Nat n) (es : List (Var n × Var n)) (t : Ledger n) → calm ns es t ≡ true → (x y : Var n) → (x , y) ∈ es → useful ns t x y ≡ false
  calm-each ns []               t c x y ()
  calm-each ns ((x′ , y′) ∷ es) t c x y m = by (useful ns t x′ y′) refl c m
    where
    by : (b : Bool) → useful ns t x′ y′ ≡ b → choose b false (calm ns es t) ≡ true → (x , y) ∈ ((x′ , y′) ∷ es) → useful ns t x y ≡ false
    by true  u ()
    by false u c (inl e) = subst (λ e → useful ns t (fst e) (snd e) ≡ false) e u
    by false u c (inr m) = calm-each ns es t c x y m

Closed-under : Family Nat n → Ledger n → Set
Closed-under {n} ns t = (x y z : Var n) → lies-in ns t x y ≡ true → (low (look t x z) ≤ low (look t y z)) × (high (look t x z) ≤ high (look t y z))

calm-closed : (ns : Family Nat n) (t : Ledger n) → calm ns (everywhere n) t ≡ true → Closed-under ns t
calm-closed {n} ns t c x y z l = isn't-less (low (look t y z)) (low (look t x z)) (fst no-news) , isn't-less (high (look t y z)) (high (look t x z)) (snd no-news)
  where
  nothing-told : tells (at t x) (at t y) ≡ false
  nothing-told = subst (λ b → choose b (tells (at t x) (at t y)) false ≡ false) l (calm-each ns (everywhere n) t c x y (in-each-with (named n) (named n) x y (in-named x) (in-named y)))
  no-news : ((low (look t y z) < low (look t x z)) ≡ false) × ((high (look t y z) < high (look t x z)) ≡ false)
  no-news = choose-false (low (look t y z) < low (look t x z)) (high (look t y z) < high (look t x z)) (trans (sym (at-together news (at t x) (at t y) z)) (none-of (together news (at t x) (at t y)) nothing-told z))

------------------------------------------------------------------------
-- 4. A triple needs no rule of its own. What is certain of it is already all that x and z share.

triple-follows : (ns : Family Nat n) (t : Ledger n) (x y z : Var n) → lies-in ns t x y ≡ true → low (look t y x) ≡ low (look t x y) → low (look t x z) ≤ certain ns t x y z
triple-follows ns t x y z l e = ≤-trans (low (look t x z)) (squeezed ns t y x z) (certain ns t x y z) enough
    (≤-trans (squeezed ns t y x z) (larger (squeezed ns t y x z) (squeezed ns t x z y)) (certain ns t x y z) (fst (larger-fits (squeezed ns t y x z) (squeezed ns t x z y)))
      (≤-trans (larger (squeezed ns t y x z) (squeezed ns t x z y)) (larger (squeezed ns t x y z) (larger (squeezed ns t y x z) (squeezed ns t x z y))) (certain ns t x y z)
        (snd (larger-fits (squeezed ns t x y z) (larger (squeezed ns t y x z) (squeezed ns t x z y))))
        (snd (larger-fits (found-third x (thirds (look t y z))) (larger (squeezed ns t x y z) (larger (squeezed ns t y x z) (squeezed ns t x z y)))))))
  where
  at-least : (a b c : Nat) → c ≤ a → b ≤ ((a + b) - c)
  at-least a       b zero    p = plus a b
    where
    plus : (a b : Nat) → b ≤ (a + b)
    plus zero    b = ≤-refl b
    plus (suc a) b = ≤-trans b (a + b) (suc (a + b)) (plus a b) (above (a + b))
      where
      above : (b : Nat) → b ≤ suc b
      above zero    = tt
      above (suc b) = above b
  at-least zero    b (suc c) ()
  at-least (suc a) b (suc c) p = at-least a b c p
  enough : low (look t x z) ≤ squeezed ns t y x z
  enough = at-least (low (look t y x)) (low (look t x z)) (at ns x) (subst (at ns x ≤_) (sym e) (is-at-most (at ns x) (low (look t x y)) l))

------------------------------------------------------------------------
-- 5. A sweep keeps a right ledger right.

module Kept {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
            (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
            (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Enclosed d Shows listed meet meet-exact number number-right using (Right ; Fits ; fresh-right ; solved-right ; enclosed ; limits-meet)
  open Pairs d Shows listed meet meet-exact number number-right using (Some)

  private
    counted : (x : X) → size (fst (listed x)) ≡ number x
    counted x = number-right x (fst (listed x)) (snd (listed x))

    shows : (x : X) (a : A) → a ∈ fst (listed x) ⇔ Shows x a
    shows x = snd (snd (listed x))

  Within : X → X → Set
  Within x y = (a : A) → Shows x a → Shows y a

  fewer : (x y : X) → Within x y → number x ≤ number y
  fewer x y f = subst (_≤ number y) (counted x) (subst (size (fst (listed x)) ≤_) (counted y)
    (no-longer (fst (listed x)) (fst (listed y)) (fst (snd (listed x))) λ a m → snd (shows y a) (f a (fst (shows x a) m))))

  -- A pair with all of x's number: x lies in y.
  all-shared : (x y : X) → number x ≤ number (meet x y) → Within x y
  all-shared x y l a s = snd (fst (meet-exact x y a) (fst (shows (meet x y) a) (nothing-missing d (fst (listed (meet x y))) (fst (listed x)) (fst (snd (listed (meet x y))))
    (λ b m → snd (shows x b) (fst (fst (meet-exact x y b) (fst (shows (meet x y) b) m)))) (subst (size (fst (listed x)) ≤_) (sym (counted (meet x y))) (subst (_≤ number (meet x y)) (sym (counted x)) l)) a (snd (shows x a) s))))

  second : (z x y : X) → Within x y → number (meet z x) ≤ number (meet z y)
  second z x y f = fewer (meet z x) (meet z y) λ a s → let p , q = fst (meet-exact z x a) s in snd (meet-exact z y a) (p , f a q)

  first-of : (z x y : X) → Within x y → number (meet x z) ≤ number (meet y z)
  first-of z x y f = fewer (meet x z) (meet y z) λ a s → let p , q = fst (meet-exact x z a) s in snd (meet-exact y z a) (f a p , q)

  module _ {n : Nat} (xs : Family X n) where

    private
      ns : Family Nat n
      ns = each number xs

    lies-within : (t : Ledger n) → Right xs t → (x y : Var n) → lies-in ns t x y ≡ true → Within (at xs x) (at xs y)
    lies-within t h x y l = all-shared (at xs x) (at xs y) (subst (_≤ number (meet (at xs x) (at xs y))) (at-each number xs x)
      (≤-trans (at ns x) (low (look t x y)) (number (meet (at xs x) (at xs y))) (is-at-most (at ns x) (low (look t x y)) l) (fst (h x y))))

    passed-on-right : (x y : Var n) (t : Ledger n) → useful ns t x y ≡ true → Right xs t → Right xs (passed-on x y t)
    passed-on-right x y t u h = passed-on-keeps (Fits xs) x y
        (λ z c c′ → raise z x z y (second (at xs z) (at xs x) (at xs y) in-y) c c′) (λ z c c′ → lower z y z x (second (at xs z) (at xs x) (at xs y) in-y) c c′)
        (λ z c c′ → raise x z y z (first-of (at xs z) (at xs x) (at xs y) in-y) c c′) (λ z c c′ → lower y z x z (first-of (at xs z) (at xs x) (at xs y) in-y) c c′) t h
      where
      lies : (b : Bool) → choose b (tells (at t x) (at t y)) false ≡ true → b ≡ true
      lies true  _ = refl
      lies false ()
      in-y = lies-within t h x y (lies (lies-in ns t x y) u)
      shared : Var n → Var n → Nat
      shared i j = number (meet (at xs i) (at xs j))
      raise : (i j k l : Var n) → shared i j ≤ shared k l → (c c′ : Cell n) → Fits xs i j c → Fits xs k l c′ → Fits xs k l (raised c c′)
      raise i j k l le c c′ (p , _) (p′ , q′ , s′) = larger-least (low c) (low c′) (shared k l) (≤-trans (low c) (shared i j) (shared k l) p le) p′ , q′ , s′
      lower : (i j k l : Var n) → shared k l ≤ shared i j → (c c′ : Cell n) → Fits xs i j c → Fits xs k l c′ → Fits xs k l (lowered c c′)
      lower i j k l le c c′ (_ , q , _) (p′ , q′ , s′) = p′ , smaller-greatest (high c) (high c′) (shared k l) (≤-trans (shared k l) (shared i j) (high c) le q) q′ , s′

    open Sweeps ns (Right xs) passed-on-right public renaming (tries-keep to tries-right ; swept-keeps to swept-right)

    ------------------------------------------------------------------
    -- 6. The limits are around the number, for every rule and every number of solves.

    module _ (rule : Rule) (us : List A) (U : Listing d (Some xs) us) where

      open Solve meet number xs ns using (Run ; run-of ; reached ; known ; narrower ; begin)
      open Swept meet number xs ns rule

      answered-right : (t : Ledger n) (q : Question n) → Right xs t → Right xs (answered t q)
      answered-right t (pair a b)     h = swept-right rule a b (pair-solved t a b (number (meet (at xs a) (at xs b)))) (solved-right xs t (pair a b) h)
      answered-right t (triple a b c) h = solved-right xs t (triple a b c) h

      spend-right : (qs : List (Question n)) (s : State n) → Right xs (ledger s) → Right xs (ledger (spend qs s))
      spend-right []       s                 h = h
      spend-right (q ∷ qs) (state zero t)    h = h
      spend-right (q ∷ qs) (state (suc k) t) h = by (open-question ns t q)
        where
        by : (b : Bool) → Right xs (ledger (choose b (spend qs (state k (answered t q))) (spend qs (state (suc k) t))))
        by true  = spend-right qs (state k (answered t q)) (answered-right t q h)
        by false = spend-right qs (state (suc k) t) h

      Around : Limits → Set
      Around k = (lowest k ≤ size us) × (size us ≤ highest k)

      Good : Run → Set
      Good r = Right xs (ledger (reached r)) × Around (known r)

      round-good : (questions : Family Nat n → Ledger n → List (Question n)) (r : Run) → Good r → Good (round questions r)
      round-good questions (run-of (state zero t) k)    g = g
      round-good questions (run-of (state (suc a) t) k) (h , l , u) = by (highest k ≤ᵇ lowest k)
        where
        s′ = spend (questions ns t) (state (suc a) t)
        h′ = spend-right (questions ns t) (state (suc a) t) h
        k′ = limits ns (ledger s′)
        e = enclosed xs (ledger s′) h′ (planned (ledger s′)) us U
        by : (b : Bool) → Good (choose b (run-of (state (suc a) t) k) (run-of s′ (narrower k k′)))
        by true  = h , l , u
        by false = h′ , larger-least (lowest k) (lowest k′) (size us) l (fst e) , smaller-greatest (highest k) (highest k′) (size us) u (snd e)

      run-good : (allowed : Nat) → Good (run allowed)
      run-good allowed = round-good along-plan (round others (round star (begin allowed))) (round-good others (round star (begin allowed)) (round-good star (begin allowed)
        (fresh-right xs , enclosed xs (fresh ns) (fresh-right xs) (planned (fresh ns)) us U)))

------------------------------------------------------------------------
-- 7. Without a sweep this is CA30R's run.

module _ {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) where

  private
    module S = Solve meet number xs ns
    module W = Swept meet number xs ns no-sweep

    same-answer : (t : Ledger n) (q : Question n) → W.answered t q ≡ S.solved t q
    same-answer t (pair _ _)     = refl
    same-answer t (triple _ _ _) = refl

    same-spend : (qs : List (Question n)) (s : State n) → W.spend qs s ≡ S.spend qs s
    same-spend []       s                 = refl
    same-spend (q ∷ qs) (state zero t)    = refl
    same-spend (q ∷ qs) (state (suc k) t) with open-question ns t q
    ... | true  = trans (cong (λ t → W.spend qs (state k t)) (same-answer t q)) (same-spend qs (state k (S.solved t q)))
    ... | false = same-spend qs (state (suc k) t)

    same-round : (questions : Family Nat n → Ledger n → List (Question n)) (r : S.Run) → W.round questions r ≡ S.round questions r
    same-round questions (S.run-of (state zero _) _)    = refl
    same-round questions (S.run-of (state (suc a) t) k) with highest k ≤ᵇ lowest k
    ... | true  = refl
    ... | false = cong (λ s → S.run-of s (S.narrower k (limits ns (ledger s)))) (same-spend (questions ns t) (state (suc a) t))

  same-as-CA30R : (allowed : Nat) → W.run allowed ≡ S.run allowed
  same-as-CA30R allowed = trans (cong (λ r → W.round along-plan (W.round others r)) (same-round star (S.begin allowed)))
    (trans (cong (W.round along-plan) (same-round others (S.round star (S.begin allowed)))) (same-round along-plan (S.round others (S.round star (S.begin allowed)))))

------------------------------------------------------------------------
-- CA27F's blocks

module _ {j n : Nat} (as : Family (Block j) n) where

  private
    module K = Kept (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right

  union-around : (us : List (Val j)) → Lists (D.Some as) us → (rule : Rule) (allowed : Nat) → (lowest (Blocks.bounded rule allowed as) ≤ size us) × (size us ≤ highest (Blocks.bounded rule allowed as))
  union-around us U rule allowed = snd (K.run-good as rule us U allowed)

  -- Any tries keep a ledger right.
  any-tries : (es : List (Var n × Var n)) (t : Ledger n) → Enclosed.Right (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right as t →
              Enclosed.Right (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right as (tries (each tuples as) es t)
  any-tries = K.tries-right as
