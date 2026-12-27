{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30R, the theorems for any members that each show finitely many things, and then for
-- CA27F's blocks. A ledger is right if each low number is at most the true one, each high number
-- at least, and each solved triple at most its own. Every ledger that is right gives limits
-- around the number, with every plan. The first ledger is right, and stays so with every
-- question. So it doesn't matter which questions are asked, in what order, or when it stops.
module CA30R.Right where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (# ; _⊕_ ; arrange ; reflexive ; +-mono ; +-comm ; +-assoc ; +-zero ; +-suc ; +-cancel ; _≤ᵇ_ ; choose ; smaller ; smaller-greatest ; difference-least ; rest)
open import CA13H.Language using (Val ; Var ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA23S.Lists using (no-longer)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Lists using (Listing ; united ; either-and-both)
open import CA29D.Exact using (listing-as) renaming (module General to Pairs)
open import CA29D.Forest using (Family ; Forest ; at ; module Sums)
import CA29D.OfBlocks as D
open import CA30D.Exact using (module General)
open import CA30D.Triples using (module Corrected)
open import CA30E.Grow using (each ; everyone ; same)
open import CA30E.OfBlocks using () renaming (module Limits to Sides)
open import CA30E.Orders using (at-each ; at-everyone ; at-in-order ; name ; name-position ; singles-in-order)
open import CA30E.Plan using (Plan ; forest-of ; in-order ; position ; parts)
open import CA30R.Ledger
open import CA30R.Spend

private variable
  m n : Nat
  Y : Set

------------------------------------------------------------------------
-- 1. Numbers

private
  larger-least : (a b z : Nat) → a ≤ z → b ≤ z → larger a b ≤ z
  larger-least a b z p q = by (a ≤ᵇ b)
    where
    by : (d : Bool) → choose d b a ≤ z
    by true  = q
    by false = p

  room : (a b c : Nat) → a + b ≤ c → a ≤ (c - b)
  room a zero    c       l = subst (_≤ c) (+-zero a) l
  room a (suc b) zero    l = ⊥-elim (subst (_≤ 0) (+-suc a b) l)
  room a (suc b) (suc c) l = room a b c (subst (_≤ suc c) (+-suc a b) l)

  same-names : (a b : Var n) → same a b ≡ true → a ≡ b
  same-names {suc n} (inl _) (inl _) e = refl
  same-names {suc n} (inl _) (inr _) ()
  same-names {suc n} (inr _) (inl _) ()
  same-names {suc n} (inr a) (inr b) e = cong inr (same-names a b e)

  largest-least : (ns : Family Nat n) (z : Nat) → ((i : Var n) → at ns i ≤ z) → largest ns ≤ z
  largest-least {zero}  _        z h = tt
  largest-least {suc n} (ns , x) z h = larger-least (largest ns) x z (largest-least ns z (λ i → h (inr i))) (h (inl tt))

  same-family : (xs ys : Family Y n) → ((i : Var n) → at xs i ≡ at ys i) → xs ≡ ys
  same-family {n = zero}  _        _        h = refl
  same-family {n = suc n} (xs , x) (ys , y) h = both (same-family xs ys (λ i → h (inr i))) (h (inl tt))
    where
    both : {xs ys : Family _ n} {x y : _} → xs ≡ ys → x ≡ y → (xs , x) ≡ (ys , y)
    both refl refl = refl

------------------------------------------------------------------------
-- 2. A changed ledger is right if the new cell is.

change-keeps : (P : Var n → Y → Set) (f : Y → Y) (xs : Family Y n) (i : Var n) → ((j : Var n) → P j (at xs j)) → P i (f (at xs i)) → (j : Var n) → P j (at (change f xs i) j)
change-keeps {suc n} P f (xs , x) (inl _) h p (inl _) = p
change-keeps {suc n} P f (xs , x) (inl _) h p (inr j) = h (inr j)
change-keeps {suc n} P f (xs , x) (inr i) h p (inl _) = h (inl tt)
change-keeps {suc n} P f (xs , x) (inr i) h p (inr j) = change-keeps (λ j → P (inr j)) f xs i (λ j → h (inr j)) p j

change-cell-keeps : (Q : Var n → Var n → Cell n → Set) (f : Cell n → Cell n) (t : Ledger n) (a b : Var n) → ((i j : Var n) → Q i j (look t i j)) → Q a b (f (look t a b))
                  → (i j : Var n) → Q i j (look (change-cell f t a b) i j)
change-cell-keeps Q f t a b h q = change-keeps (λ i row → (j : Var _) → Q i j (at row j)) (λ row → change f row b) t a h (change-keeps (Q a) f (at t a) b (h a) q)

------------------------------------------------------------------------

module Enclosed {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
                (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
                (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Pairs d Shows listed meet meet-exact number number-right using (Some ; some-at ; union ; shared ; one-step ; upper)
  open General d Shows listed meet meet-exact number number-right using (covers)
  open Sides d Shows listed meet meet-exact number number-right using (meet-symmetric ; meet-first)
  open Sums meet number
  open Corrected meet number

  private
    counted : (x : X) → size (fst (listed x)) ≡ number x
    counted x = number-right x (fst (listed x)) (snd (listed x))

    fewer : (x : X) (ys : List A) → ((a : A) → Shows x a → a ∈ ys) → number x ≤ size ys
    fewer x ys h = subst (_≤ size ys) (counted x) (no-longer (fst (listed x)) ys (fst (snd (listed x))) λ a m → h a (fst (snd (snd (listed x)) a) m))

  -- Two pairs with y in both: what they have in common is shown by all three.
  squeeze : (x y z t : X) → ((a : A) → Shows t a ⇔ (Shows (meet x y) a × Shows (meet y z) a)) → number (meet x y) + number (meet y z) ≤ number y + number t
  squeeze x y z t h = subst (_≤ number y + number t) sum (+-mono (size us) (number y) (number t) (number t) (subst (size us ≤_) (counted y) inside) (≤-refl (number t)))
    where
    L = listed (meet x y)
    M = listed (meet y z)
    U = united d (fst L) (fst M) (snd L) (snd M)
    us = fst U
    inside : size us ≤ size (fst (listed y))
    inside = no-longer us (fst (listed y)) (fst (snd U)) λ a m → snd (snd (snd (listed y)) a) (in-y a (fst (snd (snd U) a) m))
      where
      in-y : (a : A) → Shows (meet x y) a ⊎ Shows (meet y z) a → Shows y a
      in-y a (inl p) = snd (fst (meet-exact x y a) p)
      in-y a (inr p) = fst (fst (meet-exact y z a) p)
    sum : size us + number t ≡ number (meet x y) + number (meet y z)
    sum = trans (cong (size us +_) (sym (counted t))) (trans (either-and-both d (fst L) (fst M) us (fst (listed t)) (snd L) (snd M) (snd U) (listing-as d (fst (listed t)) h (snd (listed t))))
      (trans (cong (_+ size (fst M)) (counted (meet x y))) (cong (number (meet x y) +_) (counted (meet y z)))))

  module _ {n : Nat} (xs : Family X n) where

    ns : Family Nat n
    ns = each number xs

    of-pair : (a b : Var n) → Nat
    of-pair a b = number (meet (at xs a) (at xs b))

    of-triple : (a b c : Var n) → Nat
    of-triple a b c = number (meet (meet (at xs a) (at xs b)) (at xs c))

    --------------------------------------------------------------------
    -- 3. Right ledgers

    Sure : Var n → Var n → List (Var n × Nat) → Set
    Sure b c []             = ⊤
    Sure b c ((a , v) ∷ ts) = (v ≤ of-triple a b c) × Sure b c ts

    Fits : Var n → Var n → Cell n → Set
    Fits a b c = (low c ≤ of-pair a b) × ((of-pair a b ≤ high c) × Sure a b (thirds c))

    Right : Ledger n → Set
    Right t = (a b : Var n) → Fits a b (look t a b)

    fresh-right : Right (fresh ns)
    fresh-right a b = subst (Fits a b) (sym (trans (cong (λ row → at row b) (at-each (λ x → each (λ y → cell 0 (smaller x y) []) ns) ns a)) (at-each (λ y → cell 0 (smaller (at ns a) y) []) ns b)))
      (tt , smaller-greatest (at ns a) (at ns b) (of-pair a b) (subst (of-pair a b ≤_) (sym (at-each number xs a)) (meet-first (at xs a) (at xs b)))
        (subst (of-pair a b ≤_) (sym (at-each number xs b)) (subst (_≤ number (at xs b)) (meet-symmetric (at xs b) (at xs a)) (meet-first (at xs b) (at xs a)))) , tt)

    pair-right : (t : Ledger n) (a b : Var n) → Right t → Right (pair-solved t a b (of-pair a b))
    pair-right t a b h = change-cell-keeps Fits exact (change-cell exact t a b) b a once
      (reflexive turned , reflexive (sym turned) , snd (snd (once b a)))
      where
      exact : Cell n → Cell n
      exact c = cell (of-pair a b) (of-pair a b) (thirds c)
      turned = meet-symmetric (at xs a) (at xs b)
      once = change-cell-keeps Fits exact t a b h (≤-refl (of-pair a b) , ≤-refl (of-pair a b) , snd (snd (h a b)))

    triple-right : (t : Ledger n) (a b c : Var n) → Right t → Right (triple-solved t a b c (of-triple a b c))
    triple-right t a b c h = change-cell-keeps Fits (λ p → cell (low p) (high p) ((a , of-triple a b c) ∷ thirds p)) t b c h
      (let l , g , s = h b c in l , g , ≤-refl (of-triple a b c) , s)

    --------------------------------------------------------------------
    -- 4. What is said of a triple is certain.

    module _ (t : Ledger n) (h : Right t) where
      private
        low-right : (a b : Var n) → low (look t a b) ≤ of-pair a b
        low-right a b = fst (h a b)

        found-right : (a b c : Var n) (ts : List (Var n × Nat)) → Sure b c ts → found-third a ts ≤ of-triple a b c
        found-right a b c []             s       = tt
        found-right a b c ((e , v) ∷ ts) (l , s) = by (same a e) refl
          where
          by : (d : Bool) → same a e ≡ d → choose d v (found-third a ts) ≤ of-triple a b c
          by true  q = subst (λ e → v ≤ of-triple e b c) (sym (same-names a e q)) l
          by false q = found-right a b c ts s

        squeezed-right : (x y z : Var n) (w : X) → ((a : A) → Shows w a ⇔ (Shows (meet (at xs x) (at xs y)) a × Shows (meet (at xs y) (at xs z)) a)) → squeezed ns t x y z ≤ number w
        squeezed-right x y z w e = difference-least (low (look t x y) + low (look t y z)) (at ns y) (number w)
          (≤-trans (low (look t x y) + low (look t y z)) (of-pair x y + of-pair y z) (at ns y + number w)
            (+-mono (low (look t x y)) (of-pair x y) (low (look t y z)) (of-pair y z) (low-right x y) (low-right y z))
            (subst (λ k → of-pair x y + of-pair y z ≤ k + number w) (sym (at-each number xs y)) (squeeze (at xs x) (at xs y) (at xs z) w e)))

      certain-right : (a b c : Var n) → certain ns t a b c ≤ of-triple a b c
      certain-right a b c = larger-least (found-third a (thirds (look t b c))) (larger (squeezed ns t a b c) (larger (squeezed ns t b a c) (squeezed ns t a c b))) W
          (found-right a b c (thirds (look t b c)) (snd (snd (h b c))))
          (larger-least (squeezed ns t a b c) (larger (squeezed ns t b a c) (squeezed ns t a c b)) W (squeezed-right a b c w λ v → (λ s → let p , q , r = apart v s in into x y v p q , into y z v q r) , λ (s , s′) → let p , q = out x y v s ; _ , r = out y z v s′ in together v p q r)
          (larger-least (squeezed ns t b a c) (squeezed ns t a c b) W
            (squeezed-right b a c w λ v → (λ s → let p , q , r = apart v s in into y x v q p , into x z v p r) , λ (s , s′) → let q , p = out y x v s ; _ , r = out x z v s′ in together v p q r)
            (squeezed-right a c b w λ v → (λ s → let p , q , r = apart v s in into x z v p r , into z y v r q) , λ (s , s′) → let p , r = out x z v s ; _ , q = out z y v s′ in together v p q r)))
        where
        x = at xs a
        y = at xs b
        z = at xs c
        w = meet (meet x y) z
        W = of-triple a b c
        into : (x y : X) (v : A) → Shows x v → Shows y v → Shows (meet x y) v
        into x y v p q = snd (meet-exact x y v) (p , q)
        out : (x y : X) (v : A) → Shows (meet x y) v → Shows x v × Shows y v
        out x y v = fst (meet-exact x y v)
        apart : (v : A) → Shows w v → Shows x v × (Shows y v × Shows z v)
        apart v s = let s′ , r = out (meet x y) z v s ; p , q = out x y v s′ in p , q , r
        together : (v : A) → Shows x v → Shows y v → Shows z v → Shows w v
        together v p q r = into (meet x y) z v (into x y v p q) r

      ------------------------------------------------------------------
      -- 5. The lower limit, for any members in any order

      private
        members : {m : Nat} → Family (Var n) m → Family X m
        members = each (at xs)

        with-each-right : {m : Nat} (ps : Family (Var n) m) (b : Var n) → with-each (members ps) (at xs b) ≤ with-each-high t ps b
        with-each-right {zero}  _        b = tt
        with-each-right {suc m} (ps , a) b = +-mono (with-each (members ps) (at xs b)) (with-each-high t ps b) (of-pair a b) (high (look t a b)) (with-each-right ps b) (fst (snd (h a b)))

        over-right : {m : Nat} (F : Forest m) (ps : Family (Var n) m) (c : Var n) → over-certain ns t F ps c ≤ over F (members ps) (at xs c)
        over-right {zero}  _              _        c = tt
        over-right {suc m} (F , nothing) (ps , b) c = +-mono (over-certain ns t F ps c) (over F (members ps) (at xs c)) 0 0 (over-right F ps c) tt
        over-right {suc m} (F , just i)  (ps , b) c = +-mono (over-certain ns t F ps c) (over F (members ps) (at xs c)) (certain ns t (at ps i) b c) (number (meet (meet (at (members ps) i) (at xs b)) (at xs c))) (over-right F ps c)
          (subst (λ x → certain ns t (at ps i) b c ≤ number (meet (meet x (at xs b)) (at xs c))) (sym (at-each (at xs) ps i)) (certain-right (at ps i) b c))

      sum-low-right : {m : Nat} (F : Forest m) (ps : Family (Var n) m) (us : List A) → Listing d (Some (members ps)) us → sum-low ns t F ps ≤ size us
      sum-low-right {zero}  _       _        us U = tt
      sum-low-right {suc m} (F , o) (ps , b) us U = subst (λ x → sum-low ns t F ps + (x - D) ≤ size us) (sym (at-each number xs b))
          (subst (sum-low ns t F ps + (number y - D) ≤_) (snd more-here) (+-mono (sum-low ns t F ps) (size V) (number y - D) (fst more-here) (sum-low-right F ps V (snd (union ys))) (difference-least (number y) D (fst more-here) new)))
        where
        ys = members ps
        y = at xs b
        V = fst (union ys)
        K = size (fst (shared ys y))
        C = over-certain ns t F ps b
        D = with-each-high t ps b - C
        -- What the new member brings
        more-here : Σ Nat λ k → size V + k ≡ size us
        more-here = rest (size V) (size us) (no-longer V us (fst (snd (union ys))) λ a m → snd (snd U a) (inl (fst (snd (snd (union ys)) a) m)))
        shared-few : K ≤ D
        shared-few = room K C (with-each-high t ps b) (≤-trans (K + C) (K + over F ys y) (with-each-high t ps b) (+-mono K K C (over F ys y) (≤-refl K) (over-right F ps b))
          (≤-trans (K + over F ys y) (with-each ys y) (with-each-high t ps b) (covers F ys y) (with-each-right ps b)))
        all-of-it : number y ≡ K + fst more-here
        all-of-it = +-cancel (size V) (trans (sym (one-step ys y us U)) (trans (cong (_+ K) (sym (snd more-here))) (arrange (size V ∷ fst more-here ∷ K ∷ []) ((# 0 ⊕ # 1) ⊕ # 2) (# 0 ⊕ (# 2 ⊕ # 1)) refl)))
        new : number y ≤ D + fst more-here
        new = subst (_≤ D + fst more-here) (sym all-of-it) (+-mono K D (fst more-here) (fst more-here) shared-few (≤-refl (fst more-here)))

      ------------------------------------------------------------------
      -- 6. The upper limit

      private
        edges-low-right : {m : Nat} (F : Forest m) (ps : Family (Var n) m) → edges-low t F ps ≤ edges F (members ps)
        edges-low-right {zero}  _              _        = tt
        edges-low-right {suc m} (F , nothing) (ps , b) = +-mono (edges-low t F ps) (edges F (members ps)) 0 0 (edges-low-right F ps) tt
        edges-low-right {suc m} (F , just i)  (ps , b) = +-mono (edges-low t F ps) (edges F (members ps)) (low (look t (at ps i) b)) (number (meet (at (members ps) i) (at xs b))) (edges-low-right F ps)
          (subst (λ x → low (look t (at ps i) b) ≤ number (meet x (at xs b))) (sym (at-each (at xs) ps i)) (low-right (at ps i) b))

        all-singles : {n : Nat} (xs : Family X n) → parts (each number xs) ≡ singles xs
        all-singles {zero}  _        = refl
        all-singles {suc n} (xs , x) = cong (_+ number x) (all-singles xs)

        in-place : (P : Plan 0 n) (v : Var (0 CA30E.Plan.⊹ n)) → at (in-order P (everyone n)) v ≡ name P v
        in-place P v = trans (at-in-order P (everyone n) v) (at-everyone n (name P v))

        plan-members : (P : Plan 0 n) → members (in-order P (everyone n)) ≡ in-order P xs
        plan-members P = same-family (members (in-order P (everyone n))) (in-order P xs) λ v →
          trans (at-each (at xs) (in-order P (everyone n)) v) (trans (cong (at xs) (in-place P v)) (sym (at-in-order P xs v)))

      ------------------------------------------------------------------
      -- 7. Both, for every plan

      enclosed : (P : Plan 0 n) (us : List A) → Listing d (Some xs) us → (lowest (limits-with ns t P) ≤ size us) × (size us ≤ highest (limits-with ns t P))
      enclosed P us U = larger-least (largest ns) (sum-low ns t F ps) (size us) (largest-least ns (size us) one-member) (sum-low-right F ps us U′)
          , room (size us) (edges-low t F ps) (parts ns) (≤-trans (size us + edges-low t F ps) (size us + edges F (members ps)) (parts ns)
              (+-mono (size us) (size us) (edges-low t F ps) (edges F (members ps)) (≤-refl (size us)) (edges-low-right F ps))
              (subst (size us + edges F (members ps) ≤_) (trans (cong singles (plan-members P)) (trans (singles-in-order meet number P xs) (sym (all-singles xs)))) (upper F (members ps) us U′)))
        where
        F = forest-of P
        ps = in-order P (everyone n)
        member-of : (v : Var (0 CA30E.Plan.⊹ n)) → at (members ps) v ≡ at xs (name P v)
        member-of v = trans (at-each (at xs) ps v) (cong (at xs) (in-place P v))
        U′ : Listing d (Some (members ps)) us
        U′ = listing-as d us (λ a →
            (λ s → let i , p = fst (some-at xs a) s in snd (some-at (members ps) a) (position P i , subst (λ x → Shows x a) (sym (trans (member-of (position P i)) (cong (at xs) (name-position P i)))) p))
          , (λ s → let v , p = fst (some-at (members ps) a) s in snd (some-at xs a) (name P v , subst (λ x → Shows x a) (member-of v) p))) U
        one-member : (i : Var n) → at ns i ≤ size us
        one-member i = subst (_≤ size us) (sym (at-each number xs i)) (fewer (at xs i) us λ a p → snd (snd U a) (snd (some-at xs a) (i , p)))

    --------------------------------------------------------------------
    -- 8. After every question, and for every allowance

    open Solve meet number xs ns

    solved-right : (t : Ledger n) (q : Question n) → Right t → Right (solved t q)
    solved-right t (pair a b)     = pair-right t a b
    solved-right t (triple a b c) = triple-right t a b c

    spend-right : (qs : List (Question n)) (s : State n) → Right (ledger s) → Right (ledger (spend qs s))
    spend-right []       s                 h = h
    spend-right (q ∷ qs) (state zero t)    h = h
    spend-right (q ∷ qs) (state (suc k) t) h with open-question ns t q
    ... | true  = spend-right qs (state k (solved t q)) (solved-right t q h)
    ... | false = spend-right qs (state (suc k) t) h

    -- The questions that were solved, and how many. No more than were allowed.
    asked : List (Question n) → State n → List (Question n)
    asked []       s                 = []
    asked (q ∷ qs) (state zero t)    = []
    asked (q ∷ qs) (state (suc k) t) with open-question ns t q
    ... | true  = q ∷ asked qs (state k (solved t q))
    ... | false = asked qs (state (suc k) t)

    all-solved : List (Question n) → Ledger n → Ledger n
    all-solved []       t = t
    all-solved (q ∷ qs) t = all-solved qs (solved t q)

    spend-is : (qs : List (Question n)) (s : State n) → ledger (spend qs s) ≡ all-solved (asked qs s) (ledger s)
    spend-is []       s                 = refl
    spend-is (q ∷ qs) (state zero t)    = refl
    spend-is (q ∷ qs) (state (suc k) t) with open-question ns t q
    ... | true  = spend-is qs (state k (solved t q))
    ... | false = spend-is qs (state (suc k) t)

    paid : (qs : List (Question n)) (s : State n) → size (asked qs s) + left (spend qs s) ≡ left s
    paid []       s                 = refl
    paid (q ∷ qs) (state zero t)    = refl
    paid (q ∷ qs) (state (suc k) t) with open-question ns t q
    ... | true  = cong suc (paid qs (state k (solved t q)))
    ... | false = paid qs (state (suc k) t)

    -- Any questions at all, from the start: the limits are around the number.
    after-any : (qs : List (Question n)) (P : Plan 0 n) (us : List A) → Listing d (Some xs) us →
                let k = limits-with ns (all-solved qs (fresh ns)) P in (lowest k ≤ size us) × (size us ≤ highest k)
    after-any qs = enclosed (all-solved qs (fresh ns)) (all-right qs (fresh ns) fresh-right)
      where
      all-right : (qs : List (Question n)) (t : Ledger n) → Right t → Right (all-solved qs t)
      all-right []       t h = h
      all-right (q ∷ qs) t h = all-right qs (solved t q) (solved-right t q h)

    module _ (us : List A) (U : Listing d (Some xs) us) where

      Around : Limits → Set
      Around k = (lowest k ≤ size us) × (size us ≤ highest k)

      Good : Run → Set
      Good r = Right (ledger (reached r)) × Around (known r)

      round-good : (questions : Family Nat n → Ledger n → List (Question n)) (r : Run) → Good r → Good (round questions r)
      round-good questions (run-of (state zero t) k)    g = g
      round-good questions (run-of (state (suc a) t) k) (h , l , u) with highest k ≤ᵇ lowest k
      ... | true  = h , l , u
      ... | false = h′ , larger-least (lowest k) (lowest k′) (size us) l (fst e) , smaller-greatest (highest k) (highest k′) (size us) u (snd e)
        where
        s′ = spend (questions ns t) (state (suc a) t)
        h′ = spend-right (questions ns t) (state (suc a) t) h
        k′ = limits ns (ledger s′)
        e = enclosed (ledger s′) h′ (planned (ledger s′)) us U

      run-good : (allowed : Nat) → Good (run allowed)
      run-good allowed = round-good along-plan (round others (round star (begin allowed))) (round-good others (round star (begin allowed)) (round-good star (begin allowed)
        (fresh-right , enclosed (fresh ns) fresh-right (planned (fresh ns)) us U)))

    -- If the limits meet, they are the number.
    limits-meet : (k : Limits) (us : List A) → (lowest k ≤ size us) × (size us ≤ highest k) → highest k ≤ lowest k → size us ≡ highest k
    limits-meet k us (l , u) m = both-ways (size us) (highest k) u (≤-trans (highest k) (lowest k) (size us) m l)
      where
      both-ways : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
      both-ways zero    zero    _ _ = refl
      both-ways zero    (suc b) _ ()
      both-ways (suc a) zero    () _
      both-ways (suc a) (suc b) p q = cong suc (both-ways a b p q)

------------------------------------------------------------------------
-- CA27F's blocks

module OfBlocks {j : Nat} = Enclosed (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right

module _ {j n : Nat} (as : Family (Block j) n) (us : List (Val j)) (U : Lists (D.Some as) us) where

  -- However many solves are allowed
  union-around : (allowed : Nat) → (lowest (Blocks.bounded allowed as) ≤ size us) × (size us ≤ highest (Blocks.bounded allowed as))
  union-around allowed = snd (OfBlocks.run-good as us U allowed)

  union-known : (allowed : Nat) → highest (Blocks.bounded allowed as) ≤ lowest (Blocks.bounded allowed as) → size us ≡ highest (Blocks.bounded allowed as)
  union-known allowed = OfBlocks.limits-meet as (Blocks.bounded allowed as) us (union-around allowed)

  -- After any questions, in any order, with any plan
  union-around-any : (qs : List (Question n)) (P : Plan 0 n) →
                     let k = limits-with (each tuples as) (OfBlocks.all-solved as qs (fresh (each tuples as))) P in (lowest k ≤ size us) × (size us ≤ highest k)
  union-around-any qs P = OfBlocks.after-any as qs P us U
