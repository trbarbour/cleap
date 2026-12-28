{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32D, the theorems for any members that each show finitely many things, and then for
-- CA27F's blocks.
--
-- * The new upper limit is never below the number of the union, for every choice of earlier
--   members, every plan, and every ledger that is sound in CA31D's sense.
-- * With the same ledger and plan it is never above CA31D's, whatever is chosen.
-- * With all earlier members it is the number itself, when the pairs and triples of the plan are
--   solved and nothing is shown by four members.
-- * Taking only those that gain is never worse than taking all, for every ledger. So it is the
--   number in the same cases.
module CA32D.Right where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (# ; _⊕_ ; arrange ; reflexive ; +-mono ; +-comm ; +-zero ; +-suc ; ≤-cancel ; _≤ᵇ_ ; Means ; tested ; choose ; smaller ; smaller-fits ; smaller-greatest ; difference-least ; difference-covers)
open import CA13H.Language using (Val ; Var ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA23S.Lists using (no-longer)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Lists using (Listing ; as-long)
open import CA29D.Exact using (listing-as ; size-empty) renaming (module General to Members)
open import CA29D.Forest using (Family ; at ; module Sums)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each ; everyone)
open import CA30E.Orders using (at-each ; at-everyone ; at-in-order ; name ; name-position ; position-name ; singles-in-order)
open import CA30E.Plan using (Plan ; _⊹_ ; in-order ; position ; parts)
open import CA30R.Ledger
open import CA30R.Right using (module Enclosed)
open import CA30R.Spend
open import CA31D.Right using (Later ; module Tight)
open import CA31D.Two using (Near ; near ; possible ; discount ; discount-of ; savings ; two-limits ; module Both)
open import CA32D.Many

private variable
  m n : Nat
  Y : Set

------------------------------------------------------------------------
-- 1. Numbers

private
  below : (a b : Nat) → Means a b false → b ≤ a
  below a b l = ≤-trans b (suc b) a (more-by-one b) l
    where
    more-by-one : (b : Nat) → b ≤ suc b
    more-by-one zero    = tt
    more-by-one (suc b) = more-by-one b

  larger-least : (a b z : Nat) → a ≤ z → b ≤ z → larger a b ≤ z
  larger-least a b z p q = by (a ≤ᵇ b)
    where
    by : (d : Bool) → choose d b a ≤ z
    by true  = q
    by false = p

  larger-first : (a b : Nat) → a ≤ larger a b
  larger-first a b = by (a ≤ᵇ b) (tested a b)
    where
    by : (d : Bool) → Means a b d → a ≤ choose d b a
    by true  l = l
    by false _ = ≤-refl a

  larger-second : (a b : Nat) → b ≤ larger a b
  larger-second a b = by (a ≤ᵇ b) (tested a b)
    where
    by : (d : Bool) → Means a b d → b ≤ choose d b a
    by true  _ = ≤-refl b
    by false l = below a b l

  less : (a b : Nat) → (a - b) ≤ a
  less a b = difference-least a b a (subst (a ≤_) (+-comm a b) (subst (_≤ a + b) (+-zero a) (+-mono a a 0 b (≤-refl a) tt)))

  -- What is taken off may only grow.
  take-more : (a b c : Nat) → b ≤ c → (a - c) ≤ (a - b)
  take-more a b c l = difference-least a c (a - b) (≤-trans a (b + (a - b)) (c + (a - b)) (difference-covers a b (a - b) (≤-refl (a - b))) (+-mono b c (a - b) (a - b) l (≤-refl (a - b))))

  room : (a b c : Nat) → a + b ≤ c → a ≤ (c - b)
  room a zero    c       l = subst (_≤ c) (+-zero a) l
  room a (suc b) zero    l = ⊥-elim (subst (_≤ 0) (+-suc a b) l)
  room a (suc b) (suc c) l = room a b c (subst (_≤ suc c) (+-suc a b) l)

  both-ways : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
  both-ways zero    zero    _ _ = refl
  both-ways zero    (suc b) _ ()
  both-ways (suc a) zero    () _
  both-ways (suc a) (suc b) p q = cong suc (both-ways a b p q)

  sums : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → a + b ≡ a′ + b′
  sums refl refl = refl

------------------------------------------------------------------------
-- 2. The old choice stays a choice, so nothing is lost. No ledger is refused here.

private
  many-up : (t : Ledger n) (as : List (Near n)) (best : Nat) → best ≤ with-many t as best
  many-up t as best with lows as ≤ᵇ best
  ... | true  = ≤-refl best
  ... | false = larger-first best (gain (possible t) as)

  many-has : (t : Ledger n) (as : List (Near n)) (best : Nat) → gain (possible t) as ≤ with-many t as best
  many-has t as best with lows as ≤ᵇ best | tested (lows as) best
  ... | true  | l = ≤-trans (gain (possible t) as) (lows as) best (less (lows as) (overlaps (possible t) as)) l
  ... | false | _ = larger-second best (gain (possible t) as)

  many-least : (t : Ledger n) (as : List (Near n)) (best z : Nat) → best ≤ z → gain (possible t) as ≤ z → with-many t as best ≤ z
  many-least t as best z p q with lows as ≤ᵇ best
  ... | true  = p
  ... | false = larger-least best (gain (possible t) as) z p q

module _ (which : Choice n) (t : Ledger n) where

  discount-within : (ps : Family (Var n) m) (x : Var n) → discount t ps x ≤ most-shared which t ps x
  discount-within ps x = many-up t (kept (which (possible t) as) as) (discount-of t as)
    where as = near t ps x

  no-less-saved : (ps : Family (Var n) m) → savings t ps ≤ savings-with which t ps
  no-less-saved {m = zero}  _        = tt
  no-less-saved {m = suc m} (ps , x) = +-mono (savings t ps) (savings-with which t ps) (discount t ps x) (most-shared which t ps x) (no-less-saved ps) (discount-within ps x)

  no-higher : (ns : Family Nat n) (P : Plan 0 n) → highest (many-limits which ns t P) ≤ highest (two-limits ns t P)
  no-higher ns P = take-more (parts ns) (savings t ps) (savings-with which t ps) (no-less-saved ps)
    where ps = in-order P (everyone n)

same-lower : (which : Choice n) (ns : Family Nat n) (t : Ledger n) (P : Plan 0 n) → lowest (many-limits which ns t P) ≡ lowest (two-limits ns t P)
same-lower which ns t P = refl

------------------------------------------------------------------------
-- 3. Lists of earlier members

private
  All : {A : Set} → (A → Set) → List A → Set
  All P []       = ⊤
  All P (a ∷ as) = P a × All P as

  all-kept : {A : Set} (P : A → Set) (bs : List Bool) (as : List A) → All P as → All P (kept bs as)
  all-kept P []           as       h        = tt
  all-kept P (_ ∷ _)      []       h        = tt
  all-kept P (true ∷ bs)  (a ∷ as) (h , hs) = h , all-kept P bs as hs
  all-kept P (false ∷ bs) (a ∷ as) (h , hs) = all-kept P bs as hs

  all-near : (P : Near n → Set) (t : Ledger n) (ps : Family (Var n) m) (x : Var n) → ((i : Var m) → P (at ps i , look t (at ps i) x)) → All P (near t ps x)
  all-near {m = zero}  P t _        x h = tt
  all-near {m = suc m} P t (ps , a) x h with low (look t a x)
  ... | zero  = all-near P t ps x (λ i → h (inr i))
  ... | suc _ = h (inl tt) , all-near P t ps x (λ i → h (inr i))

kept-all : (over : Shared n) (as : List (Near n)) → kept (all-earlier over as) as ≡ as
kept-all over []       = refl
kept-all over (a ∷ as) = cong (a ∷_) (kept-all over as)

------------------------------------------------------------------------
-- 4. Taking those that gain is never worse than taking all, whatever the estimate says. Each one
-- left out would bring no more than it has in common with those taken before it, and with more
-- of them taken it would bring even less.

private
  across : Shared n → List (Near n) → List (Near n) → Nat
  across over taken []       = 0
  across over taken (a ∷ as) = across over taken as + with-taken over taken a

  across-more : (over : Shared n) (b : Near n) (taken as : List (Near n)) → across over (b ∷ taken) as ≡ across over taken as + with-all over b as
  across-more over b taken []       = refl
  across-more over b taken (a ∷ as) = trans (cong (_+ (with-taken over taken a + over b a)) (across-more over b taken as))
    (arrange (across over taken as ∷ with-all over b as ∷ with-taken over taken a ∷ over b a ∷ []) ((# 0 ⊕ # 1) ⊕ (# 2 ⊕ # 3)) ((# 0 ⊕ # 2) ⊕ (# 1 ⊕ # 3)) refl)

  across-none : (over : Shared n) (as : List (Near n)) → across over [] as ≡ 0
  across-none over []       = refl
  across-none over (a ∷ as) = trans (+-zero (across over [] as)) (across-none over as)

  left-out : (over : Shared n) (taken as : List (Near n)) → let ks = kept (gaining over taken as) as in
             lows as + (overlaps over ks + across over taken ks) ≤ lows ks + (overlaps over as + across over taken as)
  left-out over taken []       = tt
  left-out over taken (a ∷ as) with low (snd a) ≤ᵇ with-taken over taken a | tested (low (snd a)) (with-taken over taken a)
  ... | true  | l = subst (_≤ lows ks + ((overlaps over as + w) + (across over taken as + u))) (arrange (lows as ∷ overlaps over ks ∷ across over taken ks ∷ low (snd a) ∷ []) ((# 0 ⊕ (# 1 ⊕ # 2)) ⊕ # 3) ((# 0 ⊕ # 3) ⊕ (# 1 ⊕ # 2)) refl)
      (subst (lows as + (overlaps over ks + across over taken ks) + low (snd a) ≤_) (arrange (lows ks ∷ overlaps over as ∷ across over taken as ∷ w ∷ u ∷ []) ((# 0 ⊕ (# 1 ⊕ # 2)) ⊕ (# 3 ⊕ # 4)) (# 0 ⊕ ((# 1 ⊕ # 3) ⊕ (# 2 ⊕ # 4))) refl)
        (+-mono (lows as + (overlaps over ks + across over taken ks)) (lows ks + (overlaps over as + across over taken as)) (low (snd a)) (w + u) (left-out over taken as)
          (≤-trans (low (snd a)) u (w + u) l (+-mono 0 w u u tt (≤-refl u)))))
    where
    ks = kept (gaining over taken as) as
    u = with-taken over taken a
    w = with-all over a as
  ... | false | _ = subst (_≤ (lows ks + low (snd a)) + ((overlaps over as + w) + (across over taken as + u))) (arrange (lows as ∷ overlaps over ks ∷ across over taken ks ∷ w′ ∷ low (snd a) ∷ u ∷ []) ((# 0 ⊕ (# 1 ⊕ (# 2 ⊕ # 3))) ⊕ (# 4 ⊕ # 5)) ((# 0 ⊕ # 4) ⊕ ((# 1 ⊕ # 3) ⊕ (# 2 ⊕ # 5))) refl)
      (subst (lows as + (overlaps over ks + (across over taken ks + w′)) + (low (snd a) + u) ≤_) (arrange (lows ks ∷ overlaps over as ∷ across over taken as ∷ w ∷ low (snd a) ∷ u ∷ []) ((# 0 ⊕ (# 1 ⊕ (# 2 ⊕ # 3))) ⊕ (# 4 ⊕ # 5)) ((# 0 ⊕ # 4) ⊕ ((# 1 ⊕ # 3) ⊕ (# 2 ⊕ # 5))) refl)
        (+-mono (lows as + (overlaps over ks + (across over taken ks + w′))) (lows ks + (overlaps over as + (across over taken as + w))) (low (snd a) + u) (low (snd a) + u)
          (subst (λ e → lows as + (overlaps over ks + e) ≤ lows ks + (overlaps over as + (across over taken as + w))) (across-more over a taken ks)
            (subst (λ e → lows as + (overlaps over ks + across over (a ∷ taken) ks) ≤ lows ks + (overlaps over as + e)) (across-more over a taken as) (left-out over (a ∷ taken) as)))
          (≤-refl (low (snd a) + u))))
    where
    ks = kept (gaining over (a ∷ taken) as) as
    u = with-taken over taken a
    w = with-all over a as
    w′ = with-all over a ks

  difference-moved : (a b c e : Nat) → a + e ≤ c + b → (a - b) ≤ (c - e)
  difference-moved a b c e l = difference-least a b (c - e) (≤-cancel e a (b + (c - e)) (subst (_≤ e + (b + (c - e))) (+-comm a e)
    (≤-trans (a + e) (c + b) (e + (b + (c - e))) l (subst (c + b ≤_) (arrange (e ∷ b ∷ (c - e) ∷ []) ((# 0 ⊕ # 2) ⊕ # 1) (# 0 ⊕ (# 1 ⊕ # 2)) refl)
      (+-mono c (e + (c - e)) b b (difference-covers c e (c - e) (≤-refl (c - e))) (≤-refl b))))))

gaining-gains : (over : Shared n) (as : List (Near n)) → gain over as ≤ gain over (kept (if-gaining over as) as)
gaining-gains over as = difference-moved (lows as) (overlaps over as) (lows ks) (overlaps over ks)
  (subst (λ e → lows as + (overlaps over ks) ≤ lows ks + e) (trans (cong (overlaps over as +_) (across-none over as)) (+-zero (overlaps over as)))
    (subst (λ e → lows as + e ≤ lows ks + (overlaps over as + across over [] as)) (trans (cong (overlaps over ks +_) (across-none over ks)) (+-zero (overlaps over ks))) (left-out over [] as)))
  where ks = kept (if-gaining over as) as

module _ (t : Ledger n) where

  gaining-holds : (ps : Family (Var n) m) (x : Var n) → most-shared all-earlier t ps x ≤ most-shared if-gaining t ps x
  gaining-holds ps x = many-least t cs D (with-many t ks D) (many-up t ks D) (≤-trans (gain (possible t) cs) (gain (possible t) ks) (with-many t ks D)
      (subst (λ cs → gain (possible t) cs ≤ gain (possible t) ks) (sym (kept-all (possible t) as)) (gaining-gains (possible t) as)) (many-has t ks D))
    where
    as = near t ps x
    D = discount-of t as
    cs = kept (all-earlier (possible t) as) as
    ks = kept (if-gaining (possible t) as) as

  gaining-saves : (ps : Family (Var n) m) → savings-with all-earlier t ps ≤ savings-with if-gaining t ps
  gaining-saves {m = zero}  _        = tt
  gaining-saves {m = suc m} (ps , x) = +-mono (savings-with all-earlier t ps) (savings-with if-gaining t ps) (most-shared all-earlier t ps x) (most-shared if-gaining t ps x) (gaining-saves ps) (gaining-holds ps x)

  -- With the same ledger and plan, for any ledger
  gaining-no-higher : (ns : Family Nat n) (P : Plan 0 n) → upper-with if-gaining ns t P ≤ upper-with all-earlier ns t P
  gaining-no-higher ns P = take-more (parts ns) (savings-with all-earlier t ps) (savings-with if-gaining t ps) (gaining-saves ps)
    where ps = in-order P (everyone n)

------------------------------------------------------------------------

module Upper {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
             (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
             (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Members d Shows listed meet meet-exact number number-right using (Some ; some-at ; union ; shared ; one-step ; no-members ; lower ; lower-reached ; Lone ; Rare)
  open Sums meet number using (singles ; pairs ; with-each)
  private
    module Old = Enclosed d Shows listed meet meet-exact number number-right
    module Two = Tight d Shows listed meet meet-exact number number-right

    counted : (x : X) → size (fst (listed x)) ≡ number x
    counted x = number-right x (fst (listed x)) (snd (listed x))

    equally : (x y : X) → ((a : A) → Shows x a ⇔ Shows y a) → number x ≡ number y
    equally x y h = trans (sym (counted x)) (trans (as-long d (fst (listed x)) (fst (listed y)) (snd (listed x)) (snd (listed y)) h) (counted y))

    into : (x y : X) (v : A) → Shows x v → Shows y v → Shows (meet x y) v
    into x y v p q = snd (meet-exact x y v) (p , q)

    out : (x y : X) (v : A) → Shows (meet x y) v → Shows x v × Shows y v
    out x y v = fst (meet-exact x y v)

  module _ {n : Nat} (xs : Family X n) where
    open Solve meet number xs (each number xs) using (solved)
    open Two using (Sound ; Reaches)

    private
      N = each number xs
      of-pair   = Old.of-pair xs
      of-triple = Old.of-triple xs

      members : {m : Nat} → Family (Var n) m → Family X m
      members = each (at xs)

      common : {m : Nat} → Family (Var n) m → Var n → Nat
      common ps x = size (fst (shared (members ps) (at xs x)))

      earlier-shows : {m : Nat} (ps : Family (Var n) m) (i : Var m) (v : A) → Shows (at xs (at ps i)) v → Some (members ps) v
      earlier-shows ps i v p = snd (some-at (members ps) v) (i , subst (λ y → Shows y v) (sym (at-each (at xs) ps i)) p)

      some-earlier : {m : Nat} (ps : Family (Var n) m) (v : A) → Some (members ps) v → Σ (Var m) λ i → Shows (at xs (at ps i)) v
      some-earlier ps v s = let i , p = fst (some-at (members ps) v) s in i , subst (λ y → Shows y v) (at-each (at xs) ps i) p

      -- What the listed members have in common with x, as a family of its own. What two of these
      -- have in common is the triple.
      cuts : Var n → (as : List (Near n)) → Family X (size as)
      cuts x []             = tt
      cuts x ((a , _) ∷ as) = cuts x as , meet (at xs a) (at xs x)

      two-cuts : (a b x : Var n) → number (meet (meet (at xs b) (at xs x)) (meet (at xs a) (at xs x))) ≡ of-triple a b x
      two-cuts a b x = equally (meet (meet B Z) (meet C Z)) (meet (meet C B) Z) λ v →
          (λ s → let p , q = out (meet B Z) (meet C Z) v s ; b , z = out B Z v p ; c , _ = out C Z v q in into (meet C B) Z v (into C B v c b) z)
        , λ s → let p , z = out (meet C B) Z v s ; c , b = out C B v p in into (meet B Z) (meet C Z) v (into B Z v b z) (into C Z v c z)
        where
        B = at xs b
        C = at xs a
        Z = at xs x

    --------------------------------------------------------------------
    -- 5. Whichever earlier members are taken, no more is taken off than what they hold of x.

    module _ (t : Ledger n) (s : Sound xs t) {m : Nat} (ps : Family (Var n) m) (x : Var n) where
      private
        K = common ps x

        Fine : Near n → Set
        Fine (a , c) = (c ≡ look t a x) × ((v : A) → Shows (at xs a) v → Some (members ps) v)

        lows-fit : (as : List (Near n)) → All Fine as → lows as ≤ singles (cuts x as)
        lows-fit []             _              = tt
        lows-fit ((a , _) ∷ as) ((refl , _) , h) = +-mono (lows as) (singles (cuts x as)) (low (look t a x)) (of-pair a x) (lows-fit as h) (fst (fst s a x))

        each-enough : (a : Near n) (bs : List (Near n)) → Fine a → All Fine bs → with-each (cuts x bs) (meet (at xs (fst a)) (at xs x)) ≤ with-all (possible t) a bs
        each-enough a       []             _ _ = tt
        each-enough (a , _) ((b , _) ∷ bs) f@(refl , _) ((refl , _) , h) =
          +-mono (with-each (cuts x bs) (meet (at xs a) (at xs x))) (with-all (possible t) (a , look t a x) bs)
                 (number (meet (meet (at xs b) (at xs x)) (meet (at xs a) (at xs x)))) (possible t (a , look t a x) (b , look t b x))
                 (each-enough (a , look t a x) bs f h) (subst (_≤ possible t (a , look t a x) (b , look t b x)) (sym (two-cuts a b x)) (Two.possible-enough xs t s a b x))

        overlaps-enough : (as : List (Near n)) → All Fine as → pairs (cuts x as) ≤ overlaps (possible t) as
        overlaps-enough []       _        = tt
        overlaps-enough (a ∷ as) (f , h) = +-mono (pairs (cuts x as)) (overlaps (possible t) as) (with-each (cuts x as) (meet (at xs (fst a)) (at xs x))) (with-all (possible t) a as)
          (overlaps-enough as h) (each-enough a as f h)

        cut-common : (as : List (Near n)) → All Fine as → (v : A) → Some (cuts x as) v → Some (members ps) v × Shows (at xs x) v
        cut-common ((a , _) ∷ as) (_ , h)       v (inl p) = cut-common as h v p
        cut-common ((a , _) ∷ as) ((_ , g) , _) v (inr p) = let q , r = out (at xs a) (at xs x) v p in g v q , r

        cuts-fit : (as : List (Near n)) → All Fine as → size (fst (union (cuts x as))) ≤ K
        cuts-fit as h = no-longer (fst U) (fst S) (fst (snd U)) λ v i → snd (snd (snd S) v) (cut-common as h v (fst (snd (snd U) v) i))
          where
          U = union (cuts x as)
          S = shared (members ps) (at xs x)

      gain-fits : (as : List (Near n)) → All Fine as → gain (possible t) as ≤ K
      gain-fits as h = difference-least (lows as) (overlaps (possible t) as) K
        (≤-trans (lows as) (singles (cuts x as)) (overlaps (possible t) as + K) (lows-fit as h)
          (≤-trans (singles (cuts x as)) (size (fst U) + pairs (cuts x as)) (overlaps (possible t) as + K) (lower (cuts x as) (fst U) (snd U))
            (subst (_≤ overlaps (possible t) as + K) (+-comm (pairs (cuts x as)) (size (fst U)))
              (+-mono (pairs (cuts x as)) (overlaps (possible t) as) (size (fst U)) K (overlaps-enough as h) (cuts-fit as h)))))
        where U = union (cuts x as)

      most-fits : (which : Choice n) → most-shared which t ps x ≤ common ps x
      most-fits which = many-least t (kept bs as) (discount-of t as) K (Two.discount-fits xs t s ps x) (gain-fits (kept bs as) (all-kept Fine bs as (all-near Fine t ps x λ i → refl , earlier-shows ps i)))
        where
        as = near t ps x
        bs = which (possible t) as

    private
      -- One member more, whatever is taken off for it
      next-member : {m : Nat} (ps : Family (Var n) m) (x : Var n) (us : List A) → Listing d (Some {suc m} (members ps , at xs x)) us → (e : Nat) →
                    size us + (e + common ps x) ≡ (size (fst (union (members ps))) + e) + number (at xs x)
      next-member ps x us U e = trans (arrange (u ∷ e ∷ k ∷ []) (# 0 ⊕ (# 1 ⊕ # 2)) (# 1 ⊕ (# 0 ⊕ # 2)) refl)
          (trans (cong (e +_) (one-step (members ps) (at xs x) us U)) (arrange (v ∷ e ∷ z ∷ []) (# 1 ⊕ (# 0 ⊕ # 2)) ((# 0 ⊕ # 1) ⊕ # 2) refl))
        where
        u = size us
        k = common ps x
        v = size (fst (union (members ps)))
        z = number (at xs x)

    -- union + what is taken off ≤ all members
    savings-fit : (which : Choice n) (t : Ledger n) → Sound xs t → {m : Nat} (ps : Family (Var n) m) (us : List A) → Listing d (Some (members ps)) us →
                  size us + savings-with which t ps ≤ singles (members ps)
    savings-fit which t s {zero}  _        us U = subst (λ k → k + 0 ≤ 0) (sym (no-members us U)) tt
    savings-fit which t s {suc m} (ps , x) us U =
      ≤-trans (size us + (E + most-shared which t ps x)) (size us + (E + K)) (singles (members ps) + number (at xs x))
        (+-mono (size us) (size us) (E + most-shared which t ps x) (E + K) (≤-refl (size us)) (+-mono E E (most-shared which t ps x) K (≤-refl E) (most-fits t s ps x which)))
        (subst (_≤ singles (members ps) + number (at xs x)) (sym (next-member ps x us U E))
          (+-mono (size V + E) (singles (members ps)) (number (at xs x)) (number (at xs x)) (savings-fit which t s ps V (snd (union (members ps)))) (≤-refl (number (at xs x)))))
      where
      E = savings-with which t ps
      K = common ps x
      V = fst (union (members ps))

    private
      same-family : {n : Nat} (xs ys : Family Y n) → ((i : Var n) → at xs i ≡ at ys i) → xs ≡ ys
      same-family {n = zero}  _        _        h = refl
      same-family {n = suc n} (xs , x) (ys , y) h = joined (same-family xs ys (λ i → h (inr i))) (h (inl tt))
        where
        joined : {xs ys : Family _ n} {x y : _} → xs ≡ ys → x ≡ y → (xs , x) ≡ (ys , y)
        joined refl refl = refl

      all-singles : {n : Nat} (xs : Family X n) → parts (each number xs) ≡ singles xs
      all-singles {zero}  _        = refl
      all-singles {suc n} (xs , x) = cong (_+ number x) (all-singles xs)

      member-of : (P : Plan 0 n) (v : Var (0 ⊹ n)) → at (members (in-order P (everyone n))) v ≡ at xs (name P v)
      member-of P v = at-each (at xs) (in-order P (everyone n)) v

      in-any-order : (P : Plan 0 n) (us : List A) → Listing d (Some xs) us → Listing d (Some (members (in-order P (everyone n)))) us
      in-any-order P us = listing-as d us λ a →
          (λ s → let i , p = fst (some-at xs a) s in snd (some-at (members ps) a) (position P i , subst (λ x → Shows x a) (sym (trans (member-of P (position P i)) (cong (at xs) (name-position P i)))) p))
        , (λ s → let v , p = fst (some-at (members ps) a) s in snd (some-at xs a) (name P v , subst (λ x → Shows x a) (member-of P v) p))
        where ps = in-order P (everyone n)

      all-parts : (P : Plan 0 n) → singles (members (in-order P (everyone n))) ≡ parts N
      all-parts P = trans (cong singles (same-family (members (in-order P (everyone n))) (in-order P xs) λ v → trans (member-of P v) (sym (at-in-order P xs v))))
        (trans (singles-in-order meet number P xs) (sym (all-singles xs)))

    --------------------------------------------------------------------
    -- 6. Both limits are safe, for every choice, every sound ledger and every plan.

    many-enclosed : (which : Choice n) (t : Ledger n) → Sound xs t → (P : Plan 0 n) (us : List A) → Listing d (Some xs) us →
                    (lowest (many-limits which N t P) ≤ size us) × (size us ≤ highest (many-limits which N t P))
    many-enclosed which t s P us U = fst (Old.enclosed xs t (fst s) P us U)
      , room (size us) (savings-with which t ps) (parts N) (subst (size us + savings-with which t ps ≤_) (all-parts P) (savings-fit which t s ps us (in-any-order P us U)))
      where ps = in-order P (everyone n)

    -- Any questions at all, from the start
    after-questions : (which : Choice n) (qs : List (Question n)) (P : Plan 0 n) (us : List A) → Listing d (Some xs) us →
                      let k = many-limits which N (Two.all-solved xs qs (fresh N)) P in (lowest k ≤ size us) × (size us ≤ highest k)
    after-questions which qs = many-enclosed which (Two.all-solved xs qs (fresh N)) (Two.all-sound xs qs (fresh N) (Two.fresh-sound xs))

    --------------------------------------------------------------------
    -- 7. When all earlier members give the number

    -- No three earlier members show it together with x.
    Twice : {m : Nat} → Family (Var n) m → Var n → A → Set
    Twice {m} ps x v = (i j k : Var m) → Later i j → Later j k → Shows (at xs (at ps i)) v → Shows (at xs (at ps j)) v → Shows (at xs (at ps k)) v → Shows (at xs x) v → ⊥

    Thrice : {m : Nat} → Family (Var n) m → A → Set
    Thrice {zero}  _        v = ⊤
    Thrice {suc m} (ps , x) v = Thrice ps v × Twice ps x v

    private
      module _ (t : Ledger n) (x : Var n) where

        Pairs-known : {m : Nat} → Family (Var n) m → Set
        Pairs-known {m} ps = (i : Var m) → low (look t (at ps i) x) ≡ of-pair (at ps i) x

        Triples-known : {m : Nat} → Family (Var n) m → Set
        Triples-known {m} ps = (i j : Var m) → Later i j → possible t (at ps i , look t (at ps i) x) (at ps j , look t (at ps j) x) ≤ of-triple (at ps i) (at ps j) x

        near-lows : {m : Nat} (ps : Family (Var n) m) → Pairs-known ps → singles (cuts x (near t ps x)) ≡ lows (near t ps x)
        near-lows {zero}  _        p = refl
        near-lows {suc m} (ps , a) p with low (look t a x) in e
        ... | zero  = near-lows ps (λ i → p (inr i))
        ... | suc k = sums (near-lows ps (λ i → p (inr i))) (sym (trans e (sym (trans (sym (p (inl tt))) e))) )

        near-each : {m : Nat} (ps : Family (Var n) m) (a : Var n) → ((j : Var m) → possible t (a , look t a x) (at ps j , look t (at ps j) x) ≤ of-triple a (at ps j) x) →
                    with-all (possible t) (a , look t a x) (near t ps x) ≤ with-each (cuts x (near t ps x)) (meet (at xs a) (at xs x))
        near-each {zero}  _        a q = tt
        near-each {suc m} (ps , b) a q with low (look t b x)
        ... | zero  = near-each ps a (λ j → q (inr j))
        ... | suc _ = +-mono (with-all (possible t) (a , look t a x) (near t ps x)) (with-each (cuts x (near t ps x)) (meet (at xs a) (at xs x)))
          (possible t (a , look t a x) (b , look t b x)) (number (meet (meet (at xs b) (at xs x)) (meet (at xs a) (at xs x))))
          (near-each ps a (λ j → q (inr j))) (subst (possible t (a , look t a x) (b , look t b x) ≤_) (sym (two-cuts a b x)) (q (inl tt)))

        near-overlaps : {m : Nat} (ps : Family (Var n) m) → Triples-known ps → overlaps (possible t) (near t ps x) ≤ pairs (cuts x (near t ps x))
        near-overlaps {zero}  _        q = tt
        near-overlaps {suc m} (ps , a) q with low (look t a x)
        ... | zero  = near-overlaps ps (λ i j → q (inr i) (inr j))
        ... | suc _ = +-mono (overlaps (possible t) (near t ps x)) (pairs (cuts x (near t ps x))) (with-all (possible t) (a , look t a x) (near t ps x)) (with-each (cuts x (near t ps x)) (meet (at xs a) (at xs x)))
          (near-overlaps ps (λ i j → q (inr i) (inr j))) (near-each ps a (λ j → q (inl tt) (inr j) tt))

        -- Those left out have nothing in common with x.
        near-holds : {m : Nat} (ps : Family (Var n) m) → Pairs-known ps → (v : A) (i : Var m) → Shows (at xs (at ps i)) v → Shows (at xs x) v → Some (cuts x (near t ps x)) v
        near-holds {suc m} (ps , a) p v (inl _) r z with low (look t a x) in e
        ... | zero  = ⊥-elim (size-empty d (fst L) (trans (counted (meet (at xs a) (at xs x))) (trans (sym (p (inl tt))) e)) v (snd (snd (snd L) v) (into (at xs a) (at xs x) v r z)))
          where L = listed (meet (at xs a) (at xs x))
        ... | suc _ = inr (into (at xs a) (at xs x) v r z)
        near-holds {suc m} (ps , a) p v (inr i) r z with low (look t a x)
        ... | zero  = near-holds ps (λ i → p (inr i)) v i r z
        ... | suc _ = inl (near-holds ps (λ i → p (inr i)) v i r z)

        near-from : {m : Nat} (ps : Family (Var n) m) (v : A) → Some (cuts x (near t ps x)) v → Σ (Var m) λ i → Shows (at xs (at ps i)) v
        near-from {suc m} (ps , a) v r with low (look t a x)
        ... | zero  = let i , q = near-from ps v r in inr i , q
        near-from {suc m} (ps , a) v (inl r) | suc _ = let i , q = near-from ps v r in inr i , q
        near-from {suc m} (ps , a) v (inr r) | suc _ = inl tt , fst (out (at xs a) (at xs x) v r)

        near-lone : {m : Nat} (ps : Family (Var n) m) (y : X) (v : A) → ((j k : Var m) → Later j k → Shows (at xs (at ps j)) v → Shows (at xs (at ps k)) v → Shows y v → ⊥) → Lone (cuts x (near t ps x)) y v
        near-lone {zero}  _        y v h = tt
        near-lone {suc m} (ps , b) y v h with low (look t b x)
        ... | zero  = near-lone ps y v (λ j k → h (inr j) (inr k))
        ... | suc _ = near-lone ps y v (λ j k → h (inr j) (inr k)) , λ s r q → let k , w = near-from ps v s in h (inl tt) (inr k) tt (fst (out (at xs b) (at xs x) v r)) w q

        near-rare : {m : Nat} (ps : Family (Var n) m) (v : A) → Twice ps x v → Rare (cuts x (near t ps x)) v
        near-rare {zero}  _        v h = tt
        near-rare {suc m} (ps , a) v h with low (look t a x)
        ... | zero  = near-rare ps v (λ i j k → h (inr i) (inr j) (inr k))
        ... | suc _ = near-rare ps v (λ i j k → h (inr i) (inr j) (inr k))
                    , near-lone ps (meet (at xs a) (at xs x)) v λ j k l r w s → let q , z = out (at xs a) (at xs x) v s in h (inl tt) (inr j) (inr k) tt l q r w z

        all-taken : {m : Nat} (ps : Family (Var n) m) → Pairs-known ps → Triples-known ps → ((v : A) → Twice ps x v) → common ps x ≤ most-shared all-earlier t ps x
        all-taken ps p q h = subst (λ cs → K ≤ with-many t cs (discount-of t as)) (sym (kept-all (possible t) as))
            (≤-trans K (gain (possible t) as) (with-many t as (discount-of t as))
              (room K (overlaps (possible t) as) (lows as) (subst (K + overlaps (possible t) as ≤_) (trans (sym (lower-reached (cuts x as) (fst U) (snd U) λ v → near-rare ps v (h v))) (near-lows ps p))
                (+-mono K (size (fst U)) (overlaps (possible t) as) (pairs (cuts x as)) held (near-overlaps ps q))))
              (many-has t as (discount-of t as)))
          where
          K = common ps x
          as = near t ps x
          U = union (cuts x as)
          S = shared (members ps) (at xs x)
          held : K ≤ size (fst U)
          held = no-longer (fst S) (fst U) (fst (snd S)) λ v i → let s , z = fst (snd (snd S) v) i ; k , r = some-earlier ps v s in snd (snd (snd U) v) (near-holds ps p v k r z)

    savings-all : (t : Ledger n) → Sound xs t → {m : Nat} (ps : Family (Var n) m) (us : List A) → Listing d (Some (members ps)) us → Two.Known xs t ps → ((v : A) → Thrice ps v) →
                  size us + savings-with all-earlier t ps ≡ singles (members ps)
    savings-all t s {zero}  _        us U _           _ = trans (+-zero (size us)) (no-members us U)
    savings-all t s {suc m} (ps , x) us U (k , p , q) h =
      trans (cong (λ e → size us + (savings-with all-earlier t ps + e)) (both-ways (most-shared all-earlier t ps x) (common ps x) (most-fits t s ps x all-earlier) (all-taken t x ps p q (λ v → snd (h v)))))
        (trans (next-member ps x us U (savings-with all-earlier t ps)) (cong (_+ number (at xs x)) (savings-all t s ps (fst (union (members ps))) (snd (union (members ps))) k (λ v → fst (h v)))))

    exactly-the-number : (t : Ledger n) → Sound xs t → (P : Plan 0 n) (us : List A) → Listing d (Some xs) us → Two.Known xs t (in-order P (everyone n)) → ((v : A) → Thrice (in-order P (everyone n)) v) →
                         highest (many-limits all-earlier N t P) ≡ size us
    exactly-the-number t s P us U k h = subst (λ all → (all - E) ≡ size us) (trans (savings-all t s ps us (in-any-order P us U) k h) (all-parts P)) (take-off (size us) E)
      where
      ps = in-order P (everyone n)
      E = savings-with all-earlier t ps
      take-off : (u e : Nat) → ((u + e) - e) ≡ u
      take-off u zero    = +-zero u
      take-off u (suc e) = trans (cong (_- suc e) (+-suc u e)) (take-off u e)

    --------------------------------------------------------------------
    -- 8. The condition without a plan: no four different members show the same thing.

    AtMostThree : A → Set
    AtMostThree v = (i j k l : Var n) → (i ≡ j → ⊥) → (i ≡ k → ⊥) → (i ≡ l → ⊥) → (j ≡ k → ⊥) → (j ≡ l → ⊥) → (k ≡ l → ⊥)
                  → Shows (at xs i) v → Shows (at xs j) v → Shows (at xs k) v → Shows (at xs l) v → ⊥

    private
      later-apart : {m : Nat} (i j : Var m) → Later i j → i ≡ j → ⊥
      later-apart {suc m} (inl _) (inl _) ()
      later-apart {suc m} (inl _) (inr _) l ()
      later-apart {suc m} (inr _) (inl _) ()
      later-apart {suc m} (inr i) (inr j) l e = later-apart i j l (just-same e)
        where
        just-same : {i j : Var m} → _≡_ {A = Var (suc m)} (inr i) (inr j) → i ≡ j
        just-same {i} = cong λ { (inr k) → k ; (inl _) → i }

      later-on : {m : Nat} (i j k : Var m) → Later i j → Later j k → Later i k
      later-on {suc m} (inl _) (inl _) _       () _
      later-on {suc m} (inl _) (inr _) (inl _) _ ()
      later-on {suc m} (inl _) (inr _) (inr _) _ _ = tt
      later-on {suc m} (inr _) (inl _) _       () _
      later-on {suc m} (inr _) (inr _) (inl _) _ ()
      later-on {suc m} (inr i) (inr j) (inr k) p q = later-on i j k p q

      -- No name occurs twice.
      Apart : {m : Nat} → Family (Var n) m → Set
      Apart {m} ps = (i j : Var m) → Later i j → at ps i ≡ at ps j → ⊥

      plan-apart : (P : Plan 0 n) → Apart (in-order P (everyone n))
      plan-apart P i j l e = later-apart i j l (trans (sym (position-name P i)) (trans (cong (position P) e) (position-name P j)))

      thrice-along : (v : A) → AtMostThree v → {m : Nat} (ps : Family (Var n) m) → Apart ps → Thrice ps v
      thrice-along v h {zero}  _        a = tt
      thrice-along v h {suc m} (ps , x) a = thrice-along v h ps (λ i j → a (inr i) (inr j)) , λ i j k p q r s w z →
        h x (at ps i) (at ps j) (at ps k) (a (inl tt) (inr i) tt) (a (inl tt) (inr j) tt) (a (inl tt) (inr k) tt)
          (a (inr i) (inr j) p) (a (inr i) (inr k) (later-on i j k p q)) (a (inr j) (inr k) q) z r s w

    exact-after : (qs : List (Question n)) (P : Plan 0 n) (us : List A) → Listing d (Some xs) us → Two.All-asked xs qs (in-order P (everyone n)) → ((v : A) → AtMostThree v) →
                  highest (many-limits all-earlier N (Two.all-solved xs qs (fresh N)) P) ≡ size us
    exact-after qs P us U k h = exactly-the-number (Two.all-solved xs qs (fresh N)) (Two.all-sound xs qs (fresh N) (Two.fresh-sound xs)) P us U
      (Two.asked-known xs qs (fresh N) (in-order P (everyone n)) k) λ v → thrice-along v (h v) (in-order P (everyone n)) (plan-apart P)

    -- So those that gain give it as well.
    gaining-exact : (qs : List (Question n)) (P : Plan 0 n) (us : List A) → Listing d (Some xs) us → Two.All-asked xs qs (in-order P (everyone n)) → ((v : A) → AtMostThree v) →
                    highest (many-limits if-gaining N (Two.all-solved xs qs (fresh N)) P) ≡ size us
    gaining-exact qs P us U k h = both-ways (highest (many-limits if-gaining N t P)) (size us)
        (subst (upper-with if-gaining N t P ≤_) (exact-after qs P us U k h) (gaining-no-higher t N P)) (snd (after-questions if-gaining qs P us U))
      where t = Two.all-solved xs qs (fresh N)

    --------------------------------------------------------------------
    -- 9. The program. What it does with its ledger is to solve questions, and it pays for each.

    private
      all-solved-++ : (qs rs : List (Question n)) (t : Ledger n) → Two.all-solved xs (qs ++ rs) t ≡ Two.all-solved xs rs (Two.all-solved xs qs t)
      all-solved-++ []       rs t = refl
      all-solved-++ (q ∷ qs) rs t = all-solved-++ qs rs (solved t q)

      paid-++ : (qs rs : List (Question n)) (a b c : Nat) → size qs + b ≡ a → size rs + c ≡ b → size (qs ++ rs) + c ≡ a
      paid-++ []       rs a b c p q = trans q p
      paid-++ (_ ∷ qs) rs zero    b c () q
      paid-++ (_ ∷ qs) rs (suc a) b c p q = cong suc (paid-++ qs rs a b c (cong (_- 1) p) q)

      on-and-on : (s s′ s″ : State n) → Reaches xs s s′ → Reaches xs s′ s″ → Reaches xs s s″
      on-and-on s s′ s″ (qs , e , p) (rs , f , q) = (qs ++ rs) , trans f (trans (cong (Two.all-solved xs rs) e) (sym (all-solved-++ qs rs (ledger s)))) , paid-++ qs rs (left s) (left s′) (left s″) p q

    open Solve meet number xs N using (run-of ; reached ; known ; Run ; spend ; narrower)
    open Both meet number xs N using (final) renaming (solve to with-two)

    Within : Limits → Limits → Set
    Within k k′ = (lowest k′ ≤ lowest k) × (highest k ≤ highest k′)

    module _ (which : Choice n) where
      open Many which meet number xs N using (finish ; solve ; ended ; unspent)

      private
        -- The two limits before anything more is solved
        first-limits : Run → Limits
        first-limits (run-of s k) = from-to (lowest k) (smaller (highest k) (upper-with which N (ledger s) (planned (ledger s))))

        first-within : (r : Run) → Within (first-limits r) (known r)
        first-within (run-of s k) = ≤-refl (lowest k) , fst (smaller-fits (highest k) u (smaller (highest k) u) (≤-refl (smaller (highest k) u)))
          where u = upper-with which N (ledger s) (planned (ledger s))

        narrower-within : (k k′ : Limits) → Within (narrower k k′) k
        narrower-within k k′ = larger-first (lowest k) (lowest k′) , fst (smaller-fits (highest k) (highest k′) (smaller (highest k) (highest k′)) (≤-refl (smaller (highest k) (highest k′))))

        within-trans : (k k′ k″ : Limits) → Within k k′ → Within k′ k″ → Within k k″
        within-trans k k′ k″ (p , q) (p′ , q′) = ≤-trans (lowest k″) (lowest k′) (lowest k) p′ p , ≤-trans (highest k) (highest k′) (highest k″) q q′

      finish-reaches : (r : Run) → Reaches xs (reached r) (reached (finish r))
      finish-reaches r@(run-of s k) with highest k ≤ᵇ lowest k
      ... | true  = [] , refl , refl
      ... | false with highest (first-limits r) ≤ᵇ lowest (first-limits r)
      ... | true  = [] , refl , refl
      ... | false with asked-for which N (ledger s) (in-order (planned (ledger s)) (everyone n)) []
      ... | []     = [] , refl , refl
      ... | q ∷ qs = Old.asked xs (q ∷ qs) s , Old.spend-is xs (q ∷ qs) s , Old.paid xs (q ∷ qs) s

      -- Never more than was allowed, and CA31D's way has what it would have alone
      solve-reaches : (allowed : Nat) → Reaches xs (state allowed (fresh N)) (reached (ended (solve allowed)))
      solve-reaches allowed = on-and-on (state allowed (fresh N)) (reached r) (reached (finish r)) (Two.solve-reaches xs allowed) (finish-reaches r)
        where r = final (with-two allowed)

      unspent-is : (allowed : Nat) → unspent (solve allowed) ≡ left (reached (final (with-two allowed)))
      unspent-is allowed = refl

      -- The limits are never worse than CA31D's with the same allowance.
      finish-within : (r : Run) → Within (known (finish r)) (known r)
      finish-within r@(run-of s k) with highest k ≤ᵇ lowest k
      ... | true  = ≤-refl (lowest k) , ≤-refl (highest k)
      ... | false with highest (first-limits r) ≤ᵇ lowest (first-limits r)
      ... | true  = first-within r
      ... | false with asked-for which N (ledger s) (in-order (planned (ledger s)) (everyone n)) []
      ... | []     = first-within r
      ... | q ∷ qs = within-trans (narrower (first-limits r) k₂) (first-limits r) k (narrower-within (first-limits r) k₂) (first-within r)
        where k₂ = many-limits which N (ledger (spend (q ∷ qs) s)) (planned (ledger s))

      solve-within : (allowed : Nat) → Within (known (ended (solve allowed))) (known (final (with-two allowed)))
      solve-within allowed = finish-within (final (with-two allowed))

      module _ (us : List A) (U : Listing d (Some xs) us) where

        Around : Limits → Set
        Around k = (lowest k ≤ size us) × (size us ≤ highest k)

        private
          first-around : (r : Run) → Sound xs (ledger (reached r)) → Around (known r) → Around (first-limits r)
          first-around (run-of s k) h (l , u) = l , smaller-greatest (highest k) (upper-with which N (ledger s) (planned (ledger s))) (size us) u (snd (many-enclosed which (ledger s) h (planned (ledger s)) us U))

          narrower-around : (k k′ : Limits) → Around k → Around k′ → Around (narrower k k′)
          narrower-around k k′ (l , u) (l′ , u′) = larger-least (lowest k) (lowest k′) (size us) l l′ , smaller-greatest (highest k) (highest k′) (size us) u u′

          reached-sound : (s s′ : State n) → Reaches xs s s′ → Sound xs (ledger s) → Sound xs (ledger s′)
          reached-sound s s′ (qs , e , _) h = subst (Sound xs) (sym e) (Two.all-sound xs qs (ledger s) h)

        finish-around : (r : Run) → Sound xs (ledger (reached r)) → Around (known r) → Around (known (finish r))
        finish-around r@(run-of s k) h g with highest k ≤ᵇ lowest k
        ... | true  = g
        ... | false with highest (first-limits r) ≤ᵇ lowest (first-limits r)
        ... | true  = first-around r h g
        ... | false with asked-for which N (ledger s) (in-order (planned (ledger s)) (everyone n)) []
        ... | []     = first-around r h g
        ... | q ∷ qs = narrower-around (first-limits r) (many-limits which N (ledger s′) P) (first-around r h g)
            (many-enclosed which (ledger s′) (reached-sound s s′ (Old.asked xs (q ∷ qs) s , Old.spend-is xs (q ∷ qs) s , Old.paid xs (q ∷ qs) s) h) P us U)
          where
          P = planned (ledger s)
          s′ = spend (q ∷ qs) s

        solve-around : (allowed : Nat) → Around (known (ended (solve allowed)))
        solve-around allowed = finish-around r (reached-sound (state allowed (fresh N)) (reached r) (Two.solve-reaches xs allowed) (Two.fresh-sound xs)) (Two.solve-around xs us U allowed)
          where r = final (with-two allowed)

------------------------------------------------------------------------
-- CA27F's blocks

module OfBlocks {j : Nat} = Upper (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right

module _ {j n : Nat} (as : Family (Block j) n) (us : List (Val j)) (U : Lists (D.Some as) us) where

  -- Whatever is chosen, and however many solves are allowed
  union-within : (which : Choice n) (allowed : Nat) → (lowest (Blocks.tighter which allowed as) ≤ size us) × (size us ≤ highest (Blocks.tighter which allowed as))
  union-within which = OfBlocks.solve-around as which us U

  -- If no tuple is in four blocks, with the questions of the plan among those solved: the number
  three-each-exact : ((v : Val j) → OfBlocks.AtMostThree as v) → (qs : List (Question n)) (P : Plan 0 n) →
                     CA31D.Right.OfBlocks.All-asked as qs (in-order P (everyone n)) →
                     highest (many-limits all-earlier (each tuples as) (CA31D.Right.OfBlocks.all-solved as qs (fresh (each tuples as))) P) ≡ size us
  three-each-exact h qs P k = OfBlocks.exact-after as qs P us U k h

  gaining-each-exact : ((v : Val j) → OfBlocks.AtMostThree as v) → (qs : List (Question n)) (P : Plan 0 n) →
                       CA31D.Right.OfBlocks.All-asked as qs (in-order P (everyone n)) →
                       highest (many-limits if-gaining (each tuples as) (CA31D.Right.OfBlocks.all-solved as qs (fresh (each tuples as))) P) ≡ size us
  gaining-each-exact h qs P k = OfBlocks.gaining-exact as qs P us U k h

never-worse : {j n : Nat} (as : Family (Block j) n) (which : Choice n) (allowed : Nat) →
              let k = Blocks.tighter which allowed as ; k′ = CA31D.Two.Blocks.tighter allowed as in (lowest k′ ≤ lowest k) × (highest k ≤ highest k′)
never-worse as which allowed = OfBlocks.solve-within as which allowed
