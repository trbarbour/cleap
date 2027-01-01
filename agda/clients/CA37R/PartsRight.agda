{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37R, the direct count region by region, for all blocks, every sound ledger and safe limits.
--
-- * The number of the union is between the limits after any budgets (`direct-safe`).
-- * With a budget for what all regions can still need, both limits are the number (`direct-ends`). At the beginning that is at most one solve for
--   each choice of two or more members of an open region (`needed-at-first`). No choice goes across two regions.
-- * No more is paid than the budget (`not-more`), and it is paid only if the limits don't meet (`nothing-if-met`).
-- * The limits are never wider than before (`direct-within`).
module CA37R.PartsRight where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; smaller ; smaller-greatest ; difference-least ; test-true)
open import CA13H.Language using (Val ; Var)
open import CA15C.Finite using (size ; val-discrete)
open import CA23F.Numbers using (+-zero ; +-suc ; +-comm ; +-assoc ; ≤-refl ; ≤-trans ; ≤-more ; ≤-plus ; ≤-same)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family ; at)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Ledger ; Limits ; from-to ; lowest ; highest ; larger)
open import CA31E.Resume using (meets)
open import CA31R.Client using (narrower)
open import CA32D.Many using (Choice)
open import CA35F.Solved using (solve-block)
open import CA36D.Client using (each-region)
open import CA36D.Regions using (regions ; as-family ; plus ; limits-in)
open import CA36D.Right using (module Around)
open import CA36R.Right using (module For)
open import CA37G.OfBlocks using (around ; counted-right)
open import CA37G.Packed using (State ; Work ; done ; still ; work ; low ; high ; paid ; empty ; started ; turn ; turns ; go ; next ; step ; meet-blocks ; members ; with-one ; counted ; solved-one ; choices)
open import CA37G.Turns using (need ; enough ; Finished ; next-need ; step-need ; choices-more)
open import CA37R.Apart using (module Add)
open import CA37R.Parts

private variable
  j n : Nat

------------------------------------------------------------------------
-- 1. Numbers

private
  add-≤ : {a b c d : Nat} → a ≤ b → c ≤ d → a + c ≤ b + d
  add-≤ {a} {b} {c} {d} = ≤-plus a b c d

  difference-most : (u b t : Nat) → u + b ≤ t → u ≤ t - b
  difference-most u zero    t       l = subst (_≤ t) (+-zero u) l
  difference-most u (suc b) zero    l = ⊥-elim (subst (_≤ 0) (+-suc u b) l)
  difference-most u (suc b) (suc t) l = difference-most u b t (subst (_≤ suc t) (+-suc u b) l)

  is-below : (a b : Nat) → (a ≤ᵇ b) ≡ true → a ≤ b
  is-below zero    b       _ = tt
  is-below (suc a) zero    ()
  is-below (suc a) (suc b) e = is-below a b e

  equal-if : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
  equal-if zero    zero    _ _ = refl
  equal-if zero    (suc b) _ ()
  equal-if (suc a) zero    () _
  equal-if (suc a) (suc b) p q = cong suc (equal-if a b p q)

  larger-least : (a b z : Nat) → a ≤ z → b ≤ z → larger a b ≤ z
  larger-least a b z p q = by (a ≤ᵇ b)
    where
    by : (c : Bool) → choose c b a ≤ z
    by true  = q
    by false = p

  larger-has : (a b : Nat) → (a ≤ larger a b) × (b ≤ larger a b)
  larger-has a b = by (a ≤ᵇ b) refl
    where
    other : (a b : Nat) → (a ≤ᵇ b) ≡ false → b ≤ a
    other a       zero    _ = tt
    other zero    (suc b) ()
    other (suc a) (suc b) e = other a b e
    by : (c : Bool) → (a ≤ᵇ b) ≡ c → (a ≤ choose c b a) × (b ≤ choose c b a)
    by true  e = is-below a b e , ≤-refl b
    by false e = ≤-refl a , other a b e

  smaller-has : (a b : Nat) → (smaller a b ≤ a) × (smaller a b ≤ b)
  smaller-has a b = by (a ≤ᵇ b) refl
    where
    other : (a b : Nat) → (a ≤ᵇ b) ≡ false → b ≤ a
    other a       zero    _ = tt
    other zero    (suc b) ()
    other (suc a) (suc b) e = other a b e
    by : (c : Bool) → (a ≤ᵇ b) ≡ c → (choose c a b ≤ a) × (choose c a b ≤ b)
    by true  e = ≤-refl a , is-below a b e
    by false e = other a b e , ≤-refl b

Inside : Limits → Nat → Set
Inside k u = (lowest k ≤ u) × (u ≤ highest k)

private
  both-inside : (k l : Limits) (u : Nat) → Inside k u → Inside l u → Inside (narrower k l) u
  both-inside (from-to a b) (from-to c d) u (p , q) (r , s) = larger-least a c u p r , smaller-greatest b d u q s

  sum-inside : (k l : Limits) (u v : Nat) → Inside k u → Inside l v → Inside (plus k l) (u + v)
  sum-inside k l u v (p , q) (r , s) = add-≤ {lowest k} {u} {lowest l} {v} p r , add-≤ {u} {highest k} {v} {highest l} q s

  left-inside : (w o k : Limits) (u v : Nat) → Inside w (u + v) → Inside o v → Inside k u → Inside (left-by w o k) u
  left-inside w o k u v (a , b) (c , e) (p , q) =
      larger-least (lowest k) (lowest w - highest o) u p (difference-least (lowest w) (highest o) u
        (≤-trans (lowest w) (u + v) (highest o + u) a (subst (_≤ highest o + u) (+-comm v u) (add-≤ {v} {highest o} {u} {u} e (≤-refl u)))))
    , smaller-greatest (highest k) (highest w - lowest o) u q (difference-most u (lowest o) (highest w)
        (≤-trans (u + lowest o) (u + v) (highest w) (add-≤ {u} {u} {lowest o} {v} (≤-refl u) c) b))

  if-met : (k : Limits) (u : Nat) → Inside k u → meets k ≡ true → (lowest k ≡ u) × (highest k ≡ u)
  if-met k u (p , q) e = equal-if (lowest k) u p (≤-trans u (highest k) (lowest k) q m) , equal-if (highest k) u (≤-trans (highest k) (lowest k) u m p) q
    where m = is-below (highest k) (lowest k) e

------------------------------------------------------------------------
-- 2. What one turn of a direct count pays

pays-at-most : (g : Nat) (W : Work {j}) (l h p e : Nat) → paid (go g W l h p e) ≤ need meet-blocks W + p
pays-at-most zero    W         l h p e = subst (p ≤_) (+-comm p (need meet-blocks W)) (≤-more p (need meet-blocks W))
pays-at-most (suc g) (done s)  l h p e = ≤-refl p
pays-at-most (suc g) (still W) l h p e with step W | step-need meet-blocks W
... | solved-one x V | m = ≤-trans (paid (go g V l h (suc p) (x + e))) (need meet-blocks V + suc p) (need meet-blocks (still W) + p) (pays-at-most g V l h (suc p) (x + e))
  (subst (_≤ need meet-blocks (still W) + p) (sym (+-suc (need meet-blocks V) p)) (add-≤ {suc (need meet-blocks V)} {need meet-blocks (still W)} {p} {p} m (≤-refl p)))

pays-no-more : (g : Nat) (W : Work {j}) (l h p e : Nat) → paid (go g W l h p e) ≤ g + p
pays-no-more zero    W         l h p e = ≤-refl p
pays-no-more (suc g) (done s)  l h p e = subst (p ≤_) (+-comm p (suc g)) (≤-more p (suc g))
pays-no-more (suc g) (still W) l h p e with step W
... | solved-one x V = subst (paid (go g V l h (suc p) (x + e)) ≤_) (+-suc g p) (pays-no-more g V l h (suc p) (x + e))

------------------------------------------------------------------------
-- 3. One region

private
  after-one : (bs : List Nat) (b : Nat) (S : State {j}) → turns (bs ++ (b ∷ [])) S ≡ turn b (turns bs S)
  after-one []       b S = refl
  after-one (c ∷ bs) b S = after-one bs b (turn c S)

  size-with : {A : Set} (m : Maybe A) (ms : List A) → size (with-one m ms) ≤ suc (size ms)
  size-with nothing  ms = subst (size ms ≤_) (+-comm (size ms) 1) (≤-more (size ms) 1)
  size-with (just _) ms = ≤-refl (size ms)

  not-more-members : (as : Family (Block j) n) → size (members as) ≤ n
  not-more-members {n = zero}  _        = tt
  not-more-members {n = suc n} (as , a) = ≤-trans (size (with-one (counted (solve-block a)) (members as))) (suc (size (members as))) (suc n) (size-with (counted (solve-block a)) (members as)) (not-more-members as)

  choices-up : (k m : Nat) → k ≤ m → choices {j} k ≤ choices {j} m
  choices-up {j} k m l = subst (λ x → choices {j} k ≤ choices {j} x) (covers k m l) (choices-more {Block j} meet-blocks (m - k) k)
    where
    covers : (k m : Nat) → k ≤ m → (m - k) + k ≡ m
    covers zero    m       _ = +-zero m
    covers (suc k) zero    ()
    covers (suc k) (suc m) l = trans (+-suc (m - k) k) (cong suc (covers k m l))

  is-done : (W : Work {j}) → Finished meet-blocks W → Σ Nat λ s → W ≡ done s
  is-done (done s)  _ = s , refl
  is-done (still _) ()

-- A direct count of these blocks that has begun from safe limits and had some budgets
record Begun (bs : Family (Block j) n) (u : Nat) (S : State {j}) : Set where
  field
    from   : Limits
    safe   : Inside from u
    before : List Nat
    is     : S ≡ turns before (started (lowest from) (highest from) bs)

Good-part : Family (Block j) n → Nat → Part j → Set
Good-part bs u (shut k)  = Inside k u × (meets k ≡ true)
Good-part bs u (going S) = Begun bs u S

module _ {j n : Nat} (bs : Family (Block j) n) (us : List (Val j)) (U : Lists (D.Some bs) us) where

  part-inside : (p : Part j) → Good-part bs (size us) p → Inside (limits-of p) (size us)
  part-inside (shut k)  h = fst h
  part-inside (going S) h = subst (λ S → (low S ≤ size us) × (size us ≤ high S)) (sym (Begun.is h))
    (around bs us U (lowest (Begun.from h)) (highest (Begun.from h)) (fst (Begun.safe h)) (snd (Begun.safe h)) (Begun.before h))

  one-more : (b : Nat) (S : State {j}) → Begun bs (size us) S → Begun bs (size us) (turn b S)
  one-more b S h = record { from = Begun.from h ; safe = Begun.safe h ; before = Begun.before h ++ (b ∷ []) ; is = trans (cong (turn b) (Begun.is h)) (sym (after-one (Begun.before h) b _)) }

  -- A budget for all that is left
  ends : (b : Nat) (S : State {j}) → Begun bs (size us) S → need meet-blocks (work S) ≤ b → (low (turn b S) ≡ size us) × (high (turn b S) ≡ size us)
  ends b S h m = by (high S ≤ᵇ low S) refl
    where
    T = go b (work S) (low S) (high S) (paid S) (empty S)
    now = part-inside (going S) h
    by : (c : Bool) → (high S ≤ᵇ low S) ≡ c → (low (choose c S T) ≡ size us) × (high (choose c S T) ≡ size us)
    by true  e = if-met (from-to (low S) (high S)) (size us) now e
    by false e = on (is-done (work T) (enough meet-blocks b (work S) (low S) (high S) (paid S) (empty S) m))
      where
      is-T : turns (Begun.before h ++ (b ∷ [])) (started (lowest (Begun.from h)) (highest (Begun.from h)) bs) ≡ T
      is-T = trans (sym (Begun.is (one-more b S h))) (cong (λ c → choose c S T) e)
      on : (Σ Nat λ s → work T ≡ done s) → (low T ≡ size us) × (high T ≡ size us)
      on (s , q) = subst (λ T → (low T ≡ size us) × (high T ≡ size us)) is-T
        (counted-right bs us U (lowest (Begun.from h)) (highest (Begun.from h)) (fst (Begun.safe h)) (snd (Begun.safe h)) (Begun.before h ++ (b ∷ [])) s (trans (cong work is-T) q))

-- What a part can still need
still-needs : Part j → Nat
still-needs (shut _)  = 0
still-needs (going S) = need meet-blocks (work S)

all-need : List (Part j) → Nat
all-need []       = 0
all-need (p ∷ ps) = still-needs p + all-need ps

private
  spent : (b : Nat) (S : State {j}) → (paid (turn b S) - paid S) ≤ need meet-blocks (work S)
  spent b S = by (high S ≤ᵇ low S)
    where
    by : (c : Bool) → (paid (choose c S (go b (work S) (low S) (high S) (paid S) (empty S))) - paid S) ≤ need meet-blocks (work S)
    by true  = difference-least (paid S) (paid S) (need meet-blocks (work S)) (≤-more (paid S) (need meet-blocks (work S)))
    by false = difference-least _ (paid S) (need meet-blocks (work S)) (subst (paid (go b (work S) (low S) (high S) (paid S) (empty S)) ≤_) (+-comm (need meet-blocks (work S)) (paid S))
      (pays-at-most b (work S) (low S) (high S) (paid S) (empty S)))

  budget-is-kept : (b : Nat) (S : State {j}) → paid (turn b S) ≤ b + paid S
  budget-is-kept b S = by (high S ≤ᵇ low S)
    where
    by : (c : Bool) → paid (choose c S (go b (work S) (low S) (high S) (paid S) (empty S))) ≤ b + paid S
    by true  = subst (paid S ≤_) (+-comm (paid S) b) (≤-more (paid S) b)
    by false = pays-no-more b (work S) (low S) (high S) (paid S) (empty S)

  paid-up : (b : Nat) (S : State {j}) → paid S ≤ paid (turn b S)
  paid-up b S = by (high S ≤ᵇ low S)
    where
    up : (g : Nat) (W : Work {j}) (l h p e : Nat) → p ≤ paid (go g W l h p e)
    up zero    W         l h p e = ≤-refl p
    up (suc g) (done s)  l h p e = ≤-refl p
    up (suc g) (still W) l h p e with step W
    ... | solved-one x V = ≤-trans p (suc p) (paid (go g V l h (suc p) (x + e))) (subst (p ≤_) (+-comm p 1) (≤-more p 1)) (up g V l h (suc p) (x + e))
    by : (c : Bool) → paid S ≤ paid (choose c S (go b (work S) (low S) (high S) (paid S) (empty S)))
    by true  = ≤-refl (paid S)
    by false = up b (work S) (low S) (high S) (paid S) (empty S)

  covers : (k m : Nat) → k ≤ m → k + (m - k) ≡ m
  covers zero    m       _ = refl
  covers (suc k) zero    ()
  covers (suc k) (suc m) l = cong suc (covers k m l)

-- No more than the budget, for any parts
pays-in-all : (b : Nat) (ps : List (Part j)) → paid-in-all (pay b ps) ≤ b + paid-in-all ps
pays-in-all b []             = tt
pays-in-all b (shut _ ∷ ps)  = pays-in-all b ps
pays-in-all b (going S ∷ ps) = ≤-trans (paid S′ + paid-in-all (pay (b - q) ps)) (paid S′ + ((b - q) + paid-in-all ps)) (b + (paid S + paid-in-all ps))
    (add-≤ {paid S′} {paid S′} (≤-refl (paid S′)) (pays-in-all (b - q) ps)) (≤-same total)
  where
  S′ = turn b S
  q  = paid S′ - paid S
  P  = paid-in-all ps
  q≤b : q ≤ b
  q≤b = difference-least (paid S′) (paid S) b (subst (paid S′ ≤_) (+-comm b (paid S)) (budget-is-kept b S))
  total : paid S′ + ((b - q) + P) ≡ b + (paid S + P)
  total = trans (cong (_+ ((b - q) + P)) (sym (covers (paid S) (paid S′) (paid-up b S))))
    (trans (sym (+-assoc (paid S + q) (b - q) P)) (trans (cong (_+ P) (trans (+-assoc (paid S) q (b - q)) (trans (cong (paid S +_) (covers q b q≤b)) (+-comm (paid S) b)))) (+-assoc b (paid S) P)))

------------------------------------------------------------------------
-- 4. All regions of a ledger

-- At most one solve for each choice of two or more members of a region
in-regions : {j n : Nat} → List (List (Var n)) → Nat
in-regions         []       = 0
in-regions {j} {n} (g ∷ gs) = choices {j} (size g) + in-regions {j} {n} gs

module _ {j n : Nat} (which : {m : Nat} → Choice m) (as : Family (Block j) n) where
  private
    N = each tuples as
    module A = Around (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right
    module S = Add (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right

    u-of : List (Var n) → Nat
    u-of = S.number-in as

    listed-in : (g : List (Var n)) → Σ (List (Val j)) (Lists (D.Some (blocks-of as g)))
    listed-in g = D.union-of (blocks-of as g)

  Good-parts : List (List (Var n)) → List (Part j) → Set
  Good-parts []       []       = ⊤
  Good-parts []       (_ ∷ _)  = ⊥
  Good-parts (_ ∷ _)  []       = ⊥
  Good-parts (g ∷ gs) (p ∷ ps) = Good-part (blocks-of as g) (u-of g) p × Good-parts gs ps

  private
    together-inside : (gs : List (List (Var n))) (ps : List (Part j)) → Good-parts gs ps → Inside (together ps) (S.sum-in as gs)
    together-inside []       []       _       = tt , tt
    together-inside (g ∷ gs) (p ∷ ps) (h , H) = sum-inside (limits-of p) (together ps) (u-of g) (S.sum-in as gs) (part-inside (blocks-of as g) (fst (listed-in g)) (snd (listed-in g)) p h) (together-inside gs ps H)

    pay-good : (b : Nat) (gs : List (List (Var n))) (ps : List (Part j)) → Good-parts gs ps → Good-parts gs (pay b ps)
    pay-good b []       []             _       = tt
    pay-good b (g ∷ gs) (shut k ∷ ps)  (h , H) = h , pay-good b gs ps H
    pay-good b (g ∷ gs) (going S ∷ ps) (h , H) = one-more (blocks-of as g) (fst (listed-in g)) (snd (listed-in g)) b S h , pay-good (b - (paid (turn b S) - paid S)) gs ps H

    -- With enough for all of them, each one ends with its number.
    pay-ends : (b : Nat) (gs : List (List (Var n))) (ps : List (Part j)) → Good-parts gs ps → all-need ps ≤ b →
               (lowest (together (pay b ps)) ≡ S.sum-in as gs) × (highest (together (pay b ps)) ≡ S.sum-in as gs)
    pay-ends b []       []             _       _ = refl , refl
    pay-ends b (g ∷ gs) (shut k ∷ ps)  (h , H) m = both (fst own) (fst others) , both (snd own) (snd others)
      where
      own    = if-met k (u-of g) (fst h) (snd h)
      others = pay-ends b gs ps H m
      both : {a b c d : Nat} → a ≡ b → c ≡ d → a + c ≡ b + d
      both refl refl = refl
    pay-ends b (g ∷ gs) (going S ∷ ps) (h , H) m = both (fst own) (fst others) , both (snd own) (snd others)
      where
      q      = paid (turn b S) - paid S
      own    = ends (blocks-of as g) (fst (listed-in g)) (snd (listed-in g)) b S h (≤-trans (need meet-blocks (work S)) (all-need (going S ∷ ps)) b (≤-more (need meet-blocks (work S)) (all-need ps)) m)
      others = pay-ends (b - q) gs ps H (difference-most (all-need ps) q b (≤-trans (all-need ps + q) (all-need (going S ∷ ps)) b
        (subst (_≤ all-need (going S ∷ ps)) (+-comm q (all-need ps)) (add-≤ {q} {need meet-blocks (work S)} {all-need ps} {all-need ps} (spent b S) (≤-refl (all-need ps)))) m))
      both : {a b c d : Nat} → a ≡ b → c ≡ d → a + c ≡ b + d
      both refl refl = refl

  module _ (t : Ledger n) (s : For.T.Sound j as t) (us : List (Val j)) (U : Lists (D.Some as) us) where
    private
      total : size us ≡ S.sum-in as (regions t)
      total = S.adds-up as t s us U

      limits-right : (g : List (Var n)) → Inside (limits-in which N t g) (u-of g)
      limits-right g = subst (λ x → x ≤ u-of g) (+-zero (lowest K)) (fst h) , subst (u-of g ≤_) (+-zero (highest K)) (snd h)
        where
        K = limits-in which N t g
        h = A.all-right as t s which (g ∷ []) ((λ { _ () }) , tt) (fst (listed-in g))
          (fst (snd (listed-in g)) , λ v → (λ m → inl (fst (snd (snd (listed-in g)) v) m)) , λ { (inl p) → snd (snd (snd (listed-in g)) v) p ; (inr ()) })

      sums-right : (gs : List (List (Var n))) → Inside (sum-of as (each-region which N t gs)) (S.sum-in as gs)
      sums-right []       = tt , tt
      sums-right (g ∷ gs) = sum-inside (limits-in which N t g) (sum-of as (each-region which N t gs)) (u-of g) (S.sum-in as gs) (limits-right g) (sums-right gs)

      open-good : (g : List (Var n)) (k : Limits) → Inside k (u-of g) → Good-part (blocks-of as g) (u-of g) (open-part as g k)
      open-good g k h = by (meets k) refl
        where
        by : (c : Bool) → meets k ≡ c → Good-part (blocks-of as g) (u-of g) (choose c (shut k) (going (started (lowest k) (highest k) (blocks-of as g))))
        by true  e = h , e
        by false _ = record { from = k ; safe = h ; before = [] ; is = refl }

      opened-good : (w b : Limits) (v : Nat) (gs : List (List (Var n))) → Inside b v → Inside w (v + S.sum-in as gs) → Good-parts gs (opened as w b (each-region which N t gs))
      opened-good w b v []       _ _ = tt
      opened-good w b v (g ∷ gs) i h = open-good g (left-by w (plus b R) K) (left-inside w (plus b R) K (u-of g) (v + r) (subst (Inside w) moved h) (sum-inside b R v r i (sums-right gs)) (limits-right g))
          , opened-good w (plus b K) (v + u-of g) gs (sum-inside b K v (u-of g) i (limits-right g)) (subst (Inside w) (sym (+-assoc v (u-of g) r)) h)
        where
        K = limits-in which N t g
        R = sum-of as (each-region which N t gs)
        r = S.sum-in as gs
        moved : v + (u-of g + r) ≡ u-of g + (v + r)
        moved = trans (sym (+-assoc v (u-of g) r)) (trans (cong (_+ r) (+-comm v (u-of g))) (+-assoc (u-of g) v r))

    Good-count : Count j → Set
    Good-count c = Inside (whole c) (size us) × Good-parts (regions t) (parts c)

    private
      seen-good : (w : Limits) (ps : List (Part j)) → Inside w (size us) → Good-parts (regions t) ps → Good-count (seen w ps)
      seen-good w ps i h = both-inside w (together ps) (size us) i (subst (Inside (together ps)) (sym total) (together-inside (regions t) ps h)) , h

    begun-good : (w : Limits) → Inside w (size us) → Good-count (begun which as N t w)
    begun-good w i = seen-good w _ i (opened-good w (from-to 0 0) 0 (regions t) (tt , tt) (subst (Inside w) total i))

    direct-good : (b : Nat) (c : Count j) → Good-count c → Good-count (direct b c)
    direct-good b c (i , h) = by (meets (whole c))
      where
      by : (d : Bool) → Good-count (choose d c (seen (whole c) (pay b (parts c))))
      by true  = i , h
      by false = seen-good (whole c) (pay b (parts c)) i (pay-good b (regions t) (parts c) h)

    directs-good : (bs : List Nat) (c : Count j) → Good-count c → Good-count (directs bs c)
    directs-good []       c h = h
    directs-good (b ∷ bs) c h = directs-good bs (direct b c) (direct-good b c h)

    -- The number of the union is between the limits after any budgets.
    direct-safe : (w : Limits) → Inside w (size us) → (bs : List Nat) → Inside (whole (directs bs (begun which as N t w))) (size us)
    direct-safe w i bs = fst (directs-good bs (begun which as N t w) (begun-good w i))

    -- With a budget for all that the regions can still need, whatever was paid before, both limits are the number.
    direct-ends : (b : Nat) (c : Count j) → Good-count c → all-need (parts c) ≤ b → (lowest (whole (direct b c)) ≡ size us) × (highest (whole (direct b c)) ≡ size us)
    direct-ends b c (i , h) m = by (meets (whole c)) refl
      where
      E = pay-ends b (regions t) (parts c) h m
      ps = pay b (parts c)
      by : (d : Bool) → meets (whole c) ≡ d → (lowest (whole (choose d c (seen (whole c) ps))) ≡ size us) × (highest (whole (choose d c (seen (whole c) ps))) ≡ size us)
      by true  e = if-met (whole c) (size us) i e
      by false _ = equal-if (larger (lowest (whole c)) (lowest (together ps))) (size us) (fst k) (subst (_≤ larger (lowest (whole c)) (lowest (together ps))) (trans (fst E) (sym total)) (snd (larger-has (lowest (whole c)) (lowest (together ps)))))
                 , equal-if (smaller (highest (whole c)) (highest (together ps))) (size us) (subst (smaller (highest (whole c)) (highest (together ps)) ≤_) (trans (snd E) (sym total)) (snd (smaller-has (highest (whole c)) (highest (together ps))))) (snd k)
        where k = fst (seen-good (whole c) ps i (pay-good b (regions t) (parts c) h))

  ----------------------------------------------------------------------
  -- 5. What is paid, and what it is for. This needs no sound ledger.

  needed-at-first : (ns : Family Nat n) (t : Ledger n) (w : Limits) → all-need (parts (begun which as ns t w)) ≤ in-regions {j} (regions t)
  needed-at-first ns t w = each-one (from-to 0 0) (regions t)
    where
    one : (g : List (Var n)) (k : Limits) → still-needs (open-part as g k) ≤ choices {j} (size g)
    one g k = by (meets k)
      where
      by : (c : Bool) → still-needs (choose c (shut k) (going (started (lowest k) (highest k) (blocks-of as g)))) ≤ choices {j} (size g)
      by true  = tt
      by false = ≤-trans (need meet-blocks (next 0 (members (blocks-of as g)))) (choices {j} (size (members (blocks-of as g)))) (choices {j} (size g))
        (next-need meet-blocks 0 (members (blocks-of as g))) (choices-up {j} (size (members (blocks-of as g))) (size g) (not-more-members (blocks-of as g)))
    each-one : (b : Limits) (gs : List (List (Var n))) → all-need (opened as w b (each-region which ns t gs)) ≤ in-regions {j} gs
    each-one b []       = tt
    each-one b (g ∷ gs) = add-≤ {still-needs (open-part as g K′)} {choices {j} (size g)} {all-need (opened as w (plus b K) (each-region which ns t gs))} {in-regions {j} gs} (one g K′) (each-one (plus b K) gs)
      where
      K  = limits-in which ns t g
      K′ = left-by w (plus b (sum-of as (each-region which ns t gs))) K

-- A turn pays no more than its budget, and nothing if the limits meet.
not-more : (b : Nat) (c : Count j) → paid-in-all (parts (direct b c)) ≤ b + paid-in-all (parts c)
not-more b c = by (meets (whole c))
  where
  by : (d : Bool) → paid-in-all (parts (choose d c (seen (whole c) (pay b (parts c))))) ≤ b + paid-in-all (parts c)
  by true  = subst (paid-in-all (parts c) ≤_) (+-comm (paid-in-all (parts c)) b) (≤-more (paid-in-all (parts c)) b)
  by false = pays-in-all b (parts c)

nothing-if-met : (b : Nat) (c : Count j) → meets (whole c) ≡ true → direct b c ≡ c
nothing-if-met b c e = cong (λ d → choose d c (seen (whole c) (pay b (parts c)))) e

direct-within : (b : Nat) (c : Count j) → (lowest (whole c) ≤ lowest (whole (direct b c))) × (highest (whole (direct b c)) ≤ highest (whole c))
direct-within b c = by (meets (whole c))
  where
  by : (d : Bool) → let c′ = choose d c (seen (whole c) (pay b (parts c))) in (lowest (whole c) ≤ lowest (whole c′)) × (highest (whole c′) ≤ highest (whole c))
  by true  = ≤-refl (lowest (whole c)) , ≤-refl (highest (whole c))
  by false = fst (larger-has (lowest (whole c)) (lowest (together (pay b (parts c))))) , fst (smaller-has (highest (whole c)) (highest (together (pay b (parts c)))))

-- The same at the beginning, and nothing is paid by then. Both for any ledger.
begun-within : (which : {m : Nat} → Choice m) (as : Family (Block j) n) (ns : Family Nat n) (t : Ledger n) (w : Limits) →
               (lowest w ≤ lowest (whole (begun which as ns t w))) × (highest (whole (begun which as ns t w)) ≤ highest w)
begun-within which as ns t w = fst (larger-has (lowest w) (lowest K)) , fst (smaller-has (highest w) (highest K))
  where K = together (opened as w (from-to 0 0) (each-region which ns t (regions t)))

nothing-at-first : (which : {m : Nat} → Choice m) (as : Family (Block j) n) (ns : Family Nat n) (t : Ledger n) (w : Limits) → paid-in-all (parts (begun which as ns t w)) ≡ 0
nothing-at-first which as ns t w = each-zero (from-to 0 0) (regions t)
  where
  none : (c : Bool) (g : List (Var _)) (k : Limits) → paid-for (choose c (shut k) (going (started (lowest k) (highest k) (blocks-of as g)))) ≡ 0
  none true  g k = refl
  none false g k = refl
  each-zero : (b : Limits) (gs : List (List (Var _))) → paid-in-all (opened as w b (each-region which ns t gs)) ≡ 0
  each-zero b []       = refl
  each-zero b (g ∷ gs) = trans (cong (_+ paid-in-all (opened as w (plus b K) (each-region which ns t gs))) (none (meets K′) g K′)) (each-zero (plus b K) gs)
    where
    K  = limits-in which ns t g
    K′ = left-by w (plus b (sum-of as (each-region which ns t gs))) K
