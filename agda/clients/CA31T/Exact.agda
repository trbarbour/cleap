{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31T, the theorems about the index: with it, a row's path ends as in CA30H, the blocks are
-- CA30I's, and a way back is CA31I's. So both readers give what they gave, for every request, first
-- decisions, fuel and plan, also with repeated names and rows that are against a first decision.
module CA31T.Exact where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime using (ID ; Decisions ; Tree ; ret ; fail ; choice ; sameID ; decided ; mapMaybe ; search ; answers)
open import CA10D.Agreement using (newest ; decided-newest)
open import CA11C.Agreement using (at-put)
open import CA11C.Compressed using (Trie ; leaf ; node ; at ; put ; Meet ; meet ; same ; beyond ; inside ; apart ; atM)
open import CA14C.Program using (Keys ; Bits ; Guards ; satisfies ; check ; map ; draw ; test ; when)
open import CA15E.Assignments using (same-key)
open import CA19B.Plan using (Plan ; block ; split ; tree ; Route)
open import CA20C.Assign using (assigned ; row-decisions ; or-false ; fate ; fateC ; side)
open import CA20C.Ends using (End ; won ; lost ; halted ; step)
open import CA22G.Exact using (_!_)
open import CA25F.Exact using (successes)
open import CA27P.Merge using (Solved ; Weighed)
open import CA29G.Route using (solved ; with-end ; with-route ; replayed)
open import CA30H.Batch using (own ; listed ; rows-of ; routes ; routed-all)
open import CA30H.Exact using (own-same ; routes-each)
open import CA30I.Exact using (asked-right)
open import CA30I.Known using (Kept ; trie ; start ; extend ; retyped)
open import CA30I.Reader using (Ready ; walk ; walkC ; blocks)
open import CA31H.Chunks using (Blocks ; Chunk ; all-of ; flat ; joined ; one-more-than ; pages ; in-chunks)
open import CA31H.Exact using (chunked-exact ; in-chunks-exact ; in-chunks-successes)
open import CA31I.Place using (Place ; Found ; down ; downC ; turn ; back ; standing ; row ; choices)
open import CA31T.Index
open import CA31T.Readers

private variable
  A B X : Set
  δ ε : Decisions

module _ (m : Nat) (ws : Keys m) (δ₀ : Decisions) (ρ : Bits m) where

  private
    α : ID → Bool
    α = assigned m ws δ₀ ρ

  ------------------------------------------------------------------------
  -- 1. A source gives the bit of the assignment.

  source-right : (i : ID) → value-of m (source m ws δ₀ i) ρ ≡ α i
  source-right i = go m ws ρ
    where
    go : (m : Nat) (ws : Keys m) (ρ : Bits m) → value-of m (source m ws δ₀ i) ρ ≡ assigned m ws δ₀ ρ i
    go zero    _        _       = refl
    go (suc m) (j , js) (b , ρ) = trans (by (sameID i j)) (cong or-false (sym (decided-newest j b (row-decisions m js ρ ++ δ₀) i)))
      where
      later : (s : Source m) → value-of (suc m) (one-later s) (b , ρ) ≡ value-of m s ρ
      later (place-of x) = refl
      later (always c)   = refl
      by : (c : Bool) → value-of (suc m) (if-here c (source m js δ₀ i)) (b , ρ) ≡ or-false (newest c b (decided i (row-decisions m js ρ ++ δ₀)))
      by true  = refl
      by false = trans (later (source m js δ₀ i)) (go m js ρ)

  ------------------------------------------------------------------------
  -- 2. What is seen in a block stands for the decisions on this row's path.

  meaning : Maybe (Maybe Bool) → Bool → Maybe Bool
  meaning nothing         a = nothing
  meaning (just nothing)  a = just a
  meaning (just (just b)) a = just b

  Stands-for : Seen → Decisions → Set
  Stands-for T ε = (i : ID) → meaning (at T i) (α i) ≡ decided i ε

  at-retyped : (f : A → B) (T : Trie A) (i : ID) → at (retyped f T) i ≡ mapMaybe f (at T i)
  at-retyped f leaf           i = refl
  at-retyped f (node w m l r) i = by (meet w i)
    where
    by : (M : Meet) → atM M (mapMaybe f m) (retyped f l) (retyped f r) ≡ mapMaybe f (atM M m l r)
    by same             = refl
    by (beyond false j) = at-retyped f l j
    by (beyond true j)  = at-retyped f r j
    by (inside _ _)     = refl
    by (apart _ _ _)    = refl

  at-first : (K : Kept ε) → Stands-for (retyped just (trie K)) ε
  at-first K i = trans (cong (λ d → meaning d (α i)) (at-retyped just (trie K) i)) (trans (by (at (trie K) i)) (asked-right K i))
    where
    by : (d : Maybe Bool) → meaning (mapMaybe just d) (α i) ≡ d
    by nothing  = refl
    by (just b) = refl

  drawn-now : (T : Seen) (i : ID) → Stands-for T ε → Stands-for (put i nothing T) ((i , α i) ∷ ε)
  drawn-now {ε} T i h j = trans (cong (λ d → meaning d (α j)) (at-put i nothing T j)) (trans (by (sameID j i) refl) (sym (decided-newest i (α i) ε j)))
    where
    by : (c : Bool) → sameID j i ≡ c → meaning (newest c nothing (at T j)) (α j) ≡ newest c (α i) (decided j ε)
    by true  e = cong (λ k → just (α k)) (same-key j i e)
    by false e = h j

  ------------------------------------------------------------------------
  -- 3. THE END OF THE ROW'S OWN PATH, also where the fuel ends or a guard fails

  private
    sided : (b : Bool) {x y z : B} → (b ≡ false → x ≡ z) → (b ≡ true → y ≡ z) → side b x y ≡ z
    sided false h k = h refl
    sided true  h k = k refl

  drawn-right : (n : Nat) (T : Seen) (ks : Keys n) (f : Nat) (ε : Decisions) (k : Bits n → End A) (t : Bits n → Tree A)
              → Stands-for T ε → ((β : Bits n) (f : Nat) (ε : Decisions) → k β ≡ fate α f ε (t β))
              → drawn-on m ws δ₀ n (script m ws δ₀ n T ks) ks f ρ k ≡ fate α f ε (draw n ks t)
  drawn-right zero    T _        f ε k t h e = e tt f ε
  drawn-right (suc n) T (i , is) f ε k t h e = by (at T i) (decided i ε) (h i) f
    where
    v = source-right i
    sub : (T : Seen) (f : Nat) (ε : Decisions) (b c : Bool) → Stands-for T ε → b ≡ c
        → drawn-on m ws δ₀ n (script m ws δ₀ n T is) is f ρ (λ β → k (b , β)) ≡ fate α f ε (draw n is λ β → t (c , β))
    sub T f ε b .b h refl = drawn-right n T is f ε (λ β → k (b , β)) (λ β → t (b , β)) h λ β → e (b , β)
    by : (s : Maybe (Maybe Bool)) (d : Maybe Bool) → meaning s (α i) ≡ d → (f : Nat)
       → drawn-on m ws δ₀ (suc n) (scriptC m ws δ₀ s n T i is) (i , is) f ρ k ≡ fateC α d f ε i (draw n is λ β → t (false , β)) (draw n is λ β → t (true , β))
    by (just (just false)) _ refl f = sub T f ε false false h refl
    by (just (just true))  _ refl f = sub T f ε true true h refl
    by (just nothing)      _ refl f = drawn (α i) v
      where
      drawn : (a : Bool) → value-of m (source m ws δ₀ i) ρ ≡ a → drawn-on m ws δ₀ n (script m ws δ₀ n T is) is f ρ (λ β → k (value-of m (source m ws δ₀ i) ρ , β))
            ≡ fateC α (just a) f ε i (draw n is λ β → t (false , β)) (draw n is λ β → t (true , β))
      drawn false u = sub T f ε _ false h u
      drawn true  u = sub T f ε _ true h u
    by nothing _ refl zero    = refl
    by nothing _ refl (suc f) = trans (cong (λ a → step i a (drawn-on m ws δ₀ n (script m ws δ₀ n (put i nothing T) is) is f ρ λ β → k (value-of m (source m ws δ₀ i) ρ , β))) v)
      (cong (step i (α i)) (sym (sided (α i) (λ u → sym (now false u)) (λ u → sym (now true u)))))
      where
      now : (b : Bool) → α i ≡ b → drawn-on m ws δ₀ n (script m ws δ₀ n (put i nothing T) is) is f ρ (λ β → k (value-of m (source m ws δ₀ i) ρ , β)) ≡ fate α f ((i , b) ∷ ε) (draw n is λ β → t (b , β))
      now b u = sub (put i nothing T) f ((i , b) ∷ ε) _ b (λ j → trans (drawn-now T i h j) (cong (λ a → decided j ((i , a) ∷ ε)) u)) (trans v u)

  tested : (n : Nat) (gs : Guards n) (β : Bits n) (v : A) (f : Nat) (ε : Decisions) → ([] , if-won m ws δ₀ (satisfies n gs β) v) ≡ fate α f ε (test n gs β (ret v))
  tested n []       β v f ε = refl
  tested {A} n (g ∷ gs) β v f ε = by (check n β g)
    where
    by : (b : Bool) → _≡_ {A = End A} ([] , if-won m ws δ₀ (b && satisfies n gs β) v) (fate α f ε (when b (test n gs β (ret v))))
    by true  = tested n gs β v f ε
    by false = refl

  followed-right : (K : Kept ε) (p : Plan A) (f : Nat) → followed m ws δ₀ (splits m ws δ₀ K p) f ρ ≡ fate α f ε (tree p)
  followed-right {ε} K (block n ks gs g) f = drawn-right n _ ks f ε _ _ (at-first K) λ β → tested n gs β (g β)
  followed-right {ε} {A} K (split i p q) f = trans (by (at (trie K) i) f) (cong (λ d → fateC α d f ε i (tree p) (tree q)) (asked-right K i))
    where
    by : (d : Maybe Bool) (f : Nat) → followed m ws δ₀ (splitsC m ws δ₀ d K i p q) f ρ ≡ fateC α d f ε i (tree p) (tree q)
    by (just false) f       = followed-right K p f
    by (just true)  f       = followed-right K q f
    by nothing      zero    = refl
    by nothing      (suc f) = trans (cong (λ a → followedC m ws δ₀ a d e f ρ) (source-right i)) (to (α i))
      where
      d = splits m ws δ₀ (extend K i false) p
      e = splits m ws δ₀ (extend K i true) q
      to : (a : Bool) → followedC m ws δ₀ a d e f ρ ≡ step i a (side a (fate α f ((i , false) ∷ ε) (tree p)) (fate α f ((i , true) ∷ ε) (tree q)))
      to false = cong (step i false) (followed-right (extend K i false) p f)
      to true  = cong (step i true) (followed-right (extend K i true) q f)

------------------------------------------------------------------------
-- 4. CA31H's pages

module _ {A : Set} (m : Nat) (ws : Keys m) (δ : Decisions) (f : Nat) (p : Plan A) where

  led-right : (r : Maybe (Bits m × X)) → led m ws δ f p (splits m ws δ (start δ) p) r ≡ with-route m ws δ f p r
  led-right nothing        = refl
  led-right (just (ρ , _)) = cong (with-end m ws δ f p ρ) (followed-right m ws δ ρ (start δ) p f)

  replies-right : (I : Index m ws δ p) (bs : Blocks m ws δ f p) (ks : List Nat) → replies m ws δ f p (Index.shared I) bs ks ≡ routed-all m ws δ f p bs ks
  replies-right (index _ refl) bs ks = cong (listed rs) (trans (own-same led-right rs) (sym (routes-each m ws δ f p rs)))
    where rs = listed ks (rows-of m bs ks)

  -- Page by page, for every index of this request, any solved blocks and every cut
  indexed-exact : (I : Index m ws δ p) (bs : Blocks m ws δ f p) (cs : List (Chunk Nat)) → indexed-pages m ws δ f p I bs cs ≡ pages m ws δ f p bs cs
  indexed-exact I bs []       = refl
  indexed-exact I bs (c ∷ cs) = two (replies-right I bs (all-of c)) (indexed-exact I bs cs)
    where
    two : {x y : B} {xs ys : List B} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
    two refl refl = refl

  one-index-exact : (s : Nat) (ks : List Nat) → with-one-index m ws δ f p s ks ≡ in-chunks m ws δ f p s ks
  one-index-exact s ks = cong flat (indexed-exact (made m ws δ p) (solved m ws δ f p) (one-more-than s ks))

  -- So they are the search's own successes with these numbers.
  one-index-successes : (s : Nat) (ks : List Nat) → with-one-index m ws δ f p s ks ≡ map (successes m ws f δ (tree p) !_) ks
  one-index-successes s ks = trans (one-index-exact s ks) (in-chunks-successes m ws δ f p s ks)

------------------------------------------------------------------------
-- 5. CA31I's reader

module _ (m : Nat) (ws : Keys m) (δ₀ : Decisions) where

  walked-right : (t : Nat) (K : Kept ε) (p : Plan A) (rs : List (Ready A)) → walked m ws δ₀ t (splits m ws δ₀ K p) rs ≡ walk t K p rs
  walked-right t K (block n ks gs g) rs = refl
  walked-right t K (split i p q)     rs = by (at (trie K) i)
    where
    by : (d : Maybe Bool) → walked m ws δ₀ t (splitsC m ws δ₀ d K i p q) rs ≡ walkC d t K i p q rs
    by (just false) = walked-right t K p rs
    by (just true)  = walked-right t K q rs
    by nothing      = trans (cong (walked m ws δ₀ (suc t) (splits m ws δ₀ (extend K i false) p)) (walked-right (suc t) (extend K i true) q rs)) (walked-right (suc t) (extend K i false) p _)

  downwards-right : (t : Nat) (K : Kept ε) (p : Plan A) (π : Route) (rs : List (Ready A)) → downwards m ws δ₀ t (splits m ws δ₀ K p) π rs ≡ down t K p π rs
  downwards-right t K (block n ks gs g) []      rs = refl
  downwards-right t K (block n ks gs g) (_ ∷ _) rs = refl
  downwards-right t K (split i p q)     π       rs = by (at (trie K) i) π
    where
    by : (d : Maybe Bool) (π : Route) → downwards m ws δ₀ t (splitsC m ws δ₀ d K i p q) π rs ≡ downC d t K i p q π rs
    by (just false) π             = downwards-right t K p π rs
    by (just true)  π             = downwards-right t K q π rs
    by nothing      []            = refl
    by nothing      ((j , b) ∷ π) = to (sameID i j) b
      where
      to : (c b : Bool) → downwardsC m ws δ₀ c b t (splits m ws δ₀ (extend K i false) p) (splits m ws δ₀ (extend K i true) q) π rs ≡ turn c b t K i p q π rs
      to false b     = refl
      to true  false = trans (cong (downwards m ws δ₀ (suc t) (splits m ws δ₀ (extend K i false) p) π) (walked-right (suc t) (extend K i true) q rs)) (downwards-right (suc t) (extend K i false) p π _)
      to true  true  = downwards-right (suc t) (extend K i true) q π rs

module _ {A : Set} (m : Nat) (ws : Keys m) (δ : Decisions) (f : Nat) (p : Plan A) where

  blocks-right : (I : Index m ws δ p) → blocks-with m ws δ f p I ≡ blocks f δ p
  blocks-right (index _ refl) = walked-right m ws δ 0 (start δ) p []

  -- The very same state, with the index of its block
  back-right : (I : Index m ws δ p) (x : Place f δ p) → back-with m ws δ f p I x ≡ back f δ p x
  back-right (index _ refl) x = cong (standing f (row x)) (downwards-right m ws δ 0 (start δ) p (choices x) [])
