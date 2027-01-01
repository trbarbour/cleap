{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37G, the theorems for CA27F's blocks. The small block that a solve leaves shows what both blocks show (`packed-shows`), and the number that comes
-- with it is their number. So the laws of `Right` hold, and with them, for every family, every budget and every list of the union:
--   its length is between the limits after any turns (`around`), and if the work is done, both limits are its length (`counted-right`).
module CA37G.OfBlocks where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (Val ; Var ; look ; _is_ ; _≐_ ; _≢_ ; Sat ; All ; _⇔_)
open import CA13H.Store using (Form ; val ; not)
open import CA15C.Finite using (Once ; size ; inl≢inr ; inr-same ; val-discrete)
open import CA15D.Exact using (rest)
open import CA15D.Rows using (Row ; read)
open import CA18C.Exact using (beside ; top-part ; top-beside ; look-top)
open import CA19D.Counts using (look-skip)
open import CA21J.Tuples using (Selection ; picked)
open import CA23F.Numbers using (≤-trans)
open import CA27F.Exact using (Shows ; joint-exact ; picked-moved ; rest-beside ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; block ; joint ; tuples ; moved ; power-of) renaming (older to of-free ; newer to of-block)
open import CA29D.Exact using (member?)
open import CA29D.Forest using (Family)
open import CA29D.OfBlocks using (Some)
open import CA35F.Right using (Shown-by ; tuple-at ; Solves ; solve-right ; same-tuples ; number-right)
open import CA35F.Solved using (Solved ; solved ; free ; shows ; solve-block ; number-of ; each-name ; link ; links)
open import CA37G.Packed renaming (look to see)
open import CA37G.Right
open import CA37G.Turns using (need ; next-need)

private variable
  j n : Nat

------------------------------------------------------------------------
-- 1. The small block

private
  pair : {u v : Val j} {a b : Bool} → u ≡ v → a ≡ b → _≡_ {A = Val (suc j)} (u , a) (v , b)
  pair refl refl = refl

  firsts : {u v : Val j} {a b : Bool} → _≡_ {A = Val (suc j)} (u , a) (v , b) → u ≡ v
  firsts {j} e = cong (λ (p : Val (suc j)) → fst p) e

  lasts : {u v : Val j} {a b : Bool} → _≡_ {A = Val (suc j)} (u , a) (v , b) → a ≡ b
  lasts {j} e = cong (λ (p : Val (suc j)) → snd p) e

  -- As in CA35F.Right, where these are private
  link-means : (c w : Nat) (f : Form c) (x : Var w) (ψ : Val (w + c)) → Sat (w + c) ψ (link {c} {w} f x) ⇔ (look w (top-part c w ψ) x ≡ val c (rest w c ψ) f)
  link-means c w (p , nothing) x ψ = (λ e → trans (sym (look-top c w x ψ)) e) , λ e → trans (look-top c w x ψ) e
  link-means c w (false , just k) x ψ = (λ e → trans (sym (look-top c w x ψ)) (trans e (look-skip w ψ k))) , λ e → trans (look-top c w x ψ) (trans e (sym (look-skip w ψ k)))
  link-means c w (true , just k) x ψ = (λ n → differ _ _ λ e → n (trans (look-top c w x ψ) (trans e (sym (look-skip w ψ k)))))
                                     , λ e n → no-not _ (trans (sym e) (trans (sym (look-top c w x ψ)) (trans n (look-skip w ψ k))))
    where
    differ : (a b : Bool) → (a ≡ b → ⊥) → a ≡ not b
    differ true  true  h = ⊥-elim (h refl)
    differ true  false h = refl
    differ false true  h = refl
    differ false false h = ⊥-elim (h refl)
    no-not : (b : Bool) → not b ≡ b → ⊥
    no-not true  ()
    no-not false ()

  links-mean : (c w j : Nat) (r : Row c j) (s : Selection w j) (ψ : Val (w + c)) → All (w + c) ψ (links c w j r s) ⇔ (picked w j s (top-part c w ψ) ≡ read c j r (rest w c ψ))
  links-mean c w zero    r       s       ψ = (λ _ → refl) , λ _ → tt
  links-mean c w (suc j) (r , f) (s , x) ψ = (λ (l , ls) → pair (fst (links-mean c w j r s ψ) ls) (fst (link-means c w f x ψ) l))
                                           , λ e → snd (link-means c w f x ψ) (lasts e) , snd (links-mean c w j r s ψ) (firsts e)

  each-picked : (c : Nat) (ρ : Val c) → picked c c (each-name c) ρ ≡ ρ
  each-picked zero    ρ       = refl
  each-picked (suc c) (ρ , b) = pair (trans (picked-moved inr (ρ , b) ρ (λ _ → refl) c (each-name c)) (each-picked c ρ)) refl

packed-shows : (S : Solved j) (v : Val j) → Shows (packed S) v ⇔ Shown-by S v
packed-shows {j} S@(solved c r) v = to , from
  where
  positions : (ψ : Val (j + c)) → picked (j + c) j (moved (of-block c j) j (each-name j)) ψ ≡ top-part c j ψ
  positions ψ = trans (picked-moved (of-block c j) ψ (top-part c j ψ) (λ x → look-top c j x ψ) j (each-name j)) (each-picked j (top-part c j ψ))
  to : Shows (packed S) v → Shown-by S v
  to (ψ , all , e) = rest j c ψ , trans (sym (fst (links-mean c j j r (each-name j) ψ) all)) (trans (each-picked j (top-part c j ψ)) (trans (sym (positions ψ)) e))
  from : Shown-by S v → Shows (packed S) v
  from (ρ , e) = ψ , snd (links-mean c j j r (each-name j) ψ) (trans (each-picked j (top-part c j ψ)) (trans (top-beside c j v ρ) (trans (sym e) (cong (read c j r) (sym (rest-beside c j v ρ))))))
    , trans (positions ψ) (top-beside c j v ρ)
    where ψ = beside c j v ρ

-- What a solved block says
module _ (a : Block j) where

  nothing-shown : counted (solve-block a) ≡ nothing → (v : Val j) → Shows a v → ⊥
  nothing-shown = by (solve-block a) (solve-right a)
    where
    by : (r : Maybe (Solved j)) → Solves a r → counted r ≡ nothing → (v : Val j) → Shows a v → ⊥
    by nothing  h e = h
    by (just _) h ()

  as-shown : (c : Block j × Nat) → counted (solve-block a) ≡ just c → ((v : Val j) → Shows (fst c) v ⇔ Shows a v) × (snd c ≡ tuples a)
  as-shown = by (solve-block a) (solve-right a) (number-right a)
    where
    by : (r : Maybe (Solved j)) → Solves a r → number-of r ≡ tuples a → (c : Block j × Nat) → counted r ≡ just c → ((v : Val j) → Shows (fst c) v ⇔ Shows a v) × (snd c ≡ tuples a)
    by nothing  h k c ()
    by (just S) h k c e = subst (λ c → ((v : Val j) → Shows (fst c) v ⇔ Shows a v) × (snd c ≡ tuples a)) (just-same e)
      ((λ v → (λ s → snd (same-tuples h v) (fst (packed-shows S v) s)) , λ s → snd (packed-shows S v) (fst (same-tuples h v) s)) , k)
      where
      just-same : {A : Set} {x y : A} → just x ≡ just y → x ≡ y
      just-same {x = x} e = cong (λ { (just z) → z ; nothing → x }) e

------------------------------------------------------------------------
-- 2. The laws

shows? : Block j → Val j → Bool
shows? {j} a v = by (member? (val-discrete j) v (shown a))
  where
  by : (v ∈ shown a) ⊎ (v ∈ shown a → ⊥) → Bool
  by (inl _) = true
  by (inr _) = false

shows-is : (a : Block j) (v : Val j) → (shows? a v ≡ true) ⇔ Shows a v
shows-is {j} a v with member? (val-discrete j) v (shown a)
... | inl m = (λ _ → fst (snd (shown-lists a) v) m) , λ _ → refl
... | inr k = (λ ()) , λ s → ⊥-elim (k (snd (snd (shown-lists a) v) s))

private
  yes-no : (p q : Bool) → (p ≡ true → q ≡ true) → (q ≡ true → p ≡ true) → p ≡ q
  yes-no true  true  f g = refl
  yes-no true  false f g = sym (f refl)
  yes-no false true  f g = g refl
  yes-no false false f g = refl

  never-both : (p q : Bool) → (p ≡ true → q ≡ true → ⊥) → and p q ≡ false
  never-both true  true  h = ⊥-elim (h refl refl)
  never-both true  false h = refl
  never-both false q     h = refl

  both : {p q : Bool} → p ≡ true → q ≡ true → and p q ≡ true
  both refl refl = refl

module _ (us : List (Val j)) (once : Once us) where
  open Counting us (shows? {j})

  private
    sift : (p : Val j → Bool) → List (Val j) → List (Val j)
    sift p []       = []
    sift p (v ∷ vs) = choose (p v) (v ∷ sift p vs) (sift p vs)

    in-sift : (p : Val j → Bool) (vs : List (Val j)) (v : Val j) → v ∈ sift p vs ⇔ ((v ∈ vs) × (p v ≡ true))
    in-sift p []       v = (λ ()) , λ { (() , _) }
    in-sift p (w ∷ vs) v = by (p w) refl
      where
      by : (b : Bool) → p w ≡ b → v ∈ choose b (w ∷ sift p vs) (sift p vs) ⇔ ((v ∈ (w ∷ vs)) × (p v ≡ true))
      by true  e = (λ { (inl q) → inl q , subst (λ u → p u ≡ true) q e ; (inr m) → let a , b = fst (in-sift p vs v) m in inr a , b })
                 , λ { (inl q , _) → inl q ; (inr m , b) → inr (snd (in-sift p vs v) (m , b)) }
      by false e = (λ m → let a , b = fst (in-sift p vs v) m in inr a , b)
                 , λ { (inl q , b) → ⊥-elim (no (trans (sym e) (subst (λ u → p u ≡ true) (sym q) b))) ; (inr m , b) → snd (in-sift p vs v) (m , b) }
        where
        no : false ≡ true → ⊥
        no ()

    sift-once : (p : Val j → Bool) (vs : List (Val j)) → Once vs → Once (sift p vs)
    sift-once p []       o = o
    sift-once p (w ∷ vs) o = by (p w)
      where
      rec = sift-once p vs (λ a l m → inr-same (o a (inr l) (inr m)))
      by : (b : Bool) → Once (choose b (w ∷ sift p vs) (sift p vs))
      by false = rec
      by true a (inl q) (inl r) = cong inl (inl-same (o a (inl q) (inl r)))
        where
        inl-same : {A B : Set} {x y : A} → _≡_ {A = A ⊎ B} (inl x) (inl y) → x ≡ y
        inl-same {A} {B} {x} e = cong (λ { (inl z) → z ; (inr _) → x }) e
      by true a (inl q) (inr m) = ⊥-elim (inl≢inr (o a (inl q) (inr (fst (fst (in-sift p vs a) m)))))
      by true a (inr m) (inl q) = ⊥-elim (inl≢inr (o a (inl q) (inr (fst (fst (in-sift p vs a) m)))))
      by true a (inr m) (inr l) = cong inr (rec a m l)

    size-sift : (p : Val j → Bool) (vs : List (Val j)) → size (sift p vs) ≡ Counting.count vs (shows? {j}) p
    size-sift p []       = refl
    size-sift p (v ∷ vs) = by (p v)
      where
      by : (b : Bool) → size (choose b (v ∷ sift p vs) (sift p vs)) ≡ choose b 1 0 + Counting.count vs (shows? {j}) p
      by true  = cong suc (size-sift p vs)
      by false = size-sift p vs

  -- A member with its number, that shows only tuples of the list
  Fits : Block j × Nat → Set
  Fits (a , k) = (k ≡ tuples a) × ((v : Val j) → Shows a v → v ∈ us)

  laws : Laws us shows? meet-blocks Fits
  laws = record { number = λ { (a , k) (e , i) → trans e (count-of a i) } ; nothing-in-both = none ; in-both = some }
    where
    count-of : (a : Block j) → ((v : Val j) → Shows a v → v ∈ us) → tuples a ≡ count (shows? a)
    count-of a i = trans (sym (tuples-right a (sift (shows? a) us) (sift-once (shows? a) us once , λ v →
        (λ m → fst (shows-is a v) (snd (fst (in-sift (shows? a) us v) m))) , λ s → snd (in-sift (shows? a) us v) (i v s , snd (shows-is a v) s)))) (size-sift (shows? a) us)
    none : (a b : Block j × Nat) → Fits a → Fits b → meet-blocks (fst a) (fst b) ≡ nothing → (v : Val j) → and (shows? (fst b) v) (shows? (fst a) v) ≡ false
    none (a , _) (b , _) _ _ e v = never-both _ _ λ p q → nothing-shown (joint a b) e v (snd (joint-exact a b v) (fst (shows-is a v) q , fst (shows-is b v) p))
    some : (a b c : Block j × Nat) → Fits a → Fits b → meet-blocks (fst a) (fst b) ≡ just c → Fits c × ((v : Val j) → shows? (fst c) v ≡ and (shows? (fst b) v) (shows? (fst a) v))
    some (a , _) (b , _) (c , k) (_ , i) _ e = (trans (snd S) (tuples-same (joint a b) c λ v → snd (fst S v) , fst (fst S v)) , λ v s → i v (fst (fst (joint-exact a b v) (fst (fst S v) s))))
      , λ v → yes-no _ _
          (λ p → let l , r = fst (joint-exact a b v) (fst (fst S v) (fst (shows-is c v) p)) in both (snd (shows-is b v) r) (snd (shows-is a v) l))
          (λ p → let r , l = both-true (shows? b v) (shows? a v) p in snd (shows-is c v) (snd (fst S v) (snd (joint-exact a b v) (fst (shows-is a v) l , fst (shows-is b v) r))))
      where
      S = as-shown (joint a b) (c , k) e
      tuples-same : (a b : Block j) → ((v : Val j) → Shows a v ⇔ Shows b v) → tuples a ≡ tuples b
      tuples-same a b h = trans (sym (tuples-right a (shown a) (shown-lists a))) (tuples-right b (shown a) (fst (shown-lists a) , λ v →
        (λ m → fst (h v) (fst (snd (shown-lists a) v) m)) , λ s → snd (snd (shown-lists a) v) (snd (h v) s)))

------------------------------------------------------------------------
-- 3. For every family

module _ (as : Family (Block j) n) (us : List (Val j)) (U : Lists (Some as) us) where
  open Counting us (shows? {j})
  open Theorems us shows? meet-blocks (laws us (fst U))

  private
    -- The members show what the family shows.
    all-fit : {k : Nat} (bs : Family (Block j) k) → ((v : Val j) → Some bs v → v ∈ us) →
              Each (members bs) × ((v : Val j) → Some bs v → any (members bs) v ≡ true)
    all-fit {zero}  _        i = tt , λ v ()
    all-fit {suc k} (bs , b) i = by (counted (solve-block b)) refl
      where
      rec = all-fit bs λ v s → i v (inl s)
      by : (r : Maybe (Block j × Nat)) → counted (solve-block b) ≡ r → Each (with-one r (members bs)) × ((v : Val j) → Some bs v ⊎ Shows b v → any (with-one r (members bs)) v ≡ true)
      by nothing  e = fst rec , λ { v (inl s) → snd rec v s ; v (inr s) → ⊥-elim (nothing-shown b e v s) }
      by (just (c , k)) e = ((trans (snd S) (sym (c-same)) , λ v s → i v (inr (fst (fst S v) s))) , fst rec)
          , λ { v (inl s) → later (shows? c v) (snd rec v s) ; v (inr s) → cong (λ p → or p (any (members bs) v)) (snd (shows-is c v) (snd (fst S v) s)) }
        where
        S = as-shown b (c , k) e
        c-same : tuples c ≡ tuples b
        c-same = trans (sym (tuples-right c (shown c) (shown-lists c))) (tuples-right b (shown c) (fst (shown-lists c) , λ v →
          (λ m → fst (fst S v) (fst (snd (shown-lists c) v) m)) , λ s → snd (snd (shown-lists c) v) (snd (fst S v) s)))
        later : (p : Bool) {q : Bool} → q ≡ true → or p q ≡ true
        later true  e = refl
        later false e = e

    count-all : (p : Val j → Bool) (vs : List (Val j)) → ((v : Val j) → v ∈ vs → p v ≡ true) → Counting.count vs (shows? {j}) p ≡ size vs
    count-all p []       h = refl
    count-all p (v ∷ vs) h = trans (cong (λ b → choose b 1 0 + Counting.count vs (shows? {j}) p) (h v (inl refl))) (cong suc (count-all p vs λ w m → h w (inr m)))

    fit = all-fit as λ v s → snd (snd U v) s

    union-is : union (members as) ≡ size us
    union-is = count-all (any (members as)) us λ v m → snd fit v (fst (snd U v) m)

  module _ (l h : Nat) (below : l ≤ size us) (above : size us ≤ h) where

    private
      at-first : Sound (union (members as)) (started l h as) × Seen (union (members as)) (started l h as)
      at-first = begin-sound l h (members as) (fst fit) (subst (l ≤_) (sym union-is) below) (subst (_≤ h) (sym union-is) above)

      after : (gs : List Nat) (S : State) → Sound (union (members as)) S × Seen (union (members as)) S → Sound (union (members as)) (turns gs S) × Seen (union (members as)) (turns gs S)
      after []       S k = k
      after (g ∷ gs) S k = after gs (turn g S) (safe g (union (members as)) S k)

    -- After any turns the length of the union is between the limits.
    around : (gs : List Nat) → (low (turns gs (started l h as)) ≤ size us) × (size us ≤ high (turns gs (started l h as)))
    around gs = subst (low S ≤_) union-is (Sound.below (fst k)) , subst (_≤ high S) union-is (Sound.above (fst k))
      where
      S = turns gs (started l h as)
      k = after gs (started l h as) at-first

    -- If the work is done, both are the length.
    counted-right : (gs : List Nat) (s : Nat) → work (turns gs (started l h as)) ≡ done s → (low (turns gs (started l h as)) ≡ size us) × (high (turns gs (started l h as)) ≡ size us)
    counted-right gs s e = trans (fst k) union-is , trans (snd k) union-is
      where k = snd (after gs (started l h as) at-first) s e

    -- One turn with a solve for each choice of two or more members is enough.
    one-turn : (g : Nat) → choices {j} (size (members as)) ≤ g → (low (turn g (started l h as)) ≡ size us) × (high (turn g (started l h as)) ≡ size us)
    one-turn g n = trans (fst k) union-is , trans (snd k) union-is
      where k = exact g (union (members as)) (started l h as) at-first (≤-trans (need meet-blocks (next 0 (members as))) (choices {j} (size (members as))) g (next-need meet-blocks 0 (members as)) n)

  -- The same without limits that are known before
  from-unknown : (g : Nat) → choices {j} (size (members as)) ≤ g → (low (turn g (unknown as)) ≡ size us) × (high (turn g (unknown as)) ≡ size us)
  from-unknown = one-turn 0 (total (members as)) tt (subst (_≤ total (members as)) union-is (total-above (members as) (fst fit)))

  unknown-around : (gs : List Nat) → (low (turns gs (unknown as)) ≤ size us) × (size us ≤ high (turns gs (unknown as)))
  unknown-around = around 0 (total (members as)) tt (subst (_≤ total (members as)) union-is (total-above (members as) (fst fit)))
