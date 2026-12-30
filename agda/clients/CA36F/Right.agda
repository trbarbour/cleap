{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36F, the theorem: for every plan, all blocks and all requests the replies are those of a fresh join for each request, in the
-- same order and as often (`batch-right`). The order of four members doesn't matter (1), and a key belongs to one four (2). So
-- each answer in the table is that of any request with its key (3).
module CA36F.Right where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; sameID)
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (Val ; Var ; _⇔_)
open import CA15E.Assignments using (same-key)
open import CA15E.Prune using (add)
open import CA19G.Index using (Index ; none ; node ; insert ; find ; find-insert)
open import CA27F.Exact using (Shows ; joint-exact ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family ; at)
open import CA35F.Right using (fourth-right)
open import CA35F.Solved using (Solved ; solve-block ; with-solved)
open import CA36F.Batch

private variable
  A : Set
  j n : Nat

------------------------------------------------------------------------
-- 1. ANY ORDER

-- Blocks that show the same tuples have the same number.
same-number : (a b : Block j) → ((v : Val j) → Shows a v ⇔ Shows b v) → tuples a ≡ tuples b
same-number a b h = trans (sym (tuples-right a (shown a) (shown-lists a)))
  (tuples-right b (shown a) (fst (shown-lists a) , λ v → (λ m → fst (h v) (fst (snd (shown-lists a) v) m)) , λ s → snd (snd (shown-lists a) v) (snd (h v) s)))

module _ (as : Family (Block j) n) where

  private
    In : Var n → Val j → Set
    In i v = Shows (at as i) v

  All : Four n → Val j → Set
  All (four a b c e) v = (In a v × In b v) × (In c v × In e v)

  shared : (f : Four n) (v : Val j) → Shows (together as f) v ⇔ All f v
  shared (four a b c e) v = into , back
    where
    into : Shows (together as (four a b c e)) v → All (four a b c e) v
    into h = let abc , e′ = fst (joint-exact (joint (joint (at as a) (at as b)) (at as c)) (at as e) v) h
                 ab , c′  = fst (joint-exact (joint (at as a) (at as b)) (at as c) v) abc
             in fst (joint-exact (at as a) (at as b) v) ab , (c′ , e′)
    back : All (four a b c e) v → Shows (together as (four a b c e)) v
    back (ab , (c′ , e′)) = snd (joint-exact (joint (joint (at as a) (at as b)) (at as c)) (at as e) v)
      (snd (joint-exact (joint (at as a) (at as b)) (at as c) v) (snd (joint-exact (at as a) (at as b) v) ab , c′) , e′)

  private
    Same : Four n → Four n → Set
    Same f g = (v : Val j) → All f v ⇔ All g v

    then : {f g h : Four n} → Same f g → Same g h → Same f h
    then p q v = (λ x → fst (q v) (fst (p v) x)) , λ x → snd (p v) (snd (q v) x)

    -- A step swaps two members or does nothing.
    or-not : (b : Bool) {f g : Four n} → Same f g → Same f (choose b g f)
    or-not true  h = h
    or-not false h = λ v → (λ x → x) , λ x → x

    same-13 : (f : Four n) → Same f (by-13 f)
    same-13 (four a b c e) = or-not (younger a c) λ v → (λ { ((p , q) , (r , s)) → (r , q) , (p , s) }) , λ { ((p , q) , (r , s)) → (r , q) , (p , s) }
    same-24 : (f : Four n) → Same f (by-24 f)
    same-24 (four a b c e) = or-not (younger b e) λ v → (λ { ((p , q) , (r , s)) → (p , s) , (r , q) }) , λ { ((p , q) , (r , s)) → (p , s) , (r , q) }
    same-12 : (f : Four n) → Same f (by-12 f)
    same-12 (four a b c e) = or-not (younger a b) λ v → (λ { ((p , q) , rs) → (q , p) , rs }) , λ { ((p , q) , rs) → (q , p) , rs }
    same-34 : (f : Four n) → Same f (by-34 f)
    same-34 (four a b c e) = or-not (younger c e) λ v → (λ { (pq , (r , s)) → pq , (s , r) }) , λ { (pq , (r , s)) → pq , (s , r) }
    same-23 : (f : Four n) → Same f (by-23 f)
    same-23 (four a b c e) = or-not (younger b c) λ v → (λ { ((p , q) , (r , s)) → (p , r) , (q , s) }) , λ { ((p , q) , (r , s)) → (p , r) , (q , s) }

    same-tidy : (f : Four n) → Same f (tidy f)
    same-tidy f = then (same-13 f) (then (same-24 f₁) (then (same-12 f₂) (then (same-34 f₃) (same-23 f₄))))
      where
      f₁ = by-13 f
      f₂ = by-24 f₁
      f₃ = by-12 f₂
      f₄ = by-34 f₃

  tidy-fresh : (f : Four n) → fresh as (tidy f) ≡ fresh as f
  tidy-fresh f = same-number (together as (tidy f)) (together as f) λ v →
    (λ h → snd (shared f v) (snd (same-tidy f v) (fst (shared (tidy f) v) h))) , λ h → snd (shared (tidy f) v) (fst (same-tidy f v) (fst (shared f v) h))

------------------------------------------------------------------------
-- 2. ONE KEY, ONE FOUR

private
  tail-same : {b c : Bool} {is js : ID} → _≡_ {A = ID} (b ∷ is) (c ∷ js) → is ≡ js
  tail-same e = cong rest e
    where
    rest : ID → ID
    rest []       = []
    rest (_ ∷ is) = is

  no-code : {is js : ID} → _≡_ {A = ID} (false ∷ is) (true ∷ js) → ⊥
  no-code e = subst (λ i → starts-low i) e tt
    where
    starts-low : ID → Set
    starts-low (false ∷ _) = ⊤
    starts-low _           = ⊥

code-same : (x y : Var n) (is js : ID) → code x is ≡ code y js → (x ≡ y) × (is ≡ js)
code-same {suc n} (inl tt) (inl tt) is js e = refl , tail-same e
code-same {suc n} (inl _)  (inr y)  is js e = ⊥-elim (no-code e)
code-same {suc n} (inr x)  (inl _)  is js e = ⊥-elim (no-code (sym e))
code-same {suc n} (inr x)  (inr y)  is js e = let p , q = code-same x y is js (tail-same e) in cong inr p , q

one-four : (f g : Four n) → all-four f ≡ all-four g → f ≡ g
one-four (four a b c e) (four a′ b′ c′ e′) h =
  let p , h₁ = code-same a a′ _ _ h
      q , h₂ = code-same b b′ _ _ h₁
      r , h₃ = code-same c c′ _ _ h₂
      s , _  = code-same e e′ _ _ h₃
  in all-same p q r s
  where
  all-same : {a a′ b b′ c c′ e e′ : Var _} → a ≡ a′ → b ≡ b′ → c ≡ c′ → e ≡ e′ → four a b c e ≡ four a′ b′ c′ e′
  all-same refl refl refl refl = refl

------------------------------------------------------------------------
-- 3. THE TABLE

private
  forced-is : (v : Nat) (f : Nat → A) → forced v f ≡ f v
  forced-is zero    f = refl
  forced-is (suc v) f = refl

  ready-is : (t : Table) (f : Table → A) → ready t f ≡ f t
  ready-is none         f = refl
  ready-is (node _ _ _) f = refl

module _ (as : Family (Block j) n) where

  -- Each answer is right for every four with its key.
  Sound : Table → Set
  Sound t = (f : Four n) (v : Nat) → v ∈ find (all-four f) t → v ≡ fresh as f

  nothing-yet : Sound none
  nothing-yet f v ()

  one-more : (g : Four n) (v : Nat) (t : Table) → v ≡ fresh as g → Sound t → Sound (insert (all-four (tidy g)) v t)
  one-more g v t h s f w m = by (sameID (all-four (tidy g)) (all-four f)) refl (subst (w ∈_) (find-insert (all-four (tidy g)) (all-four f) v t) m)
    where
    by : (b : Bool) → sameID (all-four (tidy g)) (all-four f) ≡ b → w ∈ add b v (find (all-four f) t) → w ≡ fresh as f
    by true  e (inl p) = trans (sym p) (trans h (trans (sym (tidy-fresh as g)) (cong (fresh as) (one-four (tidy g) f (same-key _ _ e)))))
    by true  e (inr m) = s f w m
    by false e m       = s f w m

  module _ (x y z : Var n) (S : Maybe (Solved j)) (h : (w : Var n) → with-solved S (at as w) ≡ fresh as (four x y z w)) where

    along-sound  : (ms : List (Four n)) (t : Table) → Sound t → Sound (along as x y z S ms t)
    if-new-sound : (w : Var n) (ms : List (Four n)) (t : Table) (vs : List Nat) → Sound t → Sound (if-new as x y z w S ms t (all-four (tidy (four x y z w))) vs)
    along-sound []                  t s = s
    along-sound (four _ _ _ w ∷ ms) t s = if-new-sound w ms t (find (all-four (tidy (four x y z w))) t) s
    if-new-sound w ms t (_ ∷ _) s = along-sound ms t s
    if-new-sound w ms t []      s = subst Sound (sym (forced-is (with-solved S (at as w)) (λ v → along as x y z S ms (insert (all-four (tidy (four x y z w))) v t))))
      (along-sound ms _ (one-more (four x y z w) _ t (h w) s))

  solved-sound : (p : Plan n) (t : Table) → Sound t → Sound (solved-in as p t)
  solved-sound []                           t s = s
  solved-sound ([] ∷ gs)                    t s = solved-sound gs t s
  solved-sound (ms@(four x y z _ ∷ _) ∷ gs) t s = subst Sound (sym (ready-is (along as x y z S ms t) (solved-in as gs)))
    (solved-sound gs _ (along-sound x y z S (λ w → fourth-right (joint (joint (at as x) (at as y)) (at as z)) (at as w)) ms t s))
    where S = solve-block (joint (joint (at as x) (at as y)) (at as z))

  reply-right : (t : Table) → Sound t → (f : Four n) → or-fresh as f (find (all-four (tidy f)) t) ≡ fresh as f
  reply-right t s f = by (find (all-four (tidy f)) t) (s (tidy f))
    where
    by : (vs : List Nat) → ((v : Nat) → v ∈ vs → v ≡ fresh as (tidy f)) → or-fresh as f vs ≡ fresh as f
    by []      h = refl
    by (v ∷ _) h = trans (h v (inl refl)) (tidy-fresh as f)

  -- For any plan, also one that has nothing to do with the requests
  batch-right : (p : Plan n) (fs : List (Four n)) → batch as p fs ≡ fresh-all as fs
  batch-right p fs = by fs
    where
    t = solved-in as p none
    by : (fs : List (Four n)) → batch as p fs ≡ fresh-all as fs
    by []       = refl
    by (f ∷ fs) = both-same (reply-right t (solved-sound p none nothing-yet) f) (by fs)
      where
      both-same : {v w : Nat} {vs ws : List Nat} → v ≡ w → vs ≡ ws → v ∷ vs ≡ w ∷ ws
      both-same refl refl = refl
