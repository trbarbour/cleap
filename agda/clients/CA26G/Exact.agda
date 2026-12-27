{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26G, the theorems. Under coverage `updates` holds exactly the rows of CA24L's table that
-- were halted at fuel `f` and are won or lost at `f + g`, each once, with the new end. Put into
-- the old table it gives the new results. Together with `longer` it gives the new table.
module CA26G.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_==_)
open import Kics.Bag using (to ; from ; from-to ; ∈-each ; yes ; no ; unique ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; sameID ; decided)
open import CA14C.Program using (Keys ; Bits ; map ; select)
open import CA14C.Paths using (select-in ; map-in)
open import CA14C.Order using (each-++)
open import CA14C.Project using (size)
open import CA15C.Finite using () renaming (Once to No-repeats)
open import CA18D.Word using (length ; open-keysC ; known ; shut ; Consistent ; need ; sameID-sound ; sameID-self)
open import CA18D.Paths using (fitting-once)
open import CA18D.Order using (walk ; walkC ; walk-fitting)
open import CA19B.Plan using (Route)
open import CA19B.Table using (follow ; completions ; unguarded)
open import CA20C.Ends using (End ; Kind ; won ; lost ; halted ; ends ; endsC ; step ; Goes-on)
open import CA20C.Assign using (assigned ; assigned-named ; drawn-bit ; fate ; fateC ; side)
open import CA20C.Partition using (Covers ; CoversC) renaming (place to end-of)
open import CA20C.Order using (assignments ; assignments-once ; by-path ; by-path-once)
open import CA21G.Position using (Place ; onto ; two^)
open import CA21G.Exact using (all-places ; as-walk ; walk-size)
open import CA22G.Exact using (_!_ ; mapped)
open import CA22G.Success using (top ; rest)
open import CA23H.Page using (halves)
open import CA23H.Exact using (halves-step ; stepped)
open import CA24L.Slice using (table ; own-place)
open import CA24L.Exact using (permuted ; places-own)
open import CA26G.Update

private variable
  A B C : Set

------------------------------------------------------------------------
-- Lists

private
  two : {xs xs′ ys ys′ : List A} → xs ≡ xs′ → ys ≡ ys′ → xs ++ ys ≡ xs′ ++ ys′
  two refl refl = refl

  the : A → Maybe A → A
  the _ (just x) = x
  the x nothing  = x

  nil : (xs : List A) → xs ++ [] ≡ xs
  nil []       = refl
  nil (x ∷ xs) = cong (x ∷_) (nil xs)

  map-++ : (g : A → B) (xs ys : List A) → map g (xs ++ ys) ≡ map g xs ++ map g ys
  map-++ g []       ys = refl
  map-++ g (x ∷ xs) ys = cong (g x ∷_) (map-++ g xs ys)

  map-map : (g : B → C) (h : A → B) (xs : List A) → map g (map h xs) ≡ map (λ x → g (h x)) xs
  map-map g h []       = refl
  map-map g h (x ∷ xs) = cong (g (h x) ∷_) (map-map g h xs)

  map-id : (xs : List A) → map (λ x → x) xs ≡ xs
  map-id []       = refl
  map-id (x ∷ xs) = cong (x ∷_) (map-id xs)

  size-map : (g : A → B) (xs : List A) → size (map g xs) ≡ size xs
  size-map g []       = refl
  size-map g (_ ∷ xs) = cong suc (size-map g xs)

  -- Functions that agree on the members of the list
  map-on : (g h : A → B) (xs : List A) → ((x : A) → x ∈ xs → g x ≡ h x) → map g xs ≡ map h xs
  map-on g h []       e = refl
  map-on g h (x ∷ xs) e = trans (cong (_∷ map g xs) (e x (inl refl))) (cong (h x ∷_) (map-on g h xs λ y i → e y (inr i)))

  select-on : (p q : A → Bool) (xs : List A) → ((x : A) → x ∈ xs → p x ≡ q x) → select p xs ≡ select q xs
  select-on p q []       e = refl
  select-on p q (x ∷ xs) e with p x | q x | e x (inl refl)
  ... | true  | .true  | refl = cong (x ∷_) (select-on p q xs λ y i → e y (inr i))
  ... | false | .false | refl = select-on p q xs λ y i → e y (inr i)

  select-++ : (p : A → Bool) (xs ys : List A) → select p (xs ++ ys) ≡ select p xs ++ select p ys
  select-++ p []       ys = refl
  select-++ p (x ∷ xs) ys with p x
  ... | true  = cong (x ∷_) (select-++ p xs ys)
  ... | false = select-++ p xs ys

  select-map : (p : B → Bool) (g : A → B) (xs : List A) → select p (map g xs) ≡ map g (select (λ x → p (g x)) xs)
  select-map p g []       = refl
  select-map p g (x ∷ xs) with p (g x)
  ... | true  = cong (g x ∷_) (select-map p g xs)
  ... | false = select-map p g xs

  no-one : (p : A → Bool) (xs : List A) → ((x : A) → x ∈ xs → p x ≡ false) → select p xs ≡ []
  no-one p []       e = refl
  no-one p (x ∷ xs) e with p x | e x (inl refl)
  ... | false | _ = no-one p xs λ y i → e y (inr i)

  all-of : (p : A → Bool) (xs : List A) → ((x : A) → x ∈ xs → p x ≡ true) → select p xs ≡ xs
  all-of p []       e = refl
  all-of p (x ∷ xs) e with p x | e x (inl refl)
  ... | true | _ = cong (x ∷_) (all-of p xs λ y i → e y (inr i))

  !-map : (g : A → B) (xs : List A) (k : Nat) → map g xs ! k ≡ mapped g (xs ! k)
  !-map g []       k       = refl
  !-map g (x ∷ xs) zero    = refl
  !-map g (x ∷ xs) (suc k) = !-map g xs k

  !-left : (xs ys : List A) (k : Nat) {x : A} → xs ! k ≡ just x → (xs ++ ys) ! k ≡ just x
  !-left (_ ∷ xs) ys zero    e = e
  !-left (_ ∷ xs) ys (suc k) e = !-left xs ys k e

  !-right : (xs ys : List A) (k : Nat) → (xs ++ ys) ! (size xs + k) ≡ ys ! k
  !-right []       ys k = refl
  !-right (x ∷ xs) ys k = !-right xs ys k

  hit : (xs : List A) (k : Nat) {x : A} → xs ! k ≡ just x → x ∈ xs
  hit (y ∷ xs) zero    {x} e = inl (cong (the x) e)
  hit (y ∷ xs) (suc k) e = inr (hit xs k e)

  place-of : (xs : List A) {x : A} → x ∈ xs → Σ Nat λ k → xs ! k ≡ just x
  place-of (_ ∷ xs) (inl e) = 0 , cong just e
  place-of (_ ∷ xs) (inr i) = let k , e = place-of xs i in suc k , e

  position : (xs : List A) {x : A} → x ∈ xs → Nat
  position (_ ∷ xs) (inl _) = 0
  position (_ ∷ xs) (inr i) = suc (position xs i)

  position-hit : (xs : List A) (k : Nat) {x : A} (e : xs ! k ≡ just x) → position xs (hit xs k e) ≡ k
  position-hit (y ∷ xs) zero    e = refl
  position-hit (y ∷ xs) (suc k) e = cong suc (position-hit xs k e)

  one-place : (xs : List A) → No-repeats xs → (j k : Nat) {x : A} → xs ! j ≡ just x → xs ! k ≡ just x → j ≡ k
  one-place xs o j k p q = trans (sym (position-hit xs j p)) (trans (cong (position xs) (o _ (hit xs j p) (hit xs k q))) (position-hit xs k q))

  select-once : (p : A → Bool) (xs : List A) → No-repeats xs → No-repeats (select p xs)
  select-once p xs o y q r = trans (sym (from-to s q)) (trans (cong (from s) (pair-same (o y _ _) (bit-once _ _))) (from-to s r))
    where
    s = select-in p xs y
    pair-same : {P Q : Set} {a a′ : P} {b b′ : Q} → a ≡ a′ → b ≡ b′ → (a , b) ≡ (a′ , b′)
    pair-same refl refl = refl
    bit-once : {b : Bool} (e e′ : b ≡ true) → e ≡ e′
    bit-once {b} = unique (λ { false false → yes refl ; false true → no (λ ()) ; true false → no (λ ()) ; true true → yes refl })

  and-false : (a : Bool) → (a && false) ≡ false
  and-false true  = refl
  and-false false = refl

  and-true : (a : Bool) → (a && true) ≡ a
  and-true true  = refl
  and-true false = refl

  both-true : (a b : Bool) → (a && b) ≡ true → (a ≡ true) × (b ≡ true)
  both-true true b e = refl , e

  same-list : (xs ys : List A) → ((k : Nat) → xs ! k ≡ ys ! k) → xs ≡ ys
  same-list []       []       e = refl
  same-list []       (y ∷ ys) e with e 0
  ... | ()
  same-list (x ∷ xs) []       e with e 0
  ... | ()
  same-list (x ∷ xs) (y ∷ ys) e = trans (cong (_∷ xs) (cong (the x) (e 0))) (cong (y ∷_) (same-list xs ys λ k → e (suc k)))

------------------------------------------------------------------------
-- 1. What is kept can be brought up to date again and again. No coverage is needed.

private
  further-deeper : (g : Nat) (i : ID) (b : Bool) (ss : List (Stop A)) → further g (map (deeper i b) ss) ≡ map (deeper i b) (further g ss)
  further-deeper g i b []       = refl
  further-deeper g i b (s ∷ ss) = trans (two (sym (map-map (deeper i b) (below (route s)) _)) (further-deeper g i b ss)) (sym (map-++ (deeper i b) (map (below (route s)) (stopsC nothing g (given s) (key s) (left s) (right s))) (further g ss)))

further-stops : (f g : Nat) (δ : Decisions) (t : Tree A) → further g (stops f δ t) ≡ stops (f + g) δ t
further-stops f g δ (ret v)        = refl
further-stops f g δ fail           = refl
further-stops {A} f g δ (choice i l r) = go (decided i δ) f
  where
  go : (c : Maybe Bool) (f : Nat) → further g (stopsC c f δ i l r) ≡ stopsC c (f + g) δ i l r
  go (just false) f       = further-stops f g δ l
  go (just true)  f       = further-stops f g δ r
  go nothing      zero    = trans (nil _) (map-id _)
  go nothing      (suc f) = trans (each-++ _ (map (deeper i false) (stops f _ l)) _) (two (one false l) (one true r))
    where
    one : (b : Bool) (t : Tree A) → further g (map (deeper i b) (stops f ((i , b) ∷ δ) t)) ≡ map (deeper i b) (stops (f + g) ((i , b) ∷ δ) t)
    one b t = trans (further-deeper g i b (stops f _ t)) (cong (map (deeper i b)) (further-stops f g _ t))

------------------------------------------------------------------------
-- 2. The new ends, with their rows, are the rows of all paths at `f + g`, without those whose
-- own path had ended at `f` and those of another kind.

private
  new-deeper : (want : Kind A → Bool) (g : Nat) (i : ID) (b : Bool) (ss : List (Stop A)) → new-ends want g (map (deeper i b) ss) ≡ map (step i b) (new-ends want g ss)
  new-deeper want g i b []       = refl
  new-deeper want g i b (s ∷ ss) = trans (two (sym (map-map (step i b) (behind (route s)) _)) (new-deeper want g i b ss)) (sym (map-++ (step i b) (map (behind (route s)) (select (λ e → want (snd e)) (endsC nothing g (given s) (key s) (left s) (right s)))) (new-ends want g ss)))

  new-split : (want : Kind A → Bool) (f g : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → new-ends want g (stopsC nothing (suc f) δ i l r)
            ≡ map (step i false) (new-ends want g (stops f ((i , false) ∷ δ) l)) ++ map (step i true) (new-ends want g (stops f ((i , true) ∷ δ) r))
  new-split want f g δ i l r = trans (each-++ _ (map (deeper i false) (stops f _ l)) _) (two (new-deeper want g i false (stops f _ l)) (new-deeper want g i true (stops f _ r)))

  places-step : (m : Nat) (ws : Keys m) (δ : Decisions) (i : ID) (b : Bool) (es : List (End A)) → all-places m ws δ (map (step i b) es) ≡ map (onto i b) (all-places m ws ((i , b) ∷ δ) es)
  places-step m ws δ i b []       = refl
  places-step m ws δ i b (e ∷ es) = trans (two (sym (map-map (onto i b) (_, e) (completions m ws ((i , b) ∷ δ) (fst e)))) (places-step m ws δ i b es)) (sym (map-++ (onto i b) (map (_, e) (completions m ws ((i , b) ∷ δ) (fst e))) _))

  places-split : (m : Nat) (ws : Keys m) (δ : Decisions) (i : ID) (ls rs : List (End A)) → all-places m ws δ (map (step i false) ls ++ map (step i true) rs)
               ≡ map (onto i false) (all-places m ws ((i , false) ∷ δ) ls) ++ map (onto i true) (all-places m ws ((i , true) ∷ δ) rs)
  places-split m ws δ i ls rs = trans (each-++ _ (map (step i false) ls) _) (two (places-step m ws δ i false ls) (places-step m ws δ i true rs))

  -- Choosing ends is choosing rows by their ends.
  places-select : (m : Nat) (ws : Keys m) (δ : Decisions) (q : End A → Bool) (es : List (End A)) → all-places m ws δ (select q es) ≡ select (λ p → q (snd p)) (all-places m ws δ es)
  places-select m ws δ q []       = refl
  places-select {A} m ws δ q (e ∷ es) = trans (go (q e) refl) (sym (select-++ _ (its e) _))
    where
    its : End A → List (Place m A)
    its e = map (_, e) (completions m ws δ (fst e))
    kind : (p : Place m A) → p ∈ its e → q (snd p) ≡ q e
    kind p i = let _ , _ , u = to (map-in (_, e) (completions m ws δ (fst e)) p) i in cong (λ p → q (snd p)) (sym u)
    go : (b : Bool) → q e ≡ b → all-places m ws δ (CA14C.Program.keep-if b e (select q es)) ≡ select (λ p → q (snd p)) (its e) ++ select (λ p → q (snd p)) (all-places m ws δ es)
    go true  u = two (sym (all-of _ (its e) λ p i → trans (kind p i) u)) (places-select m ws δ q es)
    go false u = two (sym (no-one _ (its e) λ p i → trans (kind p i) u)) (places-select m ws δ q es)

module _ {A : Set} (want : Kind A → Bool) (m : Nat) (ws : Keys m) (δ₀ : Decisions) (g : Nat) where

  private
    α : Bits m → ID → Bool
    α ρ = assigned m ws δ₀ ρ

  -- The new end is wanted, and the row's own path was halted with `f`.
  Newly : Nat → Decisions → Tree A → Place m A → Bool
  Newly f δ t (ρ , e) = want (snd e) && out-of-fuel (snd (fate (α ρ) f δ t))

  private
    NewlyC : Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → Place m A → Bool
    NewlyC c f δ i l r (ρ , e) = want (snd e) && out-of-fuel (snd (fateC (α ρ) c f δ i l r))

  sparse  : (f : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t
          → all-places m ws δ (new-ends want g (stops f δ t)) ≡ select (Newly f δ t) (all-places m ws δ (ends (f + g) δ t))
  sparseC : (c : Maybe Bool) (f : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → CoversC c m ws δ i l r
          → all-places m ws δ (new-ends want g (stopsC c f δ i l r)) ≡ select (NewlyC c f δ i l r) (all-places m ws δ (endsC c (f + g) δ i l r))
  sparse f δ (ret v)        h = sym (no-one (Newly f δ (ret v)) (all-places m ws δ (([] , won v) ∷ [])) λ p _ → and-false (want (snd (snd p))))
  sparse f δ fail           h = sym (no-one (Newly f δ fail) (all-places m ws δ (([] , lost) ∷ [])) λ p _ → and-false (want (snd (snd p))))
  sparse f δ (choice i l r) h = sparseC (decided i δ) f δ i l r h
  sparseC (just false) f       δ i l r h           = sparse f δ l h
  sparseC (just true)  f       δ i l r h           = sparse f δ r h
  sparseC nothing      zero    δ i l r h           = trans (cong (all-places m ws δ) (trans (nil _) (map-id (select (λ e → want (snd e)) es))))
    (trans (places-select m ws δ (λ e → want (snd e)) es) (select-on (λ p → want (snd (snd p))) (NewlyC nothing zero δ i l r) (all-places m ws δ es) λ p _ → sym (and-true (want (snd (snd p))))))
    where es = endsC nothing g δ i l r
  sparseC nothing      (suc f) δ i l r (n , h , k) = trans (cong (all-places m ws δ) (new-split want f g δ i l r))
    (trans (places-split m ws δ i (new-ends want g (stops f _ l)) (new-ends want g (stops f _ r)))
    (trans (two (half false l h refl) (half true r k refl))
    (trans (sym (select-++ N (map (onto i false) (all-places m ws _ (ends (f + g) _ l))) _))
      (cong (select N) (sym (places-split m ws δ i (ends (f + g) _ l) (ends (f + g) _ r)))))))
    where
    N = NewlyC nothing (suc f) δ i l r
    half : (b : Bool) (t : Tree A) → Covers m ws ((i , b) ∷ δ) t → side b l r ≡ t
         → map (onto i b) (all-places m ws ((i , b) ∷ δ) (new-ends want g (stops f ((i , b) ∷ δ) t))) ≡ select N (map (onto i b) (all-places m ws ((i , b) ∷ δ) (ends (f + g) ((i , b) ∷ δ) t)))
    half b t c e = trans (cong (map (onto i b)) (trans (sparse f _ t c) (select-on (Newly f _ t) (λ p → N (onto i b p)) (all-places m ws _ (ends (f + g) _ t)) same))) (sym (select-map N (onto i b) (all-places m ws ((i , b) ∷ δ) (ends (f + g) _ t))))
      where
      same : (p : Place m A) → p ∈ all-places m ws ((i , b) ∷ δ) (ends (f + g) ((i , b) ∷ δ) t) → Newly f ((i , b) ∷ δ) t p ≡ N (onto i b p)
      same (ρ , e₁) j = cong (λ x → want (snd e₁) && out-of-fuel x) (sym (turn b (α ρ i) bit-is e))
        where
        x = to (∈-each (ends (f + g) _ t) _) j
        completes : Consistent m (follow ((i , b) ∷ δ) (fst (fst x))) ws ρ
        completes = let σ , q , u = to (map-in _ (completions m ws _ (fst (fst x))) (ρ , e₁)) (snd (snd x)) in
          subst (λ ρ → Consistent m (follow ((i , b) ∷ δ) (fst (fst x))) ws ρ) (cong fst u) (to (fitting-once m _ ws σ) (subst (σ ∈_) (unguarded m (follow ((i , b) ∷ δ) (fst (fst x))) ws) q))
        bit-is : α ρ i ≡ b
        bit-is = let n′ , q = assigned-named m ws δ₀ ρ i n in trans q (drawn-bit m δ ws ρ i b (from (end-of m ws ρ (f + g) _ t c) (fst x , fst (snd x) , completes)) n′)
        turn : (b c : Bool) → c ≡ b → {t : Tree A} → side b l r ≡ t
             → snd (step i c (side c (fate (α ρ) f ((i , false) ∷ δ) l) (fate (α ρ) f ((i , true) ∷ δ) r))) ≡ snd (fate (α ρ) f ((i , b) ∷ δ) t)
        turn false .false refl refl = refl
        turn true  .true  refl refl = refl

------------------------------------------------------------------------
-- 3. The numbers of a path's rows

-- What was decided stays so.
Keeps : Decisions → Decisions → Set
Keeps δ ε = (j : ID) (c : Bool) → decided j δ ≡ just c → decided j ε ≡ just c

private
  newest : (i : ID) (b : Bool) (δ : Decisions) → decided i ((i , b) ∷ δ) ≡ just b
  newest i b δ with sameID i i | sameID-self i
  ... | true | _ = refl

  open-more : (i : ID) (b : Bool) (δ : Decisions) → decided i δ ≡ nothing → Keeps δ ((i , b) ∷ δ)
  open-more i b δ u j c v with sameID j i in q
  ... | false = v
  ... | true with trans (sym u) (trans (cong (λ k → decided k δ) (sym (sameID-sound j i q))) v)
  ...   | ()

  -- Both sides learn the same bit, or the second one knew it.
  keeps-both : (i : ID) (b : Bool) (δ ε : Decisions) → Keeps δ ε → Keeps ((i , b) ∷ δ) ((i , b) ∷ ε)
  keeps-both i b δ ε h j c v with sameID j i
  ... | true  = v
  ... | false = h j c v

  keeps-known : (i : ID) (b : Bool) (δ ε : Decisions) → Keeps δ ε → decided i ε ≡ just b → Keeps ((i , b) ∷ δ) ε
  keeps-known i b δ ε h u j c v with sameID j i in q
  ... | true  = trans (cong (λ k → decided k ε) (sameID-sound j i q)) (trans u v)
  ... | false = h j c v

  in-map : (g : A → B) (P : B → Set) (xs : List A) → ((x : A) → x ∈ xs → P (g x)) → (y : B) → y ∈ map g xs → P y
  in-map g P xs h y i = let x , j , e = to (map-in g xs y) i in subst P e (h x j)

  -- A path only draws open keys.
  new-keeps : (want : Kind A → Bool) (f g : Nat) (δ : Decisions) (t : Tree A) (e : End A) → e ∈ new-ends want g (stops f δ t) → Keeps δ (follow δ (fst e))
  new-keeps want f g δ (choice i l r) = go (decided i δ) refl f
    where
    all-keep : (g : Nat) (δ : Decisions) (t : Tree _) (e : End _) → e ∈ ends g δ t → Keeps δ (follow δ (fst e))
    all-keepC : (c : Maybe Bool) (g : Nat) (δ : Decisions) (i : ID) (l r : Tree _) → decided i δ ≡ c → (e : End _) → e ∈ endsC c g δ i l r → Keeps δ (follow δ (fst e))
    all-keep g δ (ret v)        _ (inl refl) = λ _ _ u → u
    all-keep g δ fail           _ (inl refl) = λ _ _ u → u
    all-keep g δ (choice i l r) = all-keepC (decided i δ) g δ i l r refl
    all-keepC (just false) g       δ i l r u e          m = all-keep g δ l e m
    all-keepC (just true)  g       δ i l r u e          m = all-keep g δ r e m
    all-keepC nothing      zero    δ i l r u _ (inl refl) = λ _ _ u → u
    all-keepC nothing      (suc g) δ i l r u e          m = by (∈-++⁻ (map (step i false) (ends g _ l)) m)
      where
      half : (b : Bool) (t : Tree _) → e ∈ map (step i b) (ends g ((i , b) ∷ δ) t) → Keeps δ (follow δ (fst e))
      half b t = in-map (step i b) (λ e → Keeps δ (follow δ (fst e))) (ends g _ t) (λ x j k c v → all-keep g _ t x j k c (open-more i b δ u k c v)) e
      by : (e ∈ map (step i false) (ends g _ l)) ⊎ (e ∈ map (step i true) (ends g _ r)) → Keeps δ (follow δ (fst e))
      by (inl q) = half false l q
      by (inr q) = half true r q
    go : (c : Maybe Bool) → decided i δ ≡ c → (f : Nat) (e : End _) → e ∈ new-ends want g (stopsC c f δ i l r) → Keeps δ (follow δ (fst e))
    go (just false) u f       e m = new-keeps want f g δ l e m
    go (just true)  u f       e m = new-keeps want f g δ r e m
    go nothing      u zero    e m = all-keepC nothing g δ i l r u e (fst (to (select-in _ _ e) (subst (e ∈_) (trans (nil _) (map-id (select (λ e → want (snd e)) (endsC nothing g δ i l r)))) m)))
    go nothing      u (suc f) e m = by (∈-++⁻ (map (step i false) (new-ends want g (stops f _ l))) (subst (e ∈_) (new-split want f g δ i l r) m))
      where
      half : (b : Bool) (t : Tree _) → e ∈ map (step i b) (new-ends want g (stops f ((i , b) ∷ δ) t)) → Keeps δ (follow δ (fst e))
      half b t = in-map (step i b) (λ e → Keeps δ (follow δ (fst e))) (new-ends want g (stops f _ t)) (λ x j k c v → new-keeps want f g _ t x j k c (open-more i b δ u k c v)) e
      by : (e ∈ map (step i false) (new-ends want g (stops f _ l))) ⊎ (e ∈ map (step i true) (new-ends want g (stops f _ r))) → Keeps δ (follow δ (fst e))
      by (inl q) = half false l q
      by (inr q) = half true r q

-- Read at these numbers, the table has the path's rows, one after the other.
spots-exact : (m : Nat) (ws : Keys m) (δ ε : Decisions) → Keeps δ ε → map (walk m δ ws !_) (spots m ws (halves (need m δ ws)) δ ε) ≡ map just (walk m ε ws)
spots-exact zero    _        δ ε h = refl
spots-exact (suc m) (i , is) δ ε h = go (decided i δ) (decided i ε) refl refl
  where
  -- Below one bit of the first key: the numbers of the rest, read in a list that has them all
  below-bit : (b : Bool) (δ′ ε′ : Decisions) → Keeps δ′ ε′ → (ns : List Nat) → map (walk m δ′ is !_) ns ≡ map just (walk m ε′ is)
            → map (map (b ,_) (walk m δ′ is) !_) ns ≡ map just (map (b ,_) (walk m ε′ is))
  below-bit b δ′ ε′ h ns e = trans (map-on _ _ ns (λ k _ → !-map (b ,_) (walk m δ′ is) k)) (trans (sym (map-map (mapped (b ,_)) (walk m δ′ is !_) ns))
    (trans (cong (map (mapped (b ,_))) e) (trans (map-map (mapped (b ,_)) just (walk m ε′ is)) (sym (map-map just (b ,_) (walk m ε′ is))))))
  F T : List (Bits (suc m))
  F = map (false ,_) (walk m ((i , false) ∷ δ) is)
  T = map (true ,_) (walk m ((i , true) ∷ δ) is)
  -- The sizes: the head is the number of rows with `false`.
  sizes : decided i δ ≡ nothing → (b : Bool) → halves (need (suc m) δ (i , is)) ≡ two^ (need m ((i , b) ∷ δ) is) ∷ halves (need m ((i , b) ∷ δ) is)
  sizes u b = trans (cong halves (stepped m δ i is b u)) (halves-step (need m ((i , b) ∷ δ) is))
  ss = halves (need (suc m) δ (i , is))
  front : decided i δ ≡ nothing → (ε′ : Decisions) → Keeps ((i , false) ∷ δ) ε′ → map ((F ++ T) !_) (spots m is (rest ss) ((i , false) ∷ δ) ε′) ≡ map just (map (false ,_) (walk m ε′ is))
  front u ε′ h′ = trans (cong (λ ss → map ((F ++ T) !_) (spots m is ss ((i , false) ∷ δ) ε′)) (cong rest (sizes u false)))
    (first-part _ _ (below-bit false _ ε′ h′ _ (spots-exact m is ((i , false) ∷ δ) ε′ h′)))
    where
    first-part : (ns : List Nat) (ρs : List (Bits (suc m))) → map (F !_) ns ≡ map just ρs → map ((F ++ T) !_) ns ≡ map just ρs
    first-part []       []       e = refl
    first-part (n ∷ ns) (ρ ∷ ρs) e = trans (cong (_∷ _) (!-left F T n (cong first e))) (cong (just ρ ∷_) (first-part ns ρs (cong others e)))
      where
      first : List (Maybe (Bits (suc m))) → Maybe (Bits (suc m))
      first []      = nothing
      first (x ∷ _) = x
      others : List (Maybe (Bits (suc m))) → List (Maybe (Bits (suc m)))
      others []       = []
      others (_ ∷ xs) = xs
  back : decided i δ ≡ nothing → (ε′ : Decisions) → Keeps ((i , true) ∷ δ) ε′ → map ((F ++ T) !_) (map (top ss +_) (spots m is (rest ss) ((i , true) ∷ δ) ε′)) ≡ map just (map (true ,_) (walk m ε′ is))
  back u ε′ h′ = trans (map-map ((F ++ T) !_) (top ss +_) _) (trans (map-on _ _ _ λ k _ → trans (cong (λ s → (F ++ T) ! (s + k)) size-front) (!-right F T k))
    (trans (cong (λ ss → map (T !_) (spots m is ss ((i , true) ∷ δ) ε′)) (cong rest (sizes u true))) (below-bit true _ ε′ h′ _ (spots-exact m is ((i , true) ∷ δ) ε′ h′))))
    where
    size-front : top ss ≡ size F
    size-front = trans (cong top (sizes u false)) (sym (trans (size-map _ (walk m ((i , false) ∷ δ) is)) (walk-size m ((i , false) ∷ δ) is)))
  go : (c d : Maybe Bool) → decided i δ ≡ c → decided i ε ≡ d → map (walkC c m δ i is !_) (spotsC c d m i is ss δ ε) ≡ map just (walkC d m ε i is)
  go (just c) d u v = trans (cong (λ n → map (map (c ,_) (walk m δ is) !_) (spots m is (halves n) δ ε)) (same-need u))
    (trans (below-bit c δ ε h _ (spots-exact m is δ ε h)) (cong (λ d → map just (walkC d m ε i is)) (trans (sym (h i c u)) v)))
    where
    same-need : decided i δ ≡ just c → need (suc m) δ (i , is) ≡ need m δ is
    same-need u = cong (λ c → length (open-keysC (known c) m (shut δ) i is)) u
  go nothing (just false) u v = front u ε (keeps-known i false δ ε h v)
  go nothing (just true)  u v = back u ε (keeps-known i true δ ε h v)
  go nothing nothing      u v = trans (map-++ ((F ++ T) !_) (spots m is (rest ss) _ _) _) (trans (two (front u _ (keeps-both i false δ ε h)) (back u _ (keeps-both i true δ ε h)))
    (sym (map-++ just (map (false ,_) (walk m ((i , false) ∷ ε) is)) _)))

------------------------------------------------------------------------
-- 4. The changes, beside CA24L's two tables

-- A finished path stays as it is with more fuel.
fate-stays : (α : ID → Bool) (f g : Nat) (δ : Decisions) (t : Tree A) → Goes-on (snd (fate α f δ t)) → fate α (f + g) δ t ≡ fate α f δ t
fate-stays α f g δ (ret v)        x = refl
fate-stays α f g δ fail           x = refl
fate-stays α f g δ (choice i l r) x = go (decided i δ) f x
  where
  go : (c : Maybe Bool) (f : Nat) → Goes-on (snd (fateC α c f δ i l r)) → fateC α c (f + g) δ i l r ≡ fateC α c f δ i l r
  go (just false) f       x = fate-stays α f g δ l x
  go (just true)  f       x = fate-stays α f g δ r x
  go nothing      (suc f) x = by (α i) x
    where
    by : (b : Bool) → Goes-on (snd (side b (fate α f ((i , false) ∷ δ) l) (fate α f ((i , true) ∷ δ) r)))
       → step i b (side b (fate α (f + g) ((i , false) ∷ δ) l) (fate α (f + g) ((i , true) ∷ δ) r)) ≡ step i b (side b (fate α f ((i , false) ∷ δ) l) (fate α f ((i , true) ∷ δ) r))
    by false x = cong (step i false) (fate-stays α f g _ l x)
    by true  x = cong (step i true) (fate-stays α f g _ r x)

private
  paired : {m : Nat} → Maybe (Bits m) → End A → Maybe (Place m A)
  paired nothing  e = nothing
  paired (just ρ) e = just (ρ , e)

  -- The row with a change's number, with the change's end
  seen : (m : Nat) → Keys m → Decisions → Change A → Maybe (Place m A)
  seen m ws δ (k , e) = paired (walk m δ ws ! k) e

  seen-rows : (m : Nat) (ws : Keys m) (δ : Decisions) (es : List (End A)) → ((e : End A) → e ∈ es → Keeps δ (follow δ (fst e)))
            → map (seen m ws δ) (at-rows m ws δ (halves (need m δ ws)) es) ≡ map just (all-places m ws δ es)
  seen-rows m ws δ []       h = refl
  seen-rows m ws δ (e ∷ es) h = trans (map-++ (seen m ws δ) (map (_, e) ns) _) (trans (two here (seen-rows m ws δ es λ x i → h x (inr i))) (sym (map-++ just (map (_, e) (completions m ws δ (fst e))) _)))
    where
    ε  = follow δ (fst e)
    ns = spots m ws (halves (need m δ ws)) δ ε
    here : map (seen m ws δ) (map (_, e) ns) ≡ map just (map (_, e) (completions m ws δ (fst e)))
    here = trans (map-map (seen m ws δ) (_, e) ns) (trans (sym (map-map (λ o → paired o e) (walk m δ ws !_) ns)) (trans (cong (map (λ o → paired o e)) (spots-exact m ws δ ε (h e (inl refl))))
      (trans (map-map (λ o → paired o e) just (walk m ε ws)) (trans (sym (map-map just (_, e) (walk m ε ws)))
        (cong (λ ρs → map just (map (_, e) ρs)) (trans (walk-fitting m ε ws) (sym (unguarded m ε ws))))))))

  split-pair : {m : Nat} (o : Maybe (Bits m)) (e : End A) {ρ : Bits m} {e′ : End A} → paired o e ≡ just (ρ , e′) → (o ≡ just ρ) × (e ≡ e′)
  split-pair (just σ) e {ρ} {e′} q = cong (λ x → just (fst (the (ρ , e′) x))) q , cong (λ x → snd (the (ρ , e′) x)) q

  true-pair : (a b : Bool) → a ≡ true → b ≡ true → (a && b) ≡ true
  true-pair a b p q = trans (cong (_&& b) p) q

module _ {A : Set} (m : Nat) (ws : Keys m) (f g : Nat) (δ : Decisions) (t : Tree A) (h : Covers m ws δ t) where

  private
    S = stops f δ t
    W = walk m δ ws
    Fate : Nat → Bits m → End A
    Fate f ρ = fate (assigned m ws δ ρ) f δ t
    PT = all-places m ws δ (ends (f + g) δ t)

    -- A place of the table: the row with the number, and its own end
    at-table : (f k : Nat) (ρ : Bits m) → W ! k ≡ just ρ → table m ws f δ t ! k ≡ just (ρ , Fate f ρ)
    at-table f k ρ e = trans (!-map (own-place m ws f δ t) (assignments m ws δ) k) (cong (mapped _) (trans (cong (_! k) (as-walk m ws δ)) e))

    from-table : (f k : Nat) (ρ : Bits m) (e : End A) → table m ws f δ t ! k ≡ just (ρ , e) → (W ! k ≡ just ρ) × (e ≡ Fate f ρ)
    from-table f k ρ e q = go (W ! k) refl (trans (sym (trans (!-map (own-place m ws f δ t) (assignments m ws δ) k) (cong (λ xs → mapped (own-place m ws f δ t) (xs ! k)) (as-walk m ws δ)))) q)
      where
      go : (o : Maybe (Bits m)) → W ! k ≡ o → mapped (own-place m ws f δ t) o ≡ just (ρ , e) → (W ! k ≡ just ρ) × (e ≡ Fate f ρ)
      go (just σ) u q = trans u (cong (λ x → just (fst (the (ρ , e) x))) q)
        , trans (sym (cong (λ x → snd (the (ρ , e) x)) q)) (cong (λ x → Fate f (fst (the (ρ , e) x))) q)

    own-end : (ρ : Bits m) (e : End A) → (ρ , e) ∈ PT → e ≡ Fate (f + g) ρ
    own-end ρ e i = let σ , _ , q = to (map-in (own-place m ws (f + g) δ t) (assignments m ws δ) (ρ , e)) (from (permuted m ws (f + g) δ t h (ρ , e)) i) in
      trans (sym (cong snd q)) (cong (λ x → Fate (f + g) (fst x)) q)

    halted-kind : (k : Kind A) → out-of-fuel k ≡ true → k ≡ halted
    halted-kind halted e = refl

  module _ (want : Kind A → Bool) where

    private
      N  = Newly want m ws δ g f δ t
      CH = changes want m ws δ g S

      seen-changes : map (seen m ws δ) CH ≡ map just (select N PT)
      seen-changes = trans (seen-rows m ws δ (new-ends want g S) (new-keeps want f g δ t)) (cong (map just) (sparse want m ws δ g f δ t h))

    -- A change has the number of a row that was halted, and its new end, of a wanted kind.
    change-means : (k : Nat) (e : End A) → (k , e) ∈ CH
                 → Σ (Bits m) λ ρ → Σ Route λ r → (table m ws f δ t ! k ≡ just (ρ , r , halted)) × ((table m ws (f + g) δ t ! k ≡ just (ρ , e)) × (want (snd e) ≡ true))
    change-means k e i = let x , j , q = to (map-in just (select N PT) (seen m ws δ (k , e))) (subst (seen m ws δ (k , e) ∈_) seen-changes (from (map-in (seen m ws δ) CH _) ((k , e) , i , refl))) in
      by x (to (select-in N PT x) j) (split-pair (W ! k) e (sym q))
      where
      by : (x : Place m A) → (x ∈ PT) × (N x ≡ true) → (W ! k ≡ just (fst x)) × (e ≡ snd x)
         → Σ (Bits m) λ ρ → Σ Route λ r → (table m ws f δ t ! k ≡ just (ρ , r , halted)) × ((table m ws (f + g) δ t ! k ≡ just (ρ , e)) × (want (snd e) ≡ true))
      by (ρ , e′) (j , n) (u , v) = let wanted , out = both-true (want (snd e′)) _ n in
        ρ , fst (Fate f ρ) , trans (at-table f k ρ u) (cong (λ k → just (ρ , fst (Fate f ρ) , k)) (halted-kind _ out))
        , (trans (at-table (f + g) k ρ u) (cong (λ e → just (ρ , e)) (sym (trans v (own-end ρ e′ j)))) , trans (cong (λ e → want (snd e)) v) wanted)

    -- And each such row is there.
    change-there : (k : Nat) (ρ : Bits m) (r : Route) (e : End A) → table m ws f δ t ! k ≡ just (ρ , r , halted) → table m ws (f + g) δ t ! k ≡ just (ρ , e) → want (snd e) ≡ true → (k , e) ∈ CH
    change-there k ρ r e old new wanted = by (to (map-in (seen m ws δ) CH (just (ρ , e))) (subst (just (ρ , e) ∈_) (sym seen-changes) (from (map-in just (select N PT) _) ((ρ , e) , chosen , refl))))
      where
      at-k = fst (from-table f k ρ _ old)
      chosen : (ρ , e) ∈ select N PT
      chosen = from (select-in N PT (ρ , e)) (to (permuted m ws (f + g) δ t h (ρ , e)) (hit (table m ws (f + g) δ t) k new)
        , true-pair (want (snd e)) _ wanted (cong (λ e → out-of-fuel (snd e)) (sym (snd (from-table f k ρ _ old)))))
      by : (Σ (Change A) λ u → (u ∈ CH) × (seen m ws δ u ≡ just (ρ , e))) → (k , e) ∈ CH
      by ((j , e′) , i , q) = let u , v = split-pair (W ! j) e′ q in subst (_∈ CH) (pair-of (one-place W walk-once j k u at-k) v) i
        where
        pair-of : {a b : Nat} {x y : End A} → a ≡ b → x ≡ y → (a , x) ≡ (b , y)
        pair-of refl refl = refl
        walk-once : No-repeats W
        walk-once = subst No-repeats (as-walk m ws δ) (assignments-once m ws δ t h f)

    -- No row is there twice.
    change-once : (a b k : Nat) (e e′ : End A) → CH ! a ≡ just (k , e) → CH ! b ≡ just (k , e′) → a ≡ b
    change-once a b k e e′ p q = by (change-means k e (hit CH a p))
      where
      G = own-place m ws (f + g) δ t
      BP = by-path m ws δ (ends (f + g) δ t)
      as-rows : select N PT ≡ map G (select (λ ρ → N (G ρ)) BP)
      as-rows = trans (cong (select N) (places-own m ws (f + g) δ t h)) (select-map N G BP)
      row-at : (c : Nat) (e : End A) → CH ! c ≡ just (k , e) → (ρ : Bits m) → W ! k ≡ just ρ → select (λ ρ → N (G ρ)) BP ! c ≡ just ρ
      row-at c e p ρ u = go (select (λ ρ → N (G ρ)) BP ! c) (trans (sym (trans (cong (_! c) (trans seen-changes (trans (cong (map just) as-rows) (map-map just G _)))) (!-map (λ ρ → just (G ρ)) (select (λ ρ → N (G ρ)) BP) c)))
          (trans (!-map (seen m ws δ) CH c) (trans (cong (mapped (seen m ws δ)) p) (cong (λ o → just (paired o e)) u))))
        where
        go : (o : Maybe (Bits m)) → mapped (λ ρ → just (G ρ)) o ≡ just (just (ρ , e)) → o ≡ just ρ
        go (just σ) q = cong (λ x → just (fst (the (ρ , e) (the nothing x)))) q
      by : _ → a ≡ b
      by (ρ , r , old , _) = let u = fst (from-table f k ρ _ old) in
        one-place (select (λ ρ → N (G ρ)) BP) (select-once _ BP (by-path-once m ws δ t h (f + g))) a b (row-at a e p ρ u) (row-at b e′ q ρ u)

  ----------------------------------------------------------------------
  -- 5. The new results, and the new table

  private
    U = updates m ws δ g S
    L = longer m ws δ g S

    same-number : (j k : Nat) → (j == k) ≡ true → j ≡ k
    same-number zero    zero    e = refl
    same-number (suc j) (suc k) e = cong suc (same-number j k e)

    itself : (k : Nat) → (k == k) ≡ true
    itself zero    = refl
    itself (suc k) = itself k

    Found-in : List (Change A) → Nat → Maybe (End A) → Set
    Found-in us k (just e) = (k , e) ∈ us
    Found-in us k nothing  = (e : End A) → (k , e) ∈ us → ⊥

    look-in : (us : List (Change A)) (k : Nat) → Found-in us k (search-for us k)
    look-in []             k = λ _ ()
    look-in ((j , e) ∷ us) k with j == k in q
    ... | true  = inl (cong (_, e) (same-number j k q))
    ... | false = later (search-for us k) (look-in us k)
      where
      later : (o : Maybe (End A)) → Found-in us k o → Found-in ((j , e) ∷ us) k o
      later (just _) i = inr i
      later nothing  n = λ { e′ (inl u) → absurd (trans (sym (trans (cong (λ x → fst x == k) u) (itself k))) q) ; e′ (inr i) → n e′ i }
        where
        absurd : true ≡ false → ⊥
        absurd ()

    goes : (k : Kind A) → out-of-fuel k ≡ false → Goes-on k
    goes (won _) e = tt
    goes lost    e = tt

    kinds : (k : Kind A) → (settled k ≡ true) ⊎ (out-of-fuel k ≡ true)
    kinds (won _) = inl refl
    kinds lost    = inl refl
    kinds halted  = inr refl

    truth : (b : Bool) → (b ≡ true) ⊎ (b ≡ false)
    truth true  = inl refl
    truth false = inr refl

    other-kind : (k : Kind A) → settled k ≡ true → out-of-fuel k ≡ true → ⊥
    other-kind (won _) _ ()
    other-kind lost    _ ()
    other-kind halted  ()

    -- What a list of right changes gives for one row, if it has each row that must be there
    module Row (us : List (Change A)) (sound : (k : Nat) (e : End A) → (k , e) ∈ us → Σ (Bits m) λ ρ → Σ Route λ r → (table m ws f δ t ! k ≡ just (ρ , r , halted)) × (table m ws (f + g) δ t ! k ≡ just (ρ , e)))
               (k : Nat) (ρ : Bits m) (u : W ! k ≡ just ρ) where

      now : End A
      now = or-old (search-for us k) (Fate f ρ)

      found-right : (e : End A) → (k , e) ∈ us → e ≡ Fate (f + g) ρ
      found-right e i = let σ , r , _ , new = sound k e i ; v , w = from-table (f + g) k σ e new in trans w (cong (Fate (f + g)) (cong (the σ) (trans (sym v) u)))

      -- A finished row isn't changed.
      finished : out-of-fuel (snd (Fate f ρ)) ≡ false → now ≡ Fate (f + g) ρ
      finished x = go (search-for us k) (look-in us k)
        where
        go : (o : Maybe (End A)) → Found-in us k o → or-old o (Fate f ρ) ≡ Fate (f + g) ρ
        go (just e) i = found-right e i
        go nothing  _ = sym (fate-stays _ f g δ t (goes _ x))

      -- A row that is in the list gets its new end.
      in-list : (e : End A) → (k , e) ∈ us → now ≡ Fate (f + g) ρ
      in-list e i = go (search-for us k) (look-in us k)
        where
        go : (o : Maybe (End A)) → Found-in us k o → or-old o (Fate f ρ) ≡ Fate (f + g) ρ
        go (just e) i = found-right e i
        go nothing  n = ⊥-elim (n e i)

      -- A row that isn't there keeps its old end.
      not-there : ((e : End A) → (k , e) ∈ us → ⊥) → now ≡ Fate f ρ
      not-there n = go (search-for us k) (look-in us k)
        where
        go : (o : Maybe (End A)) → Found-in us k o → or-old o (Fate f ρ) ≡ Fate f ρ
        go (just e) i = ⊥-elim (n e i)
        go nothing  _ = refl

    was-halted : (k : Nat) (ρ : Bits m) → W ! k ≡ just ρ → out-of-fuel (snd (Fate f ρ)) ≡ true → table m ws f δ t ! k ≡ just (ρ , fst (Fate f ρ) , halted)
    was-halted k ρ u x = trans (at-table f k ρ u) (cong (λ k → just (ρ , fst (Fate f ρ) , k)) (halted-kind _ x))

    means : (want : Kind A → Bool) (k : Nat) (e : End A) → (k , e) ∈ changes want m ws δ g S → Σ (Bits m) λ ρ → Σ Route λ r → (table m ws f δ t ! k ≡ just (ρ , r , halted)) × (table m ws (f + g) δ t ! k ≡ just (ρ , e))
    means want k e i = let ρ , r , old , new , _ = change-means want k e i in ρ , r , old , new

    patched-at : (us : List (Change A)) (j : Nat) (ps : List (Place m A)) (k : Nat) → patched us j ps ! k ≡ mapped (λ p → fst p , or-old (search-for us (j + k)) (snd p)) (ps ! k)
    patched-at us j []       k       = refl
    patched-at us j (p ∷ ps) zero    = cong (λ i → just (fst p , or-old (search-for us i) (snd p))) (sym (plus-zero j))
      where
      plus-zero : (n : Nat) → n + 0 ≡ n
      plus-zero zero    = refl
      plus-zero (suc n) = cong suc (plus-zero n)
    patched-at us j (p ∷ ps) (suc k) = trans (patched-at us (suc j) ps k) (cong (λ i → mapped (λ p → fst p , or-old (search-for us i) (snd p)) (ps ! k)) (sym (+-suc j k)))
      where
      +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
      +-suc zero    b = refl
      +-suc (suc a) b = cong suc (+-suc a b)

    -- Two tables, compared row by row through a reading of their places
    by-rows : {X : Set} (read : Place m A → X) (us : List (Change A)) → ((k : Nat) (ρ : Bits m) → W ! k ≡ just ρ → read (ρ , or-old (search-for us k) (Fate f ρ)) ≡ read (ρ , Fate (f + g) ρ))
            → map read (patched us 0 (table m ws f δ t)) ≡ map read (table m ws (f + g) δ t)
    by-rows read us e = same-list _ _ λ k → trans (!-map read (patched us 0 (table m ws f δ t)) k) (trans (cong (mapped read) (patched-at us 0 (table m ws f δ t) k)) (trans (go k (W ! k) refl) (sym (!-map read (table m ws (f + g) δ t) k))))
      where
      as-mapped : (f k : Nat) → table m ws f δ t ! k ≡ mapped (own-place m ws f δ t) (W ! k)
      as-mapped f k = trans (!-map (own-place m ws f δ t) (assignments m ws δ) k) (cong (λ xs → mapped (own-place m ws f δ t) (xs ! k)) (as-walk m ws δ))
      go : (k : Nat) (o : Maybe (Bits m)) → W ! k ≡ o → mapped read (mapped (λ p → fst p , or-old (search-for us k) (snd p)) (table m ws f δ t ! k)) ≡ mapped read (table m ws (f + g) δ t ! k)
      go k (just ρ) u = trans (cong (λ o → mapped read (mapped (λ p → fst p , or-old (search-for us k) (snd p)) o)) (at-table f k ρ u)) (trans (cong just (e k ρ u)) (sym (cong (mapped read) (at-table (f + g) k ρ u))))
      go k nothing  u = trans (cong (λ o → mapped read (mapped (λ p → fst p , or-old (search-for us k) (snd p)) o)) (trans (as-mapped f k) (cong (mapped _) u))) (sym (cong (mapped read) (trans (as-mapped (f + g) k) (cong (mapped _) u))))

  -- The updates alone give every row its new result: won with its value, lost, or still halted.
  new-results : map (λ p → fst p , snd (snd p)) (patched U 0 (table m ws f δ t)) ≡ map (λ p → fst p , snd (snd p)) (table m ws (f + g) δ t)
  new-results = by-rows (λ p → fst p , snd (snd p)) U λ k ρ u → cong (ρ ,_) (by k ρ u (truth (out-of-fuel (snd (Fate f ρ)))) (kinds (snd (Fate (f + g) ρ))))
    where
    by : (k : Nat) (ρ : Bits m) → W ! k ≡ just ρ → (out-of-fuel (snd (Fate f ρ)) ≡ true) ⊎ (out-of-fuel (snd (Fate f ρ)) ≡ false) → (settled (snd (Fate (f + g) ρ)) ≡ true) ⊎ (out-of-fuel (snd (Fate (f + g) ρ)) ≡ true)
       → snd (or-old (search-for U k) (Fate f ρ)) ≡ snd (Fate (f + g) ρ)
    by k ρ u (inr x) _       = cong snd (Row.finished U (means settled) k ρ u x)
    by k ρ u (inl x) (inl y) = cong snd (Row.in-list U (means settled) k ρ u _ (change-there settled k ρ _ _ (was-halted k ρ u x) (at-table (f + g) k ρ u) y))
    by k ρ u (inl x) (inr y) = trans (cong snd (Row.not-there U (means settled) k ρ u none)) (trans (halted-kind _ x) (sym (halted-kind _ y)))
      where
      none : (e : End A) → (k , e) ∈ U → ⊥
      none e i = let _ , _ , _ , _ , s = change-means settled k e i in other-kind _ (trans (cong (λ e → settled (snd e)) (sym (Row.found-right U (means settled) k ρ u e i))) s) y

  -- With the longer routes of the rows that are halted again, the whole new table
  new-table : patched (U ++ L) 0 (table m ws f δ t) ≡ table m ws (f + g) δ t
  new-table = trans (sym (map-id _)) (trans (by-rows (λ p → p) (U ++ L) λ k ρ u → cong (ρ ,_) (by k ρ u (truth (out-of-fuel (snd (Fate f ρ)))) (kinds (snd (Fate (f + g) ρ))))) (map-id _))
    where
    sound : (k : Nat) (e : End A) → (k , e) ∈ (U ++ L) → Σ (Bits m) λ ρ → Σ Route λ r → (table m ws f δ t ! k ≡ just (ρ , r , halted)) × (table m ws (f + g) δ t ! k ≡ just (ρ , e))
    sound k e i = go (∈-++⁻ U i)
      where
      go : ((k , e) ∈ U) ⊎ ((k , e) ∈ L) → _
      go (inl i) = means settled k e i
      go (inr i) = means out-of-fuel k e i
    by : (k : Nat) (ρ : Bits m) → W ! k ≡ just ρ → (out-of-fuel (snd (Fate f ρ)) ≡ true) ⊎ (out-of-fuel (snd (Fate f ρ)) ≡ false) → (settled (snd (Fate (f + g) ρ)) ≡ true) ⊎ (out-of-fuel (snd (Fate (f + g) ρ)) ≡ true)
       → or-old (search-for (U ++ L) k) (Fate f ρ) ≡ Fate (f + g) ρ
    by k ρ u (inr x) _       = Row.finished (U ++ L) sound k ρ u x
    by k ρ u (inl x) (inl y) = Row.in-list (U ++ L) sound k ρ u _ (∈-++ˡ U (change-there settled k ρ _ _ (was-halted k ρ u x) (at-table (f + g) k ρ u) y))
    by k ρ u (inl x) (inr y) = Row.in-list (U ++ L) sound k ρ u _ (∈-++ʳ U (change-there out-of-fuel k ρ _ _ (was-halted k ρ u x) (at-table (f + g) k ρ u) y))
