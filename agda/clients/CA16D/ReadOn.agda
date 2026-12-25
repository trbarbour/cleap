{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA16D, part 2. A client that asks a list a yes-or-no question and, on yes, goes
-- on to read THE SAME list. Its answers don't show by which route the question was
-- answered, so they are a sum over routes. `kept` is the client that shows the route
-- too. It makes the same search, and each of its answers has at most one part.
module CA16D.ReadOn where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Types
open import Link.Follow
open import CA10G.Sequence using (then≅; then-final)
open import CA13G.Source
open import CA13G.Same
open import CA13G.Observe
open import CA13G.Correspond using (Reads; reads; source; labels)
open import CA13I.Replay using (each-of; on-answers)
open import CA16D.State

------------------------------------------------------------------------
-- 1. A search and a map

search-map  : {A B : Set} (f : A → B) (n : Nat) (δ : Decisions) (t : Tree A) → search n δ (mapᵀ f t) ≡ on-answers f (search n δ t)
search-mapC : {A B : Set} (f : A → B) (m : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
            → searchC m n δ i (mapᵀ f l) (mapᵀ f r) ≡ on-answers f (searchC m n δ i l r)
search-map f n δ (ret _)        = refl
search-map f n δ fail           = refl
search-map f n δ (choice i l r) = search-mapC f (decided i δ) n δ i l r
search-mapC f (just false) n       δ i l r = search-map f n δ l
search-mapC f (just true)  n       δ i l r = search-map f n δ r
search-mapC f nothing      zero    δ i l r = refl
search-mapC f nothing      (suc n) δ i l r = trans (joined (search-map f n _ l) (search-map f n _ r)) (over (search n _ l) (search n _ r))
  where
  joined : {o o′ p p′ : Outcome _} → o ≡ o′ → p ≡ p′ → join o p ≡ join o′ p′
  joined refl refl = refl
  each-++ : (xs ys : List _) → each-of f xs ++ each-of f ys ≡ each-of f (xs ++ ys)
  each-++ []       ys = refl
  each-++ (x ∷ xs) ys = cong (f x ∷_) (each-++ xs ys)
  over : (o p : Outcome _) → join (on-answers f o) (on-answers f p) ≡ on-answers f (join o p)
  over (outcome xs s) (outcome ys q) = cong (λ zs → outcome zs (both s q)) (each-++ xs ys)

------------------------------------------------------------------------
-- 2. The client

-- The part for an answer on top of what the question read. An answer that doesn't go
-- with the yes or no has none, and neither have two parts that clash.
serve : {B : Set} → Listᵖ → (B → Listᵖ) → Bool → Maybe B → Maybe Listᵖ
serve p q true  (just b) = p ⊔ˡ q b
serve p q true  nothing  = nothing
serve p q false (just _) = nothing
serve p q false nothing  = just p

module _ {A B : Set} (O : Observation A) (yes? : A → Bool) (P : Observation B) where

  -- What is done with the yes or no: `nothing` on no, and on yes the second reading.
  resume : Listᴸ → Bool → Tree (Maybe B)
  resume t true  = mapᵀ just (look P t)
  resume t false = ret nothing

  -- The question is put to `t` and the second reading is of `u`. To read on is the case
  -- that they are one list. The state is handed on by `>>=ᵀ`.
  asked-then : Listᴸ → Listᴸ → Tree (Maybe B)
  asked-then t u = mapᵀ yes? (look O t) >>=ᵀ resume u

  read-on : Listᴸ → Tree (Maybe B)
  read-on t = asked-then t t

  kept-then : Listᴸ → Listᴸ → Tree (A × Maybe B)
  kept-then t u = look O t >>=ᵀ λ a → resume u (yes? a) >>=ᵀ λ z → ret (a , z)

  kept : Listᴸ → Tree (A × Maybe B)
  kept t = kept-then t t

  -- To show the route costs the search nothing: it is the same tree but for its answers.
  forget : (t u : Listᴸ) → mapᵀ snd (kept-then t u) ≡ asked-then t u
  forget t u = trans (then-assoc (look O t) _ _)
    (trans (then-cong (look O t) λ a → trans (then-assoc (resume u (yes? a)) _ _) (then-ret (resume u (yes? a)))) (sym (then-assoc (look O t) _ _)))

  -- So at every fuel the answers come in the same ORDER, and the status is the same.
  in-order-too : (n : Nat) (δ : Decisions) (t u : Listᴸ) → search n δ (asked-then t u) ≡ on-answers snd (search n δ (kept-then t u))
  in-order-too n δ t u = trans (cong (search n δ) (sym (forget t u))) (search-map snd n δ (kept-then t u))

------------------------------------------------------------------------
-- 3. The part that an answer needs together with its route: one, or none

  part : A → Maybe B → Maybe Listᵖ
  part a z = serve (needs O a) (needs P) (yes? a) z

  private
    eqᶻ : Discrete (Maybe B)
    eqᶻ = maybes (equals P)
    eqʷ : Discrete (A × Maybe B)
    eqʷ = pairs (equals O) eqᶻ
    just-inj : {x y : B} → just x ≡ just y → x ≡ y
    just-inj {x} = cong λ { nothing → x ; (just z) → z }

    -- Only the route `a` leads to an answer with `a` in it.
    this-route : (u : Listᴸ) (a : A) (z : Maybe B) (δ : Decisions) (a′ : A) → Derivation δ (resume u (yes? a′) >>=ᵀ λ z → ret (a′ , z)) (a , z) → a′ ≡ a
    this-route u a z δ a′ d with equals O a′ a
    ... | yes e = e
    ... | no n  = ⊥-elim (then-none δ (resume u (yes? a′)) _ (λ _ _ e → n (cong fst e)) d)

    second : (u : Listᴸ) (a : A) (b : B) (δ : Decisions) → δ ⊢ ((mapᵀ just (look P u) >>=ᵀ λ z → ret (a , z)) , (a , just b)) ≋ (demandᴸ u (needs P b) , tt)
    second u a b = same-map {f = a ,_} {v = just b} eqᶻ eqʷ (λ _ → cong snd)
      (same-map {f = just} {v = b} (equals P) eqᶻ (λ _ → just-inj) (meets P u b))

  -- One demand after the other, for any two lists.
  in-turn : (t u : Listᴸ) (a : A) (b : B) → yes? a ≡ true → (δ : Decisions)
          → δ ⊢ (kept-then t u , (a , just b)) ≋ ((demandᴸ t (needs O a) >>=ᵀ λ _ → demandᴸ u (needs P b)) , tt)
  in-turn t u a b h = same-then (equals O) (meets O t a) (this-route u a (just b))
    λ δ → subst (λ y → δ ⊢ ((resume u y >>=ᵀ λ z → ret (a , z)) , (a , just b)) ≋ (demandᴸ u (needs P b) , tt)) (sym h) (second u a b δ)

  answered-no : (t u : Listᴸ) (a : A) → yes? a ≡ false → (δ : Decisions) → δ ⊢ (kept-then t u , (a , nothing)) ≋ (demandᴸ t (needs O a) , tt)
  answered-no t u a h δ = same-trans (same-then (equals O) {m = ret tt} {w = tt} (meets O t a) (this-route u a nothing)
    (λ δ → subst (λ y → δ ⊢ ((resume u y >>=ᵀ λ z → ret (a , z)) , (a , nothing)) ≋ (ret tt , tt)) (sym h) (same-ret (yes-yes eqʷ tts))) δ) (dropped _ δ)

  private
    -- An answer that doesn't go with the yes or no of its route.
    no-second : (u : Listᴸ) (a : A) (b : B) → yes? a ≡ false → (δ : Decisions) → Derivation δ (resume u (yes? a) >>=ᵀ λ z → ret (a , z)) (a , just b) → ⊥
    no-second u a b h δ d = nothing≢just (cong snd (subst (λ y → Derivation δ (resume u y >>=ᵀ λ z → ret (a , z)) (a , just b)) h d))
    has-second : (u : Listᴸ) (a : A) → yes? a ≡ true → (δ : Decisions) → Derivation δ (resume u (yes? a) >>=ᵀ λ z → ret (a , z)) (a , nothing) → ⊥
    has-second u a h δ d = then-none δ (look P u) _ (λ _ b e → nothing≢just (sym (cong snd e)))
      (subst (λ t → Derivation δ t (a , nothing)) (then-assoc (look P u) _ _) (subst (λ y → Derivation δ (resume u y >>=ᵀ λ z → ret (a , z)) (a , nothing)) h d))

  -- `Front`: no gaps in what the question reads.
  kept-part : ((a : A) → Front (needs O a)) → (t : Listᴸ) (a : A) (z : Maybe B) (m : Listᵖ) → part a z ≡ just m
            → (δ : Decisions) → δ ⊢ (kept t , (a , z)) ≋ (demandᴸ t m , tt)
  kept-part f t a z m e = at (yes? a) refl z e
    where
    at : (y : Bool) → yes? a ≡ y → (z : Maybe B) → serve (needs O a) (needs P) y z ≡ just m → (δ : Decisions) → δ ⊢ (kept t , (a , z)) ≋ (demandᴸ t m , tt)
    at true  h (just b) e δ = same-trans (in-turn t t a b h δ) (read-twice t (needs O a) (needs P b) m (f a) e δ)
    at true  h nothing  e δ = ⊥-elim (nothing≢just e)
    at false h (just b) e δ = ⊥-elim (nothing≢just e)
    at false h nothing  e δ = subst (λ m → δ ⊢ (kept t , (a , nothing)) ≋ (demandᴸ t m , tt)) (cong (λ { nothing → m ; (just x) → x }) e) (answered-no t t a h δ)

  -- Where there is no part, that route never leads to that answer.
  kept-none : (t : Listᴸ) (a : A) (z : Maybe B) → part a z ≡ nothing → (δ : Decisions) → Derivation δ (kept t) (a , z) → ⊥
  kept-none t a z e δ = at (yes? a) refl z e
    where
    -- A derivation goes through the route `a` itself.
    through : (z : Maybe B) → ((δ : Decisions) → Derivation δ (resume t (yes? a) >>=ᵀ λ z → ret (a , z)) (a , z) → ⊥) → Derivation δ (kept t) (a , z) → ⊥
    through z n = then-none δ (look O t) _ λ δ a′ d → n δ (subst (λ a′ → Derivation δ (resume t (yes? a′) >>=ᵀ λ z → ret (a′ , z)) (a , z)) (this-route t a z δ a′ d) d)
    at : (y : Bool) → yes? a ≡ y → (z : Maybe B) → serve (needs O a) (needs P) y z ≡ nothing → Derivation δ (kept t) (a , z) → ⊥
    at true  h (just b) e d = never-both t (needs O a) (needs P b) e δ (to (ways (in-turn t t a b h δ)) d)
    at true  h nothing  e d = through nothing (has-second t a h) d
    at false h (just b) e d = through (just b) (no-second t a b h) d
    at false h nothing  e d = ⊥-elim (nothing≢just (sym e))

  -- On a no there is no second reading, whichever list it would have been of.
  not-after-no : (t u : Listᴸ) (a : A) (b : B) → yes? a ≡ false → (δ : Decisions) → Derivation δ (kept-then t u) (a , just b) → ⊥
  not-after-no t u a b h δ = then-none δ (look O t) _ λ δ a′ d → no-second u a b h δ
    (subst (λ a′ → Derivation δ (resume u (yes? a′) >>=ᵀ λ z → ret (a′ , z)) (a , just b)) (this-route u a (just b) δ a′ d) d)

  -- Without `Front` the same holds of the ways, and of the states by lookup.
  kept-part-≈ : (t : Listᴸ) (a : A) (b : B) (m : Listᵖ) → yes? a ≡ true → needs O a ⊔ˡ needs P b ≡ just m
              → (δ : Decisions) → Corresponds δ (kept t) (a , just b) (demandᴸ t m) tt
  kept-part-≈ t a b m h e δ = let same c k = in-turn t t a b h δ ; c′ , k′ = read-twice-≈ t (needs O a) (needs P b) m e δ in
    (c ∘≅ c′) , λ d i → trans (cong (decided i) (k d)) (k′ (to c d) i)

------------------------------------------------------------------------
-- 4. The sum over routes

  -- What a list has, by parts: `W m` are the ways to a part, and `mark m w` the state at the end of one.
  module _ (W : Listᵖ → Set) (mark : (m : Listᵖ) → W m → Decisions) where

    Way : Maybe Listᵖ → Set
    Way nothing  = ⊥
    Way (just m) = W m

    marked : (j : Maybe Listᵖ) → Way j → Decisions
    marked nothing  ()
    marked (just m) w = mark m w

    Routes : Maybe B → Set
    Routes z = Σ A λ a → Way (part a z)

    -- One to one, and with the SAME LIST of decisions at the end. Two routes to one
    -- answer are two ways to it, and so are two ways along one route.
    by-routes : ((a : A) → Front (needs O a)) → (t : Listᴸ) (δ : Decisions) → ((m : Listᵖ) → Reads δ (demandᴸ t m , tt) (W m) (mark m))
              → (z : Maybe B) → Reads δ (read-on t , z) (Routes z) (λ { (a , w) → marked (part a z) w })
    by-routes f t δ r z = subst (λ u → Reads δ (u , z) (Routes z) (λ { (a , w) → marked (part a z) w })) (forget t t) (reads
      (then≅ δ (kept t) _ ∘≅ only-z ∘≅ Σ≅ λ a → source (at a (part a z) refl))
      (λ p → trans (then-final δ (kept t) _ p) (end-of (to (then≅ δ (kept t) _) p))))
      where
      at : (a : A) (j : Maybe Listᵖ) → part a z ≡ j → Reads δ (kept t , (a , z)) (Way j) (marked j)
      at a nothing  e = reads (iso (λ d → kept-none t a z e δ d) (λ ()) (λ d → ⊥-elim (kept-none t a z e δ d)) (λ ())) λ d → ⊥-elim (kept-none t a z e δ d)
      at a (just m) e = let same c k = kept-part f t a z m e δ in reads (c ∘≅ source (r m)) λ d → trans (k d) (labels (r m) (to c d))

      Cut : Set
      Cut = Σ (A × Maybe B) λ w → Σ (Derivation δ (kept t) w) λ d → snd w ≡ z
      only-z : Cut ≅ Σ A λ a → Derivation δ (kept t) (a , z)
      only-z = iso (λ { ((a , _) , d , refl) → a , d }) (λ { (a , d) → (a , z) , d , refl }) (λ { (_ , _ , refl) → refl }) (λ _ → refl)
      end-of : (x : Cut) → let a , d = to only-z x in final δ (kept t) (fst (snd x)) ≡ marked (part a z) (to (source (at a (part a z) refl)) d)
      end-of ((a , _) , d , refl) = labels (at a (part a z) refl) d
