{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11J: a reader of the search with compressed paths and a waiting `join` that
-- follows that search itself, as CA11D.Operational does for the plain trie. It goes down
-- the tree with the store that the search had there, and names neither the list of
-- decisions, nor the runtime's search, nor the equality of outcomes. That it agrees with
-- the certificate of CA11J.Certified, which is carried along that equality, is a theorem.
module CA11J.Compressed where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Meaning.Demand using (Val)
open import CA10A.Answers
open import CA10A.Provider using (Follows)
open import CA11C.Compressed
open import CA11C.Agreement using (_≃_; start; left-successor; right-successor; waits; waitsC)
open import CA10E.Budgets using (either)
open import CA10J.Linked
open import CA10J.RightFirst using (rightward; left-first; right-first)
open import CA11D.Maps
open import CA11D.Square
open import CA11D.Store using (reindex; carried-reads)
open import CA11J.Engines using (Engine; _with-join_; compressed; waiting; search-by)
open import CA11J.Certified using (as-runtime; answers-of; to-runtime; from-runtime)

------------------------------------------------------------------------
-- The reader, and its own account of a path

Path  : {A : Set} → Trie Bool → Tree A → A → Set
PathC : {A : Set} → Maybe Bool → Trie Bool → ID → Tree A → Tree A → A → Set
Path τ (ret w)        v = w ≡ v
Path τ (choice i l r) v = PathC (at τ i) τ i l r v
Path τ fail           v = ⊥
PathC (just false) τ i l r v = Path τ l v
PathC (just true)  τ i l r v = Path τ r v
PathC nothing      τ i l r v = Path (put i false τ) l v ⊎ Path (put i true τ) r v

walk  : {A : Set} {v : A} (n : Nat) (τ : Trie Bool) (t : Tree A) → v ∈ answers (waitingFrom n τ t) → Path τ t v
walkC : {A : Set} {v : A} (d : Maybe Bool) (n : Nat) (τ : Trie Bool) (i : ID) (l r : Tree A) → v ∈ answers (waitingFromC d n τ i l r) → PathC d τ i l r v
walk n τ (ret w)        (inl e) = e
walk n τ (choice i l r) m       = walkC (at τ i) n τ i l r m
walkC (just false) n       τ i l r m = walk n τ l m
walkC (just true)  n       τ i l r m = walk n τ r m
walkC nothing      (suc n) τ i l r m =
  either (walk n (put i false τ) l) (walk n (put i true τ) r) (∈-++⁻ (answers (waitingFrom n (put i false τ) l)) m)

------------------------------------------------------------------------
-- A path of the store as one of the runtime's derivations, when their lookups agree

-- (`τ ≃ δ` is an equation for each key, which doesn't determine the two, so they are given.)

private variable
  A : Set
  v : A

listed  : (τ : Trie Bool) (δ : Decisions) → τ ≃ δ → (t : Tree A) → Path τ t v → Derivation δ t v
listedC : (d : Maybe Bool) (τ : Trie Bool) (δ : Decisions) → τ ≃ δ → (i : ID) (l r : Tree A) → PathC d τ i l r v → DerivationC d δ i l r v
listed τ δ s (ret w) e = e
listed {v = v} τ δ s (choice i l r) d = listedC (decided i δ) τ δ s i l r (subst (λ o → PathC o τ i l r v) (s i) d)
listedC (just false) τ δ s i l r d = listed τ δ s l d
listedC (just true)  τ δ s i l r d = listed τ δ s r d
listedC nothing      τ δ s i l r d = either (listed _ _ (left-successor τ δ s i) l) (listed _ _ (right-successor τ δ s i) r) d

------------------------------------------------------------------------
-- The theorem: read by the search's own walk, or carried to the reference and read there

private
  carry-trans : {r s u : Outcome A} (p : r ≡ s) (q : s ≡ u) (m : v ∈ answers r) → reindex (trans p q) m ≡ reindex q (reindex p m)
  carry-trans refl q m = refl

  -- A lookup's answer replaced by an equal one, in the path and in the position.
  walk-lookup : {d d′ : Maybe Bool} (e : d ≡ d′) (n : Nat) (τ : Trie Bool) (i : ID) (l r : Tree A) (m : v ∈ answers (waitingFromC d n τ i l r))
              → subst (λ o → PathC o τ i l r v) e (walkC d n τ i l r m)
              ≡ walkC d′ n τ i l r (reindex (cong (λ o → waitingFromC o n τ i l r) e) m)
  walk-lookup refl n τ i l r m = refl

  either-same : {B C : Set} (x : B ⊎ C) → either (λ b → b) (λ c → c) x ≡ x
  either-same (inl b) = refl
  either-same (inr c) = refl

module _ (n : Nat) (τ : Trie Bool) (δ : Decisions) (s : τ ≃ δ) (i : ID) (l r : Tree A) where
  -- The equations of the two sides of an open choice.
  on-left : waitingFrom n (put i false τ) l ≡ search n ((i , false) ∷ δ) l
  on-left = waits n {put i false τ} {(i , false) ∷ δ} (left-successor τ δ s i) l
  on-right : waitingFrom n (put i true τ) r ≡ search n ((i , true) ∷ δ) r
  on-right = waits n {put i true τ} {(i , true) ∷ δ} (right-successor τ δ s i) r

  -- Each side of the list is carried along its own.
  sides : (m : v ∈ answers (waitingFromC nothing (suc n) τ i l r))
        → ∈-++⁻ (answers (search n ((i , false) ∷ δ) l)) (reindex (waitsC nothing (suc n) {τ} {δ} s i l r) m)
        ≡ either (reindex on-left) (reindex on-right) (∈-++⁻ (answers (waitingFrom n (put i false τ) l)) m)
  sides m
    with waitingFrom n (put i false τ) l | waits n {put i false τ} {(i , false) ∷ δ} (left-successor τ δ s i) l
       | waitingFrom n (put i true τ) r | waits n {put i true τ} {(i , true) ∷ δ} (right-successor τ δ s i) r
  ... | _ | refl | _ | refl = sym (either-same _)

walks  : (n : Nat) (τ : Trie Bool) (δ : Decisions) (s : τ ≃ δ) (t : Tree A) (m : v ∈ answers (waitingFrom n τ t))
       → listed τ δ s t (walk n τ t m) ≡ sound n δ t (reindex (waits n {τ} {δ} s t) m)
walksC : (d : Maybe Bool) (n : Nat) (τ : Trie Bool) (δ : Decisions) (s : τ ≃ δ) (i : ID) (l r : Tree A) (m : v ∈ answers (waitingFromC d n τ i l r))
       → listedC d τ δ s i l r (walkC d n τ i l r m) ≡ soundC d n δ i l r (reindex (waitsC d n {τ} {δ} s i l r) m)
walks n τ δ s (ret w) (inl e) = refl
walks n τ δ s (choice i l r) m =
  trans (cong (listedC (decided i δ) τ δ s i l r) (walk-lookup (s i) n τ i l r m))
  (trans (walksC (decided i δ) n τ δ s i l r (reindex looked m))
         (cong (soundC (decided i δ) n δ i l r) (sym (carry-trans looked (waitsC (decided i δ) n {τ} {δ} s i l r) m))))
  where looked = cong (λ o → waitingFromC o n τ i l r) (s i)
walksC (just false) n       τ δ s i l r m = walks n τ δ s l m
walksC (just true)  n       τ δ s i l r m = walks n τ δ s r m
walksC nothing      (suc n) τ δ s i l r m =
  trans (per-side (∈-++⁻ (answers (waitingFrom n (put i false τ) l)) m)) (cong (soundJ n δ i l r) (sym (sides n τ δ s i l r m)))
  where
  per-side : (x : _ ⊎ _) → listedC nothing τ δ s i l r (either (walk n _ l) (walk n _ r) x)
                         ≡ soundJ n δ i l r (either (reindex (on-left n τ δ s i l r)) (reindex (on-right n τ δ s i l r)) x)
  per-side (inl a) = cong inl (walks n _ _ (left-successor τ δ s i) l a)
  per-side (inr b) = cong inr (walks n _ _ (right-successor τ δ s i) r b)

------------------------------------------------------------------------
-- The certificate whose reader is the walk

engine : Engine
engine = compressed with-join waiting

module _ (p : Linked) (n : Nat) where

  compressedly : Outcome (Val (ty p))
  compressedly = search-by engine n (shape p)

  own-reader : {v : Val (ty p)} → v ∈ answers compressedly → Derivation [] (shape p) v
  own-reader m = listed leaf [] start (shape p) (walk n leaf (shape p) m)

  -- `answers-of` keeps CA10A's separate law with the walk as the named reader: the
  -- induced certificate isn't a rearranged one.
  induced-follows : Follows (answers-of engine p n) (link p) own-reader
  induced-follows {v} m = trans (cong (to (link p v)) (carried-reads (as-runtime engine n (shape p)) (left-first p n) m))
    (trans (to-from (link p v) _) (sym (walks n leaf [] start (shape p) m)))

  own-reads : {v : Val (ty p)} (m : v ∈ answers compressedly) → from (link p v) (own-reader m) ≡ founded (answers-of engine p n) m
  own-reads {v} m = trans (cong (from (link p v)) (sym (induced-follows m))) (from-to (link p v) _)

  -- Its reader is the walk. The other three fields come from the induced certificate,
  -- through the equation above.
  compressed-first : Answers {ty p} (source p) compressedly
  compressed-first = record
    { founded = λ {v} m → from (link p v) (own-reader m)
    ; once    = λ m m′ e → once induced m m′ (trans (sym (own-reads m)) (trans e (own-reads m′)))
    ; all     = all induced
    ; agrees  = λ x m → trans (agrees induced x m) (sym (own-reads m))
    }
    where induced = answers-of engine p n

  own-to-induced : compressed-first ⇒ answers-of engine p n
  own-to-induced = keeping (λ m → m) (λ m → sym (own-reads m))

  induced-to-own : answers-of engine p n ⇒ compressed-first
  induced-to-own = keeping (λ m → m) own-reads

------------------------------------------------------------------------
-- The squares with this store. Both runs may be cut.

module _ (p : Linked) where

  -- To the list, and back.
  to-list : (n : Nat) → compressed-first p n ⇒ left-first p n
  to-list n = own-to-induced p n then to-runtime engine p n

  to-compressed : (n : Nat) → left-first p n ⇒ compressed-first p n
  to-compressed n = from-runtime engine p n then induced-to-own p n

  grow-compressed : (n m : Nat) → n ≤ m → compressed-first p n ⇒ compressed-first p m
  grow-compressed n m q = to-list n then grow-left p n m q then to-compressed m

  turn-compressed : (n : Nat) → compressed-first p n ⇒ right-first p n
  turn-compressed n = to-list n then turn p n

  -- The store's own run with more fuel and then the other order, against the other order
  -- first and more fuel for that search.
  compressed-square : (n m : Nat) (q : n ≤ m) {v : Val (ty p)} (x : v ∈ answers (compressedly p n))
              → move (turn-compressed m) (move (grow-compressed n m q) x) ≡ move (grow-right p n m q) (move (turn-compressed n) x)
  compressed-square n m q = square (grow-compressed n m q) (turn-compressed m) (turn-compressed n) (grow-right p n m q)

  -- Once the target has finished, a client's own lookup is one of these routes.
  compressed-placed : (n m : Nat) (q : n ≤ m) (y : Exhausted (status (rightward p m))) {v : Val (ty p)} (x : v ∈ answers (compressedly p n))
              → part-of (compressed-first p n) (right-first p m) y x ≡ move (turn-compressed m) (move (grow-compressed n m q) x)
  compressed-placed n m q y = one-map (into-finished (compressed-first p n) (right-first p m) y) (grow-compressed n m q then turn-compressed m)
