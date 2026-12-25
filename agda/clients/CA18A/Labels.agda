{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18A, two runs side by side: CA14G's machine on a tree, and the same machine on the
-- tree with CA17A's labels. A state of the first comes with an observer, which says
-- something of each derivation behind it. `Follows` says that the second state is the first
-- one with those observations as labels. Every transition keeps it, if the observer goes
-- through CA14G's own account of that transition. So nothing about the order is proved here
-- again: the labelled run has it from CA17A, and this says whose labels they are.
module CA18A.Labels where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA11F.Machine using (Item; item; onto)
open import CA14G.Machine
open import CA14G.Demand
open import CA17A.Words using (Word; mark; word; wordC)
open import CA18A.Hidden using (landed-onto; onto-none; onto-more; onto-step)
open Keep

private variable
  A B : Set

------------------------------------------------------------------------
-- What an observer says of each position of a list, in the order of the list

observed : (xs : List A) → ((v : A) → v ∈ xs → B) → List B
observed []       o = []
observed (x ∷ xs) o = o x (inl refl) ∷ observed xs (λ v m → o v (inr m))

observed-same : (xs : List A) (o p : (v : A) → v ∈ xs → B) → ((v : A) (m : v ∈ xs) → o v m ≡ p v m) → observed xs o ≡ observed xs p
observed-same []       o p h = refl
observed-same (x ∷ xs) o p h = joined (h x (inl refl)) (observed-same xs _ _ λ v m → h v (inr m))
  where
  joined : {a b : B} {as bs : List B} → a ≡ b → as ≡ bs → a ∷ as ≡ b ∷ bs
  joined refl refl = refl

observed-++ : (xs ys : List A) (o : (v : A) → v ∈ (xs ++ ys) → B)
            → observed (xs ++ ys) o ≡ observed xs (λ v m → o v (∈-++ˡ xs m)) ++ observed ys (λ v m → o v (∈-++ʳ xs m))
observed-++ []       ys o = refl
observed-++ (x ∷ xs) ys o = cong (o x (inl refl) ∷_) (observed-++ xs ys (λ v m → o v (inr m)))

-- Two parts, each with an observer of its own.
observed-parts : (xs ys : List A) (o : (v : A) → (v ∈ xs) ⊎ (v ∈ ys) → B)
               → observed (xs ++ ys) (λ v m → o v (∈-++⁻ xs m)) ≡ observed xs (λ v m → o v (inl m)) ++ observed ys (λ v m → o v (inr m))
observed-parts xs ys o = trans (observed-++ xs ys _)
  (observed-same xs _ _ (λ v m → cong (o v) (to-from (∈-++ xs) (inl m))) ⊹ observed-same ys _ _ (λ v m → cong (o v) (to-from (∈-++ xs) (inr m))))
  where
  _⊹_ : {as bs cs ds : List B} → as ≡ cs → bs ≡ ds → as ++ bs ≡ cs ++ ds
  refl ⊹ refl = refl

-- What is held is turned round when it is handed over, and the account turns with it.
observed-onto : (vs ys : List A) (o : (v : A) → (v ∈ vs) ⊎ (v ∈ ys) → B)
              → onto (observed vs (λ v m → o v (inl m))) (observed ys (λ v m → o v (inr m))) ≡ observed (onto vs ys) (λ v m → o v (to (landed-onto vs ys) m))
observed-onto []       ys o = observed-same ys _ _ (λ v m → cong (o v) (sym (onto-none ys m)))
observed-onto (x ∷ vs) ys o = trans (observed-onto vs (x ∷ ys) (λ v m → o v (onto-step {vs = vs} {ys = ys} m)))
  (observed-same (onto vs (x ∷ ys)) _ _ (λ v m → cong (o v) (sym (onto-more x vs ys m))))

------------------------------------------------------------------------
-- The second state is the first one with labels

Labelled : (δ : Decisions) (t : Tree A) → ((v : A) → Derivation δ t v → B) → (Word → A → B) → Set
Labelled {A = A} δ t o g = (v : A) (d : Derivation δ t v) → o v d ≡ g (word δ t (v , d)) v

Pending : (k : List (Item A)) → List (Item B) → ((v : A) → pendingᴰ k v → B) → Set
Pending []               []       o = ⊤
Pending []               (_ ∷ _)  o = ⊥
Pending (_ ∷ _)          []       o = ⊥
Pending {A = A} {B = B} (item n δ t ∷ k) (j ∷ k′) o =
  (Σ (Word → A → B) λ g → (j ≡ item n δ (mark g t)) × Labelled δ t (λ v d → o v (inl d)) g) × Pending k k′ (λ v p → o v (inr p))

Waits : (ws : List (Waiting A)) → List (Waiting B) → ((v : A) → waitingᴰ ws v → B) → Set
Waits []                   []       o = ⊤
Waits []                   (_ ∷ _)  o = ⊥
Waits (_ ∷ _)              []       o = ⊥
Waits {A = A} {B = B} (waits δ i l r ∷ ws) (w ∷ ws′) o =
  (Σ (Word → A → B) λ g → (w ≡ waits δ i (mark (λ u → g (false ∷ u)) l) (mark (λ u → g (true ∷ u)) r))
    × ((v : A) (d : DerivationC nothing δ i l r v) → o v (inl d) ≡ g (wordC nothing δ i l r (v , d)) v)) × Waits ws ws′ (λ v p → o v (inr p))

record Follows (σ : State A) (τ : State B) (o : (v : A) → Behind σ v → B) : Set where
  constructor follows
  field
    held    : latest τ ≡ observed (latest σ) (λ v m → o v (inl m))
    pending : Pending (now σ) (now τ) (λ v p → o v (inr (inl p)))
    waiting : Waits (later σ) (later τ) (λ v p → o v (inr (inr p)))
open Follows public

------------------------------------------------------------------------
-- One transition

advance-follows  : (vs : List A) (ws : List (Waiting A)) (n : Nat) (δ : Decisions) (t : Tree A) (k : List (Item A)) (τ : State B)
                   (o : (v : A) → Behind (state vs (item n δ t ∷ k) ws) v → B) (g : Word → A → B) (k′ : List (Item B))
                 → latest τ ≡ observed vs (λ v m → o v (inl m)) → Labelled δ t (λ v d → o v (inr (inl (inl d)))) g
                 → Pending k k′ (λ v p → o v (inr (inl (inr p)))) → Waits ws (later τ) (λ v p → o v (inr (inr p)))
                 → Follows (advance vs ws n δ t k) (advance (latest τ) (later τ) n δ (mark g t) k′) (λ v b → o v (to (advance-behind vs ws n δ t k) b))
advanceC-follows : (d : Maybe Bool) (vs : List A) (ws : List (Waiting A)) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (k : List (Item A)) (τ : State B)
                   (o : (v : A) → (v ∈ vs) ⊎ ((DerivationC d δ i l r v ⊎ pendingᴰ k v) ⊎ waitingᴰ ws v) → B) (g : Word → A → B) (k′ : List (Item B))
                 → latest τ ≡ observed vs (λ v m → o v (inl m)) → ((v : A) (e : DerivationC d δ i l r v) → o v (inr (inl (inl e))) ≡ g (wordC d δ i l r (v , e)) v)
                 → Pending k k′ (λ v p → o v (inr (inl (inr p)))) → Waits ws (later τ) (λ v p → o v (inr (inr p)))
                 → Follows (advanceC d vs ws n δ i l r k) (advanceC d (latest τ) (later τ) n δ i (mark (λ u → g (false ∷ u)) l) (mark (λ u → g (true ∷ u)) r) k′)
                           (λ v b → o v (to (advanceC-behind d vs ws n δ i l r k) b))
advance-follows vs ws n δ (ret x)        k τ o g k′ h e p w = follows (joined (sym (e x refl)) h) p w
  where
  joined : {a b : _} {as bs : List _} → a ≡ b → as ≡ bs → a ∷ as ≡ b ∷ bs
  joined refl refl = refl
advance-follows vs ws n δ (choice i l r) k τ o g k′ h e p w = advanceC-follows (decided i δ) vs ws n δ i l r k τ o g k′ h e p w
advance-follows vs ws n δ fail           k τ o g k′ h e p w = follows h p w
advanceC-follows (just false) vs ws n       δ i l r k τ o g k′ h e p w = follows h ((_ , refl , e) , p) w
advanceC-follows (just true)  vs ws n       δ i l r k τ o g k′ h e p w = follows h ((_ , refl , e) , p) w
advanceC-follows nothing      vs ws zero    δ i l r k τ o g k′ h e p w = follows h p ((g , refl , e) , w)
advanceC-follows nothing      vs ws (suc n) δ i l r k τ o g k′ h e p w =
  follows h ((_ , refl , λ v d → e v (inl d)) , (_ , refl , λ v d → e v (inr d)) , p) w

pending-same : (k : List (Item A)) (k′ : List (Item B)) (o p : (v : A) → pendingᴰ k v → B) → ((v : A) (d : pendingᴰ k v) → o v d ≡ p v d) → Pending k k′ o → Pending k k′ p
pending-same []               []       o p h x                  = tt
pending-same (item n δ t ∷ k) (_ ∷ k′) o p h ((g , e , l) , x) = (g , e , λ v d → trans (sym (h v (inl d))) (l v d)) , pending-same k k′ _ _ (λ v d → h v (inr d)) x

-- A choice that waited is now two items, in front of those that were opened before it.
two-sides : {δ : Decisions} {i : ID} {l r : Tree A} {v : A} {K W : Set}
          → (Derivation ((i , false) ∷ δ) l v ⊎ (Derivation ((i , true) ∷ δ) r v ⊎ K)) ⊎ W → K ⊎ (DerivationC nothing δ i l r v ⊎ W)
two-sides (inl (inl d))       = inr (inl (inl d))
two-sides (inl (inr (inl d))) = inr (inl (inr d))
two-sides (inl (inr (inr k))) = inl k
two-sides (inr w)             = inr (inr w)

opened-follows : (g : Nat) (ws : List (Waiting A)) (ws′ : List (Waiting B)) (k : List (Item A)) (k′ : List (Item B)) (o : (v : A) → pendingᴰ k v ⊎ waitingᴰ ws v → B)
               → Pending k k′ (λ v p → o v (inl p)) → Waits ws ws′ (λ v p → o v (inr p))
               → Pending (opened g ws k) (opened g ws′ k′) (λ v p → o v (to (opened-behind g ws k) p))
opened-follows g []                   []        k k′ o p w = p
opened-follows g (waits δ i l r ∷ ws) (_ ∷ ws′) k k′ o p ((f , refl , e) , w) =
  pending-same (opened g ws k₂) (opened g ws′ _) _ _ same (opened-follows g ws ws′ k₂ _ (λ v x → o v (two-sides {δ = δ} {i} {l} {r} x)) ((_ , refl , λ v d → e v (inl d)) , (_ , refl , λ v d → e v (inr d)) , p) w)
  where
  k₂ = item g ((i , false) ∷ δ) l ∷ item g ((i , true) ∷ δ) r ∷ k
  same : (v : _) (p : pendingᴰ (opened g ws k₂) v) → o v (two-sides {δ = δ} {i} {l} {r} (to (opened-behind g ws k₂) p)) ≡ o v (to (opened-behind g (waits δ i l r ∷ ws) k) p)
  same v p with to (opened-behind g ws k₂) p
  ... | inl (inl d)       = refl
  ... | inl (inr (inl d)) = refl
  ... | inl (inr (inr q)) = refl
  ... | inr w             = refl

tick-follows : (grow : Nat → Nat) (s : Search A) (s′ : Search B) (o : (v : A) → Behind (now′ s) v → B)
             → gap s′ ≡ gap s → Follows (now′ s) (now′ s′) o
             → (gap (tick grow s′) ≡ gap (tick grow s)) × Follows (now′ (tick grow s)) (now′ (tick grow s′)) (λ v b → o v (to (tick-behind grow s) b))
tick-follows grow (search′ g (state vs [] []))               (search′ _ (state us [] []))          o refl f = refl , f
tick-follows grow (search′ g (state vs [] ws@(_ ∷ _)))       (search′ _ (state us [] ws′@(_ ∷ _))) o refl (follows h p w) = refl ,
  follows h (opened-follows g ws ws′ [] [] (λ v x → o v (inr x)) tt w) tt
tick-follows grow (search′ g (state vs (item n δ t ∷ k) ws)) (search′ _ (state us (_ ∷ k′) ws′)) o refl (follows h ((l , refl , e) , p) w) =
  refl , advance-follows vs ws n δ t k (state us k′ ws′) o l k′ h e p w
tick-follows grow (search′ g (state vs [] []))      (search′ _ (state us [] (_ ∷ _))) o e (follows h p ())
tick-follows grow (search′ g (state vs [] (_ ∷ _))) (search′ _ (state us [] []))      o e (follows h p ())
tick-follows grow (search′ g (state vs [] _))       (search′ _ (state us (_ ∷ _) _))  o e (follows h () w)
tick-follows grow (search′ g (state vs (_ ∷ _) _))  (search′ _ (state us [] _))       o e (follows h () w)

ticks-follow : (grow : Nat → Nat) (q : Nat) (s : Search A) (s′ : Search B) (o : (v : A) → Behind (now′ s) v → B)
             → gap s′ ≡ gap s → Follows (now′ s) (now′ s′) o
             → (gap (ticks grow q s′) ≡ gap (ticks grow q s)) × Follows (now′ (ticks grow q s)) (now′ (ticks grow q s′)) (λ v b → o v (to (ticks-behind grow q s) b))
ticks-follow grow zero    s s′ o e f = e , f
ticks-follow grow (suc q) s s′ o e f = let e′ , f′ = tick-follows grow s s′ o e f in ticks-follow grow q (tick grow s) (tick grow s′) _ e′ f′

------------------------------------------------------------------------
-- An observer counts only by what it says

waits-same : (ws : List (Waiting A)) (ws′ : List (Waiting B)) (o p : (v : A) → waitingᴰ ws v → B) → ((v : A) (d : waitingᴰ ws v) → o v d ≡ p v d) → Waits ws ws′ o → Waits ws ws′ p
waits-same []                   []       o p h x                  = tt
waits-same (waits δ i l r ∷ ws) (_ ∷ ws′) o p h ((g , e , f) , x) = (g , e , λ v d → trans (sym (h v (inl d))) (f v d)) , waits-same ws ws′ _ _ (λ v d → h v (inr d)) x

follows-same : (σ : State A) (τ : State B) (o p : (v : A) → Behind σ v → B) → ((v : A) (b : Behind σ v) → o v b ≡ p v b) → Follows σ τ o → Follows σ τ p
follows-same (state vs k ws) (state us k′ ws′) o p h (follows a b c) =
  follows (trans a (observed-same vs _ _ λ v m → h v (inl m))) (pending-same k k′ _ _ (λ v d → h v (inr (inl d))) b) (waits-same ws ws′ _ _ (λ v d → h v (inr (inr d))) c)

------------------------------------------------------------------------
-- Handing over what is held

-- What is left was there before.
kept : (σ : State A) {v : A} → Behind (snd (collect σ)) v → Behind σ v
kept (state vs k ws) (inr x) = inr x

first-of : {C : Set} → C ⊎ ⊥ → C
first-of (inl c) = c

-- What is handed over was held.
was-held : (σ : State A) {v : A} → v ∈ fst (collect σ) → v ∈ latest σ
was-held (state vs k ws) m = first-of (to (landed-onto vs []) m)

collect-follows : (σ : State A) (τ : State B) (o : (v : A) → Behind σ v → B) → Follows σ τ o
                → (fst (collect τ) ≡ observed (fst (collect σ)) (λ v m → o v (inl (was-held σ m)))) × Follows (snd (collect σ)) (snd (collect τ)) (λ v b → o v (kept σ b))
collect-follows (state vs k ws) (state _ k′ ws′) o (follows refl p w) =
  observed-onto vs [] (λ v m → o v (inl (first-of m))) , follows refl p w
