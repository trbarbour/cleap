{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18A, whose labels a client's answers have. After any requests, the labels that the
-- labelled run has handed over are what the observer says of the answers of the run itself,
-- position by position, through CA14G's account (`requests-follow`), and for the sessions of
-- CA11J.Rounds too (`serve-follows`). Both are about one stretch of a session, from any state
-- on. What it needs from before is an observer of all that is left, and it leaves one.
module CA18A.Session where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA11F.Machine using (onto)
open import CA14G.Machine
open import CA14G.Demand
open import CA11F.Meaning using (++-assoc)
open import CA11J.Rounds hiding (given)
open import CA11J.RoundsCertified using (Left; Same; as-requests)
open import CA17A.Words using (mark)
open import CA18A.Hidden using (landed-onto; landed-pairs)
open import CA18A.Labels
open Keep

private variable
  A B : Set

------------------------------------------------------------------------
-- One request

-- The labelled run stops where the run itself does.
ask-alike : (grow : Nat → Nat) (k q : Nat) (s : Search A) (s′ : Search B) (o : (v : A) → Behind (now′ s) v → B)
          → gap s′ ≡ gap s → Follows (now′ s) (now′ s′) o → ask grow k q s′ ≡ ticks grow (used (ask-is grow k q s)) s′
ask-alike grow zero    q       s s′ o e f = refl
ask-alike grow (suc k) zero    s s′ o e f = refl
ask-alike grow (suc k) (suc q) (search′ g (state vs [] [])) (search′ _ (state us [] [])) o e f = refl
ask-alike grow (suc k) (suc q) s@(search′ g (state vs [] ws@(_ ∷ _))) s′@(search′ _ (state us [] ws′@(_ ∷ _))) o e f
  with ask-is grow (suc k) q (tick grow s) | ask-alike grow (suc k) q (tick grow s) (tick grow s′) _ (fst (tick-follows grow s s′ o e f)) (snd (tick-follows grow s s′ o e f))
... | asked u w a (inl x) | h = h
... | asked u w a (inr x) | h = h
ask-alike grow (suc k) (suc q) s@(search′ g (state vs (item n δ t ∷ p) ws)) s′@(search′ _ (state us (_ ∷ p′) ws′)) o e f@(follows _ ((l , refl , _) , _) _)
  with ask-is grow (still t k) q (tick grow s) | ask-alike grow (still t k) q (tick grow s) (tick grow s′) _ (fst (tick-follows grow s s′ o e f)) (snd (tick-follows grow s s′ o e f))
... | asked u w a (inl x) | h = trans (cong (λ j → ask grow j q (tick grow s′)) (still-mark l t k)) h
  where
  still-mark : (l : _) (t : Tree _) (k : Nat) → still (mark l t) k ≡ still t k
  still-mark l (ret _)        k = refl
  still-mark l (choice _ _ _) k = refl
  still-mark l fail           k = refl
... | asked u w a (inr x) | h = trans (cong (λ j → ask grow j q (tick grow s′)) (still-mark l t k)) h
  where
  still-mark : (l : _) (t : Tree _) (k : Nat) → still (mark l t) k ≡ still t k
  still-mark l (ret _)        k = refl
  still-mark l (choice _ _ _) k = refl
  still-mark l fail           k = refl
ask-alike grow (suc k) (suc q) (search′ g (state vs [] []))      (search′ _ (state us [] (_ ∷ _))) o e (follows h p ())
ask-alike grow (suc k) (suc q) (search′ g (state vs [] (_ ∷ _))) (search′ _ (state us [] []))      o e (follows h p ())
ask-alike grow (suc k) (suc q) (search′ g (state vs [] _))       (search′ _ (state us (_ ∷ _) _))  o e (follows h () w)
ask-alike grow (suc k) (suc q) (search′ g (state vs (_ ∷ _) _))  (search′ _ (state us [] _))       o e (follows h () w)

-- From what is behind the state after a request to what was behind the state before it.
through : (grow : Nat → Nat) (k q : Nat) (s : Search A) {v : A} → Behind (now′ (ask grow k q s)) v → Behind (now′ s) v
through grow k q s {v} b = to (ticks-behind grow (used x) s) (subst (λ r → Behind (now′ r) v) (after x) b)
  where x = ask-is grow k q s

ask-follows : (grow : Nat → Nat) (k q : Nat) (s : Search A) (s′ : Search B) (o : (v : A) → Behind (now′ s) v → B)
            → gap s′ ≡ gap s → Follows (now′ s) (now′ s′) o
            → (gap (ask grow k q s′) ≡ gap (ask grow k q s)) × Follows (now′ (ask grow k q s)) (now′ (ask grow k q s′)) (λ v b → o v (through grow k q s b))
ask-follows grow k q s s′ o e f with ask grow k q s′ | ask-alike grow k q s s′ o e f
... | _ | refl with ask grow k q s | ask-is grow k q s
...   | _ | asked u _ refl _ = ticks-follow grow u s s′ o e f

------------------------------------------------------------------------
-- CA14G's account of several requests, taken apart into those of its parts

module _ (grow : Nat → Nat) (k q : Nat) (qs : List (Nat × Nat)) (s : Search A) where

  private
    σ = now′ (ask grow k q s)

  -- The search after the first request, when its answers are handed over.
  onward : Search A
  onward = search′ (gap (ask grow k q s)) (snd (collect σ))

  first-given rest-given : List A
  first-given = fst (collect σ)
  rest-given  = given (fst (requests grow qs onward))

  -- Where an answer comes from, whether the first request gave it or a later one.
  origin : {v : A} → (v ∈ first-given) ⊎ (v ∈ rest-given) → Behind (now′ s) v
  origin (inl m) = through grow k q s (inl (was-held σ m))
  origin (inr m) = through grow k q s (kept σ (to (requests-behind grow qs onward) (inl m)))

  given-origin : {v : A} (m : v ∈ (first-given ++ rest-given)) → origin (∈-++⁻ first-given m) ≡ to (requests-behind grow ((k , q) ∷ qs) s) (inl m)
  given-origin m with ∈-++⁻ first-given m
  ... | inl x with ask grow k q s | ask-is grow k q s
  ...   | _ | asked u _ refl _ with to (landed-onto (latest (now′ (ticks grow u s))) []) x
  ...     | inl y = refl
  given-origin m | inr x with to (requests-behind grow qs onward) (inl x)
  ...   | inr y with ask grow k q s | ask-is grow k q s
  ...     | _ | asked u _ refl _ = refl

  left-origin : {v : A} (b : Behind (now′ (snd (requests grow qs onward))) v)
              → through grow k q s (kept σ (to (requests-behind grow qs onward) (inr b))) ≡ to (requests-behind grow ((k , q) ∷ qs) s) (inr b)
  left-origin b with to (requests-behind grow qs onward) (inr b)
  ... | inr y with ask grow k q s | ask-is grow k q s
  ...   | _ | asked u _ refl _ = refl

------------------------------------------------------------------------
-- A stretch of a session. The observer after it is the one before it, through the account.

requests-follow : (grow : Nat → Nat) (qs : List (Nat × Nat)) (s : Search A) (s′ : Search B) (o : (v : A) → Behind (now′ s) v → B)
                → gap s′ ≡ gap s → Follows (now′ s) (now′ s′) o
                → (given (fst (requests grow qs s′)) ≡ observed (given (fst (requests grow qs s))) (λ v m → o v (to (requests-behind grow qs s) (inl m))))
                  × (gap (snd (requests grow qs s′)) ≡ gap (snd (requests grow qs s)))
                  × Follows (now′ (snd (requests grow qs s))) (now′ (snd (requests grow qs s′))) (λ v b → o v (to (requests-behind grow qs s) (inr b)))
requests-follow grow []             s s′ o e f = refl , (e , f)
requests-follow grow ((k , q) ∷ qs) s s′ o e f =
  trans (joined (fst c) (fst r)) (trans (sym (observed-parts fg rg (λ v m → o v (origin grow k q qs s m)))) (observed-same (fg ++ rg) _ _ λ v m → cong (o v) (given-origin grow k q qs s m))) ,
  (fst (snd r) , follows-same _ _ _ _ (λ v b → cong (o v) (left-origin grow k q qs s b)) (snd (snd r)))
  where
  a  = ask-follows grow k q s s′ o e f
  c  = collect-follows _ _ _ (snd a)
  r  = requests-follow grow qs (onward grow k q qs s) (onward grow k q qs s′) _ (fst a) (snd c)
  fg = first-given grow k q qs s
  rg = rest-given grow k q qs s
  joined : {xs ys us ws : List _} → xs ≡ us → ys ≡ ws → xs ++ ys ≡ us ++ ws
  joined refl refl = refl

------------------------------------------------------------------------
-- The same of a session of CA11J.Rounds

-- CA14G's account of what a session gives from any state on: each derivation that was left
-- in it is now behind one answer that was given, or is still left, and never both.
stretch : (rs : List Request) (s : Session A) {v : A} → (v ∈ fst (serve rs s)) ⊎ Left (snd (serve rs s)) v ≅ Left s v
stretch {A = A} rs s {v} = along (requests by-one (landed-pairs rs) (resumed s)) (as-requests rs s) (requests-behind by-one (landed-pairs rs) (resumed s))
  where
  along : (r : List (List A) × Search A) → Same rs s r → (v ∈ given (fst r)) ⊎ Behind (now′ (snd r)) v ≅ Left s v → (v ∈ fst (serve rs s)) ⊎ Left (snd (serve rs s)) v ≅ Left s v
  along r (e , e′) f = subst (λ vs → (v ∈ vs) ⊎ Left (snd (serve rs s)) v ≅ Left s v) e (subst (λ z → (v ∈ given (fst r)) ⊎ Behind (now′ z) v ≅ Left s v) e′ f)

-- What has to be kept beside a session to go on: an observer of all that is left in it.
FollowsS : (s : Session A) → Session B → ((v : A) → Left s v → B) → Set
FollowsS s s′ o = Follows (now′ (resumed s)) (now′ (resumed s′)) o

serve-follows : (rs : List Request) (s : Session A) (s′ : Session B) (o : (v : A) → Left s v → B) → FollowsS s s′ o
              → (fst (serve rs s′) ≡ observed (fst (serve rs s)) (λ v m → o v (to (stretch rs s) (inl m))))
                × FollowsS (snd (serve rs s)) (snd (serve rs s′)) (λ v b → o v (to (stretch rs s) (inr b)))
serve-follows {A = A} {B = B} rs s s′ o f =
  let x , (_ , y) = requests-follow by-one (landed-pairs rs) (resumed s) (resumed s′) o refl f
      e , l = as-requests rs s
      e′ , l′ = as-requests rs s′
  in along (Left s) e l e′ l′ (requests-behind by-one (landed-pairs rs) (resumed s)) o x y
  where
  -- The equations of `Same`, taken away. All that they speak about are variables here.
  along : (D : A → Set) {gs vs : List A} {z : Search A} {c : Session A} {gs′ vs′ : List B} {z′ : Search B} {c′ : Session B}
          (e : gs ≡ vs) (l : z ≡ resumed c) (e′ : gs′ ≡ vs′) (l′ : z′ ≡ resumed c′)
          (g : {v : A} → (v ∈ gs) ⊎ Behind (now′ z) v ≅ D v) (o : (v : A) → D v → B)
        → gs′ ≡ observed gs (λ v m → o v (to g (inl m))) → Follows (now′ z) (now′ z′) (λ v b → o v (to g (inr b)))
        → let h = λ {v : A} → subst (λ vs → (v ∈ vs) ⊎ Left c v ≅ D v) e (subst (λ z → (v ∈ gs) ⊎ Behind (now′ z) v ≅ D v) l (g {v})) in
          (vs′ ≡ observed vs (λ v m → o v (to h (inl m)))) × FollowsS c c′ (λ v b → o v (to h (inr b)))
  along D refl refl refl refl g o x y = x , y

-- Two lists of requests, one after the other.
serve-++ : (rs rs′ : List Request) (s : Session A) → serve (rs ++ rs′) s ≡ ((fst (serve rs s) ++ fst (serve rs′ (snd (serve rs s)))) , snd (serve rs′ (snd (serve rs s))))
serve-++ []       rs′ s = refl
serve-++ (r ∷ rs) rs′ s with more r s
... | vs , s₁ = trans (cong (λ z → (vs ++ fst z) , snd z) (serve-++ rs rs′ s₁)) (cong (_, _) (sym (++-assoc vs _ _)))
