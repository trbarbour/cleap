{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23C, a reader who also learns where an answer comes from. Give each answer of a
-- tree the path to it (`labelled`). The search goes the same way, and the notes of
-- the plain tree are those of the labelled one with the paths left out (`plain-notes`,
-- `plain-notes-after`). The criterion of CA23C.Exact holds for answers of any type, so it
-- holds for answers with paths: such a reader learns exactly the labelled notes.
--
-- The same labelled notes give the same plain notes. The converse fails for equal answers
-- in different places (CA23C.Controls.same-value).
module CA23C.Origins where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import CA11F.Machine using (Item; item; onto)
open import CA14G.Machine using (Waiting; waits; module Keep)
open import CA11J.Rounds
open import CA19J.Runs using (stepped; stepped-+)
open import CA23C.Trace
open Keep using (opened)

private variable
  A B : Set

-- `false` is the left side, and the first choice comes last.
Path : Set
Path = List Bool

labelled : Path → Tree A → Tree (Path × A)
labelled p (ret v)        = ret (p , v)
labelled p (choice i l r) = choice i (labelled (false ∷ p) l) (labelled (true ∷ p) r)
labelled p fail           = fail

without : (p : Path) (t : Tree A) → mapᵀ snd (labelled p t) ≡ t
without p (ret v)        = refl
without p (choice i l r) = same (without (false ∷ p) l) (without (true ∷ p) r)
  where
  same : {l l′ r r′ : Tree _} → l ≡ l′ → r ≡ r′ → choice i l r ≡ choice i l′ r′
  same refl refl = refl
without p fail           = refl

------------------------------------------------------------------------
-- A search doesn't look at its answers

map-notes : (A → B) → Trace A → Trace B
map-notes g ended        = ended
map-notes g going        = going
map-notes g (silent t)   = silent (map-notes g t)
map-notes g (yields v t) = yields (g v) (map-notes g t)

module _ (g : A → B) where

  private
    each : List A → List B
    each []       = []
    each (v ∷ vs) = g v ∷ each vs

    items : List (Item A) → List (Item B)
    items []               = []
    items (item n δ t ∷ k) = item n δ (mapᵀ g t) ∷ items k

    waiting′ : List (Waiting A) → List (Waiting B)
    waiting′ []                   = []
    waiting′ (waits δ i l r ∷ ws) = waits δ i (mapᵀ g l) (mapᵀ g r) ∷ waiting′ ws

  mapped-session : Session A → Session B
  mapped-session (session ps ws) = session (items ps) (waiting′ ws)

  private
    mapped-page : List A × Session A → List B × Session B
    mapped-page (vs , y) = each vs , mapped-session y

    opened-map : (n : Nat) (ws : List (Waiting A)) (k : List (Item A)) → opened n (waiting′ ws) (items k) ≡ items (opened n ws k)
    opened-map n []                   k = refl
    opened-map n (waits δ i l r ∷ ws) k = opened-map n ws (item n ((i , false) ∷ δ) l ∷ item n ((i , true) ∷ δ) r ∷ k)

    step-map : (x : Session A) → stepped 1 (mapped-session x) ≡ mapped-page (stepped 1 x)
    step-map (session [] [])                           = refl
    step-map (session [] ws@(waits _ _ _ _ ∷ _))       = cong (λ k → [] , session k []) (opened-map 0 ws [])
    step-map (session (item n δ (ret v) ∷ k) ws)       = refl
    step-map (session (item n δ fail ∷ k) ws)          = refl
    step-map (session (item n δ (choice i l r) ∷ k) ws) with decided i δ
    ... | just false = refl
    ... | just true  = refl
    ... | nothing    with n
    ...   | zero  = refl
    ...   | suc _ = refl

    state-map : (x : Session A) → state-of (mapped-session x) ≡ state-of x
    state-map (session [] [])                    = refl
    state-map (session [] (waits _ _ _ _ ∷ _))   = refl
    state-map (session (item _ _ _ ∷ _) ws)      = refl

  notes-map : (q : Nat) (x : Session A) → trace q (mapped-session x) ≡ map-notes g (trace q x)
  notes-map q x = trans (cong (λ st → told st q (mapped-session x)) (state-map x)) (by (state-of x) q)
    where
    added : (vs : List A) (t : Trace A) → add (each vs) (map-notes g t) ≡ map-notes g (add vs t)
    added []       t = refl
    added (v ∷ vs) t = refl
    by : (st : Status) (q : Nat) → told st q (mapped-session x) ≡ map-notes g (told st q x)
    by exhausted q       = refl
    by cut       zero    = refl
    by cut       (suc q) = trans (cong (λ r → add (fst r) (trace q (snd r))) (step-map x))
      (trans (cong (add (each (fst (stepped 1 x)))) (notes-map q (snd (stepped 1 x)))) (added (fst (stepped 1 x)) (trace q (snd (stepped 1 x)))))

  after-map : (T : Nat) (x : Session A) → snd (stepped T (mapped-session x)) ≡ mapped-session (snd (stepped T x))
  after-map zero    (session ps ws) = refl
  after-map (suc T) x = trans (cong snd (stepped-+ 1 T (mapped-session x))) (trans (cong (λ r → snd (stepped T (snd r))) (step-map x))
    (trans (after-map T (snd (stepped 1 x))) (cong mapped-session (sym (cong snd (stepped-+ 1 T x))))))

------------------------------------------------------------------------
-- So the labelled search is the plain one, at each place

plain-notes-after : (q T first : Nat) (t : Tree A)
                  → map-notes snd (trace q (snd (stepped T (by-rounds first (labelled [] t))))) ≡ trace q (snd (stepped T (by-rounds first t)))
plain-notes-after q T first t = trans (sym (notes-map snd q (snd (stepped T (by-rounds first (labelled [] t))))))
  (trans (cong (trace q) (sym (after-map snd T (by-rounds first (labelled [] t))))) (cong (λ t → trace q (snd (stepped T (by-rounds first t)))) (without [] t)))

plain-notes : (q first : Nat) (t : Tree A) → map-notes snd (trace q (by-rounds first (labelled [] t))) ≡ trace q (by-rounds first t)
plain-notes q first t = plain-notes-after q 0 first t
