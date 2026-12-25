{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18F, the invariant while a store is reopened. The waiting choices at the start
-- are the transferred ones and then the remaining ones. What is ready is what opening the
-- transferred ones alone gives. Both hold for tries and for lists, with the same number
-- transferred, and each part corresponds to its counterpart.
module CA18F.Parts where

open import Kics.Base
open import Kics.Bag using (cong; trans; sym; subst)
open import Kics.Runtime
open import CA11C.Compressed using (Trie; put)
open import CA11F.Machine as F using (length)
open import CA11F.Meaning using (++-assoc; ++-[])
open import CA13B.Simulation using (_∼_)
open import CA14G.Machine as L using (module Keep)
import CA17B.Machine as B
import CA17D.Machine as C
open import CA17D.Same as Old using (_∼ʷ_)
open import CA18F.Machine
open import CA18F.Same

private variable
  A : Set

-- One microstep makes two stores, for one choice. This holds by computation for lists
-- `ws` and `k` of which nothing is known, so it neither looks into them nor leaves work
-- for them behind. How far `put` goes into the trie `t` depends on the key.
one-choice : (g : Nat) (vs : List A) (t : Trie Bool) (i : ID) (l r : Tree A) (ws : List (Waiting A)) (j : Item A) (k : List (Item A))
           → step (opening g vs (waits t i l r ∷ ws) j k) ≡ opening g vs ws (item g (put i false t) l) (item g (put i true t) r ∷ j ∷ k)
one-choice g vs t i l r ws j k = refl

record Parted (g : Nat) (ws : List (Waiting A)) (us : List (L.Waiting A)) (m : Nat)
              (rest : List (Waiting A)) (k : List (Item A)) (rest′ : List (L.Waiting A)) (h : List (F.Item A)) : Set where
  constructor parted
  field
    done         : List (Waiting A)
    done′        : List (L.Waiting A)
    count        : length done ≡ m
    parts        : ws ≡ done ++ rest
    parts′       : us ≡ done′ ++ rest′
    placed       : k ≡ C.opened g done []
    placed′      : h ≡ Keep.opened g done′ []
    transferred∼ : done ∼ʷ done′
    remaining∼   : rest ∼ʷ rest′
open Parted public

-- m choices of `ws` and of `us` are transferred, and no answer was added to `vs`.
Midway : Nat → List A → List (Waiting A) → List (L.Waiting A) → Nat → State A → B.State A → Set
Midway g vs ws us m (opening e ys rest i k) (B.opening e′ ys′ rest′ j h) =
  ((e ≡ g) × (e′ ≡ g)) × (((ys ≡ vs) × (ys′ ≡ vs)) × Parted g ws us m rest (i ∷ k) rest′ (j ∷ h))
Midway g vs ws us m _                       _                            = ⊥

private
  opened-++ : (g : Nat) (ds ws : List (Waiting A)) (k : List (Item A)) → C.opened g (ds ++ ws) k ≡ C.opened g ws (C.opened g ds k)
  opened-++ g []                   ws k = refl
  opened-++ g (waits t i l r ∷ ds) ws k = opened-++ g ds ws _

  openedᴸ-++ : (g : Nat) (ds ws : List (L.Waiting A)) (k : List (F.Item A)) → Keep.opened g (ds ++ ws) k ≡ Keep.opened g ws (Keep.opened g ds k)
  openedᴸ-++ g []                     ws k = refl
  openedᴸ-++ g (L.waits δ i l r ∷ ds) ws k = openedᴸ-++ g ds ws _

  length-snoc : {B : Set} (ds : List B) (w : B) → length (ds ++ (w ∷ [])) ≡ suc (length ds)
  length-snoc []       w = refl
  length-snoc (_ ∷ ds) w = cong suc (length-snoc ds w)

  snoc∼ : (ds : List (Waiting A)) (es : List (L.Waiting A)) (w : Waiting A) (u : L.Waiting A) → ds ∼ʷ es → (w ∷ []) ∼ʷ (u ∷ []) → (ds ++ (w ∷ [])) ∼ʷ (es ++ (u ∷ []))
  snoc∼ []       []       w u d e                   = e
  snoc∼ (_ ∷ ds) (_ ∷ es) w u (a , b , c , d , r) e = a , b , c , d , snoc∼ ds es w u r e
  snoc∼ []       (_ ∷ _)  w u () e
  snoc∼ (_ ∷ _)  []       w u () e

  -- One more is transferred.
  another : (g : Nat) (ws : List (Waiting A)) (us : List (L.Waiting A)) (m : Nat) (w : Waiting A) (rest : List (Waiting A)) (u : L.Waiting A) (rest′ : List (L.Waiting A))
            (k : List (Item A)) (h : List (F.Item A)) → Parted g ws us m (w ∷ rest) k (u ∷ rest′) h → Parted g ws us (suc m) rest (C.opened g (w ∷ []) k) rest′ (Keep.opened g (u ∷ []) h)
  another g ws us m w rest u rest′ k h (parted ds es c p p′ q q′ d (a , b , x , y , r)) = parted (ds ++ (w ∷ [])) (es ++ (u ∷ []))
    (trans (length-snoc ds w) (cong suc c))
    (trans p (sym (++-assoc ds _ rest))) (trans p′ (sym (++-assoc es _ rest′)))
    (trans (cong (C.opened g (w ∷ [])) q) (sym (opened-++ g ds (w ∷ []) []))) (trans (cong (Keep.opened g (u ∷ [])) q′) (sym (openedᴸ-++ g es (u ∷ []) [])))
    (snoc∼ ds es w u d (a , b , x , y , tt)) r

  onwards : (p g m : Nat) (vs : List A) (ws : List (Waiting A)) (us : List (L.Waiting A)) (rest : List (Waiting A)) (i : Item A) (k : List (Item A)) (rest′ : List (L.Waiting A)) (j : F.Item A) (h : List (F.Item A))
          → p ≤ length rest → Parted g ws us m rest (i ∷ k) rest′ (j ∷ h)
          → Midway g vs ws us (p + m) (resume p (opening g vs rest i k)) (B.resume p (B.opening g vs rest′ j h))
  onwards zero    g m vs ws us rest i k rest′ j h l a = (refl , refl) , (refl , refl) , a
  onwards (suc p) g m vs ws us (w@(waits _ _ _ _) ∷ rest) i k (u@(L.waits _ _ _ _) ∷ rest′) j h l a =
    subst (λ n → Midway g vs ws us n (resume p (open-one g vs w rest (i ∷ k))) (B.resume p (B.open-one g vs u rest′ (j ∷ h)))) (+-suc p m)
      (onwards p g (suc m) vs ws us rest _ _ rest′ _ _ l (another g ws us m w rest u rest′ (i ∷ k) (j ∷ h) a))
    where
    +-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
    +-suc zero    n = refl
    +-suc (suc m) n = cong suc (+-suc m n)
  onwards (suc p) g m vs ws us (_ ∷ _) i k [] j h l (parted _ _ _ _ _ _ _ _ ())

-- After the raise and p microsteps more, p + 1 choices are transferred, in both machines.
at-pause : (g p : Nat) (vs : List A) (w : Waiting A) (ws : List (Waiting A)) (u : L.Waiting A) (us : List (L.Waiting A)) → (w ∷ ws) ∼ʷ (u ∷ us) → p ≤ length ws
         → Midway g vs (w ∷ ws) (u ∷ us) (p + 1) (resume p (raise g (searching vs [] (w ∷ ws)))) (B.resume p (B.raise g (B.searching vs [] (u ∷ us))))
at-pause g p vs w@(waits _ _ _ _) ws u@(L.waits _ _ _ _) us (a , b , c , d , r) l =
  onwards p g 1 vs (w ∷ ws) (u ∷ us) ws _ _ us _ _ l (parted (w ∷ []) (u ∷ []) refl refl refl refl refl (a , b , c , d , tt) r)

-- One microstep after the last choice the round can go on, and nothing waits.
just-after : (g : Nat) (vs : List A) (w : Waiting A) (ws : List (Waiting A))
           → resume (suc (length ws)) (raise g (searching vs [] (w ∷ ws))) ≡ searching vs (C.opened g (w ∷ ws) []) []
just-after g vs (waits t i l r) ws = through ws _ _
  where
  through : (ws : List (Waiting _)) (i : Item _) (k : List (Item _)) → resume (suc (length ws)) (opening g vs ws i k) ≡ searching vs (C.opened g ws (i ∷ k)) []
  through []                   i k = refl
  through (waits _ _ _ _ ∷ ws) i k = through ws _ _

module _ {g m : Nat} {ws rest : List (Waiting A)} {us rest′ : List (L.Waiting A)} {k : List (Item A)} {h : List (F.Item A)} (a : Parted g ws us m rest k rest′ h) where

  -- What is ready corresponds, because what was transferred does.
  ready∼ : k ∼ h
  ready∼ = subst (λ k → k ∼ h) (sym (placed a)) (subst (λ h → C.opened g (done a) [] ∼ h) (sym (placed′ a)) (Old.opened-alike g (done a) (done′ a) (transferred∼ a) [] [] tt))

  -- To open the remaining ones puts all in the places where the raise in one step puts them.
  whole : C.opened g rest k ≡ C.opened g ws []
  whole = trans (cong (C.opened g rest) (placed a)) (trans (sym (opened-++ g (done a) rest [])) (cong (λ ws → C.opened g ws []) (sym (parts a))))

  left-over : length ws ≡ m + length rest
  left-over = trans (cong length (parts a)) (trans (sum (done a)) (cong (_+ length rest) (count a)))
    where
    sum : (ds : List (Waiting A)) → length (ds ++ rest) ≡ length ds + length rest
    sum []       = refl
    sum (_ ∷ ds) = cong suc (sum ds)
