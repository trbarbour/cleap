{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20K, a checkpoint of CA19J replayed on either store of CA11J. Both stores are
-- faithful readers by CA11J's own theorem, so their replies need no new proof. The states
-- of the two stores are never compared here.
--
-- Two things are added. The compressed store's own machine makes as many transitions as the
-- list's for the same requests (`same-count`), so a checkpoint has the same numbers
-- whichever store counted them. And after the replay the answers have the origins that
-- they have in the history, by CA19I (`origins-kept`).
module CA20K.Stores where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import Meaning.Demand using (Val)
open import CA10J.Linked
open import CA11F.Machine using (item; length)
open import CA11F.Meaning using (++-[])
open import CA11J.Rounds
open import CA11J.RoundsStores hiding (serve-on)
open import CA11J.RoundsStoresCertified
open import CA14G.Demand using (ask-is; asked; used)
open import CA14G.Machine using (module Keep)
import CA17D.Machine as C
open import CA17D.Same using (_≈ˢ_; alikeˢ; alike; advance-alike; opened-alike)
open import CA18A.Occurrences using (place)
open import CA19I.Stores
open import CA19J.Marks using (Checkpoint; checkpoint; restored; from-limit_after_; _having-spent_)
open import CA19J.Runs using (spent; used-by)
open import CA20K.Readers

private variable
  A : Set

private
  sums : {a b c d : Nat} → a ≡ b → c ≡ d → a + c ≡ b + d
  sums refl refl = refl

------------------------------------------------------------------------
-- Both stores are readers, and faithful

stored : Keeping → Nat → Tree A → Reader A
stored {A = A} s first t = record { Held = SessionIn s A ; begin = by-rounds-in s first t ; reply = more-in s ; state-at = state-in s }

private
  as-replies : (s : Keeping) (first : Nat) (t : Tree A) (rs : List Request) (x : SessionIn s A) → replies-of (stored s first t) rs x ≡ replies s rs x
  as-replies s first t []       x = refl
  as-replies s first t (r ∷ rs) x = cong (outcome (fst (more-in s r x)) (state-in s (snd (more-in s r x))) ∷_) (as-replies s first t rs (snd (more-in s r x)))

  as-reference : (first : Nat) (t : Tree A) (rs : List Request) (x : Session A) → replies-of (reference first t) rs x ≡ replies list rs x
  as-reference first t []       x = refl
  as-reference first t (r ∷ rs) x = cong (outcome (fst (more r x)) (state-of (snd (more r x))) ∷_) (as-reference first t rs (snd (more r x)))

faithful : (s : Keeping) (first : Nat) (t : Tree A) → Faithful (stored s first t) first t
faithful s first t rs = trans (as-replies s first t rs (by-rounds-in s first t)) (trans (same-replies s first t rs) (sym (as-reference first t rs (by-rounds first t))))

-- From one store to the other, either way, or to itself.
across : (s s′ : Keeping) (first : Nat) (t : Tree A) (rs qs : List Request)
       → replies-of (stored s′ first t) qs (replayed (stored s′ first t) first t rs) ≡ replies-of (stored s first t) qs (held-after (stored s first t) rs (by-rounds-in s first t))
across s s′ first t rs qs = trans (ported (stored s′ first t) first t (faithful s′ first t) rs qs) (sym (later (stored s first t) first t (faithful s first t) rs qs))

------------------------------------------------------------------------
-- The compressed store counts for itself

-- The transitions of `C.ask`, counted along its own steps.
countᶜ : (k q : Nat) → C.Search A → Nat
countᶜ zero    q       s                                             = zero
countᶜ (suc k) zero    s                                             = zero
countᶜ (suc k) (suc q) (C.search′ g (C.state vs [] []))              = zero
countᶜ (suc k) (suc q) (C.search′ g (C.state vs [] ws@(_ ∷ _)))      = suc (countᶜ (suc k) q (C.search′ (by-one g) (C.state vs (C.opened g ws []) [])))
countᶜ (suc k) (suc q) (C.search′ g (C.state vs (C.item n t x ∷ p) ws)) = suc (countᶜ (Keep.still x k) q (C.search′ g (C.advance vs ws n t x p)))

used-in : (s : Keeping) → Request → SessionIn s A → Nat
used-in list       r                    x = used-by r x
used-in compressed (k answers-within q) x = countᶜ k q (resumedᶜ x)

spent-in : (s : Keeping) → List Request → SessionIn s A → Nat
spent-in s []       x = zero
spent-in s (r ∷ rs) x = used-in s r x + spent-in s rs (snd (more-in s r x))

private
  count-alike : (k q : Nat) (s : C.Search A) (r : Keep.Search A) → s ≈ˢ r → countᶜ k q s ≡ used (ask-is by-one k q r)
  count-alike zero    q       s r e = refl
  count-alike (suc k) zero    s r e = refl
  count-alike (suc k) (suc q) (C.search′ g (C.state vs [] [])) (Keep.search′ .g (Keep.state .vs [] [])) (alikeˢ refl (alike refl _ _)) = refl
  count-alike (suc k) (suc q) (C.search′ g (C.state vs [] [])) (Keep.search′ .g (Keep.state .vs [] (_ ∷ _))) (alikeˢ refl (alike refl _ ()))
  count-alike (suc k) (suc q) (C.search′ g (C.state vs [] (_ ∷ _))) (Keep.search′ .g (Keep.state .vs [] [])) (alikeˢ refl (alike refl _ ()))
  count-alike (suc k) (suc q) (C.search′ g (C.state vs [] ws@(_ ∷ _))) (Keep.search′ .g (Keep.state .vs [] us@(_ ∷ _))) (alikeˢ refl (alike refl p w))
    with ask-is by-one (suc k) q (Keep.search′ (by-one g) (Keep.state vs (Keep.opened g us []) []))
       | count-alike (suc k) q (C.search′ (by-one g) (C.state vs (C.opened g ws []) [])) (Keep.search′ (by-one g) (Keep.state vs (Keep.opened g us []) [])) (alikeˢ refl (alike refl (opened-alike g ws us w [] [] tt) tt))
  ... | asked u _ _ (inl _) | h = cong suc h
  ... | asked u _ _ (inr _) | h = cong suc h
  count-alike (suc k) (suc q) (C.search′ g (C.state vs [] ws)) (Keep.search′ .g (Keep.state .vs (_ ∷ _) us)) (alikeˢ refl (alike refl () w))
  count-alike (suc k) (suc q) (C.search′ g (C.state vs (_ ∷ _) ws)) (Keep.search′ .g (Keep.state .vs [] us)) (alikeˢ refl (alike refl () w))
  count-alike (suc k) (suc q) (C.search′ g (C.state vs (C.item n t x ∷ p) ws)) (Keep.search′ .g (Keep.state .vs (item .n δ .x ∷ h) us)) (alikeˢ refl (alike refl (refl , a , refl , e) w))
    with ask-is by-one (Keep.still x k) q (Keep.search′ g (Keep.advance vs us n δ x h))
       | count-alike (Keep.still x k) q (C.search′ g (C.advance vs ws n t x p)) (Keep.search′ g (Keep.advance vs us n δ x h)) (alikeˢ refl (advance-alike vs ws us w n t δ a x p h e))
  ... | asked u _ _ (inl _) | j = cong suc j
  ... | asked u _ _ (inr _) | j = cong suc j

  used-alike : (s : Keeping) (r : Request) (x : SessionIn s A) (y : Session A) → Alike s x y → used-in s r x ≡ used-by r y
  used-alike list       r                    x              .x            refl    = refl
  used-alike compressed (k answers-within q) (sessionᶜ _ _) (session _ _) (p , w) = count-alike k q _ _ (alikeˢ refl (alike refl p w))

  spent-alike : (s : Keeping) (rs : List Request) (x : SessionIn s A) (y : Session A) → Alike s x y → spent-in s rs x ≡ spent rs y
  spent-alike s []       x y e = refl
  spent-alike s (r ∷ rs) x y e = sums (used-alike s r x y e) (spent-alike s rs (snd (more-in s r x)) (snd (more r y)) (snd (more-alike s r x y e)))

-- For the same requests from the beginning.
same-count : (s : Keeping) (first : Nat) (t : Tree A) (rs : List Request) → spent-in s rs (by-rounds-in s first t) ≡ spent rs (by-rounds first t)
same-count s first t rs = spent-alike s rs (by-rounds-in s first t) (by-rounds first t) (opened-alike-in s first t)

-- The checkpoint that a store's own history gives, with its own count of both numbers.
checkpoint-in : (s : Keeping) (first : Nat) (t : Tree A) → List Request → Checkpoint t
checkpoint-in s first t rs = from-limit first after length (fst (serve-in s rs (by-rounds-in s first t))) having-spent spent-in s rs (by-rounds-in s first t)

one-checkpoint : (s : Keeping) (first : Nat) (t : Tree A) (rs : List Request) → checkpoint-in s first t rs ≡ checkpoint first t rs
one-checkpoint s first t rs = same (cong length (fst (serve-alike s rs _ _ (opened-alike-in s first t)))) (same-count s first t rs)
  where
  same : {a b c d : Nat} → a ≡ b → c ≡ d → _≡_ {A = Checkpoint t} (from-limit first after a having-spent c) (from-limit first after b having-spent d)
  same refl refl = refl

------------------------------------------------------------------------
-- Certified origins

module _ (p : Linked) (first : Nat) (rs : List Request) where

  -- The replay of a history's checkpoint, as a list of requests.
  replay : List Request
  replay = request (checkpoint first (shape p) rs) ∷ []

  private
    as-long : (s s′ : Keeping) → length (page₁ s p first replay []) ≡ length (page₁ s′ p first rs [])
    as-long s s′ = cong length (trans (fst (serve-alike s replay _ _ (opened-alike-in s first (shape p))))
      (trans (++-[] (fst (more (request (checkpoint first (shape p) rs)) (by-rounds first (shape p)))))
        (trans (cong fst (restored first (shape p) rs)) (sym (fst (serve-alike s′ rs _ _ (opened-alike-in s′ first (shape p))))))))

  -- After the replay on s, and after the history on s′: the same place of the next page has
  -- the same value with the same derivation, as each store's own certificate reads it.
  origins-kept : (s s′ : Keeping) (qs qs′ : List Request) {v w : Val (ty p)} (m : v ∈ page₂ s p first replay qs) (n : w ∈ page₂ s′ p first rs qs′)
               → place (page₂ s p first replay qs) m ≡ place (page₂ s′ p first rs qs′) n → origin₂ s p first replay qs m ≡ origin₂ s′ p first rs qs′ n
  origins-kept s s′ qs qs′ m n e = same-origin-on-pages p first s s′ replay qs rs qs′ m n (sums (as-long s s′) e)
