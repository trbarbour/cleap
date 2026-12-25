{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11J: a client of the search by rounds can't tell the stores apart by what it gets.
-- For every tree, first limit and list of requests, each reply has the same answers in the
-- same order, and the status after it is the same. So all that is proved of CA11J.Rounds
-- holds with either store: the certificate, the way to and from an engine's answers, and
-- CA17A's law of the order. Time and memory differ, and nothing here speaks of them.
module CA11J.RoundsStoresCertified where

open import Kics.Base
open import Kics.Bag using (subst; trans; sym; cong)
open import Kics.Runtime
open import Meaning.Demand using (Val)
open import CA10A.Answers
open import CA10J.Linked
open import CA11C.Agreement using () renaming (start to nothing-decided)
open import CA11D.Maps
open import CA11F.Machine using (length)
open import CA11J.Certified using (answers-of)
open import CA11J.Engines using (Engine; search-by)
open import CA11J.Rounds
open import CA11J.RoundsCertified using (by-rounds-given; answers-by-rounds)
open import CA11J.RoundsStores hiding (serve-on)
open import CA13B.Simulation using (_∼_)
open import CA14G.Machine using (module Keep)
import CA17A.Served as Order
import CA17D.Machine as C
open import CA17D.Same

private variable
  A : Set

------------------------------------------------------------------------
-- Two sessions at the same place: what is pending and what waits corresponds one by one, in
-- order, with the same price, key and subtrees, and stores that agree on every key

Alike : (s : Keeping) → SessionIn s A → Session A → Set
Alike list       x y = x ≡ y
Alike compressed x y = (Sessionᶜ.pending x ∼ Session.pending y) × (Sessionᶜ.waiting x ∼ʷ Session.waiting y)

-- The same reply, and again at the same place.
SameReply : (s : Keeping) → List A × SessionIn s A → List A × Session A → Set
SameReply s m n = (fst m ≡ fst n) × Alike s (snd m) (snd n)

opened-alike-in : (s : Keeping) (first : Nat) (t : Tree A) → Alike s (by-rounds-in s first t) (by-rounds first t)
opened-alike-in list       first t = refl
opened-alike-in compressed first t = (refl , nothing-decided , refl , tt) , tt

private
  paused-alike : (a : C.Search A) (b : Keep.Search A) → a ≈ˢ b → SameReply compressed (pausedᶜ a) (paused b)
  paused-alike (C.search′ _ (C.state vs _ _)) (Keep.search′ _ (Keep.state .vs _ _)) (alikeˢ _ (alike refl p w)) = refl , p , w

opaque
  unfolding more moreᶜ

  more-alike : (s : Keeping) (r : Request) (x : SessionIn s A) (y : Session A) → Alike s x y → SameReply s (more-in s r x) (more r y)
  more-alike list       r                    x              .x            refl    = refl , refl
  more-alike compressed (k answers-within q) (sessionᶜ _ _) (session _ _) (p , w) =
    paused-alike _ _ (ask-alike by-one k q _ _ (alikeˢ refl (alike refl p w)))

state-alike : (s : Keeping) (x : SessionIn s A) (y : Session A) → Alike s x y → state-in s x ≡ state-of y
state-alike list       x                          .x                       refl     = refl
state-alike compressed (sessionᶜ [] [])           (session [] [])          e        = refl
state-alike compressed (sessionᶜ [] (_ ∷ _))      (session [] (_ ∷ _))     e        = refl
state-alike compressed (sessionᶜ (_ ∷ _) _)       (session (_ ∷ _) _)      e        = refl
state-alike compressed (sessionᶜ [] _)            (session (_ ∷ _) _)      (() , _)
state-alike compressed (sessionᶜ (_ ∷ _) _)       (session [] _)           (() , _)
state-alike compressed (sessionᶜ [] [])           (session [] (_ ∷ _))     (_ , ())
state-alike compressed (sessionᶜ [] (_ ∷ _))      (session [] [])          (_ , ())

------------------------------------------------------------------------
-- Any list of requests, reply for reply

-- Each reply with the status after it. A specification: programs use `serve-in`.
replies    : (s : Keeping) → List Request → SessionIn s A → List (Outcome A)
replies-on : (s : Keeping) → List Request → List A × SessionIn s A → List (Outcome A)
replies s []       x = []
replies s (r ∷ rs) x = replies-on s rs (more-in s r x)
replies-on s rs (vs , x) = outcome vs (state-in s x) ∷ replies s rs x

private
  outcome≡ : {xs ys : List A} {p q : Status} → xs ≡ ys → p ≡ q → outcome xs p ≡ outcome ys q
  outcome≡ refl refl = refl

  _∷≡_ : {x y : A} {xs ys : List A} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
  refl ∷≡ refl = refl

  _++≡_ : {vs ws xs ys : List A} → vs ≡ ws → xs ≡ ys → vs ++ xs ≡ ws ++ ys
  refl ++≡ refl = refl

  replies-alike : (s : Keeping) (rs : List Request) (x : SessionIn s A) (y : Session A) → Alike s x y → replies s rs x ≡ replies list rs y
  replies-alike s []       x y e = refl
  replies-alike s (r ∷ rs) x y e = on (more-in s r x) (more r y) (more-alike s r x y e)
    where
    on : (m : List _ × SessionIn s _) (n : List _ × Session _) → SameReply s m n → replies-on s rs m ≡ replies-on list rs n
    on (_ , x′) (_ , y′) (vs≡ , e′) = outcome≡ vs≡ (state-alike s x′ y′ e′) ∷≡ replies-alike s rs x′ y′ e′

serve-alike : (s : Keeping) (rs : List Request) (x : SessionIn s A) (y : Session A) → Alike s x y → SameReply s (serve-in s rs x) (serve rs y)
serve-alike s []       x y e = refl , e
serve-alike s (r ∷ rs) x y e = on (more-in s r x) (more r y) (more-alike s r x y e)
  where
  on : (m : List _ × SessionIn s _) (n : List _ × Session _) → SameReply s m n → SameReply s (CA11J.RoundsStores.serve-on s rs m) (serve-on rs n)
  on (_ , x′) (_ , y′) (vs≡ , e′) with serve-alike s rs x′ y′ e′
  ... | ws≡ , e″ = (vs≡ ++≡ ws≡) , e″

module _ (s : Keeping) (first : Nat) (t : Tree A) (rs : List Request) where

  private
    here  = serve-in s rs (by-rounds-in s first t)
    there = serve rs (by-rounds first t)
    same  = serve-alike s rs (by-rounds-in s first t) (by-rounds first t) (opened-alike-in s first t)

  same-replies : replies s rs (by-rounds-in s first t) ≡ replies list rs (by-rounds first t)
  same-replies = replies-alike s rs _ _ (opened-alike-in s first t)

  same-given : given-in s rs (by-rounds-in s first t) ≡ given rs (by-rounds first t)
  same-given = outcome≡ (fst same) (state-alike s (snd here) (snd there) (snd same))

  -- CA17A's law: sorted by the larger of the first limit and the price, ties from left to
  -- right. What was served is a beginning of that list, and all of it at the end.
  served-prefix-in : Σ (List A) λ later → Order.in-order first t rs ≡ fst here ++ later
  served-prefix-in = let later , e = Order.served-prefix first t rs in later , trans e (cong (_++ later) (sym (fst same)))

  served-complete-in : Exhausted (state-in s (snd here)) → fst here ≡ Order.in-order first t rs
  served-complete-in x = trans (fst same) (Order.served-complete first t rs (subst Exhausted (state-alike s (snd here) (snd there) (snd same)) x))

------------------------------------------------------------------------
-- The certificate, and the way to an engine's answers and back

module _ (s : Keeping) (p : Linked) (first : Nat) (rs : List Request) where

  by-rounds-given-in : Outcome (Val (ty p))
  by-rounds-given-in = given-in s rs (by-rounds-in s first (shape p))

  answers-by-rounds-in : Answers {ty p} (source p) by-rounds-given-in
  answers-by-rounds-in = subst (Answers {ty p} (source p)) (sym (same-given s first (shape p) rs)) (answers-by-rounds p first rs)

  to-engine-in : (e : Engine) (n : Nat) → Exhausted (status (search-by e n (shape p))) → answers-by-rounds-in ⇒ answers-of e p n
  to-engine-in e n = into-finished answers-by-rounds-in (answers-of e p n)

  from-engine-in : Exhausted (status by-rounds-given-in) → (e : Engine) (n : Nat) → answers-of e p n ⇒ answers-by-rounds-in
  from-engine-in x e n = into-finished (answers-of e p n) answers-by-rounds-in x
