{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13F: binder forms that CA11H's queries don't have, each beside its handwritten
-- term. The registry is this step's own, on top of the shared one.
module CA13F.Binders where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime using (Supply)
open import Kics.Examples
open import Link.Certify
open import CA13F.Look
open import CA13F.Reference using (_≤?_; down; price; only; each)
open import CA13F.Requests
import CA13F.Spec as Spec

ignoring asking unread drawn renamed inside : Nat → Nat → Nat → Pair
ignoring t b c = bind x ⇐ failure inn (bind y ⇐ upTo c inn pair y t)
asking   t b c = bind x ⇐ failure inn (bind y ⇐ upTo c inn pair y x)
unread   t b c = bind x ⇐ upTo b inn (bind y ⇐ 2 inn pair y t)
-- Agda contracts `λ y → pair x y` to `pair x`. Who puts the binder back must make room for
-- it: x is one place further away inside.
drawn    t b c = bind x ⇐ upTo b inn (bind y ⇐ upTo c inn pair x y)
renamed  t b c = bind x ⇐ t inn (bind y ⇐ c inn pair y x)
inside   t b c = bind x ⇐ (bind z ⇐ upTo b inn (z + z)) inn (bind y ⇐ upTo c inn pair y (x + t))

unquoteDecl ignoringᴸ ignoringᴱ R-ignoring = certify links (quote ignoring) ignoringᴸ ignoringᴱ R-ignoring
unquoteDecl askingᴸ askingᴱ R-asking = certify R-ignoring (quote asking) askingᴸ askingᴱ R-asking
unquoteDecl drawnᴸ drawnᴱ R-drawn = certify R-asking (quote drawn) drawnᴸ drawnᴱ R-drawn
unquoteDecl renamedᴸ renamedᴱ R-renamed = certify R-drawn (quote renamed) renamedᴸ renamedᴱ R-renamed
unquoteDecl insideᴸ insideᴱ R-inside = certify R-renamed (quote inside) insideᴸ insideᴱ R-inside
unquoteDecl unreadᴸ unreadᴱ R-unread = certify R-inside (quote unread) unreadᴸ unreadᴱ R-unread

binder-links : Registry
binder-links = R-unread

ignoring-term : termFor binder-links ignoring ≡ Spec.ignoring
ignoring-term = refl
asking-term : termFor binder-links asking ≡ Spec.asking
asking-term = refl
unread-term : termFor binder-links unread ≡ Spec.unread
unread-term = refl
drawn-term : termFor binder-links drawn ≡ Spec.drawn
drawn-term = refl
renamed-term : termFor binder-links renamed ≡ Spec.renamed
renamed-term = refl
inside-term : termFor binder-links inside ≡ Spec.inside
inside-term = refl

------------------------------------------------------------------------
-- What they return, by the arithmetic of prices, for all requests of size 9 at most

private
  as-expected : (Supply → Natᴸ → Natᴸ → Natᴸ → Pairᴸ) → Account → Set
  as-expected f want = first-apart exactly (account f) want 0 10 ≡ nothing

-- The failure that nobody reads costs nothing and stops nothing.
ignoring-seen : as-expected (programFor binder-links ignoring) λ t b c n → (each (down c) λ y → only (price c y ≤? n) ((y , t) ∷ [])) , (c ≤? n)
ignoring-seen = refl
-- The one that is read leaves no pair. The search still asks for y first.
asking-seen : as-expected (programFor binder-links asking) λ t b c n → [] , (c ≤? n)
asking-seen = refl
-- Without fuel, and with b choices unmet
unread-seen : as-expected (programFor binder-links unread) λ t b c n → (2 , t) ∷ [] , true
unread-seen = refl
drawn-seen : as-expected (programFor binder-links drawn) λ t b c n →
  (each (down b) λ x → each (down c) λ y → only (price b x + price c y ≤? n) ((x , y) ∷ [])) , (b + c ≤? n)
drawn-seen = refl
renamed-seen : as-expected (programFor binder-links renamed) λ t b c n → (c , t) ∷ [] , true
renamed-seen = refl
-- The first field is y, so the search draws y before z.
inside-seen : as-expected (programFor binder-links inside) λ t b c n →
  (each (down c) λ y → each (down b) λ z → only (price c y + price b z ≤? n) ((y , (z + z) + t) ∷ [])) , (b + c ≤? n)
inside-seen = refl

-- To read x for t, one binder too near, is well typed. It turns the first of these into the second.
misread : first-apart exactly (account ignoringᴸ) (account askingᴸ) 0 10 ≡ just (ask 0 0 0 0 , ((0 , 0) ∷ [] , true) , ([] , true))
misread = refl
