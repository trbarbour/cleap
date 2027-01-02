{-# OPTIONS --safe --cubical-compatible #-}

module CA39P.Controls where

open import Kics.Base
open import Kics.Runtime using (outcome; exhausted; cut)
open import CA35B.Language using (Condition; Named; No-names; names?)
open import CA36A.Wider using (Single; single-guard; or-pair)
open import CA39P.Enough using (read)

H : Condition
H zero zero = true
H 1 1 = true
H _ _ = false

exists : {C : Condition} → Named C 2 ⊎ No-names C 2 → Bool
exists (inl _) = true
exists (inr _) = false

proof : {C : Condition} (a : Named C 2 ⊎ No-names C 2) → exists a ≡ true → Named C 2
proof (inl n) _ = n
proof (inr _) ()

-- This class includes cases where a names-only plan takes priority.
plain : Named H 2
plain = proof (names? H 2) refl

p q : Single H 2
p = single-guard 2 2 (tt , tt) refl (proof (names? (or-pair 2 2 H) 2) refl)
q = single-guard 1 0 (tt , tt) refl (proof (names? (or-pair 1 0 H) 2) refl)

at = read [] H 2 1 0

left-cut : at 1 p ≡ outcome [] cut
left-cut = refl

right-cut : at 1 q ≡ outcome ((0 , 0) ∷ []) cut
right-cut = refl

complete : (at 2 p ≡ outcome ((0 , 0) ∷ []) exhausted) × (at 2 p ≡ at 2 q)
complete = refl , refl

-- Least (bound, target, z bound, fuel) in the model. No row can
-- weigh zero. Only the number of open questions matters here.
J : Condition
J 2 1 = true
J 2 0 = true
J 0 0 = true
J _ _ = false

also-plain : Named J 2
also-plain = proof (names? J 2) refl

a d : Single J 2
a = single-guard 1 0 (tt , tt) refl (proof (names? (or-pair 1 0 J) 2) refl)
d = single-guard 2 2 (tt , tt) refl (proof (names? (or-pair 2 2 J) 2) refl)

empty-at = read [] J 2 0 0

done : empty-at 2 a ≡ outcome [] exhausted
done = refl

unfinished : empty-at 2 d ≡ outcome [] cut
unfinished = refl

again : (empty-at 3 a ≡ outcome [] exhausted) × (empty-at 3 a ≡ empty-at 3 d)
again = refl , refl
