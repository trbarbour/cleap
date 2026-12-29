{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33I, what CA32I does for the text of one saved place, for any codec: a value has one text. The reading
-- is lenient, and then the value is written again and compared (1). So no text that was cut off, continued or
-- spelled in another way is read (2).
module CA33I.Whole where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import CA22B.Text using (Symbol ; write ; read ; same ; written ; read-back ; same-text ; same-itself)
open import CA32I.Codec using (Codec ; put ; get ; right ; front ; _then_ ; once ; no-two)

module Whole {X : Set} (format : Codec X) where

  ----------------------------------------------------------------------
  -- 1. The part that runs

  encode : X → List Symbol
  encode x = write (put format x [])

  if-written : X → Bool → Maybe X
  if-written x true  = just x
  if-written x false = nothing

  alone : List Symbol → X × List Nat → Maybe X
  alone text (x , [])    = if-written x (same (encode x) text)
  alone text (_ , _ ∷ _) = nothing

  decode : List Symbol → Maybe X
  decode text = get format (read text) then alone text

  ----------------------------------------------------------------------
  -- 2. One text for each value, and no other text

  decoded : (x : X) → decode (encode x) ≡ just x
  decoded x = trans (cong (_then alone (encode x)) (trans (cong (get format) (read-back (put format x []))) (right format x []))) (cong (if-written x) (same-itself (encode x)))

  only-its-text : (x : X) (text : List Symbol) → decode text ≡ just x → text ≡ encode x
  only-its-text x text = from (get format (read text))
    where
    if-so : (y : X) (b : Bool) → same (encode y) text ≡ b → if-written y b ≡ just x → text ≡ encode x
    if-so y true h e = trans (sym (same-text (encode y) text h)) (cong encode (once e))
    from : (m : Maybe (X × List Nat)) → (m then alone text) ≡ just x → text ≡ encode x
    from (just (y , [])) e = if-so y (same (encode y) text) refl e

  private
    cancel : {A : Set} (xs ys : List A) → xs ++ ys ≡ xs → ys ≡ []
    cancel []       ys e = e
    cancel (x ∷ xs) ys e = cancel xs ys (cong (λ { [] → [] ; (_ ∷ zs) → zs }) e)

    no-cons : {A : Set} {x : A} {xs : List A} → x ∷ xs ≡ [] → ⊥
    no-cons ()

  no-longer : (x y : X) (more : List Symbol) → encode x ++ more ≡ encode y → (x ≡ y) × (more ≡ [])
  no-longer x y more e = fst both , cancel (encode x) more (trans e (cong encode (sym (fst both))))
    where
    both = no-two format {x} {y} (trans (front format x (read more)) (trans (sym (written (put format x []) more)) (trans (cong read e) (read-back (put format y [])))))

  no-text : (text : List Symbol) → ((x : X) → text ≡ encode x → ⊥) → decode text ≡ nothing
  no-text text none = by (decode text) refl
    where
    by : (r : Maybe X) → decode text ≡ r → decode text ≡ nothing
    by nothing  e = e
    by (just x) e = ⊥-elim (none x (only-its-text x text e))

  cut-off : (x : X) (text : List Symbol) (c : Symbol) (cs : List Symbol) → text ++ (c ∷ cs) ≡ encode x → decode text ≡ nothing
  cut-off x text c cs e = no-text text λ y e′ → no-cons (snd (no-longer y x (c ∷ cs) (trans (cong (_++ (c ∷ cs)) (sym e′)) e)))

  continued : (x : X) (c : Symbol) (cs : List Symbol) → decode (encode x ++ (c ∷ cs)) ≡ nothing
  continued x c cs = no-text (encode x ++ (c ∷ cs)) λ y e → no-cons (snd (no-longer x y (c ∷ cs) e))
