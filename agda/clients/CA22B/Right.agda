{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22B, what the text of a mark fixes. Every mark has one text and every accepted text
-- one mark (`decoded`, `only-its-text`). No text begins with another (`no-longer`), so what
-- was cut off or continued is refused. And a caller's query is admitted from its own text
-- and from no other (`own`, `only-own`).
module CA22B.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Agda.Builtin.Nat using (_==_)
open import CA22B.Text
open import CA22B.Header

private
  once : {A : Set} {a b : A} → just a ≡ just b → a ≡ b
  once {a = a} e = cong (λ { (just x) → x ; nothing → a }) e

  taken : (m : Mark) (ns : List Nat) → take (words m ++ ns) ≡ just (m , ns)
  taken (mark o v (up-to n) f T)       ns = refl
  taken (mark o v (payment t b c) f T) ns = refl
  taken (mark o v (redrawn t b c) f T) ns = refl

  taken-alone : (m : Mark) → take (words m) ≡ just (m , [])
  taken-alone m = trans (cong take (sym (++-nil (words m)))) (taken m [])

------------------------------------------------------------------------
-- One text for each mark

decoded : (m : Mark) → decode (encode m) ≡ just m
decoded m with take (read (encode m)) | trans (cong take (read-back (words m))) (taken-alone m)
... | _ | refl with same (encode m) (encode m) | same-itself (encode m)
... | _ | refl = refl

only-its-text : (m : Mark) (text : List Symbol) → decode text ≡ just m → text ≡ encode m
only-its-text m text e with take (read text)
... | just (m′ , []) with same (encode m′) text | same-text (encode m′) text
...   | true | h = trans (sym (h refl)) (cong encode (once e))

private
  cancel : {A : Set} (xs ys : List A) → xs ++ ys ≡ xs → ys ≡ []
  cancel []       ys e = e
  cancel (x ∷ xs) ys e = cancel xs ys (cong (λ { [] → [] ; (_ ∷ zs) → zs }) e)

-- No mark's text continues that of another.
no-longer : (m m′ : Mark) (more : List Symbol) → encode m ++ more ≡ encode m′ → (m ≡ m′) × (more ≡ [])
no-longer m m′ more e = same-mark , cancel (encode m) more (trans e (cong encode (sym same-mark)))
  where
  both : just (m , read more) ≡ just (m′ , [])
  both = trans (sym (taken m (read more))) (trans (cong take (trans (sym (written (words m) more)) (trans (cong read e) (read-back (words m′))))) (taken-alone m′))
  same-mark : m ≡ m′
  same-mark = cong fst (once both)

------------------------------------------------------------------------
-- One query

private
  three : {t t′ b b′ c c′ : Nat} (f : Nat → Nat → Nat → Query) → ((t == t′) && ((b == b′) && (c == c′))) ≡ true → f t b c ≡ f t′ b′ c′
  three {t} {t′} {b} {b′} {c} {c′} f e = let p , r = both-true e ; q , s = both-true r in
    on (same-number t t′ p) (same-number b b′ q) (same-number c c′ s)
    where
    on : t ≡ t′ → b ≡ b′ → c ≡ c′ → f t b c ≡ f t′ b′ c′
    on refl refl refl = refl

  three-itself : (t b c : Nat) → ((t == t) && ((b == b) && (c == c))) ≡ true
  three-itself t b c with t == t | itself t | b == b | itself b | c == c | itself c
  ... | _ | refl | _ | refl | _ | refl = refl

same-query-is : (q q′ : Query) → same-query q q′ ≡ true → q ≡ q′
same-query-is (up-to n)       (up-to n′)         e = cong up-to (same-number n n′ e)
same-query-is (payment t b c) (payment t′ b′ c′) e = three payment e
same-query-is (redrawn t b c) (redrawn t′ b′ c′) e = three redrawn e
same-query-is (up-to _)       (payment _ _ _)    ()
same-query-is (up-to _)       (redrawn _ _ _)    ()
same-query-is (payment _ _ _) (up-to _)          ()
same-query-is (payment _ _ _) (redrawn _ _ _)    ()
same-query-is (redrawn _ _ _) (up-to _)          ()
same-query-is (redrawn _ _ _) (payment _ _ _)    ()

query-itself : (q : Query) → same-query q q ≡ true
query-itself (up-to n)       = itself n
query-itself (payment t b c) = three-itself t b c
query-itself (redrawn t b c) = three-itself t b c

private
  compared : (q : Query) (m : Mark) {f T : Nat} → compare q m ≡ admitted f T → m ≡ mark this-order this-version q f T
  compared q (mark o v q′ f T) e
    with o == this-order | same-number o this-order | v == this-version | same-number v this-version | same-query q q′ | same-query-is q q′
  ... | true | a | true | b | true | c = on (a refl) (b refl) (c refl) (cong first-of e) (cong number-of e)
    where
    first-of number-of : Admitted → Nat
    first-of (admitted f _) = f
    first-of (refused _)    = 0
    number-of (admitted _ T) = T
    number-of (refused _)    = 0
    on : {o v f f′ T T′ : Nat} {q q′ : Query} → o ≡ this-order → v ≡ this-version → q ≡ q′ → f ≡ f′ → T ≡ T′ → mark o v q′ f T ≡ mark this-order this-version q f′ T′
    on refl refl refl refl refl = refl

-- A stored place is admitted for its query, if the text isn't too long,
own : (limit : Nat) (q : Query) (f T : Nat) → within limit (save q f T) ≡ true → admit limit q (save q f T) ≡ admitted f T
own limit q f T s with within limit (save q f T)
own limit q f T refl | _ with decode (save q f T) | decoded (mark this-order this-version q f T)
... | _ | refl with same-query q q | query-itself q
... | _ | refl = refl

-- and only that text is.
only-own : (limit : Nat) (q : Query) (text : List Symbol) {f T : Nat} → admit limit q text ≡ admitted f T → text ≡ save q f T
only-own limit q text e with within limit text
... | true with decode text | only-its-text′
  where
  only-its-text′ : (m : Mark) → decode text ≡ just m → text ≡ encode m
  only-its-text′ m = only-its-text m text
...   | just m | h = trans (h m refl) (cong encode (compared q m e))

-- The text of any mark, also of one with another order, version or query, is judged by its
-- numbers.
judged : (limit : Nat) (q : Query) (m : Mark) → within limit (encode m) ≡ true → admit limit q (encode m) ≡ compare q m
judged limit q m s with within limit (encode m)
judged limit q m refl | _ with decode (encode m) | decoded m
... | _ | refl = refl

private
  not-same : (b : Bool) → (b ≡ true → ⊥) → b ≡ false
  not-same true  h = ⊥-elim (h refl)
  not-same false h = refl

-- A query with other inputs, or of another kind, is refused as such.
foreign : (limit : Nat) (q q′ : Query) (f T : Nat) → (q ≡ q′ → ⊥) → within limit (save q′ f T) ≡ true → admit limit q (save q′ f T) ≡ refused other-query
foreign limit q q′ f T apart s = trans (judged limit q (mark this-order this-version q′ f T) s) other
  where
  other : compare q (mark this-order this-version q′ f T) ≡ refused other-query
  other with same-query q q′ | not-same (same-query q q′) (λ e → apart (same-query-is q q′ e))
  ... | _ | refl = refl

------------------------------------------------------------------------
-- Cut off, or continued

no-mark : (text : List Symbol) → ((m : Mark) → text ≡ encode m → ⊥) → decode text ≡ nothing
no-mark text none = by (decode text) refl
  where
  by : (r : Maybe Mark) → decode text ≡ r → decode text ≡ nothing
  by nothing  e = e
  by (just m) e = ⊥-elim (none m (only-its-text m text e))

private
  no-cons : {A : Set} {x : A} {xs : List A} → x ∷ xs ≡ [] → ⊥
  no-cons ()

cut-off : (m : Mark) (text : List Symbol) (c : Symbol) (cs : List Symbol) → text ++ (c ∷ cs) ≡ encode m → decode text ≡ nothing
cut-off m text c cs e = no-mark text λ m′ e′ → no-cons (snd (no-longer m′ m (c ∷ cs) (trans (cong (_++ (c ∷ cs)) (sym e′)) e)))

continued : (m : Mark) (c : Symbol) (cs : List Symbol) → decode (encode m ++ (c ∷ cs)) ≡ nothing
continued m c cs = no-mark (encode m ++ (c ∷ cs)) λ m′ e → no-cons (snd (no-longer m m′ (c ∷ cs) e))
