{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20E, this fuel and all fuel. The number at fuel f counts what is delivered. More
-- fuel adds what the stopped paths find. If the runtime says `exhausted`, or if there is
-- a unit of fuel for each common bit, the number is final.
module CA20E.Fuel where

open import Kics.Base
open import Kics.Bag using (each ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (answers ; status ; Exhausted)
open import CA13H.Language using (Problem)
open import CA15B.Program using (none)
open import CA15B.Regions using (Path ; answer ; failure ; waiting ; paths ; Ended ; ended ; free-none ; _≤_)
open import CA15B.Link using (Keys ; Distinct ; agree-none ; states)
open import CA18H.Lists using (total)
open import CA19C.Noted using (Success ; success ; successes ; later-of)
open import CA19C.Linked using (runtime-noted)
open import CA19C.Resumed using (path-by-path)
open import CA19D.Spec using (Search)
open import CA20E.Count

private
  variable
    A : Set

  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  +-swap : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
  +-swap zero    b       c = refl
  +-swap (suc a) b       c = trans (cong suc (+-swap a b c)) (sym (shift b a c))
    where
    shift : (b a c : Nat) → b + suc (a + c) ≡ suc (b + (a + c))
    shift zero    a c = refl
    shift (suc b) a c = cong suc (shift b a c)

  +-zero : (a : Nat) → a + 0 ≡ a
  +-zero zero    = refl
  +-zero (suc a) = cong suc (+-zero a)

  total-++ : (g : A → Nat) (xs ys : List A) → total g (xs ++ ys) ≡ total g xs + total g ys
  total-++ g []       ys = refl
  total-++ g (x ∷ xs) ys = trans (cong (g x +_) (total-++ g xs ys)) (sym (+-assoc (g x) _ _))

  add : {a b c d : Nat} → a ≡ b → c ≡ d → a + c ≡ b + d
  add refl refl = refl

  -- What each path had, and what it finds later
  parted : {n : Nat} (w : Success n A → Nat) (g : Nat) (ps : List (Path n A))
         → total w (each ps λ e → success e ++ later-of n g e) ≡ total w (successes ps) + total (λ e → total w (later-of n g e)) ps
  parted w g []       = refl
  parted {n = n} w g (e ∷ ps) = trans (total-++ w (success e ++ later-of n g e) _) (trans (add (total-++ w (success e) (later-of n g e)) (parted w g ps))
    (trans (+-assoc (total w (success e)) L _) (trans (cong (total w (success e) +_) (+-swap L (total w (successes ps)) _))
      (trans (sym (+-assoc (total w (success e)) (total w (successes ps)) _)) (cong (_+ (L + total (λ e → total w (later-of n g e)) ps)) (sym (total-++ w (success e) (successes ps))))))))
    where L = total w (later-of n g e)

  nothing-later : {n : Nat} (w : Success n A → Nat) (g : Nat) (ps : List (Path n A)) → Exhausted (states ps) → total (λ e → total w (later-of n g e)) ps ≡ 0
  nothing-later w g []                     x = refl
  nothing-later w g ((σ , answer _) ∷ ps)  x = nothing-later w g ps x
  nothing-later w g ((σ , failure) ∷ ps)   x = nothing-later w g ps x
  nothing-later w g ((σ , waiting _) ∷ ps) ()

  all-ended : {n : Nat} (ps : List (Path n A)) → ((e : Path n A) → e ∈ ps → Ended n (snd e)) → Exhausted (states ps)
  all-ended []                     h = tt
  all-ended ((σ , answer _) ∷ ps)  h = all-ended ps λ e m → h e (inr m)
  all-ended ((σ , failure) ∷ ps)   h = all-ended ps λ e m → h e (inr m)
  all-ended ((σ , waiting _) ∷ ps) h = h _ (inl refl)

module _ (n k : Nat) (key : Keys n) (d : Distinct n key) (cs : Problem k) (t : Search n k) where

  private
    now : Nat → Nat
    now f = delivered-now n k key f cs t
    noted-at : (f : Nat) → runtime n k key f t ≡ _
    noted-at f = runtime-noted n key d f [] (none n) (agree-none n key) t

  -- What g more units find where the search with f was stopped
  owed : Nat → Nat → Nat
  owed f g = total (λ e → all-completions n k cs (later-of n g e)) (paths n f (none n) t)

  more-fuel : (f g : Nat) → now (f + g) ≡ now f + owed f g
  more-fuel f g = trans (cong (λ o → all-completions n k cs (answers o)) (noted-at (f + g))) (trans (cong (all-completions n k cs) (path-by-path n f g (none n) t))
    (trans (parted (completions n k cs) g (paths n f (none n) t)) (cong (λ o → all-completions n k cs (answers o) + owed f g) (sym (noted-at f)))))

  -- The runtime's own status tells that the number is final.
  final : (f : Nat) → Exhausted (status (runtime n k key f t)) → (g : Nat) → now (f + g) ≡ now f
  final f x g = trans (more-fuel f g) (trans (cong (now f +_) (nothing-later (completions n k cs) g (paths n f (none n) t) (subst (λ o → Exhausted (status o)) (noted-at f) x))) (+-zero (now f)))

  -- One unit for each common bit is enough. The local bits need no fuel.
  enough : (f : Nat) → n ≤ f → Exhausted (status (runtime n k key f t))
  enough f h = subst (λ o → Exhausted (status o)) (sym (noted-at f)) (all-ended (paths n f (none n) t) (ended n f (none n) t (subst (_≤ f) (sym (free-none n)) h)))

  eventual : Nat
  eventual = now n

  settled : (g : Nat) → now (n + g) ≡ eventual
  settled = final n (enough n (≤-refl n))
    where
    ≤-refl : (n : Nat) → n ≤ n
    ≤-refl zero    = tt
    ≤-refl (suc n) = ≤-refl n
