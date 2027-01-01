{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38G, a credit that is divided into turns, beside one turn with all of it, for CA37G's walk with any members and any solve.
--
-- * What the turns do is what one piece of work with some smaller budget does (`as-one`). So they pay nothing that one turn wouldn't pay.
-- * So they never pay more than one turn with the same credit (`never-dearer`).
-- * They end as the one turn does, or their limits meet (`same-or-met`). In the second case they can have paid less.
-- * If the laws of `CA37G.Right` hold, their limits are never wider than those of the one turn (`Never.wider`).
-- For `go`, the work itself, the two are equal (`go-in-parts`), and `CA37G.Turns.in-parts` says that already. The difference comes only from the test in `turn`.
module CA38G.Turns where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; smaller ; Means ; tested ; test-true)
open import CA23F.Numbers using (+-zero ; +-suc ; +-assoc ; +-comm ; ≤-refl ; ≤-trans ; ≤-more ; ≤-plus ; ≤-same)
open import CA30R.Ledger using (larger)
open import CA37G.Right using (Laws ; module Theorems)
open import CA37G.Turns using (Same ; same-work ; same-paid ; same-empty ; narrower-go ; Narrower ; not-lower ; not-higher)
open import CA37G.Walk

credit : List Nat → Nat
credit []       = 0
credit (g ∷ gs) = g + credit gs

private
  chosen : {A : Set} (P : A → Set) (a b : Nat) {x y : A} → (a ≤ b → P x) → (suc b ≤ a → P y) → P (choose (a ≤ᵇ b) x y)
  chosen P a b {x} {y} f g = by (a ≤ᵇ b) (tested a b)
    where
    by : (c : Bool) → Means a b c → P (choose c x y)
    by true  m = f m
    by false m = g m

  one-less : (a : Nat) → a ≤ suc a
  one-less a = subst (a ≤_) (+-comm a 1) (≤-more a 1)

  larger-left : (a b : Nat) → a ≤ larger a b
  larger-left a b = chosen (a ≤_) a b (λ l → l) (λ _ → ≤-refl a)

  larger-right : (a b : Nat) → b ≤ larger a b
  larger-right a b = chosen (b ≤_) a b (λ _ → ≤-refl b) (λ l → ≤-trans b (suc b) a (one-less b) l)

  larger-below : (a b u : Nat) → a ≤ u → b ≤ u → larger a b ≤ u
  larger-below a b u p q = chosen (_≤ u) a b (λ _ → q) (λ _ → p)

  smaller-left : (a b : Nat) → smaller a b ≤ a
  smaller-left a b = chosen (_≤ a) a b (λ _ → ≤-refl a) (λ l → ≤-trans b (suc b) a (one-less b) l)

  smaller-right : (a b : Nat) → smaller a b ≤ b
  smaller-right a b = chosen (_≤ b) a b (λ l → l) (λ _ → ≤-refl b)

  smaller-above : (a b u : Nat) → u ≤ a → u ≤ b → u ≤ smaller a b
  smaller-above a b u p q = chosen (u ≤_) a b (λ _ → p) (λ _ → q)

module _ {X : Set} (meet : X → X → Maybe (X × Nat)) where
  open Walk meet

  turns : List Nat → State → State
  turns []       S = S
  turns (g ∷ gs) S = turns gs (turn g S)

  -- The work of a state, gone on with, without the test
  on-from : Nat → State → State
  on-from g S = go g (work S) (low S) (high S) (paid S) (empty S)

  -- What a turn is: nothing if the limits meet, and else the work
  turn-is : (g : Nat) (S : State) → ((high S ≤ low S) × (turn g S ≡ S)) ⊎ (turn g S ≡ on-from g S)
  turn-is g S = by (high S ≤ᵇ low S) (tested (high S) (low S))
    where
    by : (b : Bool) → Means (high S) (low S) b → ((high S ≤ low S) × (choose b S (on-from g S) ≡ S)) ⊎ (choose b S (on-from g S) ≡ on-from g S)
    by true  m = inl (m , refl)
    by false m = inr refl

  met-stays : (gs : List Nat) (S : State) → high S ≤ low S → turns gs S ≡ S
  met-stays []       S l = refl
  met-stays (g ∷ gs) S l = trans (cong (turns gs) (stays g)) (met-stays gs S l)
    where
    stays : (g : Nat) → turn g S ≡ S
    stays g = cong (λ b → choose b S (on-from g S)) (test-true (high S) (low S) l)

  ------------------------------------------------------------------------
  -- 1. The work itself

  -- The second part starts from the limits that the first one started from. Then the two are one, limits included.
  go-in-parts : (g k : Nat) (W : Work) (l h p e : Nat) → go (g + k) W l h p e ≡ go k (work (go g W l h p e)) l h (paid (go g W l h p e)) (empty (go g W l h p e))
  go-in-parts zero    k       W         l h p e = refl
  go-in-parts (suc g) zero    (done s)  l h p e = refl
  go-in-parts (suc g) (suc k) (done s)  l h p e = refl
  go-in-parts (suc g) k       (still W) l h p e with step W
  ... | solved-one x V = go-in-parts g k V l h (suc p) (x + e)

  -- From other limits the same is done and paid. From better ones the limits at the end are at least as good.
  other-limits : (k : Nat) (W : Work) (l h l′ h′ p e : Nat) → Same meet (go k W l′ h′ p e) (go k W l h p e)
  other-limits zero    W         l h l′ h′ p e = record { same-work = refl ; same-paid = refl ; same-empty = refl }
  other-limits (suc k) (done s)  l h l′ h′ p e = record { same-work = refl ; same-paid = refl ; same-empty = refl }
  other-limits (suc k) (still W) l h l′ h′ p e with step W
  ... | solved-one x V = other-limits k V l h l′ h′ (suc p) (x + e)

  better-limits : (k : Nat) (W : Work) (l h l′ h′ p e : Nat) → l ≤ l′ → h′ ≤ h →
                  (low (go k W l h p e) ≤ low (go k W l′ h′ p e)) × (high (go k W l′ h′ p e) ≤ high (go k W l h p e))
  better-limits zero    W         l h l′ h′ p e a b = looked W l h l′ h′ a b
    where
    looked : (W : Work) (l h l′ h′ : Nat) → l ≤ l′ → h′ ≤ h → (larger l (lowest W) ≤ larger l′ (lowest W)) × (smaller h′ (highest W) ≤ smaller h (highest W))
    looked W l h l′ h′ a b = larger-below l (lowest W) (larger l′ (lowest W)) (≤-trans l l′ (larger l′ (lowest W)) a (larger-left l′ (lowest W))) (larger-right l′ (lowest W))
                           , smaller-above h (highest W) (smaller h′ (highest W)) (≤-trans (smaller h′ (highest W)) h′ h (smaller-left h′ (highest W)) b) (smaller-right h′ (highest W))
  better-limits (suc k) (done s)  l h l′ h′ p e a b = better-limits zero (done s) l h l′ h′ p e a b
  better-limits (suc k) (still W) l h l′ h′ p e a b with step W
  ... | solved-one x V = better-limits k V l h l′ h′ (suc p) (x + e) a b

  -- The stored limits are at least as good as those of the work. That is so after each turn, and at the beginning.
  Looked : State → Set
  Looked S = (lowest (work S) ≤ low S) × (high S ≤ highest (work S))

  look-looked : (W : Work) (l h p e : Nat) → Looked (look W l h p e)
  look-looked W l h p e = larger-right l (lowest W) , smaller-right h (highest W)

  go-looked : (g : Nat) (W : Work) (l h p e : Nat) → Looked (go g W l h p e)
  go-looked zero    W         l h p e = look-looked W l h p e
  go-looked (suc g) (done s)  l h p e = look-looked (done s) l h p e
  go-looked (suc g) (still W) l h p e with step W
  ... | solved-one x V = go-looked g V l h (suc p) (x + e)

  pays-on : (k : Nat) (W : Work) (l h p e : Nat) → p ≤ paid (go k W l h p e)
  pays-on zero    W         l h p e = ≤-refl p
  pays-on (suc k) (done s)  l h p e = ≤-refl p
  pays-on (suc k) (still W) l h p e with step W
  ... | solved-one x V = ≤-trans p (suc p) _ (one-less p) (pays-on k V l h (suc p) (x + e))

  private
    _then_ : {R S T : State} → Same meet R S → Same meet S T → Same meet R T
    a then b = record { same-work = trans (same-work a) (same-work b) ; same-paid = trans (same-paid a) (same-paid b) ; same-empty = trans (same-empty a) (same-empty b) }

    equal : {S T : State} → S ≡ T → Same meet S T
    equal refl = record { same-work = refl ; same-paid = refl ; same-empty = refl }

    -- On from where g stopped, with its better limits, and g + k at once
    on-again : (g k : Nat) (S : State) → Same meet (on-from k (on-from g S)) (on-from (g + k) S)
    on-again g k S = other-limits k (work G) (low S) (high S) (low G) (high G) (paid G) (empty G) then equal (sym (go-in-parts g k (work S) (low S) (high S) (paid S) (empty S)))
      where G = on-from g S

  ------------------------------------------------------------------------
  -- 2. Many turns

  -- `E` is where something ends that had the credit c and began with S: one budget does the same, and it is at most c.
  record One-budget (c : Nat) (S E : State) : Set where
    field
      used      : Nat
      no-more   : used ≤ c
      as-budget : Same meet E (on-from used S)
  open One-budget public

  private
    nothing-used : (S : State) → Same meet S (on-from 0 S)
    nothing-used S = record { same-work = refl ; same-paid = refl ; same-empty = refl }

  as-one : (gs : List Nat) (S : State) → One-budget (credit gs) S (turns gs S)
  as-one []       S = record { used = 0 ; no-more = tt ; as-budget = nothing-used S }
  as-one (g ∷ gs) S = by (turn g S) (turn-is g S)
    where
    by : (T : State) → ((high S ≤ low S) × (T ≡ S)) ⊎ (T ≡ on-from g S) → One-budget (g + credit gs) S (turns gs T)
    by .S (inl (l , refl)) = record { used = 0 ; no-more = tt ; as-budget = equal (met-stays gs S l) then nothing-used S }
    by ._ (inr refl) = record { used = g + used rest ; no-more = ≤-plus g g (used rest) (credit gs) (≤-refl g) (no-more rest) ; as-budget = as-budget rest then on-again g (used rest) S }
      where rest = as-one gs (on-from g S)

  -- The credit in parts never costs more.
  never-dearer : (gs : List Nat) (S : State) → paid (turns gs S) ≤ paid (turn (credit gs) S)
  never-dearer gs S = by (turn (credit gs) S) (turn-is (credit gs) S)
    where
    O = as-one gs S
    by : (T : State) → ((high S ≤ low S) × (T ≡ S)) ⊎ (T ≡ on-from (credit gs) S) → paid (turns gs S) ≤ paid T
    by .S (inl (l , refl)) = ≤-same (cong paid (met-stays gs S l))
    by ._ (inr refl) = subst (_≤ paid (on-from (credit gs) S)) (sym (same-paid (as-budget O))) (more-pays (used O) (credit gs) (no-more O) S)
      where
      more-pays : (k c : Nat) → k ≤ c → (S : State) → paid (on-from k S) ≤ paid (on-from c S)
      more-pays k c l S = along k c l (work S) (low S) (high S) (paid S) (empty S)
        where
        along : (k c : Nat) → k ≤ c → (W : Work) (l h p e : Nat) → paid (go k W l h p e) ≤ paid (go c W l h p e)
        along zero    c       m W         l h p e = pays-on c W l h p e
        along (suc k) zero    () W        l h p e
        along (suc k) (suc c) m (done s)  l h p e = ≤-refl p
        along (suc k) (suc c) m (still W) l h p e with step W
        ... | solved-one x V = along k c m V l h (suc p) (x + e)

  -- Both end alike, or the limits of the turns have met.
  same-or-met : (gs : List Nat) (S : State) → Same meet (turns gs S) (turn (credit gs) S) ⊎ (high (turns gs S) ≤ low (turns gs S))
  same-or-met []       S = by (turn 0 S) (turn-is 0 S)
    where
    by : (T : State) → ((high S ≤ low S) × (T ≡ S)) ⊎ (T ≡ on-from 0 S) → Same meet S T ⊎ (high S ≤ low S)
    by .S (inl (l , refl)) = inr l
    by ._ (inr refl) = inl (nothing-used S)
  same-or-met (g ∷ gs) S = by (turn g S) (turn-is g S) (turn (g + credit gs) S) (turn-is (g + credit gs) S)
    where
    by : (T : State) → ((high S ≤ low S) × (T ≡ S)) ⊎ (T ≡ on-from g S) → (T′ : State) → ((high S ≤ low S) × (T′ ≡ S)) ⊎ (T′ ≡ on-from (g + credit gs) S) →
         Same meet (turns gs T) T′ ⊎ (high (turns gs T) ≤ low (turns gs T))
    by .S (inl (l , refl)) T′ _ = inr (subst (λ R → high R ≤ low R) (sym (met-stays gs S l)) l)
    by ._ (inr refl) .S (inl (l , refl)) = inr (stays-met gs (on-from g S) (≤-trans (high G) (high S) (low G) (snd (narrower-go meet g (work S) (low S) (high S) (paid S) (empty S)))
                                                 (≤-trans (high S) (low S) (low G) l (fst (narrower-go meet g (work S) (low S) (high S) (paid S) (empty S))))))
      where
      G = on-from g S
      stays-met : (gs : List Nat) (S : State) → high S ≤ low S → high (turns gs S) ≤ low (turns gs S)
      stays-met gs S l = subst (λ R → high R ≤ low R) (sym (met-stays gs S l)) l
    by ._ (inr refl) ._ (inr refl) = last (same-or-met gs G) (turn-is (credit gs) G)
      where
      G = on-from g S
      last : Same meet (turns gs G) (turn (credit gs) G) ⊎ (high (turns gs G) ≤ low (turns gs G)) → ((high G ≤ low G) × (turn (credit gs) G ≡ G)) ⊎ (turn (credit gs) G ≡ on-from (credit gs) G) →
             Same meet (turns gs G) (on-from (g + credit gs) S) ⊎ (high (turns gs G) ≤ low (turns gs G))
      last (inr m) _             = inr m
      last (inl s) (inl (l , _)) = inr (subst (λ R → high R ≤ low R) (sym (met-stays gs G l)) l)
      last (inl s) (inr e)       = inl (s then (equal e then on-again g (credit gs) S))

  ------------------------------------------------------------------------
  -- 3. The limits

  module Never {A : Set} (all : List A) (χ : X → A → Bool) {Good : X × Nat → Set} (laws : Laws all χ meet Good) where
    open Theorems all χ meet laws

    private
      meet-at : {S : State} {u : Nat} → Sound u S → high S ≤ low S → (low S ≡ u) × (high S ≡ u)
      meet-at {S} {u} s m = between (low S) u (below s) (≤-trans u (high S) (low S) (above s) m) , between (high S) u (≤-trans (high S) (low S) u m (below s)) (above s)
        where
        between : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
        between zero    zero    _ _ = refl
        between zero    (suc b) _ ()
        between (suc a) zero    () _
        between (suc a) (suc b) p q = cong suc (between a b p q)

      goes-sound : (g u : Nat) (S : State) → Sound u S × Seen u S → Sound u (on-from g S) × Seen u (on-from g S)
      goes-sound g u S (h , _) = go-sound g (work S) u (low S) (high S) (paid S) (empty S) (holds h) (below h) (above h)

    -- With the right number u between the limits, the turns leave limits that are at least as narrow as those of one turn.
    wider : (gs : List Nat) (S : State) (u : Nat) → Looked S → Sound u S × Seen u S → Narrower meet (turn (credit gs) S) (turns gs S)
    wider []       S u (a , b) k = by (turn 0 S) (turn-is 0 S)
      where
      by : (T : State) → ((high S ≤ low S) × (T ≡ S)) ⊎ (T ≡ on-from 0 S) → Narrower meet T S
      by .S (inl (l , refl)) = record { not-lower = ≤-refl (low S) ; not-higher = ≤-refl (high S) }
      by ._ (inr refl) = record { not-lower = larger-below (low S) (lowest (work S)) (low S) (≤-refl (low S)) a ; not-higher = smaller-above (high S) (highest (work S)) (high S) (≤-refl (high S)) b }
    wider (g ∷ gs) S u a k = by (turn g S) (turn-is g S)
      where
      c = g + credit gs
      G = on-from g S
      E = turns gs G
      -- One turn is never narrower than the right number.
      to-number : Sound u (turn c S)
      to-number = fst (safe c u S k)
      number-first : {R : State} → (low R ≡ u) × (high R ≡ u) → Narrower meet (turn c S) R
      number-first {R} (p , q) = record { not-lower = subst (low (turn c S) ≤_) (sym p) (below to-number) ; not-higher = subst (_≤ high (turn c S)) (sym q) (above to-number) }
      by : (T : State) → ((high S ≤ low S) × (T ≡ S)) ⊎ (T ≡ G) → Narrower meet (turn c S) (turns gs T)
      by .S (inl (l , refl)) = subst (Narrower meet (turn c S)) (sym (met-stays gs S l)) (number-first (meet-at (fst k) l))
      by ._ (inr refl) = last (turn-is c S) (turn-is (credit gs) G)
        where
        kG = goes-sound g u S k
        rest = wider gs G u (go-looked g (work S) (low S) (high S) (paid S) (empty S)) kG
        last : ((high S ≤ low S) × (turn c S ≡ S)) ⊎ (turn c S ≡ on-from c S) → ((high G ≤ low G) × (turn (credit gs) G ≡ G)) ⊎ (turn (credit gs) G ≡ on-from (credit gs) G) → Narrower meet (turn c S) E
        last _ (inl (l , _)) = subst (Narrower meet (turn c S)) (sym (met-stays gs G l)) (number-first (meet-at (fst kG) l))
        last (inl (l , e)) (inr _) = subst (Narrower meet (turn c S)) (sym (met-stays gs G met)) (number-first (meet-at (fst kG) met))
          where
          n = narrower-go meet g (work S) (low S) (high S) (paid S) (empty S)
          met = ≤-trans (high G) (high S) (low G) (snd n) (≤-trans (high S) (low S) (low G) l (fst n))
        last (inr e) (inr f) = record
          { not-lower  = ≤-trans (low (turn c S)) (low (on-from (credit gs) G)) (low E) (subst (_≤ low (on-from (credit gs) G)) (sym (cong low whole)) (fst better)) (subst (λ R → low R ≤ low E) f (not-lower rest))
          ; not-higher = ≤-trans (high E) (high (on-from (credit gs) G)) (high (turn c S)) (subst (λ R → high E ≤ high R) f (not-higher rest)) (subst (high (on-from (credit gs) G) ≤_) (sym (cong high whole)) (snd better)) }
          where
          whole = trans e (go-in-parts g (credit gs) (work S) (low S) (high S) (paid S) (empty S))
          n = narrower-go meet g (work S) (low S) (high S) (paid S) (empty S)
          better = better-limits (credit gs) (work G) (low S) (high S) (low G) (high G) (paid G) (empty G) (fst n) (snd n)
