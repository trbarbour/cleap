{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35L, any history of the pool that carries its wishes, at either time of noting them.
--   It is a history of CA33S's pool for a longer list of commands (`written`), of which only
--     the caller's own are answered. So what CA33S proves for each state holds here:
--     the charge stays within the budget, there are no more wishes than sessions, and where all
--     sessions with a version wish, the part that is common to their ways has no places
--     (`charge-within`, `wishes-few`, `nothing-left`).
--   Clears that are asked again change no answer: each lookup, fork, opening and refusal is as
--     CA31L tells it for the caller's commands alone, at any two budgets (`as-in-CA31L`).
module CA35L.Told where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _==_ ; _<_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA14C.Program using (map)
open import CA14C.Project using () renaming (size to length)
open import CA29I.Fresh using (All ; Seen ; seen ; Account ; account ; Entry ; expected ; expected-of ; open-in ; fork-in ; lookup-in ; release-in ; clear-in)
open import CA29I.Pool using (taken ; taken-if ; beside)
open import CA30K.Charge using (==-self ; ==-reads)
open import CA30K.Pool using (Question ; tagged ; Command ; open-new ; fork ; lookup ; release ; clear ; released)
open import CA31L.Common using (Member ; member ; none-yet)
import CA31L.Kept as Before
open import CA33S.Accounting using (Nothing-left ; nothing-left-over)
import CA33S.Agree as Counted
open import CA33S.Agree using (onward-is)
open import CA33S.Counted using (all-wishes)
open import CA33S.Wished
open import CA35L.Carry

private variable
  A E : Set

------------------------------------------------------------------------
-- 1. The longer list. `true` marks the caller's own commands.

silent : List (Command A) → List (Bool × Command A) → List (Bool × Command A)
silent []       ys = ys
silent (c ∷ cs) ys = (false , c) ∷ silent cs ys

module _ {A : Set} (w : When) where

  private
    module At (c : Command A) (V : Heeding A) (K : Marks) (L : Ledger) where
      P = planned w c V K L
      own = Plan.own P
      ready-for = quietly (Plan.before P) V L
      r = by-wish own (fst ready-for) (snd ready-for)
      then = afterwards w c V (snd (fst r))
      end = quietly then (snd (fst r)) (snd r)
      K′ = swept c V (fst end) (Plan.marks P)

  written : List (Command A) → Heeding A → Marks → Ledger → List (Bool × Command A)
  written []       V K L = []
  written (c ∷ cs) V K L = silent (Plan.before P) ((true , own) ∷ silent then (written cs (fst end) K′ (snd end)))
    where open At c V K L

  -- What is said of one command, and the rest
  one-more-said : (c : Command A) (cs : List (Command A)) (V : Heeding A) (K : Marks) (L : Ledger) → let open At c V K L in
                  carry w (c ∷ cs) V K L ≡ ((fst (fst r) , fst end) , snd end) ∷ carry w cs (fst end) K′ (snd end)
  one-more-said c cs V K L = by (carry-step w c V K L)
    where
    by : (x : Said A × Marks) → onward-marked (carry w cs) x ≡ fst x ∷ carry w cs (snd (fst (fst x))) (snd x) (snd (fst x))
    by (x , leaf)           = onward-is _ x
    by (x , K@(node _ _ _)) = onward-is _ x

------------------------------------------------------------------------
-- 2. Each state is one of CA33S's

  module _ (X : Heeding A → Ledger → Set) where

    Holds-after : Said A → Set
    Holds-after ((_ , V) , L) = X V L

    past : (xs : List (Command A)) (ys : List (Bool × Command A)) (V : Heeding A) (L : Ledger) → X V L → All Holds-after (wished (map snd (silent xs ys)) V L)
         → X (fst (quietly xs V L)) (snd (quietly xs V L)) × All Holds-after (wished (map snd ys) (fst (quietly xs V L)) (snd (quietly xs V L)))
    past []       ys V L x h = x , h
    past (c ∷ xs) ys V L x h = past xs ys _ _ (fst h′) (snd h′)
      where
      h′ = subst (All Holds-after) (onward-is (wished (map snd (silent xs ys))) (by-wish c V L)) h

    each-state : (cs : List (Command A)) (V : Heeding A) (K : Marks) (L : Ledger) → X V L → All Holds-after (wished (map snd (written cs V K L)) V L) → All Holds-after (carry w cs V K L)
    each-state []       V K L x h = tt
    each-state (c ∷ cs) V K L x h = subst (All Holds-after) (sym (one-more-said c cs V K L)) (fst after , each-state cs _ K′ _ (fst after) (snd after))
      where
      open At c V K L
      rest = silent then (written cs (fst end) K′ (snd end))
      before = past (Plan.before P) ((true , own) ∷ rest) V L x h
      now = subst (All Holds-after) (onward-is (wished (map snd rest)) r) (snd before)
      after = past then (written cs (fst end) K′ (snd end)) _ _ (fst now) (snd now)

------------------------------------------------------------------------
-- 3. The caller's own answers, taken out

  shown : List (Bool × Command A) → List E → List E
  shown []                 es       = []
  shown (_ ∷ _)            []       = []
  shown ((true , _) ∷ ys)  (e ∷ es) = e ∷ shown ys es
  shown ((false , _) ∷ ys) (_ ∷ es) = shown ys es

  answer : Said A → Seen A
  answer r = seen (fst (fst r))

  answers-of : List (Bool × Command A) → Heeding A → Ledger → List (Seen A)
  answers-of ys V L = shown ys (map answer (wished (map snd ys) V L))

  past-silent : (xs : List (Command A)) (ys : List (Bool × Command A)) (V : Heeding A) (L : Ledger) → answers-of (silent xs ys) V L ≡ answers-of ys (fst (quietly xs V L)) (snd (quietly xs V L))
  past-silent []       ys V L = refl
  past-silent (c ∷ xs) ys V L = trans (cong (λ rs → shown ((false , c) ∷ silent xs ys) (map answer rs)) (onward-is (wished (map snd (silent xs ys))) (by-wish c V L))) (past-silent xs ys _ _)

  own-answers : (cs : List (Command A)) (V : Heeding A) (K : Marks) (L : Ledger) → map answer (carry w cs V K L) ≡ answers-of (written cs V K L) V L
  own-answers []       V K L = refl
  own-answers (c ∷ cs) V K L = trans (cong (map answer) (one-more-said c cs V K L)) (sym (trans (past-silent (Plan.before P) _ V L)
    (trans (cong (λ rs → shown ((true , own) ∷ rest) (map answer rs)) (onward-is (wished (map snd rest)) r))
    (cong (answer r ∷_) (trans (past-silent then _ _ _) (sym (own-answers cs _ K′ _)))))))
    where
    open At c V K L
    rest = silent then (written cs (fst end) K′ (snd end))

------------------------------------------------------------------------
-- 4. In CA29I's account a clear only brings its session to the front. So the accounts with and
-- without silent clears have the same sessions in another order. They are alike: as many, and
-- under each name the same.

private
  if-named : Bool → Question A → List (Question A) → List (Question A)
  if-named true  q qs = q ∷ qs
  if-named false q qs = qs

named-so : Nat → List (Entry A) → List (Question A)
named-so n []             = []
named-so n ((k , q) ∷ es) = if-named (n == k) q (named-so n es)

record Alike (a a′ : Account A) : Set where
  constructor alike
  field
    slots-same : Account.slots a ≡ Account.slots a′
    next-same  : Account.next a ≡ Account.next a′
    as-many    : length (Account.entries a) ≡ length (Account.entries a′)
    each-name  : (n : Nat) → named-so n (Account.entries a) ≡ named-so n (Account.entries a′)

private
  tail : List E → List E
  tail []       = []
  tail (_ ∷ es) = es

  -- What `taken` finds, told by what is under the name
  Takes : (n : Nat) (es : List (Entry A)) → Maybe (Entry A × List (Entry A)) → Set
  Takes n es nothing               = named-so n es ≡ []
  Takes n es (just ((k , q) , rest)) = (named-so n es ≡ q ∷ named-so n rest) × ((k ≡ n) × ((length es ≡ suc (length rest)) × ((i : Nat) → named-so i es ≡ named-so i ((k , q) ∷ rest))))

  clash : {X : Set} → true ≡ false → X
  clash ()

  swap : (a b : Bool) (p r : Question A) (qs : List (Question A)) → (a ≡ true → b ≡ true → ⊥) → if-named a p (if-named b r qs) ≡ if-named b r (if-named a p qs)
  swap true  true  p r qs h = ⊥-elim (h refl refl)
  swap true  false p r qs h = refl
  swap false b     p r qs h = refl

  takes : (n : Nat) (es : List (Entry A)) → Takes n es (taken fst n es)
  takes n []                 = refl
  takes {A} n ((k , q) ∷ es) = by (n == k) refl
    where
    apart : (i j : Nat) → (n == k) ≡ false → j ≡ n → (i == k) ≡ true → (i == j) ≡ true → ⊥
    apart i j e f g h = clash (trans (sym (subst (λ x → (n == x) ≡ true) (trans (sym f) (trans (sym (==-reads i j h)) (==-reads i k g))) (==-self n))) e)
    under : (n == k) ≡ false → (r : Maybe (Entry A × List (Entry A))) → Takes n es r → Takes n ((k , q) ∷ es) (beside (k , q) r)
    under e nothing                h              = trans (cong (λ b → if-named b q (named-so n es)) e) h
    under e (just ((j , p) , rest)) (h , (f , (l , g))) = trans (cong (λ b → if-named b q (named-so n es)) e) (trans h (cong (λ b → p ∷ if-named b q (named-so n rest)) (sym e)))
      , (f , (cong suc l , λ i → trans (cong (if-named (i == k) q) (g i)) (swap (i == k) (i == j) q p (named-so i rest) (apart i j e f))))
    by : (b : Bool) → (n == k) ≡ b → Takes n ((k , q) ∷ es) (taken-if b fst n (k , q) es)
    by true  e = cong (λ b → if-named b q (named-so n es)) e , (sym (==-reads n k e) , (refl , λ i → refl))
    by false e = under e (taken fst n es) (takes n es)

  first-is : {x y : E} {xs ys : List E} → x ∷ xs ≡ y ∷ ys → x ≡ y
  first-is {x = x} e = cong (λ { [] → x ; (z ∷ _) → z }) e

  -- One session under the name in both accounts, or none in either
  Both : (n : Nat) (r r′ : Maybe (Entry A × List (Entry A))) → Set
  Both n nothing                 nothing                    = ⊤
  Both n (just ((k , q) , rest)) (just ((k′ , q′) , rest′)) = (k ≡ k′) × ((q ≡ q′) × ((length rest ≡ length rest′) × ((i : Nat) → named-so i rest ≡ named-so i rest′)))
  Both n _                       _                          = ⊥

  both-take : (n : Nat) (es es′ : List (Entry A)) → length es ≡ length es′ → ((i : Nat) → named-so i es ≡ named-so i es′) → Both n (taken fst n es) (taken fst n es′)
  both-take {A} n es es′ l h = by (taken fst n es) (taken fst n es′) (takes n es) (takes n es′)
    where
    nowhere : {X : Set} {q : Question A} {qs : List (Question A)} → q ∷ qs ≡ [] → X
    nowhere ()
    by : (r r′ : Maybe (Entry A × List (Entry A))) → Takes n es r → Takes n es′ r′ → Both n r r′
    by nothing  nothing  _       _       = tt
    by nothing  (just _) e       (g , _) = nowhere (trans (sym g) (trans (sym (h n)) e))
    by (just _) nothing  (g , _) e       = nowhere (trans (sym g) (trans (h n) e))
    by (just ((k , q) , rest)) (just ((k′ , q′) , rest′)) (g , (f , (m , o))) (g′ , (f′ , (m′ , o′))) = same-k , (same-q , (less , rests))
      where
      same-k = trans f (sym f′)
      same-q = first-is (trans (sym g) (trans (h n) g′))
      less = cong (λ x → x - 1) (trans (sym m) (trans l m′))
      off : (b : Bool) {q q′ : Question A} {xs ys : List (Question A)} → if-named b q xs ≡ if-named b q′ ys → xs ≡ ys
      off true  e = cong tail e
      off false e = e
      rests : (i : Nat) → named-so i rest ≡ named-so i rest′
      rests i = off (i == k) (trans (sym (o i)) (trans (h i) (trans (o′ i) (cong (λ x → if-named (i == x) q′ (named-so i rest′)) (sym same-k)))))

Same-told : (x y : Seen A × Account A) → Set
Same-told (o , a) (o′ , a′) = (o ≡ o′) × Alike a a′

private
  in-front : (k : Nat) (q : Question A) (rest rest′ : List (Entry A)) → ((i : Nat) → named-so i rest ≡ named-so i rest′) → (i : Nat) → named-so i ((k , q) ∷ rest) ≡ named-so i ((k , q) ∷ rest′)
  in-front k q rest rest′ h i = cong (if-named (i == k) q) (h i)

alike-told : (c : Command A) (a a′ : Account A) → Alike a a′ → Same-told (expected-of c a) (expected-of c a′)
alike-told {A} (open-new q) (account s x es) (account _ _ es′) (alike refl refl l h) =
  subst (λ b → Same-told (open-in s x (length es < s) es q) (open-in s x b es′ q)) (cong (_< s) l) (by (length es < s))
  where
  by : (b : Bool) → Same-told (open-in s x b es q) (open-in s x b es′ q)
  by true  = refl , alike refl refl (cong suc l) (in-front x q es es′ h)
  by false = refl , alike refl refl l h
alike-told {A} (fork n) (account s x es) (account _ _ es′) (alike refl refl l h) =
  subst (λ b → Same-told (fork-in s x (length es < s) es (taken fst n es)) (fork-in s x b es′ (taken fst n es′))) (cong (_< s) l) (by (length es < s) _ _ (both-take n es es′ l h))
  where
  by : (b : Bool) (r r′ : Maybe (Entry A × List (Entry A))) → Both n r r′ → Same-told (fork-in s x b es r) (fork-in s x b es′ r′)
  by b     nothing        nothing        _ = refl , alike refl refl l h
  by false (just _)       (just _)       _ = refl , alike refl refl l h
  by true  (just ((k , q) , rest)) (just (_ , rest′)) (refl , (refl , (m , g))) = refl , alike refl refl (cong (λ x → suc (suc x)) m) (in-front x q ((k , q) ∷ rest) ((k , q) ∷ rest′) (in-front k q rest rest′ g))
  by _     nothing        (just _)       ()
  by _     (just _)       nothing        ()
alike-told {A} (lookup n k) (account s x es) (account _ _ es′) (alike refl refl l h) = by _ _ (both-take n es es′ l h)
  where
  by : (r r′ : Maybe (Entry A × List (Entry A))) → Both n r r′ → Same-told (lookup-in s x k es r) (lookup-in s x k es′ r′)
  by nothing  nothing  _ = refl , alike refl refl l h
  by (just ((j , q) , rest)) (just (_ , rest′)) (refl , (refl , (m , g))) = refl , alike refl refl (cong suc m) (in-front j q rest rest′ g)
  by nothing  (just _) ()
  by (just _) nothing  ()
alike-told {A} (release n) (account s x es) (account _ _ es′) (alike refl refl l h) = by _ _ (both-take n es es′ l h)
  where
  by : (r r′ : Maybe (Entry A × List (Entry A))) → Both n r r′ → Same-told (release-in s x es r) (release-in s x es′ r′)
  by nothing  nothing  _ = refl , alike refl refl l h
  by (just (_ , rest)) (just (_ , rest′)) (_ , (_ , (m , g))) = refl , alike refl refl m g
  by nothing  (just _) ()
  by (just _) nothing  ()
alike-told {A} (clear n _) (account s x es) (account _ _ es′) (alike refl refl l h) = by _ _ (both-take n es es′ l h)
  where
  by : (r r′ : Maybe (Entry A × List (Entry A))) → Both n r r′ → Same-told (clear-in s x es r) (clear-in s x es′ r′)
  by nothing  nothing  _ = refl , alike refl refl l h
  by (just ((j , q) , rest)) (just (_ , rest′)) (refl , (refl , (m , g))) = refl , alike refl refl (cong suc m) (in-front j q rest rest′ g)
  by nothing  (just _) ()
  by (just _) nothing  ()

-- A clear by itself
only-front : (n : Nat) (bs : List Bool) (a a′ : Account A) → Alike a a′ → Alike (snd (expected-of (clear n bs) a)) a′
only-front {A} n bs (account s x es) a′ (alike e f l h) = by (taken fst n es) (takes n es)
  where
  by : (r : Maybe (Entry A × List (Entry A))) → Takes n es r → Alike (snd (clear-in s x es r)) a′
  by nothing  _                   = alike e f l h
  by (just _) (_ , (_ , (m , o))) = alike e f (trans (sym m) l) (λ i → trans (sym (o i)) (h i))

------------------------------------------------------------------------
-- 5. The answers

-- The clears that are asked again are clears, and the caller's command is the same, but for the
-- way in a clear.
Only-clears : List (Command A) → Set
Only-clears []                 = ⊤
Only-clears (clear _ _ ∷ cs)   = Only-clears cs
Only-clears (open-new _ ∷ cs)  = ⊥
Only-clears (fork _ ∷ cs)      = ⊥
Only-clears (lookup _ _ ∷ cs)  = ⊥
Only-clears (release _ ∷ cs)   = ⊥

private
  Tells-as : Command A → Command A → Set
  Tells-as {A} c′ c = (a : Account A) → expected-of c′ a ≡ expected-of c a

  again-clears : (b : Bool) (M : _) (ws : List (Nat × List Bool)) → Only-clears (again {A} b M ws)
  again-clears b     M []       = tt
  again-clears true  M (_ ∷ ws) = again-clears true M ws
  again-clears false M (_ ∷ ws) = again-clears false M ws

module _ {A : Set} (w : When) where

  private
    Fair : Command A → Plan A → Set
    Fair c P = Only-clears (Plan.before P) × Tells-as (Plan.own P) c

    fair : (c : Command A) (V : Heeding A) (K : Marks) (L : Ledger) → Fair c (planned w c V K L)
    fair (open-new q) V K L = tt , λ _ → refl
    fair (fork n)     V K L = tt , λ _ → refl
    fair (lookup n k) V K L = tt , λ _ → refl
    fair (clear n bs) V@(heeding _ W) K L = by w (who n V)
      where
      g = λ M → clear n (note-for M bs)
      by : (w : When) (r : Maybe (Member A)) → Fair (clear n bs) (planned-for w (path n) (clear n bs) g r V K L)
      by w          nothing                                   = tt , λ _ → refl
      by at-once    (just (member (tagged _ nothing) _))      = tt , λ _ → refl
      by when-asked (just (member (tagged _ nothing) _))      = tt , λ _ → refl
      by at-once    (just (member (tagged _ (just j)) _))     = tt , λ _ → refl
      by when-asked (just M@(member (tagged _ (just j)) _))   = at (marked j K) (all-others j (path n) W L)
        where
        at : (a b : Bool) → Fair (clear n bs) (on-demand a b j (path n) M (clear n bs) (g M) W K)
        at true  _     = tt , λ _ → refl
        at false true  = again-clears true M (others j (path n) W) , λ _ → refl
        at false false = tt , λ _ → refl
    fair (release n) V@(heeding _ W) K L = by w (who n V)
      where
      by : (w : When) (r : Maybe (Member A)) → Fair (release n) (planned-for w (path n) (release n) (λ _ → release n) r V K L)
      by w          nothing                                   = tt , λ _ → refl
      by at-once    (just (member (tagged _ nothing) _))      = tt , λ _ → refl
      by when-asked (just (member (tagged _ nothing) _))      = tt , λ _ → refl
      by at-once    (just (member (tagged _ (just j)) _))     = tt , λ _ → refl
      by when-asked (just M@(member (tagged _ (just j)) _))   = at (marked j K) (all-others j (path n) W L)
        where
        at : (a b : Bool) → Fair (release n) (on-demand a b j (path n) M (release n) (release n) W K)
        at true  _     = tt , λ _ → refl
        at false true  = again-clears true M (others j (path n) W) , λ _ → refl
        at false false = tt , λ _ → refl

    clears-after : (c : Command A) (V V′ : Heeding A) → Only-clears (afterwards w c V V′)
    clears-after (open-new _) V V′ = tt
    clears-after (fork _)     V V′ = tt
    clears-after (release _)  V V′ = tt
    clears-after (clear _ _)  V V′ = tt
    clears-after (lookup n _) V V′ = by (who n V) (who n V′)
      where
      by : (r r′ : Maybe (Member A)) → Only-clears (since w (path n) r r′ (Heeding.wishes V))
      by nothing                                 _                                             = tt
      by (just (member (tagged _ nothing) _))    _                                             = tt
      by (just (member (tagged _ (just _)) _))   nothing                                       = tt
      by (just (member (tagged _ (just _)) _))   (just (member (tagged _ nothing) _))          = tt
      by (just (member (tagged _ (just j)) _))   (just M@(member (tagged _ (just i)) _))       = at (i == j)
        where
        at : (b : Bool) → Only-clears (if-replaced w b j (path n) M (Heeding.wishes V))
        at true  = tt
        at false = again-clears (noted-now {A} w) M (others j (path n) (Heeding.wishes V))

    -- Silent clears leave an account alike.
    silent-alike : (xs : List (Command A)) → Only-clears xs → (ys : List (Bool × Command A)) (a a′ : Account A) → Alike a a′
                 → Σ (Account A) (λ d → Alike d a′ × (shown w (silent xs ys) (expected (map snd (silent xs ys)) a) ≡ shown w ys (expected (map snd ys) d)))
    silent-alike []               _ ys a a′ h = a , (h , refl)
    silent-alike (clear n bs ∷ xs) o ys a a′ h = silent-alike xs o ys _ a′ (only-front n bs a a′ h)
    silent-alike (open-new _ ∷ _) ()
    silent-alike (fork _ ∷ _)     ()
    silent-alike (lookup _ _ ∷ _) ()
    silent-alike (release _ ∷ _)  ()

    as-alone : (cs : List (Command A)) (V : Heeding A) (K : Marks) (L : Ledger) (a a′ : Account A) → Alike a a′ → shown w (written w cs V K L) (expected (map snd (written w cs V K L)) a) ≡ expected cs a′
    as-alone []       V K L a a′ h = refl
    as-alone (c ∷ cs) V K L a a′ h = trans (snd (snd before)) (two (trans (cong fst (snd (fair c V K L) d)) (fst now)) (trans (snd (snd after)) (as-alone cs _ _ _ (fst after) _ (fst (snd after)))))
      where
      P = planned w c V K L
      here = quietly (Plan.before P) V L
      r = by-wish (Plan.own P) (fst here) (snd here)
      then = afterwards w c V (snd (fst r))
      end = quietly then (snd (fst r)) (snd r)
      others-too = written w cs (fst end) (swept c V (fst end) (Plan.marks P)) (snd end)
      before = silent-alike (Plan.before P) (fst (fair c V K L)) ((true , Plan.own P) ∷ silent then others-too) a a′ h
      d = fst before
      now = alike-told c d a′ (fst (snd before))
      after = silent-alike then (clears-after c V (snd (fst r))) others-too (snd (expected-of (Plan.own P) d)) (snd (expected-of c a′))
        (subst (λ x → Alike (snd x) (snd (expected-of c a′))) (sym (snd (fair c V K L) d)) (snd now))
      two : {x y : Seen A} {xs ys : List (Seen A)} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
      two refl refl = refl

  module _ (s b : Nat) (cs : List (Command A)) where

    private
      long : List (Command A)
      long = map snd (written w cs (nobody-asks s b) leaf no-entries)
      R : List (Said A)
      R = carried-pool w s b cs

      over : (X : Heeding A → Ledger → Set) → X (nobody-asks s b) no-entries → All (λ r → X (snd (fst r)) (snd r)) (wished long (nobody-asks s b) no-entries) → All (λ r → X (snd (fst r)) (snd r)) R
      over X x h = each-state w X cs (nobody-asks s b) leaf no-entries x h

    as-in-CA31L : (b′ : Nat) → map (λ r → seen (fst (fst r))) R ≡ Before.seen-in cs (none-yet s b′)
    as-in-CA31L b′ = trans (own-answers w cs (nobody-asks s b) leaf no-entries)
      (trans (cong (shown w (written w cs (nobody-asks s b) leaf no-entries)) (trans (Counted.as-in-CA31L s b long b′) (Before.as-expected s b′ long)))
      (trans (as-alone cs (nobody-asks s b) leaf no-entries (account s 0 []) (account s 0 []) (alike refl refl refl (λ _ → refl))) (sym (Before.as-expected s b′ cs))))

    charge-within : All (λ r → Ledger.charged (snd r) ≤ b) R
    charge-within = over (λ _ L → Ledger.charged L ≤ b) tt (Counted.charge-within s b long)

    wishes-few : All (λ r → all-wishes (Heeding.wishes (snd (fst r))) ≤ Named.count (Grouped.pool (Heeding.state (snd (fst r))))) R
    wishes-few = over (λ V _ → all-wishes (Heeding.wishes V) ≤ Named.count (Grouped.pool (Heeding.state V))) tt (Counted.wishes-few s b long)

    -- If all sessions with a version wish, the part that is common to their ways has no places.
    nothing-left : All Nothing-left R
    nothing-left = over (λ V L → Nothing-left ((released , V) , L)) (λ _ _ _ _ ()) (nothing-left-over s b long)
