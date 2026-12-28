{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31K, the comparison. For any history and any policy, a pool with its table tells
-- what CA30K's pool tells, and has the same sessions with the same identities behind each
-- command (`history-same`). The total of the table is then CA30K's charge (`total-same`), so
-- it is within the budget (`total-within`), and an identity whose last reference is gone has
-- no row, then or later (`stale-has-no-row`).
module CA31K.Same where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_ ; _==_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (_≤ᵇ_)
open import CA14C.Program using (map)
open import CA14C.Project using () renaming (size to length)
open import CA28Q.Bounded using (Bounded ; bounded-by ; evict)
open import CA29I.Fresh using (All ; All-found ; taken-all)
open import CA30K.Pool
open import CA30K.Charge using (Kept ; kept ; empty-kept ; told-kept ; references-few ; Ready ; ready ; roomy-ready ; Reordered ; Splits ; taken-splits ; Fine ; Under ; unknown)
open import CA30K.Identity using (never-again)
open import CA31K.Table
open import CA31K.Rows

private
  under-of : {A : Set} (x i : Nat) (Ts : List (Tagged A)) → All (Fine x i) Ts → All (Under i) Ts
  under-of x i []       h                  = tt
  under-of x i (T ∷ Ts) ((_ , u , _) , hs) = u , under-of x i Ts hs

module _ {A : Set} (p : Policy) where

  private
    Pair : Set
    Pair = Tagged A × List (Tagged A)

  -- The same is told, and the table is right for the pool behind it.
  Agrees : Tabled A → Told A → Set
  Agrees r u = (fst r ≡ u) × Right (Pool.sessions (snd u)) (snd r)

  private
    ready-from : (s b x i : Nat) (all : List (Tagged A)) (T : Tagged A) (Ts : List (Tagged A)) → Kept s b (pool s b x i all) → Reordered all T Ts → Fine x i T × All (Fine x i) Ts → Ready s b x i (T , Ts)
    ready-from s b x i all T Ts K R f = ready f (Reordered.coherent R) (subst (_≤ b) (Reordered.charged R) (Kept.enough K)) (subst (_≤ s) (Reordered.as-many R) (Kept.few K))

    -- A table compares with its total, and the sum over the sessions is the same number.
    room-same : (b i n : Nat) (T : Tagged A) (Ts : List (Tagged A)) (t : Table) → Right (T ∷ Ts) t
              → (fst (roomy-by p b i n (T , Ts) t) ≡ roomy p b i n T Ts) × Right (fst (roomy p b i n T Ts) ∷ snd (roomy p b i n T Ts)) (snd (roomy-by p b i n (T , Ts) t))
    room-same b i n T Ts t R = subst (λ m → One ((n + m) ≤ᵇ b) ((n + charge (T ∷ Ts)) ≤ᵇ b)) (sym (total-is-charge (T ∷ Ts) t R)) (by ((n + charge (T ∷ Ts)) ≤ᵇ b))
      where
      One : Bool → Bool → Set
      One c d = (fst (roomy-by-if p c b i n (T , Ts) t) ≡ roomy-if d p b i n T Ts) × Right (fst (roomy-if d p b i n T Ts) ∷ snd (roomy-if d p b i n T Ts)) (snd (roomy-by-if p c b i n (T , Ts) t))
      by : (c : Bool) → One c c
      by true  = refl , R
      by false = refl , without-right (p b n (told-to i T Ts)) (T ∷ Ts) t R

    looked-up-same : (s b x i k : Nat) (T : Tagged A) (Ts : List (Tagged A)) (t : Table) → Right (T ∷ Ts) t → All (Under i) Ts
                   → Agrees (looked-up-by p s b x i k ((T , Ts) , t)) (looked-up p s b x i k (T , Ts))
    looked-up-same s b x i k T@(tagged (live n q S) e) Ts t R u = subst (λ m → One (keeping w c (b - m)) (keeping w c (b - charge Ts))) (sym (total-is-charge Ts off R′)) (by (keeping w c (b - charge Ts)))
      where
      w   = wants S k
      c   = charge-of T
      off = less e t
      R′ : Right Ts off
      R′ = less-right T Ts t R
      One : Keeping → Keeping → Set
      One c d = Agrees (grown p c i t off (looked-up-as p s b x i k c (T , Ts))) (looked-up-as p s b x i k d (T , Ts))
      by : (c : Keeping) → One c c
      by stays = refl , R
      by grows = refl , entered-right _ i Ts off u R′

    lookup-same : (s b x i k : Nat) (T : Tagged A) (Ts : List (Tagged A)) (t : Table) → Right (T ∷ Ts) t → Ready s b x i (T , Ts)
                → Agrees (looked-up-by p s b x i k (roomy-by p b i (needs-by p T t k) (T , Ts) t)) (looked-up p s b x i k (roomy p b i (needs T Ts k) T Ts))
    lookup-same s b x i k T Ts t R ok = subst (λ n → Agrees (looked-up-by p s b x i k (roomy-by p b i n (T , Ts) t)) (looked-up p s b x i k (roomy p b i N T Ts))) (sym same-needs)
      (onward (roomy-by p b i N (T , Ts) t) (roomy p b i N T Ts) (fst room) (snd room) (under-of x i _ (snd (Ready.all-fine (roomy-ready p s b x i N T Ts ok)))))
      where
      N    = needs T Ts k
      room = room-same b i N T Ts t R
      same-needs : needs-by p T t k ≡ N
      same-needs = cong (λ d → beyond d (wants (Live.held (Tagged.on T)) k) (charge-of T)) (shared-row-is T Ts t R)
      onward : (G : Pair × Table) (r : Pair) → fst G ≡ r → Right (fst r ∷ snd r) (snd G) → All (Under i) (snd r) → Agrees (looked-up-by p s b x i k G) (looked-up p s b x i k r)
      onward (r , t) .r refl R u = looked-up-same s b x i k (fst r) (snd r) t R u

    cleared-same : (s b x i : Nat) (bs : List Bool) (T : Tagged A) (Ts : List (Tagged A)) (t : Table) → Right (T ∷ Ts) t → All (Under i) Ts
                 → Agrees (cleared-by p s b x i bs (T , Ts) t) (cleared-in p s b x i bs (T , Ts))
    cleared-same s b x i bs (tagged (live n q S) nothing)      Ts t R u = refl , R
    cleared-same s b x i bs T@(tagged (live n q S) (just j)) Ts t R u =
      subst (λ m → One ((Bounded.used S′ + m) ≤ᵇ b) ((Bounded.used S′ + charge Ts) ≤ᵇ b)) (sym (total-is-charge Ts off R′)) (by ((Bounded.used S′ + charge Ts) ≤ᵇ b))
      where
      S′  = evict bs S
      off = less (just j) t
      R′ : Right Ts off
      R′ = less-right T Ts t R
      One : Bool → Bool → Set
      One c d = Agrees (smaller-by p s b x i c n q S′ Ts off) (smaller p s b x i d n q S′ Ts)
      by : (c : Bool) → One c c
      by true  = refl , entered-right (live n q S′) i Ts off u R′
      by false = refl , right (matches (Right.same R′) (Right.once R′)) (Right.summed R′)

  told-same : (s b : Nat) (c : Command A) (P : Pool A) (t : Table) → Kept s b P → Right (Pool.sessions P) t → Agrees (told-by p c P t) (told p c P)
  told-same s b (open-new q@(question m ws f δ g)) (pool .s .b x i all) t K@(kept (refl , refl) _ _ _ _) R = by (length all < s)
    where
    by : (d : Bool) → Agrees (on-open p s b x i d all q , t) (on-open p s b x i d all q)
    by true  = refl , right (matches (Right.same R) (Right.once R)) (Right.summed R)
    by false = refl , R
  told-same s b (fork n) (pool .s .b x i all) t K@(kept (refl , refl) h c e l) R = by (length all < s) (taken name-of n all) (taken-asked n all c)
    where
    by : (d : Bool) (r : Maybe Pair) → Same-asked all r → Agrees (on-fork p s b x i d all r , fork-table p d r t) (on-fork p s b x i d all r)
    by true  nothing                                 _ = refl , R
    by false nothing                                 _ = refl , R
    by false (just _)                                _ = refl , R
    by true  (just (T@(tagged (live m q S) e) , Ts)) g = refl , again-right (live m q S) (live x q S) e Ts t (reorder all T Ts t g R)
  told-same s b (lookup n k) (pool .s .b x i all) t K@(kept (refl , refl) h c e l) R = by (taken name-of n all) (taken-asked n all c) (taken-splits n all c) (taken-all (Fine x i) name-of n all h)
    where
    by : (r : Maybe Pair) → Same-asked all r → Splits all r → All-found (Fine x i) r → Agrees (lookup-by p s b x i k all r t) (on-lookup p s b x i k all r)
    by nothing         _ _ _ = refl , R
    by (just (T , Ts)) g Q f = lookup-same s b x i k T Ts t (reorder all T Ts t g R) (ready-from s b x i all T Ts K Q f)
  told-same s b (release n) (pool .s .b x i all) t K@(kept (refl , refl) h c e l) R = by (taken name-of n all) (taken-asked n all c)
    where
    by : (r : Maybe Pair) → Same-asked all r → Agrees (on-release p s b x i all r , release-table p r t) (on-release p s b x i all r)
    by nothing         _ = refl , R
    by (just (T , Ts)) g = refl , less-right T Ts t (reorder all T Ts t g R)
  told-same s b (clear n bs) (pool .s .b x i all) t K@(kept (refl , refl) h c e l) R = by (taken name-of n all) (taken-asked n all c) (taken-all (Fine x i) name-of n all h)
    where
    by : (r : Maybe Pair) → Same-asked all r → All-found (Fine x i) r → Agrees (clear-by p s b x i bs all r t) (on-clear p s b x i bs all r)
    by nothing         _ _        = refl , R
    by (just (T , Ts)) g (_ , fs) = cleared-same s b x i bs T Ts t (reorder all T Ts t g R) (under-of x i Ts fs)

  ----------------------------------------------------------------------
  -- Any history

  Step-right : Tabled A → Set
  Step-right r = Right (Pool.sessions (snd (fst r))) (snd r)

  settled-is : (next : Pool A → Table → List (Tabled A)) (r : Tabled A) → settled p next r ≡ r ∷ next (snd (fst r)) (snd r)
  settled-is next ((o , P) , table rs zero)    = refl
  settled-is next ((o , P) , table rs (suc n)) = refl

  from-right : (s b : Nat) (cs : List (Command A)) (P : Pool A) (t : Table) → Kept s b P → Right (Pool.sessions P) t
             → (map fst (history-by p cs P t) ≡ history p cs P) × All Step-right (history-by p cs P t)
  from-right s b []       P t K R = refl , tt
  from-right s b (c ∷ cs) P t K R = subst (λ H → (map fst H ≡ history p (c ∷ cs) P) × All Step-right H) (sym (settled-is (history-by p cs) (told-by p c P t)))
                                (onward (told-by p c P t) (told p c P) (told-same s b c P t K R) (told-kept p s b c P K))
    where
    onward : (r : Tabled A) (u : Told A) → Agrees r u → Kept s b (snd u)
           → (map fst (r ∷ history-by p cs (snd (fst r)) (snd r)) ≡ u ∷ history p cs (snd u)) × All Step-right (r ∷ history-by p cs (snd (fst r)) (snd r))
    onward (u , t) .u (refl , R) K = cong (u ∷_) (fst rest) , R , snd rest
      where rest = from-right s b cs (snd u) t K R

  module _ (s b : Nat) (cs : List (Command A)) where

    history-same : map fst (history-by p cs (empty s b) no-rows) ≡ history p cs (empty s b)
    history-same = fst (from-right s b cs (empty s b) no-rows (empty-kept s b) nothing-yet)

    tables-right : All Step-right (history-by p cs (empty s b) no-rows)
    tables-right = snd (from-right s b cs (empty s b) no-rows (empty-kept s b) nothing-yet)

  private
    all-map : {E : Set} {P Q : E → Set} → ({x : E} → P x → Q x) → (xs : List E) → All P xs → All Q xs
    all-map f []       h        = tt
    all-map f (x ∷ xs) (h , hs) = f h , all-map f xs hs

    along : {E F : Set} (f : E → F) (Q : F → Set) (xs : List E) → All Q (map f xs) → All (λ x → Q (f x)) xs
    along f Q []       h        = tt
    along f Q (x ∷ xs) (h , hs) = h , along f Q xs hs

    both : {E : Set} {P Q R : E → Set} → ({x : E} → P x → Q x → R x) → (xs : List E) → All P xs → All Q xs → All R xs
    both f []       _        _        = tt
    both f (x ∷ xs) (h , hs) (g , gs) = f h g , both f xs hs gs

  -- The number in the table is CA30K's charge.
  total-same : (s b : Nat) (cs : List (Command A)) → All (λ r → Table.total (snd r) ≡ charge (Pool.sessions (snd (fst r)))) (history-by p cs (empty s b) no-rows)
  total-same s b cs = all-map (λ {r} R → total-is-charge (Pool.sessions (snd (fst r))) (snd r) R) (history-by p cs (empty s b) no-rows) (tables-right s b cs)

  total-within : (s b : Nat) (cs : List (Command A)) → All (λ r → Table.total (snd r) ≤ b) (history-by p cs (empty s b) no-rows)
  total-within s b cs = both (λ {r} e w → subst (_≤ b) (sym e) (fst w)) H (total-same s b cs)
    (along fst (λ u → (charge (Pool.sessions (snd u)) ≤ b) × (length (Pool.sessions (snd u)) ≤ s)) H (subst (All _) (sym (history-same s b cs)) (CA30K.Charge.within p s b cs)))
    where H = history-by p cs (empty s b) no-rows

  -- There are never more rows than slots.
  rows-within : (s b : Nat) (cs : List (Command A)) → All (λ r → length (Table.rows (snd r)) ≤ s) (history-by p cs (empty s b) no-rows)
  rows-within s b cs = both (λ {r} R w → few (Pool.sessions (snd (fst r))) (Table.rows (snd r)) (Right.rows-right R) (snd w)) H (tables-right s b cs)
    (along fst (λ u → (charge (Pool.sessions (snd u)) ≤ b) × (length (Pool.sessions (snd u)) ≤ s)) H (subst (All _) (sym (history-same s b cs)) (CA30K.Charge.within p s b cs)))
    where
    H = history-by p cs (empty s b) no-rows
    few : (Ts : List (Tagged A)) (rs : List Row) → Matches Ts rs → length Ts ≤ s → length rs ≤ s
    few Ts rs M l = ≤-trans (length rs) (references Ts) s (rows-few Ts rs M) (≤-trans (references Ts) (length Ts) s (references-few Ts) l)

  -- An identity that was given and that nobody refers to has no row, and gets none again.
  stale-has-no-row : (s b : Nat) (P : Pool A) (t : Table) → Kept s b P → Right (Pool.sessions P) t → (i : Nat) → suc i ≤ Pool.fresh-id P → find i (Table.rows t) ≡ nothing
                   → (cs : List (Command A)) → All (λ r → find i (Table.rows (snd r)) ≡ nothing) (history-by p cs P t)
  stale-has-no-row s b P t K R i l h cs = both (λ {r} R′ e → trans (Right.same R′ i) (nobody-has i (Pool.sessions (snd (fst r))) e)) H (snd steps)
    (along fst (λ u → referred i (Pool.sessions (snd u)) ≡ false) H (subst (All _) (sym (fst steps)) (never-again p P i l gone cs)))
    where
    H     = history-by p cs P t
    steps = from-right s b cs P t K R
    gone : referred i (Pool.sessions P) ≡ false
    gone = trans (referred-is i (Pool.sessions P)) (cong there (trans (sym (Right.same R i)) h))
