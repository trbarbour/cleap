{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32K, what a search costs and how large the map is, after each command of any history.
-- If the names that were ever given are at most `greatest d`, so one of 2, 6, 14, 30 and so on,
-- each search meets at most d + 2 nodes, for any name, also one that nobody has or had
-- (`searches-short`). There are at most d + 1 nodes for each session that is left
-- (`map-small`). So released sessions leave nothing behind.
module CA32K.Small where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_ ; _<_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl ; ≤-suc)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (_≤ᵇ_)
open import CA14C.Project using () renaming (size to length)
open import CA28Q.Bounded using (Bounded ; evict)
open import CA29I.Fresh using (All)
open import CA30K.Pool using (Question ; question ; live ; wants ; tagged ; Keeping ; stays ; grows ; Command ; open-new ; fork ; lookup ; release ; clear)
open import CA31L.Common using (Member ; member ; Commons ; none-yet ; growth)
open import CA31S.Counted using (Table ; no-rows ; extended ; less ; Tabled ; history-by)
open import CA32K.Laws
open import CA32K.Named
open import CA32K.Agree

private variable
  A E : Set

------------------------------------------------------------------------
-- 1. A search in a neat map, for any path

met-neat : (d : Nat) (T : Index E) (p : Path) → Neat d T → met T p ≤ suc (suc d)
met-neat d       leaf         p           h                 = tt
met-neat d       (node l x r) []          h                 = tt
met-neat zero    (node .leaf x .leaf) (false ∷ p) (_ , (refl , refl)) = tt
met-neat zero    (node .leaf x .leaf) (true ∷ p)  (_ , (refl , refl)) = tt
met-neat (suc d) (node l x r) (false ∷ p) (_ , (hl , hr))   = met-neat d l p hl
met-neat (suc d) (node l x r) (true ∷ p)  (_ , (hl , hr))   = met-neat d r p hr

-- What is found stands no deeper.
found-short : (d : Nat) (T : Index E) (p : Path) (e : E) → Neat d T → find T p ≡ just e → length p ≤ d
found-short d       leaf         p           e h                 ()
found-short d       (node l x r) []          e h                 f = tt
found-short zero    (node .leaf x .leaf) (false ∷ p) e (_ , (refl , refl)) ()
found-short zero    (node .leaf x .leaf) (true ∷ p)  e (_ , (refl , refl)) ()
found-short (suc d) (node l x r) (false ∷ p) e (_ , (hl , hr))   f = found-short d l p e hl f
found-short (suc d) (node l x r) (true ∷ p)  e (_ , (hl , hr))   f = found-short d r p e hr f

------------------------------------------------------------------------
-- 2. Each command keeps the map neat.

Compact : Named A → Set
Compact P = (d : Nat) → Named.next P ≤ suc (greatest d) → Neat d (Named.sessions P)

After : Step A → Set
After r = Compact (snd (fst r))

module _ {A : Set} (s b x i m : Nat) (T : Index (Member A)) (t : Table) (C : Compact (named s b x i m T)) where

  private
    -- One name more
    added : (M : Member A) → Compact (named s b (suc x) i (suc m) (put (path x) M T))
    added M d l = put-neat d (path x) M T (path-short d x l) (C d (≤-trans x (suc x) (suc (greatest d)) (≤-suc x x (≤-refl x)) l))

    changed : (n : Nat) (M M′ : Member A) (i′ m′ : Nat) → find T (path n) ≡ just M → Compact (named s b x i′ m′ (put (path n) M′ T))
    changed n M M′ i′ m′ e d l = put-neat d (path n) M′ T (found-short d T (path n) M (C d l) e) (C d l)

  open-compact : (c : Bool) (q : Question A) → After (on-open s b x i m T c q t)
  open-compact false q                      = C
  open-compact true  q@(question w ws f δ r) = added _

  fork-compact : (c : Bool) (r : Maybe (Member A)) → After (on-fork s b x i m T c r t)
  fork-compact true  nothing                                    = C
  fork-compact false nothing                                    = C
  fork-compact false (just _)                                   = C
  fork-compact true  (just (member (tagged (live n q S) e) f)) = added _

  release-compact : (p : Path) (r : Maybe (Member A)) → After (on-release s b x i m p T r t)
  release-compact p nothing  = C
  release-compact p (just _) = λ d l → drop-neat d p T (C d l)

  lookup-compact : (k : Nat) (r : Maybe (Member A)) → After (on-lookup s b x i m k T r t)
  lookup-compact k nothing                                    = C
  lookup-compact k (just (member (tagged (live n q S) e) f)) = by (growth (wants S k) (Bounded.used S) (Table.total (extended e t)) b)
    where
    by : (c : Keeping) → After (looked-up-as s b x i m k T c (member (tagged (live n q S) e) f) t (extended e t))
    by stays = C
    by grows = λ d l → each-neat d _ T (C d l)

  clear-compact : (bs : List Bool) (n : Nat) (r : Maybe (Member A)) → find T (path n) ≡ r → After (on-clear s b x i m bs (path n) T r t)
  clear-compact bs n nothing                                             e = C
  clear-compact bs n (just (member (tagged (live n′ q S) nothing) f))   e = C
  clear-compact bs n (just M@(member (tagged (live n′ q S) (just j)) f)) e = by ((Bounded.used (evict bs S) + Table.total (less (just j) t)) ≤ᵇ b)
    where
    by : (c : Bool) → After (smaller s b x i m (path n) T c n′ q (evict bs S) f (less (just j) t))
    by true  = changed n M _ (suc i) m e
    by false = changed n M _ i m e

step-compact : (c : Command A) (P : Named A) (t : Table) → Compact P → After (step c P t)
step-compact (open-new q)  (named s b x i m T) t C = open-compact s b x i m T t C (m < s) q
step-compact (fork n)     (named s b x i m T) t C = fork-compact s b x i m T t C (m < s) (find T (path n))
step-compact (lookup n k) (named s b x i m T) t C = lookup-compact s b x i m T t C k (find T (path n))
step-compact (release n)  (named s b x i m T) t C = release-compact s b x i m T t C (path n) (find T (path n))
step-compact (clear n bs) (named s b x i m T) t C = clear-compact s b x i m T t C bs n (find T (path n)) refl

------------------------------------------------------------------------
-- 3. Any history

private
  -- The number that is kept is the number of entries.
  Counted : Step A → Set
  Counted r = entries (Named.sessions (snd (fst r))) ≡ Named.count (snd (fst r))

  counted-all : (rs : List (Step A)) (us : List (Tabled A)) → Along rs us → All Counted rs
  counted-all []       []       h                                                    = tt
  counted-all (((o , named s b x i m T) , t) ∷ rs) (((_ , Q) , _) ∷ us) ((_ , (_ , (_ , (c , Z)))) , ks) =
    trans (Stands.sums Z (λ _ → 1)) (trans (ones (Commons.members Q)) (sym c)) , counted-all rs us ks

  compact-all : (cs : List (Command A)) (P : Named A) (t : Table) → Compact P → All After (steps cs P t)
  compact-all []       P t C = tt
  compact-all (c ∷ cs) P t C = subst (All After) (sym (onward-is (steps cs) (step c P t))) (step-compact c P t C , compact-all cs (snd (fst (step c P t))) (snd (step c P t)) (step-compact c P t C))

  all-both : {P Q R : E → Set} → ({x : E} → P x → Q x → R x) → (xs : List E) → All P xs → All Q xs → All R xs
  all-both f []       _        _        = tt
  all-both f (x ∷ xs) (h , hs) (g , gs) = f h g , all-both f xs hs gs

module _ {A : Set} (s b : Nat) (cs : List (Command A)) where

  private
    R : List (Step A)
    R = steps cs (nobody s b) no-rows

    compact : All After R
    compact = compact-all cs (nobody s b) no-rows (λ { zero _ → tt ; (suc d) _ → tt })

  searches-short : All (λ r → (d : Nat) → Named.next (snd (fst r)) ≤ suc (greatest d) → (p : Path) → met (Named.sessions (snd (fst r))) p ≤ suc (suc d)) R
  searches-short = all-both (λ {r} C _ d l p → met-neat d (Named.sessions (snd (fst r))) p (C d l)) R compact compact

  map-small : All (λ r → (d : Nat) → Named.next (snd (fst r)) ≤ suc (greatest d) → nodes (Named.sessions (snd (fst r))) ≤ Named.count (snd (fst r)) * suc d) R
  map-small = all-both (λ {r} C c d l → subst (λ k → nodes (Named.sessions (snd (fst r))) ≤ k * suc d) c (nodes-few d (Named.sessions (snd (fst r))) (C d l))) R compact
    (counted-all R (history-by cs (none-yet s b) no-rows) (alongside s b cs))
