{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33K, the comparison. For any history of acts, the pool with its map of families tells
-- what CA32S tells, and has the SAME sessions and the same charge after each act (`told-same`,
-- `pool-same`, `charge-same`). After each act the groups say exactly which session is in which
-- family, and the rows say what CA32S's table says (`always-linked`). So what CA32S and CA32L
-- prove holds here. A family's walk meets at most d + 1 nodes for each member (`walk-short`).
module CA33K.Agree where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _*_ ; _<_ ; _==_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl ; ≤-suc)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (_≤ᵇ_ ; never ; more ; +-zero)
open import CA14C.Program using (map)
open import CA28Q.Bounded using (Bounded ; request ; evict ; bounded-by)
open import CA29I.Fresh using (All ; seen)
open import CA29I.Pool using (among)
open import CA30K.Charge using (==-self ; ==-reads ; ==-flip)
open import CA30K.Pool using (Question ; question ; live ; limited ; wants ; tagged ; Keeping ; stays ; grows ; Command ; open-new ; fork ; lookup ; release ; clear ; Outcome)
open import CA31K.Rows using (Says ; Distinct ; Right ; pick ; unless ; lowered ; raised ; last-width ; less-other ; less-same ; less-gives ; again-other ; again-same ; without-find) renaming (find to row-of)
open import CA31L.Common using (Member ; member ; called ; entry-of ; Commons ; none-yet ; no-other ; if-kin ; given ; given-if ; growth ; bare)
import CA31L.Kept as Before
open import CA31K.Table using (less-in ; again-in ; without-in)
open import CA31S.Counted using (Row ; row ; Table ; table ; no-rows ; again ; less ; entered ; extended ; for-all)
open import CA31S.Agree using (Same-bare)
open import CA32K.Laws using (greatest ; entries ; nodes ; Neat ; nodes-few ; find-put ; find-put-other ; find-drop ; find-drop-other ; find-each)
open import CA32K.Named using (Step ; one-if ; total) renaming (each to each-entry)
import CA32K.Named as Listed
import CA32K.Agree
open import CA32S.Indexed using (indexed ; acts-by ; others-in) renaming (given-back to given-back-by-pass ; on-together to on-together-by-pass)
import CA32S.Indexed as Pass
open import CA32S.Agree using (Same ; same ; act-same ; Tells)
import CA32S.Agree as Checked
open import CA33K.Families
open import CA33K.Groups

private variable
  A E : Set

------------------------------------------------------------------------
-- 1. The rows under their identities say what CA31S's table says.

record Alike (L : Ledger) (t : Table) : Set where
  constructor alike
  field
    rows-same   : (j : Nat) → find (Ledger.rows L) (path j) ≡ row-of j (Table.rows t)
    amount-same : Ledger.charged L ≡ Table.total t

private
  flipped : (i j : Nat) → (path i ≡ path j → ⊥) → (i == j) ≡ false
  flipped i j d = by (i == j) refl
    where
    by : (b : Bool) → (i == j) ≡ b → b ≡ false
    by true  e = ⊥-elim (d (cong path (==-reads i j e)))
    by false e = refl

  gone-only : (j k : Nat) → (path j ≡ path k → ⊥) → (r : Says) → unless (among k (j ∷ [])) r ≡ r
  gone-only j k d r = cong (λ b → unless (b || false) r) (flipped k j (λ e → d (sym e)))

  itself-gone : (j : Nat) (r : Says) → unless (among j (j ∷ [])) r ≡ nothing
  itself-gone j r = cong (λ b → unless (b || false) r) (==-self j)

  width-of : Says → Nat
  width-of nothing        = 0
  width-of (just (_ , w)) = w

  -- The places that a row gives back when it goes with all its references
  gives : (j : Nat) (rs : List Row) → Distinct rs → snd (without-in (j ∷ []) rs) ≡ width-of (row-of j rs)
  gives j []                D        = refl
  gives j (row k n w ∷ rs) (o , D) = by (k == j) refl
    where
    by : (b : Bool) → (k == j) ≡ b → snd (without-in (j ∷ []) (row k n w ∷ rs)) ≡ width-of (row-of j (row k n w ∷ rs))
    by true  e = trans (cong (λ b → snd (CA31K.Table.without-in-if (b || false) (row k n w) (without-in (j ∷ []) rs))) e)
      (trans (cong (w +_) (trans (gives j rs D) (cong width-of (subst (λ i → row-of i rs ≡ nothing) (==-reads k j e) o))))
        (trans (+-zero w) (sym (cong (λ b → width-of (pick b (n , w) (row-of j rs))) (trans (==-flip j k) e)))))
    by false e = trans (cong (λ b → snd (CA31K.Table.without-in-if (b || false) (row k n w) (without-in (j ∷ []) rs))) e)
      (trans (gives j rs D) (sym (cong (λ b → width-of (pick b (n , w) (row-of j rs))) (trans (==-flip j k) e))))

taken-off-alike : (e : Maybe Nat) (L : Ledger) (t : Table) → Distinct (Table.rows t) → Alike L t → Alike (taken-off e L) (extended e t)
taken-off-alike nothing  L            t            D Z = Z
taken-off-alike (just j) (ledger R c) (table rs a) D (alike Z refl) with find R (path j) | trans (gives j rs D) (cong width-of (sym (Z j))) | Z j
... | nothing      | g | h = alike (λ k → trans (Z k) (trans (by k (same-name? j k)) (sym (without-find (j ∷ []) k rs)))) (cong (a -_) (sym g))
  where
  by : (k : Nat) → (j ≡ k) ⊎ (path j ≡ path k → ⊥) → row-of k rs ≡ unless (among k (j ∷ [])) (row-of k rs)
  by k (inl refl) = trans (sym h) (sym (itself-gone j (row-of j rs)))
  by k (inr d)    = sym (gone-only j k d (row-of k rs))
... | just (n , w) | g | h = alike (λ k → trans (by k (same-name? j k)) (sym (without-find (j ∷ []) k rs))) (cong (a -_) (sym g))
  where
  by : (k : Nat) → (j ≡ k) ⊎ (path j ≡ path k → ⊥) → find (drop (path j) R) (path k) ≡ unless (among k (j ∷ [])) (row-of k rs)
  by k (inl refl) = trans (find-drop (path j) R) (sym (itself-gone j (row-of j rs)))
  by k (inr d)    = trans (find-drop-other (path j) (path k) R d) (trans (Z k) (sym (gone-only j k d (row-of k rs))))

one-less-alike : (e : Maybe Nat) (L : Ledger) (t : Table) → Distinct (Table.rows t) → Alike L t → Alike (one-less e L) (less e t)
one-less-alike nothing  L            t            D Z = Z
one-less-alike (just j) (ledger R c) (table rs a) D (alike Z refl) with find R (path j) | trans (less-same j rs D) (cong lowered (sym (Z j))) | trans (less-gives j rs) (cong last-width (sym (Z j))) | Z j
... | nothing          | l | g | h = alike (λ k → by k (same-name? j k)) (cong (a -_) (sym g))
  where
  by : (k : Nat) → (j ≡ k) ⊎ (path j ≡ path k → ⊥) → find R (path k) ≡ row-of k (fst (less-in j rs))
  by k (inl refl) = trans (Z j) (trans (sym h) (sym l))
  by k (inr d)    = trans (Z k) (sym (less-other j k rs (flipped k j (λ e → d (sym e)))))
... | just (zero , w)  | l | g | h = alike (λ k → by k (same-name? j k)) (cong (a -_) (sym g))
  where
  by : (k : Nat) → (j ≡ k) ⊎ (path j ≡ path k → ⊥) → find (drop (path j) R) (path k) ≡ row-of k (fst (less-in j rs))
  by k (inl refl) = trans (find-drop (path j) R) (sym l)
  by k (inr d)    = trans (find-drop-other (path j) (path k) R d) (trans (Z k) (sym (less-other j k rs (flipped k j (λ e → d (sym e))))))
... | just (suc n , w) | l | g | h = alike (λ k → by k (same-name? j k)) (cong (a -_) (sym g))
  where
  by : (k : Nat) → (j ≡ k) ⊎ (path j ≡ path k → ⊥) → find (put (path j) (n , w) R) (path k) ≡ row-of k (fst (less-in j rs))
  by k (inl refl) = trans (find-put (path j) (n , w) R) (sym l)
  by k (inr d)    = trans (find-put-other (path j) (path k) (n , w) R d) (trans (Z k) (sym (less-other j k rs (flipped k j (λ e → d (sym e))))))

one-more-alike : (e : Maybe Nat) (L : Ledger) (t : Table) → Alike L t → Alike (one-more e L) (again e t)
one-more-alike nothing  L            t            Z = Z
one-more-alike (just j) (ledger R c) (table rs a) (alike Z refl) with find R (path j) | Z j | trans (again-same j rs) (cong raised (sym (Z j)))
... | nothing          | h | l = alike (λ k → by k (same-name? j k)) refl
  where
  by : (k : Nat) → (j ≡ k) ⊎ (path j ≡ path k → ⊥) → find R (path k) ≡ row-of k (again-in j rs)
  by k (inl refl) = trans (Z j) (trans (sym h) (sym l))
  by k (inr d)    = trans (Z k) (sym (again-other j k rs (flipped k j (λ e → d (sym e)))))
... | just (zero , w)  | h | l = alike (λ k → by k (same-name? j k)) refl
  where
  by : (k : Nat) → (j ≡ k) ⊎ (path j ≡ path k → ⊥) → find (put (path j) (1 , w) R) (path k) ≡ row-of k (again-in j rs)
  by k (inl refl) = trans (find-put (path j) (1 , w) R) (sym l)
  by k (inr d)    = trans (find-put-other (path j) (path k) (1 , w) R d) (trans (Z k) (sym (again-other j k rs (flipped k j (λ e → d (sym e))))))
... | just (suc n , w) | h | l = alike (λ k → by k (same-name? j k)) refl
  where
  by : (k : Nat) → (j ≡ k) ⊎ (path j ≡ path k → ⊥) → find (put (path j) (suc (suc n) , w) R) (path k) ≡ row-of k (again-in j rs)
  by k (inl refl) = trans (find-put (path j) (suc (suc n) , w) R) (sym l)
  by k (inr d)    = trans (find-put-other (path j) (path k) (suc (suc n) , w) R d) (trans (Z k) (sym (again-other j k rs (flipped k j (λ e → d (sym e))))))

new-entry-alike : (i n w : Nat) (L : Ledger) (t : Table) → Alike L t → Alike (new-entry i n w L) (for-all i n w t)
new-entry-alike i n w (ledger R c) (table rs a) (alike Z refl) = cases n
  where
  by : (n k : Nat) → (i ≡ k) ⊎ (path i ≡ path k → ⊥) → find (put (path i) (n , w) R) (path k) ≡ pick (k == i) (n , w) (row-of k rs)
  by n k (inl refl) = trans (find-put (path i) (n , w) R) (sym (cong (λ b → pick b (n , w) (row-of i rs)) (==-self i)))
  by n k (inr d)    = trans (find-put-other (path i) (path k) (n , w) R d) (trans (Z k) (sym (cong (λ b → pick b (n , w) (row-of k rs)) (flipped k i (λ e → d (sym e))))))
  cases : (n : Nat) → Alike (new-entry i n w (ledger R c)) (for-all i n w (table rs c))
  cases zero    = alike (λ k → by zero k (same-name? i k)) refl
  cases (suc n) = alike (λ k → by (suc n) k (same-name? i k)) refl

others-alike : (j : Nat) (L : Ledger) (t : Table) → Alike L t → others-by j L ≡ others-in j t
others-alike j L t Z with find (Ledger.rows L) (path j) | row-of j (Table.rows t) | Alike.rows-same Z j
... | nothing      | .nothing        | refl = refl
... | just (n , w) | .(just (n , w)) | refl = refl

------------------------------------------------------------------------
-- 2. What holds between two states

-- No name that will be given is there yet.
Fresh : Nat → Index E → Set
Fresh x T = (n : Nat) → x ≤ n → find T (path n) ≡ nothing

record Linked {A : Set} (F : Index Group) (L : Ledger) (P : Named A) (t : Table) : Set where
  constructor linked
  field
    fits  : Fits F (Named.sessions P)
    fresh : Fresh (Named.next P) (Named.sessions P)
    alike-rows : Alike L t

-- The same is told, the sessions are the same ones, and the rest is linked.
Follows : Done A → Step A → Set
Follows ((o , grouped P F) , L) ((o′ , P′) , t) = (o ≡ o′) × ((P ≡ P′) × Linked F L P′ t)

private
  just-not : {e : E} {r : Maybe E} → r ≡ nothing → r ≡ just e → ⊥
  just-not refl ()

  fresh-put : (x : Nat) (e : E) (T : Index E) → Fresh x T → Fresh (suc x) (put (path x) e T)
  fresh-put x e T Z n l = by (same-name? x n)
    where
    by : (x ≡ n) ⊎ (path x ≡ path n → ⊥) → find (put (path x) e T) (path n) ≡ nothing
    by (inl refl) = ⊥-elim (never x l)
    by (inr d)    = trans (find-put-other (path x) (path n) e T d) (Z n (≤-trans x (suc x) n (≤-suc x x (≤-refl x)) l))

  fresh-change : (x : Nat) (p : Path) (e e′ : E) (T : Index E) → find T p ≡ just e → Fresh x T → Fresh x (put p e′ T)
  fresh-change x p e e′ T h Z n l = by (same-path? p (path n))
    where
    by : (p ≡ path n) ⊎ (p ≡ path n → ⊥) → find (put p e′ T) (path n) ≡ nothing
    by (inl refl) = ⊥-elim (just-not (Z n l) h)
    by (inr d)    = trans (find-put-other p (path n) e′ T d) (Z n l)

  fresh-drop : (x : Nat) (p : Path) (T : Index E) → Fresh x T → Fresh x (drop p T)
  fresh-drop x p T Z n l = by (same-path? p (path n))
    where
    by : (p ≡ path n) ⊎ (p ≡ path n → ⊥) → find (drop p T) (path n) ≡ nothing
    by (inl refl) = find-drop p T
    by (inr d)    = trans (find-drop-other p (path n) T d) (Z n l)

  fresh-each : (x : Nat) (g : E → E) (T : Index E) → Fresh x T → Fresh x (each-entry g T)
  fresh-each x g T Z n l = trans (find-each g T (path n)) (cong (map-maybe g) (Z n l))

  -- A longer index leaves another family alone, and never moves a session to another family.
  not-served : (f : Nat) (e : Maybe Nat) (q : Question A) (S : Bounded A (Question.width q)) (i : Nat) (M : Member A) → in-family f M ≡ false → given f e q S i M ≡ M
  not-served f e q S i M h = cong (λ b → given-if (if-kin b (no-other e (entry-of M))) f q S i M) h

  not-counted : (f : Nat) (e : Maybe Nat) (M : Member A) → in-family f M ≡ false → serves f e M ≡ 0
  not-counted f e M h = cong (λ b → one-if (if-kin b (no-other e (entry-of M)))) h

  same-family : (f : Nat) (e : Maybe Nat) (q : Question A) (S : Bounded A (Question.width q)) (i : Nat) (M : Member A) → Member.family (given f e q S i M) ≡ Member.family M
  same-family f e q S i M = by (f == Member.family M) (no-other e (entry-of M)) refl
    where
    by : (b c : Bool) → (f == Member.family M) ≡ b → Member.family (given-if (if-kin b c) f q S i M) ≡ Member.family M
    by true  true  h = ==-reads f (Member.family M) h
    by true  false h = refl
    by false c     h = refl

------------------------------------------------------------------------
-- 3. Each command

module _ {A : Set} (s b x i m : Nat) (T : Index (Member A)) (F : Index Group) (L : Ledger) (t : Table) (Z : Linked F L (named s b x i m T) t) where

  open Linked Z

  -- An index goes to the same sessions by a walk along the group as by a pass over all.
  handed-same : (o : Outcome A) (f : Nat) (e : Maybe Nat) (q : Question A) (S′ : Bounded A (Question.width q)) (L′ : Ledger) (t′ : Table) → Alike L′ t′
              → Follows (handed-out s b x i m o f e q S′ T F L′) ((o , named s b x (suc i) m (each-entry (given f e q S′ i) T)) , for-all i (total (serves f e) T - 1) (Bounded.used S′) t′)
  handed-same o f e q S′ L′ t′ W =
    refl , cong (named s b x (suc i) m) (along-each (given f e q S′ i) (members-of f F) T (λ p M h g → not-served f e q S′ i M (outside f F T fits p M h g)))
    , linked (each-fits F T fits (given f e q S′ i) (same-family f e q S′ i)) (fresh-each x (given f e q S′ i) T fresh)
        (subst (λ n → Alike (new-entry i (total-along (serves f e) (members-of f F) T - 1) (Bounded.used S′) L′) (for-all i (n - 1) (Bounded.used S′) t′))
          (total-along-is (serves f e) (members-of f F) T (λ p M h g → not-counted f e M (outside f F T fits p M h g)))
          (new-entry-alike i (total-along (serves f e) (members-of f F) T - 1) (Bounded.used S′) L′ t′ W))

  lookup-same : (k : Nat) (r : Maybe (Member A)) → Distinct (Table.rows t) → Follows (on-lookup s b x i m k T F r L) (Listed.on-lookup s b x i m k T r t)
  lookup-same k nothing                                         D = refl , refl , Z
  lookup-same k (just M@(member (tagged (live n q S) e) f)) D =
    subst (λ a → Follows (looked-up s b x i m k T F (growth (wants S k) (Bounded.used S) a b) M L (taken-off e L)) (Listed.on-lookup s b x i m k T (just M) t)) (sym (Alike.amount-same off))
      (by (growth (wants S k) (Bounded.used S) (Table.total (extended e t)) b))
    where
    off = taken-off-alike e L t D alike-rows
    by : (c : Keeping) → Follows (looked-up s b x i m k T F c M L (taken-off e L)) (Listed.looked-up-as s b x i m k T c M t (extended e t))
    by stays = refl , refl , Z
    by grows = longer (request (limited (Bounded.used S + wants S k) S) k)
      where
      longer : (r : _) → Follows (handed-out s b x i m (CA30K.Pool.answered (Question.width q) (fst r)) f e q (snd r) T F (taken-off e L))
                               ((CA30K.Pool.answered (Question.width q) (fst r) , named s b x (suc i) m (each-entry (given f e q (snd r) i) T)) , for-all i (total (serves f e) T - 1) (Bounded.used (snd r)) (extended e t))
      longer (a , S′) = handed-same (CA30K.Pool.answered (Question.width q) a) f e q S′ (taken-off e L) (extended e t) off

  fork-same : (c : Bool) (r : Maybe (Member A)) → Follows (on-fork s b x i m T F c r L) (Listed.on-fork s b x i m T c r t)
  fork-same true  nothing                                    = refl , refl , Z
  fork-same false nothing                                    = refl , refl , Z
  fork-same false (just _)                                   = refl , refl , Z
  fork-same true  (just (member (tagged (live n q S) e) f)) = refl , refl , linked (join-fits F T fits x _ (fresh x (≤-refl x))) (fresh-put x _ T fresh) (one-more-alike e L t alike-rows)

  open-same : (c : Bool) (q : Question A) → Follows (on-open s b x i m T F c q L) (Listed.on-open s b x i m T c q t)
  open-same false q                      = refl , refl , Z
  open-same true  q@(question w ws f δ r) = refl , refl , linked (join-fits F T fits x _ (fresh x (≤-refl x))) (fresh-put x _ T fresh) alike-rows

  release-same : (p : Path) (r : Maybe (Member A)) → find T p ≡ r → Distinct (Table.rows t) → Follows (on-release s b x i m p T F r L) (Listed.on-release s b x i m p T r t)
  release-same p nothing  h D = refl , refl , Z
  release-same p (just M) h D = refl , refl , linked (leave-fits F T fits p M h) (fresh-drop x p T fresh) (one-less-alike (entry-of M) L t D alike-rows)

  clear-same : (bs : List Bool) (p : Path) (r : Maybe (Member A)) → find T p ≡ r → Distinct (Table.rows t) → Follows (on-clear s b x i m bs p T F r L) (Listed.on-clear s b x i m bs p T r t)
  clear-same bs p nothing                                              h D = refl , refl , Z
  clear-same bs p (just (member (tagged (live n q S) nothing) f))    h D = refl , refl , Z
  clear-same bs p (just M@(member (tagged (live n q S) (just j)) f)) h D =
    subst (λ a → Follows (smaller s b x i m p T F ((Bounded.used S′ + a) ≤ᵇ b) n q S′ f (one-less (just j) L)) (Listed.on-clear s b x i m bs p T (just M) t)) (sym (Alike.amount-same off))
      (by ((Bounded.used S′ + Table.total (less (just j) t)) ≤ᵇ b))
    where
    S′  = evict bs S
    off = one-less-alike (just j) L t D alike-rows
    by : (c : Bool) → Follows (smaller s b x i m p T F c n q S′ f (one-less (just j) L)) (Listed.smaller s b x i m p T c n q S′ f (less (just j) t))
    by true  = refl , refl , linked (changed-fits F T fits p M _ h refl) (fresh-change x p M _ T h fresh) (new-entry-alike i 0 (Bounded.used S′) (one-less (just j) L) (less (just j) t) off)
    by false = refl , refl , linked (changed-fits F T fits p M _ h refl) (fresh-change x p M _ T h fresh) off

  together-same : (n : Nat) (ns : List Nat) (bs : List Bool) (p : Path) (r : Maybe (Member A)) → Distinct (Table.rows t)
                → Follows (on-together s b x i m ns bs p T F r L) (on-together-by-pass s b x i m ns bs p T r t)
  together-same n ns bs p nothing                                              D = refl , refl , Z
  together-same n ns bs p (just (member (tagged (live _ q S) nothing) f))    D = refl , refl , Z
  together-same n ns bs p (just M@(member (tagged (live _ q S) (just j)) f)) D =
    subst (λ a → Follows (given-back s b x i m T F (clearing (a - given-up j ns (drop p T)) (Bounded.used S) (Bounded.used S′)) q S′ f j L) (on-together-by-pass s b x i m ns bs p T (just M) t)) (sym (others-alike j L t alike-rows))
      (by (clearing (others-in j t - given-up j ns (drop p T)) (Bounded.used S) (Bounded.used S′)))
    where
    S′ = evict bs S
    by : (c : Clearing) → Follows (given-back s b x i m T F c q S′ f j L) (given-back-by-pass s b x i m T c q S′ f j t)
    by left  = refl , refl , Z
    by frees = handed-same CA30K.Pool.cleared f (just j) q S′ (taken-off (just j) L) (extended (just j) t) (taken-off-alike (just j) L t D alike-rows)

step-follows : (a : Act A) (P : Named A) (F : Index Group) (L : Ledger) (t : Table) → Linked F L P t → Distinct (Table.rows t) → Follows (by-family a (grouped P F) L) (indexed a P t)
step-follows (each (open-new q))  (named s b x i m T) F L t Z D = open-same s b x i m T F L t Z (m < s) q
step-follows (each (fork n))     (named s b x i m T) F L t Z D = fork-same s b x i m T F L t Z (m < s) (find T (path n))
step-follows (each (lookup n k)) (named s b x i m T) F L t Z D = lookup-same s b x i m T F L t Z k (find T (path n)) D
step-follows (each (release n))  (named s b x i m T) F L t Z D = release-same s b x i m T F L t Z (path n) (find T (path n)) refl D
step-follows (each (clear n bs)) (named s b x i m T) F L t Z D = clear-same s b x i m T F L t Z bs (path n) (find T (path n)) refl D
step-follows (together n ns bs)   (named s b x i m T) F L t Z D = together-same s b x i m T F L t Z n ns bs (path n) (find T (path n)) D

------------------------------------------------------------------------
-- 4. Any history

onward-is : (next : Grouped A → Ledger → List (Done A)) (r : Done A) → onward next r ≡ r ∷ next (snd (fst r)) (snd r)
onward-is next ((o , grouped P F) , L) = trans (groups F) (numbers P L)
  where
  groups : (F : Index Group) → with-groups next o P F L ≡ numbers-too next o P F L
  groups leaf         = refl
  groups (node _ _ _) = refl
  numbers : (P : Named _) (L : Ledger) → numbers-too next o P F L ≡ ((o , grouped P F) , L) ∷ next (grouped P F) L
  numbers (named s b x i zero T)    (ledger R zero)    = refl
  numbers (named s b x i zero T)    (ledger R (suc c)) = refl
  numbers (named s b x i (suc m) T) (ledger R zero)    = refl
  numbers (named s b x i (suc m) T) (ledger R (suc c)) = refl

Along : List (Done A) → List (Step A) → Set
Along []       []       = ⊤
Along []       (_ ∷ _)  = ⊥
Along (_ ∷ _)  []       = ⊥
Along (r ∷ rs) (u ∷ us) = Follows r u × Along rs us

along-history : (s b : Nat) (as : List (Act A)) (P : Named A) (F : Index Group) (L : Ledger) (t : Table) (Q : Commons A) → Linked F L P t → Same s b P t Q → Along (families as (grouped P F) L) (acts-by as P t)
along-history s b []       P F L t Q Z Y = tt
along-history s b (a ∷ as) P F L t Q Z Y =
  subst (λ rs → Along rs (acts-by (a ∷ as) P t)) (sym (onward-is (families as) (by-family a (grouped P F) L)))
    (subst (Along (by-family a (grouped P F) L ∷ families as (snd (fst (by-family a (grouped P F) L))) (snd (by-family a (grouped P F) L)))) (sym (CA32K.Agree.onward-is (acts-by as) (indexed a P t)))
      (here , rest (by-family a (grouped P F) L) (indexed a P t) here (snd (act-same s b a P t Q Y))))
  where
  here = step-follows a P F L t Z (Right.once (Same.rows Y))
  rest : (r : Done _) (u : Step _) → Follows r u → {Q′ : Commons _} → Same s b (snd (fst u)) (snd u) Q′ → Along (families as (snd (fst r)) (snd r)) (acts-by as (snd (fst u)) (snd u))
  rest ((o , grouped P′ F′) , L′) ((_ , .P′) , t′) (_ , (refl , Z′)) {Q′} Y′ = along-history s b as P′ F′ L′ t′ Q′ Z′ Y′

private
  read : {X : Set} (f : Done A → X) (g : Step A → X) → ((r : Done A) (u : Step A) → Follows r u → f r ≡ g u) → (rs : List (Done A)) (us : List (Step A)) → Along rs us → map f rs ≡ map g us
  read f g h []       []       _        = refl
  read f g h (r ∷ rs) (u ∷ us) (k , ks) = two _∷_ (h r u k) (read f g h rs us ks)

  every : {P : Done A → Set} → ((r : Done A) (u : Step A) → Follows r u → P r) → (rs : List (Done A)) (us : List (Step A)) → Along rs us → All P rs
  every h []       []       _        = tt
  every h (r ∷ rs) (u ∷ us) (k , ks) = h r u k , every h rs us ks

  every-with : {P Y : Done A → Set} {W : Step A → Set} → ((r : Done A) (u : Step A) → Follows r u → W u → Y r → P r) → (rs : List (Done A)) (us : List (Step A)) → Along rs us → All W us → All Y rs → All P rs
  every-with h []       []       _        _        _        = tt
  every-with h (r ∷ rs) (u ∷ us) (k , ks) (w , ws) (y , ys) = h r u k w y , every-with h rs us ks ws ys

------------------------------------------------------------------------
-- 5. No group is deeper than the names need, and none is empty.

Trim : Grouped A → Set
Trim P = (d : Nat) → Named.next (Grouped.pool P) ≤ suc (greatest d) → Tidy d (Grouped.groups P)

private
  After : Done A → Set
  After r = Trim (snd (fst r))

  module _ {A : Set} (s b x i m : Nat) (T : Index (Member A)) (F : Index Group) (L : Ledger) (Y : Trim (grouped (named s b x i m T) F)) where

    one-more-name : (f : Nat) (d : Nat) → suc x ≤ suc (greatest d) → Tidy d (join f x F)
    one-more-name f d l = join-tidy d f x F l (Y d (≤-trans x (suc x) (suc (greatest d)) (≤-suc x x (≤-refl x)) l))

    trim-lookup : (k : Nat) (r : Maybe (Member A)) → After (on-lookup s b x i m k T F r L)
    trim-lookup k nothing                                    = Y
    trim-lookup k (just (member (tagged (live n q S) e) f)) = by (growth (wants S k) (Bounded.used S) (Ledger.charged (taken-off e L)) b)
      where
      by : (c : Keeping) → After (looked-up s b x i m k T F c (member (tagged (live n q S) e) f) L (taken-off e L))
      by stays = Y
      by grows = Y

    trim-fork : (c : Bool) (r : Maybe (Member A)) → After (on-fork s b x i m T F c r L)
    trim-fork true  nothing                                    = Y
    trim-fork false nothing                                    = Y
    trim-fork false (just _)                                   = Y
    trim-fork true  (just (member (tagged (live n q S) e) f)) = one-more-name f

    trim-open : (c : Bool) (q : Question A) → After (on-open s b x i m T F c q L)
    trim-open false q                      = Y
    trim-open true  q@(question w ws f δ r) = one-more-name x

    trim-release : (p : Path) (r : Maybe (Member A)) → After (on-release s b x i m p T F r L)
    trim-release p nothing  = Y
    trim-release p (just M) = λ d l → leave-tidy d (Member.family M) p F (Y d l)

    trim-clear : (bs : List Bool) (p : Path) (r : Maybe (Member A)) → After (on-clear s b x i m bs p T F r L)
    trim-clear bs p nothing                                             = Y
    trim-clear bs p (just (member (tagged (live n q S) nothing) f))   = Y
    trim-clear bs p (just (member (tagged (live n q S) (just j)) f))  = by ((Bounded.used (evict bs S) + Ledger.charged (one-less (just j) L)) ≤ᵇ b)
      where
      by : (c : Bool) → After (smaller s b x i m p T F c n q (evict bs S) f (one-less (just j) L))
      by true  = Y
      by false = Y

    trim-together : (ns : List Nat) (bs : List Bool) (p : Path) (r : Maybe (Member A)) → After (on-together s b x i m ns bs p T F r L)
    trim-together ns bs p nothing                                             = Y
    trim-together ns bs p (just (member (tagged (live n q S) nothing) f))   = Y
    trim-together ns bs p (just (member (tagged (live n q S) (just j)) f))  = by (clearing (others-by j L - given-up j ns (drop p T)) (Bounded.used S) (Bounded.used (evict bs S)))
      where
      by : (c : Clearing) → After (given-back s b x i m T F c q (evict bs S) f j L)
      by left  = Y
      by frees = Y

  step-trim : (a : Act A) (P : Grouped A) (L : Ledger) → Trim P → After (by-family a P L)
  step-trim (each (open-new q))  (grouped (named s b x i m T) F) L Y = trim-open s b x i m T F L Y (m < s) q
  step-trim (each (fork n))     (grouped (named s b x i m T) F) L Y = trim-fork s b x i m T F L Y (m < s) (find T (path n))
  step-trim (each (lookup n k)) (grouped (named s b x i m T) F) L Y = trim-lookup s b x i m T F L Y k (find T (path n))
  step-trim (each (release n))  (grouped (named s b x i m T) F) L Y = trim-release s b x i m T F L Y (path n) (find T (path n))
  step-trim (each (clear n bs)) (grouped (named s b x i m T) F) L Y = trim-clear s b x i m T F L Y bs (path n) (find T (path n))
  step-trim (together n ns bs)   (grouped (named s b x i m T) F) L Y = trim-together s b x i m T F L Y ns bs (path n) (find T (path n))

  trim-all : (as : List (Act A)) (P : Grouped A) (L : Ledger) → Trim P → All After (families as P L)
  trim-all []       P L Y = tt
  trim-all (a ∷ as) P L Y = subst (All After) (sym (onward-is (families as) (by-family a P L))) (step-trim a P L Y , trim-all as (snd (fst (by-family a P L))) (snd (by-family a P L)) (step-trim a P L Y))

------------------------------------------------------------------------
-- 6. What this gives

-- How many sessions of a family there are, counted among all
in-all : Nat → Named A → Nat
in-all f P = total (λ M → one-if (in-family f M)) (Named.sessions P)

module _ {A : Set} (s b : Nat) (as : List (Act A)) where

  private
    R : List (Done A)
    R = families as (nobody-yet s b) no-entries
    U : List (Step A)
    U = acts-by as (nobody s b) no-rows

  always-linked : Along R U
  always-linked = along-history s b as (nobody s b) leaf no-entries no-rows (none-yet s b) (linked (none-fit {A}) (λ n _ → refl) (alike (λ j → refl) refl))
    (same ((refl , refl , refl , refl) , refl , CA32K.Agree.empty-stands) CA31K.Rows.nothing-yet (Before.none-sound s b))

  told-same : map (λ r → fst (fst r)) R ≡ map (λ u → fst (fst u)) U
  told-same = read _ _ (λ r u h → fst h) R U always-linked

  -- The very same sessions, identities and names
  pool-same : map (λ r → Grouped.pool (snd (fst r))) R ≡ map (λ u → snd (fst u)) U
  pool-same = read _ _ (λ r u h → fst (snd h)) R U always-linked

  charge-same : map (λ r → Ledger.charged (snd r)) R ≡ map (λ u → Table.total (snd u)) U
  charge-same = read _ _ (λ r u h → Alike.amount-same (Linked.alike-rows (snd (snd h)))) R U always-linked

  charge-within : All (λ r → Ledger.charged (snd r) ≤ b) R
  charge-within = every-with {Y = λ _ → ⊤} (λ r u h w _ → subst (_≤ b) (sym (Alike.amount-same (Linked.alike-rows (snd (snd h))))) w) R U always-linked (Checked.total-within s b as) (trivial R)
    where
    trivial : (rs : List (Done A)) → All (λ _ → ⊤) rs
    trivial []       = tt
    trivial (_ ∷ rs) = tt , trivial rs

  as-in-CA31L : (b′ : Nat) → map (λ r → seen (fst (fst r))) R ≡ Before.seen-in (map Pass.as-command as) (none-yet s b′)
  as-in-CA31L b′ = trans (read _ _ (λ r u h → cong seen (fst h)) R U always-linked) (Checked.as-in-CA31L s b as b′)

  -- After each act, whoever is in a group is there, in that family, and nobody is missing.
  always-fits : All (λ r → Fits (Grouped.groups (snd (fst r))) (Named.sessions (Grouped.pool (snd (fst r))))) R
  always-fits = every (λ r u h → subst (λ P → Fits (Grouped.groups (snd (fst r))) (Named.sessions P)) (sym (fst (snd h))) (Linked.fits (snd (snd h)))) R U always-linked

  private
    trimmed : All After R
    trimmed = trim-all as (nobody-yet s b) no-entries (λ d l f G e → none (path f) G e)
      where
      none : (p : Path) (G : Group) → find leaf p ≡ just G → {X : Set} → X
      none p G ()

    fits-of : (r : Done A) (u : Step A) → Follows r u → (f : Nat) → entries (members-of f (Grouped.groups (snd (fst r)))) ≡ in-all f (Grouped.pool (snd (fst r)))
    fits-of r u h f = group-counts f (members-of f (Grouped.groups (snd (fst r)))) (Named.sessions (Grouped.pool (snd (fst r))))
      (subst (λ P → Fits (Grouped.groups (snd (fst r))) (Named.sessions P)) (sym (fst (snd h))) (Linked.fits (snd (snd h))) f)

  -- The walk along a family meets at most d + 1 nodes for each of its members, if no name is
  -- greater than `greatest d`, however many other sessions there are.
  walk-short : All (λ r → (f d : Nat) → Named.next (Grouped.pool (snd (fst r))) ≤ suc (greatest d)
                        → nodes (members-of f (Grouped.groups (snd (fst r)))) ≤ in-all f (Grouped.pool (snd (fst r))) * suc d) R
  walk-short = every-with {W = λ _ → ⊤}
    (λ r u h _ Y f d l → subst (λ n → nodes (members-of f (Grouped.groups (snd (fst r)))) ≤ n * suc d) (fits-of r u h f)
      (nodes-few d (members-of f (Grouped.groups (snd (fst r)))) (members-neat d f (Grouped.groups (snd (fst r))) (Y d l))))
    R U always-linked (trivial U) trimmed
    where
    trivial : (us : List (Step A)) → All (λ _ → ⊤) us
    trivial []       = tt
    trivial (_ ∷ us) = tt , trivial us

  -- A group is kept only for a family that has a member.
  no-empty-group : All (λ r → (f d : Nat) (G : Group) → Named.next (Grouped.pool (snd (fst r))) ≤ suc (greatest d) → find (Grouped.groups (snd (fst r))) (path f) ≡ just G
                            → 1 ≤ in-all f (Grouped.pool (snd (fst r)))) R
  no-empty-group = every-with {W = λ _ → ⊤}
    (λ r u h _ Y f d G l e → subst (1 ≤_) (trans (cong (λ x → entries (or-leaf x)) (sym e)) (fits-of r u h f)) (snd (Y d l f G e)))
    R U always-linked (trivial U) trimmed
    where
    trivial : (us : List (Step A)) → All (λ _ → ⊤) us
    trivial []       = tt
    trivial (_ ∷ us) = tt , trivial us
