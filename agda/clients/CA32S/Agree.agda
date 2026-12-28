{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32S, the comparison. For any history of acts, the map with its table tells what
-- CA32L's list of sessions tells, which looks at all sessions to find who keeps an index
-- (`told-same`). The total of the table is CA32L's charge after each act (`total-same`), so it
-- is within the budget (`total-within`). What is told is CA31L's too, at any budget
-- (`as-in-CA31L`). A search for a name stays short, and the map small (`searches-short`,
-- `map-small`).
module CA32S.Agree where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _*_ ; _==_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (+-assoc ; +-comm ; +-suc ; +-zero)
open import CA14C.Program using (map)
open import CA14C.Project using () renaming (size to length)
open import CA28Q.Bounded using (Bounded ; evict)
open import CA29I.Fresh using (All ; seen ; map-length)
open import CA29I.Pool using (among)
open import CA30K.Pool using (Question ; Live ; live ; taken ; Tagged ; tagged ; charge-of ; charge ; is)
open import CA30K.Charge using (==-self ; ==-reads ; Kept ; kept)
open import CA31K.Rows using (Right ; asked ; joined ; Says ; nothing-yet ; total-is-charge ; reorder) renaming (find to row-of)
open import CA31L.Common using (Member ; member ; Commons ; commons ; called ; entry-of ; bare ; given ; none-yet)
import CA31L.Kept as Before
open Before using (Sound ; sound ; none-sound ; Asking ; Asks ; found-asking)
open import CA31S.Agree using (extended-right ; for-all-right ; taken-same ; Same-bare) renaming (told-same to list-told-same)
open import CA31S.Counted using (Table ; table ; no-rows ; extended ; for-all ; how-many ; told-by)
open import CA32K.Laws using (met ; greatest ; nodes ; entries ; each-neat ; nodes-few)
open import CA32K.Agree using (summed ; Not ; Apart ; Part ; Parted ; Stands ; Taken ; taken-is ; front-stands ; each-stands ; drop-stands ; given-name ; serves-itself ; how-many-sum ; ones ; Beside ; empty-stands ; step-same ; onward-is)
open import CA32K.Small using (Compact ; After ; step-compact ; met-neat)
import CA32L.Thrift as Scan
open Scan using (Told ; keepers ; keeps ; keeps-if ; act ; acts)
import CA32L.Kept as Thrifty
open import CA32S.Indexed

private variable
  A E : Set

private
  two : {X Y Z : Set} (f : X → Y → Z) {a a′ : X} {b b′ : Y} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
  two f refl refl = refl

  all-map : {P Q : E → Set} → ({x : E} → P x → Q x) → (xs : List E) → All P xs → All Q xs
  all-map f []       h        = tt
  all-map f (x ∷ xs) (h , hs) = f h , all-map f xs hs

------------------------------------------------------------------------
-- 1. The row says how many sessions have the entry.

holds : Nat → Member A → Nat
holds j U = one-if (is j (entry-of U))

private

  count-of : Says → Nat
  count-of nothing        = 0
  count-of (just (n , _)) = suc n

  others-of : Says → Nat
  others-of nothing        = 0
  others-of (just (n , _)) = n

  counted : (j : Nat) (Us : List (Member A)) → count-of (asked j (bare Us)) ≡ summed (holds j) Us
  counted j []       = refl
  counted j (U ∷ Us) = trans (by (is j (entry-of U)) (asked j (bare Us))) (cong (holds j U +_) (counted j Us))
    where
    by : (b : Bool) (r : Says) → count-of (joined b (charge-of (Member.session U)) r) ≡ one-if b + count-of r
    by true  nothing  = refl
    by true  (just _) = refl
    by false r        = refl

  others-are : (j : Nat) (t : Table) → others-in j t ≡ others-of (row-of j (Table.rows t))
  others-are j t with row-of j (Table.rows t)
  ... | nothing = refl
  ... | just _  = refl

-- For the entry of the session that asks, the row counts the sessions beside it.
others-right : (j : Nat) (M : Member A) (Ms : List (Member A)) (t : Table) → entry-of M ≡ just j → Right (bare (M ∷ Ms)) t → others-in j t ≡ summed (holds j) Ms
others-right j M Ms t e R = trans (others-are j t) (trans (cong others-of (trans (Right.same R j) (cong (λ b → joined b (charge-of (Member.session M)) (asked j (bare Ms))) (trans (cong (is j) e) (==-self j)))))
  (trans (by (asked j (bare Ms))) (counted j Ms)))
  where
  by : (r : Says) → others-of (joined true (charge-of (Member.session M)) r) ≡ count-of r
  by nothing  = refl
  by (just _) = refl

------------------------------------------------------------------------
-- 2. Those that were named are counted by their names.

private
  as-sum : (ns : List Nat) (j : Nat) (Us : List (Member A)) → keepers ns j Us ≡ summed (keeps ns j) Us
  as-sum ns j []       = refl
  as-sum ns j (U ∷ Us) = cong (keeps ns j U +_) (as-sum ns j Us)

  same-sum : (f g : Member A → Nat) (Us : List (Member A)) → All (λ U → f U ≡ g U) Us → summed f Us ≡ summed g Us
  same-sum f g []       h        = refl
  same-sum f g (U ∷ Us) (h , hs) = two _+_ h (same-sum f g Us hs)

  -- A name that a session doesn't have changes nothing for it.
  passes : (n : Nat) (ns : List Nat) (j : Nat) {U : Member A} → Not n U → keeps (n ∷ ns) j U ≡ keeps ns j U
  passes n ns j {U} d = by (called U == n) refl
    where
    by : (b : Bool) → (called U == n) ≡ b → keeps-if (is j (entry-of U)) ((called U == n) || among (called U) ns) ≡ keeps ns j U
    by true  e = ⊥-elim (d (sym (==-reads (called U) n e)))
    by false e = cong (λ b → keeps-if (is j (entry-of U)) (b || among (called U) ns)) e

  named-is : (n : Nat) (ns : List Nat) (j : Nat) (M : Member A) → n ≡ called M → keeps (n ∷ ns) j M ≡ 0
  named-is .(called M) ns j M refl = trans (cong (λ b → keeps-if (is j (entry-of M)) (b || among (called M) ns)) (==-self (called M))) (by (is j (entry-of M)))
    where
    by : (b : Bool) → keeps-if b true ≡ 0
    by true  = refl
    by false = refl

  swap : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
  swap a b c = trans (sym (+-assoc a b c)) (trans (cong (_+ c) (+-comm a b)) (+-assoc b a c))

-- Whoever has the entry keeps it or was named, and nobody is counted twice.
all-counted : (s b x i j : Nat) (t : Table) (ns : List Nat) (T : Index (Member A)) (all : List (Member A)) → Stands x T all → keepers ns j all + given-up j ns T ≡ summed (holds j) all
all-counted s b x i j t []       T all Z = trans (+-zero (keepers [] j all)) (trans (as-sum [] j all) (every all))
  where
  every : (Us : List (Member _)) → summed (keeps [] j) Us ≡ summed (holds j) Us
  every []       = refl
  every (U ∷ Us) = two _+_ (by (is j (entry-of U))) (every Us)
    where
    by : (b : Bool) → keeps-if b false ≡ one-if b
    by true  = refl
    by false = refl
all-counted {A} s b x i j t (n ∷ ns) T all Z = by (taken called n all) (taken-is s b x i T all t Z n)
  where
  by : (r : Maybe (Member A × List (Member A))) → Taken s b x i T all t Z n r → keepers (n ∷ ns) j all + given-up j (n ∷ ns) T ≡ summed (holds j) all
  by nothing (e , (no , _)) = trans (two _+_ (trans (as-sum (n ∷ ns) j all) (trans (same-sum _ _ all (all-map (λ {U} → passes n ns j {U}) all no)) (sym (as-sum ns j all)))) (cong (given-up-1 j ns (path n) T) e))
    (all-counted s b x i j t ns T all Z)
  by (just (M , Ms)) (e , (P , (th , un))) =
    trans (two _+_ (trans (as-sum (n ∷ ns) j all) (trans (Part.sum-is P (keeps (n ∷ ns) j)) (trans (cong (_+ summed (keeps (n ∷ ns) j) Ms) (named-is n ns j M (Part.its-name P)))
        (trans (same-sum _ _ Ms (all-map (λ {U} → passes n ns j {U}) Ms (Part.nobody-else P))) (sym (as-sum ns j Ms))))))
      (cong (given-up-1 j ns (path n) T) e))
    (trans (swap (keepers ns j Ms) (holds j M) (given-up j ns (drop (path n) T)))
      (trans (cong (holds j M +_) (all-counted s b x i j t ns (drop (path n) T) Ms (drop-stands x n T all M Ms Z e P th un))) (sym (Part.sum-is P (holds j)))))

private
  minus : (a b : Nat) → (a + b) - b ≡ a
  minus a zero    = +-zero a
  minus a (suc b) = trans (cong (_- suc b) (+-suc a b)) (minus a b)

------------------------------------------------------------------------
-- 3. One act

-- The map has the sessions of the list, and the table is right for them.
record Same (s b : Nat) (P : Named A) (t : Table) (Q : Commons A) : Set where
  constructor same
  field
    beside : Beside P Q
    rows   : Right (bare (Commons.members Q)) t
    wise   : Sound s b Q

Tells : (s b : Nat) → Step A → Told A → Set
Tells s b r u = (fst (fst r) ≡ fst u) × Same s b (snd (fst r)) (snd r) (snd u)

private
  together-same : (s b x i : Nat) (n : Nat) (ns : List Nat) (bs : List Bool) (T : Index (Member A)) (all : List (Member A)) (t : Table) (Z : Stands x T all)
                → Right (bare all) t → (W : Sound s b (commons s b x i all)) → Sound s b (snd (act (together n ns bs) (commons s b x i all)))
                → Tells s b (indexed (together n ns bs) (named s b x i (length all) T) t) (act (together n ns bs) (commons s b x i all))
  together-same {A} s b x i n ns bs T all t Z R W W′ = by (taken called n all) (taken-is s b x i T all t Z n) (taken-same s b n all W) (found-asking s b x i n all W) W′
    where
    m = length all
    Goal : Maybe (Member A) → Maybe (Member A × List (Member A)) → Set
    Goal g r = Tells s b (on-together s b x i m ns bs (path n) T g t) (Scan.on-together s b x i ns bs all r)
    by : (r : Maybe (Member A × List (Member A))) → Taken s b x i T all t Z n r → Same-bare all r → Asks s b x i r → Sound s b (snd (Scan.on-together s b x i ns bs all r)) → Goal (find T (path n)) r
    by nothing (e , _) _ _ V = subst (λ g → Goal g nothing) (sym e) (refl , same ((refl , refl , refl , refl) , refl , Z) R V)
    by (just (M@(member U@(tagged (live n′ q S) nothing) f) , Ms)) (e , (P , (th , un))) h Q V =
      subst (λ g → Goal g (just (M , Ms))) (sym e) (refl , same ((refl , refl , refl , refl) , size , front-stands x n T all M Ms Z e P th un) (reorder (bare all) U (bare Ms) t h R) V)
      where
      size : m ≡ length (M ∷ Ms)
      size = trans (sym (ones all)) (trans (Part.sum-is P (λ _ → 1)) (cong suc (ones Ms)))
    by (just (M@(member U@(tagged (live n′ q S) (just j)) f) , Ms)) (e , (P , (th , un))) h Q V =
      subst (λ g → Goal g (just (M , Ms))) (sym e) (subst (λ k → Tells s b (given-back s b x i m T (clearing k (Bounded.used S) (Bounded.used S′)) q S′ f j t) (Scan.together-in s b x i ns bs (M , Ms))) (sym keep) (go (clearing (keepers ns j Ms) (Bounded.used S) (Bounded.used S′)) V))
      where
      S′ = evict bs S
      g  = given f (just j) q S′ i
      Rf = reorder (bare all) U (bare Ms) t h R
      front = front-stands x n T all M Ms Z e P th un
      size : (M′ : Member A) → m ≡ length (M′ ∷ Ms)
      size M′ = trans (sym (ones all)) (trans (Part.sum-is P (λ _ → 1)) (cong suc (ones Ms)))
      keep : others-in j t - given-up j ns (drop (path n) T) ≡ keepers ns j Ms
      keep = trans (cong (_- given-up j ns (drop (path n) T)) (trans (others-right j M Ms t refl Rf) (sym (all-counted s b x i j t ns (drop (path n) T) Ms (drop-stands x n T all M Ms Z e P th un)))))
        (minus (keepers ns j Ms) (given-up j ns (drop (path n) T)))
      served-others : total (serves f (just j)) T - 1 ≡ how-many f (just j) Ms
      served-others = cong (_- 1) (trans (Stands.sums front (serves f (just j))) (two _+_ (cong one-if (serves-itself U f)) (how-many-sum f (just j) Ms)))
      smaller-is : g M ≡ member (tagged (live n′ q S′) (just i)) f
      smaller-is = cong (λ b → CA31L.Common.given-if b f q S′ i M) (serves-itself U f)
      go : (c : Clearing) → Sound s b (snd (Scan.given-back s b x i c n′ q S S′ f j Ms)) → Tells s b (given-back s b x i m T c q S′ f j t) (Scan.given-back s b x i c n′ q S S′ f j Ms)
      go left  V = refl , same ((refl , refl , refl , refl) , size M , front) Rf V
      go frees V = refl , same ((refl , refl , refl , refl) , trans (size M) (cong suc (sym (map-length g Ms))) , subst (λ M′ → Stands x (each-entry g T) (M′ ∷ map g Ms)) smaller-is (each-stands x g T (M ∷ Ms) (given-name f (just j) q S′ i) front))
        (subst (λ k → Right (bare (member (tagged (live n′ q S′) (just i)) f ∷ map g Ms)) (for-all i k (Bounded.used S′) (extended (just j) t))) (sym served-others)
          (for-all-right f (just j) q S′ i n′ Ms (extended (just j) t) (all-map (λ F → fst (snd F)) Ms (snd (Asking.fine Q))) (extended-right M Ms t (fst (Asking.kin Q)) Rf))) V

act-same : (s b : Nat) (a : Act A) (P : Named A) (t : Table) (Q : Commons A) → Same s b P t Q → Tells s b (indexed a P t) (act a Q)
act-same s b (each c) P t Q (same B R W) = by (step c P t) (told-by c Q t) (step-same c P Q t B) (list-told-same s b c Q t W R) (fst (Before.told-sound s b c Q W))
  where
  by : (r : Step _) (u : CA31S.Counted.Tabled _) → CA32K.Agree.Agrees r u → CA31S.Agree.Agrees u (CA31L.Common.told c Q) → Sound s b (snd (CA31L.Common.told c Q)) → Tells s b r (CA31L.Common.told c Q)
  by ((o , P′) , t′) (u , .t′) (h , refl , B′) (e , R′) W′ = trans h (cong fst e) , same (subst (λ v → Beside P′ (snd v)) e B′) R′ W′
act-same s b a@(together n ns bs) (named .s .b x i .(length all) T) t (commons s′ b′ x′ i′ all) (same ((refl , refl , refl , refl) , refl , Z) R W@(sound (kept (refl , refl) _ _ _ _) _ _ _)) =
  together-same s b x i n ns bs T all t Z R W (fst (Thrifty.act-sound s b a (commons s b x i all) W))

------------------------------------------------------------------------
-- 4. Any history

-- Two histories of one length, act by act
Along : (s b : Nat) → List (Step A) → List (Told A) → Set
Along s b []       []       = ⊤
Along s b []       (_ ∷ _)  = ⊥
Along s b (_ ∷ _)  []       = ⊥
Along s b (r ∷ rs) (u ∷ us) = Tells s b r u × Along s b rs us

along : (s b : Nat) (as : List (Act A)) (P : Named A) (t : Table) (Q : Commons A) → Same s b P t Q → Along s b (acts-by as P t) (acts as Q)
along s b []       P t Q Z = tt
along s b (a ∷ as) P t Q Z = subst (λ rs → Along s b rs (acts (a ∷ as) Q)) (sym (onward-is (acts-by as) (indexed a P t))) (now , along s b as (snd (fst (indexed a P t))) (snd (indexed a P t)) (snd (act a Q)) (snd now))
  where now = act-same s b a P t Q Z

private
  read : (s b : Nat) {X : Set} (f : Step A → X) (g : Told A → X) → ((r : Step A) (u : Told A) → Tells s b r u → f r ≡ g u) → (rs : List (Step A)) (us : List (Told A)) → Along s b rs us → map f rs ≡ map g us
  read s b f g h []       []       _        = refl
  read s b f g h (r ∷ rs) (u ∷ us) (k , ks) = two _∷_ (h r u k) (read s b f g h rs us ks)

module _ {A : Set} (s b : Nat) (as : List (Act A)) where

  private
    R : List (Step A)
    R = acts-by as (nobody s b) no-rows
    H : List (Told A)
    H = acts as (none-yet s b)

  alongside : Along s b R H
  alongside = along s b as (nobody s b) no-rows (none-yet s b) (same ((refl , refl , refl , refl) , refl , empty-stands) nothing-yet (none-sound s b))

  -- The scan of all sessions, under the same policy, tells the same.
  told-same : map (λ r → fst (fst r)) R ≡ map fst H
  told-same = read s b _ _ (λ r u h → fst h) R H alongside

  total-same : map (λ r → Table.total (snd r)) R ≡ map (λ u → charge (bare (Commons.members (snd u)))) H
  total-same = read s b _ _ (λ r u h → total-is-charge (bare (Commons.members (snd u))) (snd r) (Same.rows (snd h))) R H alongside

  total-within : All (λ r → Table.total (snd r) ≤ b) R
  total-within = go R H alongside
    where
    go : (rs : List (Step A)) (us : List (Told A)) → Along s b rs us → All (λ r → Table.total (snd r) ≤ b) rs
    go []       []       _        = tt
    go (r ∷ rs) (u ∷ us) (h , hs) = subst (_≤ b) (sym (total-is-charge (bare (Commons.members (snd u))) (snd r) (Same.rows (snd h)))) (Kept.enough (Sound.as-one (Same.wise (snd h)))) , go rs us hs

  as-in-CA31L : (b′ : Nat) → map (λ r → seen (fst (fst r))) R ≡ Before.seen-in (map as-command as) (none-yet s b′)
  as-in-CA31L b′ = trans (read s b _ _ (λ r u h → cong seen (fst h)) R H alongside) (Thrifty.as-in-CA31L s b b′ as)

------------------------------------------------------------------------
-- 5. Searches and the size of the map, as in CA32K

together-compact : (n : Nat) (ns : List Nat) (bs : List Bool) (P : Named A) (t : Table) → Compact P → After (indexed (together n ns bs) P t)
together-compact {A} n ns bs (named s b x i m T) t C = by (find T (path n))
  where
  by : (g : Maybe (Member A)) → After (on-together s b x i m ns bs (path n) T g t)
  by nothing                                             = C
  by (just (member (tagged (live n′ q S) nothing) f))  = C
  by (just (member (tagged (live n′ q S) (just j)) f)) = go (clearing (others-in j t - given-up j ns (drop (path n) T)) (Bounded.used S) (Bounded.used (evict bs S)))
    where
    go : (c : Clearing) → After (given-back s b x i m T c q (evict bs S) f j t)
    go left  = C
    go frees = λ d l → each-neat d _ T (C d l)

private
  compact-all : (as : List (Act A)) (P : Named A) (t : Table) → Compact P → All After (acts-by as P t)
  compact-all []       P t C = tt
  compact-all (a ∷ as) P t C = subst (All After) (sym (onward-is (acts-by as) (indexed a P t))) (now a , compact-all as (snd (fst (indexed a P t))) (snd (indexed a P t)) (now a))
    where
    now : (a : Act _) → After (indexed a P t)
    now (each c)           = step-compact c P t C
    now (together n ns bs) = together-compact n ns bs P t C

module _ {A : Set} (s b : Nat) (as : List (Act A)) where

  private
    R : List (Step A)
    R = acts-by as (nobody s b) no-rows

    compact : All After R
    compact = compact-all as (nobody s b) no-rows (λ { zero _ → tt ; (suc d) _ → tt })

  searches-short : All (λ r → (d : Nat) → Named.next (snd (fst r)) ≤ suc (greatest d) → (p : Path) → met (Named.sessions (snd (fst r))) p ≤ suc (suc d)) R
  searches-short = all-map (λ {r} C d l p → met-neat d (Named.sessions (snd (fst r))) p (C d l)) R compact

  map-small : All (λ r → (d : Nat) → Named.next (snd (fst r)) ≤ suc (greatest d) → nodes (Named.sessions (snd (fst r))) ≤ Named.count (snd (fst r)) * suc d) R
  map-small = go R (acts as (none-yet s b)) (alongside s b as) compact
    where
    go : (rs : List (Step A)) (us : List (Told A)) → Along s b rs us → All After rs
       → All (λ r → (d : Nat) → Named.next (snd (fst r)) ≤ suc (greatest d) → nodes (Named.sessions (snd (fst r))) ≤ Named.count (snd (fst r)) * suc d) rs
    go []       []       _        _        = tt
    go (r ∷ rs) (u ∷ us) (h , hs) (C , Cs) = (λ d l → subst (λ k → nodes (Named.sessions (snd (fst r))) ≤ k * suc d) (as-many (snd (fst r)) (snd u) (Same.beside (snd h))) (nodes-few d (Named.sessions (snd (fst r))) (C d l))) , go rs us hs Cs
      where
      as-many : (P : Named A) (Q : Commons A) → Beside P Q → entries (Named.sessions P) ≡ Named.count P
      as-many (named _ _ _ _ m T) (commons _ _ _ _ all) (_ , c , Z) = trans (Stands.sums Z (λ _ → 1)) (trans (ones all) (sym c))
