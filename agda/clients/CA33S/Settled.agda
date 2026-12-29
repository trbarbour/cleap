{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33S, a version is settled in one look at the ledger. The row counts its sessions, the
-- wishes count themselves, and the difference is the keepers that CA33L's scan finds
-- (`keepers-left`). All sessions with one version have one content, so the content of any of
-- them serves for the first one that a scan meets. After it both pools and what they wish are
-- the same again (`settle-same`).
module CA33S.Settled where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_ ; _==_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA13D.Arithmetic using (+-suc ; +-zero)
open import CA14C.Program using (map)
open import CA14C.Project using () renaming (size to length)
open import CA28Q.Bounded using (Bounded ; evict)
open import CA29I.Fresh using (All ; All-found ; map-length ; map-found)
open import CA29I.Pool using (taken-if)
open import CA30K.Pool using (Question ; Live ; live ; taken ; beside ; Tagged ; tagged ; charge-of ; is ; Outcome)
open import CA30K.Charge using (==-self ; ==-reads ; just-reads)
open import CA31K.Rows using (Says ; Matches ; matches ; Right ; right ; asked ; joined ; reorder)
open import CA31L.Common using (Member ; member ; called ; entry-of ; bare ; Commons ; commons ; given)
open import CA31L.Kept using (Pairs ; Sound ; Asking ; found-asking)
import CA31L.Kept as Pools
open import CA31S.Agree using (Same-bare ; taken-same ; extended-right ; for-all-right)
open import CA31S.Counted using (Table ; extended ; for-all ; how-many)
open import CA32K.Agree using (summed ; ones ; Part ; Stands ; Taken ; taken-is ; each-stands ; given-name ; serves-itself ; how-many-sum ; Beside)
open import CA32K.Laws using (find-drop-other ; same-name)
open import CA32K.Named using (one-if ; total) renaming (each to each-entry)
open import CA32L.Thrift using (keepers)
open import CA32S.Agree using (holds ; all-counted ; Same ; same)
open import CA32S.Indexed using (given-up ; given-up-1)
open import CA33K.Agree using (Linked ; linked ; Alike ; handed-same ; taken-off-alike)
open import CA33L.Bound using (Apart ; Holds ; Of ; Bound ; bound ; all-map)
open import CA33L.Kept using (holder-has ; Settled ; freed)
open import CA33L.Wishes using (Wish ; wish ; Wishing ; wishing ; askers ; askers-if ; agreed ; beyond ; holder ; holder-if)
import CA33L.Wishes as Scan
open import CA33S.Counted
open import CA33S.Shared using (same-agreed)
open import CA33S.Wished

private variable
  A E : Set

private
  two : {X Y Z : Set} (f : X → Y → Z) {a a′ : X} {b b′ : Y} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
  two f refl refl = refl

  just-is : {x y : E} → just x ≡ just y → x ≡ y
  just-is {x = x} e = cong (λ { nothing → x ; (just y) → y }) e

  clash : {X : Set} → false ≡ true → X
  clash ()

  none-is : {X : Set} {k : Nat} → 0 ≡ suc k → X
  none-is ()

  minus : (a b : Nat) → (a + b) - b ≡ a
  minus a zero    = +-zero a
  minus a (suc b) = trans (cong (_- suc b) (+-suc a b)) (minus a b)

------------------------------------------------------------------------
-- 1. How many sessions have the version

private
  so-many : Says → Nat
  so-many nothing        = 0
  so-many (just (n , _)) = suc n

  asked-many : (j : Nat) (Us : List (Member A)) → so-many (asked j (bare Us)) ≡ summed (holds j) Us
  asked-many j []       = refl
  asked-many j (U ∷ Us) = trans (by (is j (entry-of U)) (asked j (bare Us))) (cong (holds j U +_) (asked-many j Us))
    where
    by : (b : Bool) (r : Says) → so-many (joined b (charge-of (Member.session U)) r) ≡ one-if b + so-many r
    by true  nothing  = refl
    by true  (just _) = refl
    by false r        = refl

holders-are : (j : Nat) (L : Ledger) (t : Table) (all : List (Member A)) → Alike L t → Right (bare all) t → holders-by j L ≡ summed (holds j) all
holders-are j L t all Z R = trans (trans (by-row (find (Ledger.rows L) (path j)) refl) (cong so-many (trans (Alike.rows-same Z j) (Right.same R j)))) (asked-many j all)
  where
  by-row : (r : Says) → find (Ledger.rows L) (path j) ≡ r → holders-by j L ≡ so-many (find (Ledger.rows L) (path j))
  by-row r e with find (Ledger.rows L) (path j)
  ... | nothing = refl
  ... | just _  = refl

------------------------------------------------------------------------
-- 2. Each wish counts for one of them.

private
  -- A session with this name stands in the map, and has the version.
  Has : Nat → Index (Member A) → Nat → Set
  Has j T n = Σ (Member _) (λ U → (find T (path n) ≡ just U) × (entry-of U ≡ just j))

  Different : Nat → Nat → Set
  Different m n = m ≡ n → ⊥

all-given : (j : Nat) (ns : List Nat) (T : Index (Member A)) → Pairs Different ns → All (Has j T) ns → given-up j ns T ≡ length ns
all-given j []       T _        _              = refl
all-given {A} j (n ∷ ns) T (d , ds) ((U , (f , e)) , hs) = trans (cong (given-up-1 j ns (path n) T) f)
  (two _+_ (trans (cong (λ r → one-if (is j r)) e) (cong one-if (==-self j))) (all-given j ns (drop (path n) T) ds (still ns d hs)))
  where
  still : (ms : List Nat) → All (Different n) ms → All (Has j T) ms → All (Has j (drop (path n) T)) ms
  still []       _        _                  = tt
  still (m ∷ ms) (g , gs) ((V , (h , i)) , vs) = (V , (trans (find-drop-other (path n) (path m) T (λ q → g (same-name n m q))) h , i)) , still ms gs vs

private
  askers-all : {P : Nat → Set} (j : Nat) (ws : List Wish) → All (λ w → (j == Wish.version w) ≡ true → P (Wish.who w)) ws → All P (askers j ws)
  askers-all j []                 h        = tt
  askers-all {P} j (wish n i _ ∷ ws) (h , hs) = by (j == i) refl
    where
    by : (b : Bool) → (j == i) ≡ b → All P (askers-if b n (askers j ws))
    by true  e = h e , askers-all j ws hs
    by false _ = askers-all j ws hs

  askers-differ : (j : Nat) (ws : List Wish) → Pairs Apart ws → Pairs Different (askers j ws)
  askers-differ j []                 h        = tt
  askers-differ j (wish n i _ ∷ ws) (h , hs) = by (j == i)
    where
    by : (b : Bool) → Pairs Different (askers-if b n (askers j ws))
    by true  = askers-all j ws (all-map (λ w a _ e → clash (trans (sym a) (trans (cong (n ==_) (sym e)) (==-self n)))) ws h) , askers-differ j ws hs
    by false = askers-differ j ws hs

-- Who holds a version is found under its name.
held-found : (m k : Nat) (T : Index (Member A)) (all : List (Member A)) → All (λ U → find T (path (called U)) ≡ just U) all → Holds m k all → Has k T m
held-found m k T (U ∷ Us) (h , hs) (inl (refl , e)) = U , (h , e)
held-found m k T (U ∷ Us) (h , hs) (inr i)       = held-found m k T Us hs i

------------------------------------------------------------------------
-- 3. What a version's settling needs

-- All sessions that have it have this question, these places and this family.
Content : (j : Nat) (q : Question A) → Bounded A (Question.width q) → Nat → Member A → Set
Content j q S f U = entry-of U ≡ just j → U ≡ member (tagged (live (called U) q S) (just j)) f

-- Both pools have the same sessions, with some table between them, and the map shows the wishes.
record Matched (s b : Nat) (V : Heeding A) (L : Ledger) (Q : Wishing A) : Set where
  constructor matched
  field
    between : Table
    rows-fit : Linked (Grouped.groups (Heeding.state V)) L (Grouped.pool (Heeding.state V)) between
    list-fits : Same s b (Grouped.pool (Heeding.state V)) between (Wishing.pool Q)
    shown    : Shows (Heeding.wishes V) (Wishing.wishes Q)

Follow : (s b : Nat) → Said A → Outcome A × Wishing A → Set
Follow s b ((o , V) , L) (o′ , Q) = (o ≡ o′) × Matched s b V L Q

private
  taken-each : (n : Nat) (g : Member A → Member A) → ((U : Member A) → called (g U) ≡ called U) → (all : List (Member A)) → taken called n (map g all) ≡ map-found g (taken called n all)
  taken-each n g c []       = refl
  taken-each n g c (U ∷ Us) = trans (cong (λ k → taken-if (n == k) called n (g U) (map g Us)) (c U)) (by (n == called U))
    where
    behind : (r : Maybe (Member _ × List (Member _))) → beside (g U) (map-found g r) ≡ map-found g (beside U r)
    behind nothing  = refl
    behind (just _) = refl
    by : (d : Bool) → taken-if d called n (g U) (map g Us) ≡ map-found g (taken-if d called n U Us)
    by true  = refl
    by false = trans (cong (beside (g U)) (taken-each n g c Us)) (behind (taken called n Us))

  found-in : (T : Index (Member A)) (M : Member A) (all : List (Member A)) → M ∈ all → All (λ U → find T (path (called U)) ≡ just U) all → find T (path (called M)) ≡ just M
  found-in T M (U ∷ Us) (inl refl) (h , _)  = h
  found-in T M (U ∷ Us) (inr i) (_ , hs) = found-in T M Us i hs

  one-of : {P : E → Set} {x : E} (xs : List E) → x ∈ xs → All P xs → P x
  one-of {P = P} (y ∷ ys) (inl e) (h , _)  = subst P e h
  one-of (y ∷ ys) (inr i) (_ , hs) = one-of ys i hs

  no-holder : (j : Nat) (all : List (Member A)) → holder j all ≡ nothing → summed (holds j) all ≡ 0
  no-holder j []       h = refl
  no-holder j (U ∷ Us) h = by (is j (entry-of U)) h
    where
    by : (b : Bool) → holder-if b U (holder j Us) ≡ nothing → one-if b + summed (holds j) Us ≡ 0
    by true  ()
    by false h = no-holder j Us h

  some-holder : (j : Nat) (all : List (Member A)) (M : Member A) → holder j all ≡ just M → summed (holds j) all ≡ 0 → ⊥
  some-holder j (U ∷ Us) M h z = by (is j (entry-of U)) h z
    where
    by : (b : Bool) → holder-if b U (holder j Us) ≡ just M → one-if b + summed (holds j) Us ≡ 0 → ⊥
    by true  h ()
    by false h z = some-holder j Us M h z

module _ {A : Set} (s b x i m : Nat) (T : Index (Member A)) (F : Index Group) (L : Ledger) (t : Table) (all : List (Member A)) (W : Wishes) (ws : List Wish) (j : Nat)
         (Z : Linked F L (named s b x i m T) t) (Y : Same s b (named s b x i m T) t (commons s b x i all)) (B : Bound ws all) (H : Shows W ws) where

  private
    P : Commons A
    P = commons s b x i all

    stand : Stands x T all
    stand = snd (snd (Same.beside Y))

    as-given : given-up j (askers j ws) T ≡ number j ws
    as-given = all-given j (askers j ws) T (askers-differ j ws (Bound.apart B))
      (askers-all j ws (all-map (λ w h e → subst (λ k → Has k T (Wish.who w)) (sym (==-reads j (Wish.version w) e)) (held-found (Wish.who w) (Wish.version w) T all (Stands.there stand) h)) ws (Bound.held B)))

  -- Each session with the version keeps it or wishes to give up a part.
  each-counted : holders-by j L ≡ keepers (askers j ws) j all + number j ws
  each-counted = trans (holders-are j L t all (Linked.alike-rows Z) (Same.rows Y)) (trans (sym (all-counted s b x i j t (askers j ws) T all stand)) (cong (keepers (askers j ws) j all +_) as-given))

  -- The row less the wishes: whom the scan finds that keep it
  keepers-left : holders-by j L - number j ws ≡ keepers (askers j ws) j all
  keepers-left = trans (cong (_- number j ws) each-counted) (minus (keepers (askers j ws) j all) (number j ws))

  unsettled-same : (o : Outcome A) → Follow s b ((o , heeding (grouped (named s b x i m T) F) W) , L) (o , wishing ws P)
  unsettled-same o = refl , matched t Z Y H

  module _ (q : Question A) (S : Bounded A (Question.width q)) (f : Nat) (C : All (Content j q S f) all) (o : Outcome A) where

    -- The smaller index is handed out in place. For the table, the first holder is taken out of
    -- the list and put back.
    freed-same : (n : Nat) → holder j all ≡ just (member (tagged (live n q S) (just j)) f) → (ds : List Bool) → agreed j ws ≡ just ds
               → clearing (keepers (askers j ws) j all) (Bounded.used S) (Bounded.used (evict ds S)) ≡ frees
               → Follow s b (settled-as s b x i m T F frees o j q (evict ds S) f L W) (o , Scan.settled-as ws j frees q (evict ds S) f P)
    freed-same n h ds a c = fst handed , matched t′ (subst (λ N → Linked F L′ N t′) (sym (fst (snd handed))) (snd (snd handed)))
        (subst (λ N → Same s b N t′ (commons s b x (suc i) (map g all))) (sym (fst (snd handed)))
          (same ((refl , refl , refl , refl) , trans (fst (snd (Same.beside Y))) (sym (map-length g all)) , each-stands x g T all (given-name f (just j) q S′ i) stand) rows (Settled.still-sound R)))
        (shows-beyond j W ws H)
      where
      M : Member A
      M  = member (tagged (live n q S) (just j)) f
      S′ = evict ds S
      g : Member A → Member A
      g  = given f (just j) q S′ i
      t′ = for-all i (total (serves f (just j)) T - 1) (Bounded.used S′) (extended (just j) t)
      handed = handed-same s b x i m T F L t Z o f (just j) q S′ (taken-off (just j) L) (extended (just j) t) (taken-off-alike (just j) L t (Right.once (Same.rows Y)) (Linked.alike-rows Z))
      L′ = snd (handed-out s b x i m o f (just j) q S′ T F (taken-off (just j) L))
      R  = freed s b x i ws j all ds n q S (just j) f (Same.wise Y) B h a c
      M-there : find T (path n) ≡ just M
      M-there = found-in T M all (fst (holder-has j all M h)) (Stands.there stand)
      rows : Right (bare (map g all)) t′
      rows = by (taken called n all) refl (taken-is s b x i T all t stand n) (taken-same s b n all (Same.wise Y)) (found-asking s b x i n all (Same.wise Y))
          (subst (Same-bare (map g all)) (taken-each n g (given-name f (just j) q S′ i) all) (taken-same s b n (map g all) (Settled.still-sound R)))
        where
        by : (r : Maybe (Member A × List (Member A))) → taken called n all ≡ r → Taken s b x i T all t stand n r → Same-bare all r → Pools.Asks s b x i r → Same-bare (map g all) (map-found g r) → Right (bare (map g all)) t′
        by nothing          _ (e , _)       _ _ _ = none-there (trans (sym e) M-there)
          where
          none-there : {X : Set} {V : Member A} → nothing ≡ just V → X
          none-there ()
        by (just (M′ , Ms)) _ (e , (K , _)) k Q k′ with just-is (trans (sym e) M-there)
        ... | refl = right (matches (λ l → trans (Right.same now l) (trans (cong (λ V → asked l (bare (V ∷ map g Ms))) (sym smaller-is)) (sym (k′ l)))) (Right.once now)) (Right.summed now)
          where
          smaller-is : g M ≡ member (tagged (live n q S′) (just i)) f
          smaller-is = cong (λ c → CA31L.Common.given-if c f q S′ i M) (serves-itself (Member.session M) f)
          served-others : total (serves f (just j)) T - 1 ≡ how-many f (just j) Ms
          served-others = cong (_- 1) (trans (Stands.sums stand (serves f (just j))) (trans (Part.sum-is K (serves f (just j))) (two _+_ (cong one-if (serves-itself (Member.session M) f)) (how-many-sum f (just j) Ms))))
          now : Right (bare (member (tagged (live n q S′) (just i)) f ∷ map g Ms)) t′
          now = subst (λ c → Right (bare (member (tagged (live n q S′) (just i)) f ∷ map g Ms)) (for-all i c (Bounded.used S′) (extended (just j) t))) (sym served-others)
            (for-all-right f (just j) q S′ i n Ms (extended (just j) t) (all-map (λ _ F → fst (snd F)) Ms (snd (Asking.fine Q))) (extended-right M Ms t (fst (Asking.kin Q)) (reorder (bare all) (Member.session M) (bare Ms) t k (Same.rows Y))))

    settle-same : Follow s b (settle o j q S f (grouped (named s b x i m T) F) L W) (o , Scan.settle ws j P)
    settle-same = with-holder (holder j all) refl
      where
      -- The scan's side, once the holder is known, for each number of keepers and each common part
      Side : Maybe (Member A) → Wishing A
      Side r = Scan.settled-for ws j r P
      stays-put : (k : Nat) → keepers (askers j ws) j all ≡ suc k → (M : Member A) (r : Maybe (List Bool)) → Scan.settled-by ws j r M P ≡ wishing ws P
      stays-put k e M nothing                                             = refl
      stays-put k e (member (tagged (live n q₁ S₁) _) f₁) (just ds) = cong (λ c → Scan.settled-as ws j (clearing c (Bounded.used S₁) (Bounded.used (evict ds S₁))) q₁ (evict ds S₁) f₁ P) e
      Mine : Asks → Said A
      Mine (asks zero _)     = (o , heeding (grouped (named s b x i m T) F) W) , L
      Mine (asks (suc c) Ps) = settled-if s b x i m T F (holders-by j L - suc c) Ps o j q S f L W
      mine-is : settle o j q S f (grouped (named s b x i m T) F) L W ≡ Mine (asks-of j W)
      mine-is with asks-of j W
      ... | asks zero _    = refl
      ... | asks (suc _) _ = refl
      none-asks : number j ws ≡ 0 → keepers (askers j ws) j all ≡ summed (holds j) all
      none-asks z = trans (sym keepers-left) (trans (cong (holders-by j L -_) z) (holders-are j L t all (Linked.alike-rows Z) (Same.rows Y)))
      ask : (K : Asks) → Asks.many K ≡ number j ws → ((p : Path) → find (Asks.parts K) p ≡ part-at j p ws) → (r : Maybe (Member A)) → holder j all ≡ r → Follow s b (Mine K) (o , Side r)
      ask (asks zero _)     n p nothing  h = unsettled-same o
      ask (asks zero _)     n p (just M) h = by (summed (holds j) all) refl
        where
        by : (k : Nat) → summed (holds j) all ≡ k → Follow s b (Mine (asks zero leaf)) (o , Side (just M))
        by zero    e = ⊥-elim (some-holder j all M h e)
        by (suc k) e = subst (λ V → Follow s b (Mine (asks zero leaf)) (o , V)) (sym (stays-put k (trans (none-asks (sym n)) e) M (agreed j ws))) (unsettled-same o)
      ask (asks (suc c) Ps) n p nothing  h = subst (λ k → Follow s b (settled-if s b x i m T F k Ps o j q S f L W) (o , wishing ws P)) (sym (trans (cong (holders-by j L -_) n) keepers-left))
          (none-is (trans (sym (trans (all-counted s b x i j t (askers j ws) T all stand) (no-holder j all h))) (trans (cong (keepers (askers j ws) j all +_) as-many) (+-suc (keepers (askers j ws) j all) c))))
        where
        as-many : given-up j (askers j ws) T ≡ suc c
        as-many = trans as-given (sym n)
      ask (asks (suc c) Ps) n p (just M) h = subst (λ k → Follow s b (settled-if s b x i m T F k Ps o j q S f L W) (o , Side (just M))) (sym (trans (cong (holders-by j L -_) n) keepers-left))
          (by (keepers (askers j ws) j all) refl)
        where
        M₀ : Member A
        M₀ = member (tagged (live (called M) q S) (just j)) f
        M-is : M ≡ M₀
        M-is = one-of {P = Content j q S f} all (fst (holder-has j all M h)) C (snd (holder-has j all M h))
        part-by : (r : Maybe (List Bool)) → agreed j ws ≡ r → keepers (askers j ws) j all ≡ 0 → Follow s b (settled-by s b x i m T F r o j q S f L W) (o , Scan.settled-by ws j r M₀ P)
        part-by nothing   _ _ = unsettled-same o
        part-by (just ds) a z = subst (λ k → Follow s b (settled-by s b x i m T F (just ds) o j q S f L W) (o , Scan.settled-as ws j (clearing k (Bounded.used S) (Bounded.used S′)) q S′ f P)) (sym z) (go (clearing 0 (Bounded.used S) (Bounded.used S′)) refl)
          where
          S′ = evict ds S
          go : (c : Clearing) → clearing 0 (Bounded.used S) (Bounded.used S′) ≡ c → Follow s b (settled-as s b x i m T F c o j q S′ f L W) (o , Scan.settled-as ws j c q S′ f P)
          go left  _ = unsettled-same o
          go frees e = freed-same (called M) (trans h (cong just M-is)) ds a (trans (cong (λ k → clearing k (Bounded.used S) (Bounded.used S′)) z) e)
        by : (k : Nat) → keepers (askers j ws) j all ≡ k → Follow s b (settled-if s b x i m T F k Ps o j q S f L W) (o , Side (just M))
        by (suc k) e = subst (λ V → Follow s b (settled-if s b x i m T F (suc k) Ps o j q S f L W) (o , V)) (sym (stays-put k e M (agreed j ws))) (unsettled-same o)
        by zero    e = subst (λ N → Follow s b (settled-by s b x i m T F (agreed-in Ps) o j q S f L W) (o , Scan.settled-by ws j (agreed j ws) N P)) (sym M-is)
          (subst (λ r → Follow s b (settled-by s b x i m T F r o j q S f L W) (o , Scan.settled-by ws j (agreed j ws) M₀ P)) (sym (same-agreed j ws Ps (Bound.apart B) p)) (part-by (agreed j ws) refl e))
      with-holder : (r : Maybe (Member A)) → holder j all ≡ r → Follow s b (settle o j q S f (grouped (named s b x i m T) F) L W) (o , Side (holder j all))
      with-holder r h = subst (λ V → Follow s b V (o , Side (holder j all))) (sym mine-is) (subst (λ v → Follow s b (Mine (asks-of j W)) (o , Side v)) (sym h) (ask (asks-of j W) (Shows.many-same H j) (Shows.parts-same H j) r h))
