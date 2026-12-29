{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33S, the comparison. For any history of commands, the map of families with its map of
-- wishes tells what CA33L's scan of all sessions and wishes tells, has the same sessions, the
-- same charge and the same wishes (`told-same`, `charge-same`, `alongside`). So what CA33L
-- proves holds here: the budget (`charge-within`), CA31L's words at any budget (`as-in-CA31L`),
-- and no more wishes than sessions (`wishes-few`).
module CA33S.Agree where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_ ; _==_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA14C.Program using (map)
open import CA14C.Project using () renaming (size to length)
open import CA28Q.Bounded using (Bounded)
open import CA29I.Fresh using (All ; All-found ; seen ; map-length)
open import CA30K.Pool using (Question ; Live ; live ; taken ; Tagged ; tagged ; charge ; Command ; open-new ; fork ; lookup ; release ; clear ; Outcome ; released ; cleared ; declined ; no-session)
open import CA30K.Charge using (==-self ; ==-reads ; Alike ; Kept)
open import CA31K.Rows using (Right ; reorder ; total-is-charge)
open import CA31L.Common using (Member ; member ; called ; entry-of ; bare ; Commons ; commons ; none-yet ; Told ; told)
import CA31L.Common as Shared
open import CA31L.Kept as Before using (Sound ; Akin ; akin ; Asking ; asking-sound ; found-asking)
open import CA31S.Agree using (Same-bare ; taken-same)
open import CA31S.Counted using (Table ; table ; no-rows)
open import CA32K.Agree using (ones ; Part ; Stands ; Taken ; taken-is ; front-stands ; Beside ; empty-stands)
open import CA32S.Agree using (Same ; same ; act-same)
open import CA32S.Indexed using (indexed)
open import CA33K.Agree using (Linked ; linked ; alike ; step-follows ; Follows) renaming (Alike to Rows-alike)
open import CA33K.Groups using (none-fit)
open import CA33L.Bound using (Holds ; Of ; Bound ; all-map ; few-wishes ; unless-pairs)
open import CA33L.Kept as Wise using (Fine-state ; fine-state ; fine-none ; step-sound ; found-named ; found-bound ; rest-bound ; Is-named ; Bound-found ; as-told ; with-same)
open import CA33L.Wishes using (Wish ; wish ; Wishing ; wishing ; no-wishes ; without ; beyond ; kept-unless ; askers)
import CA33L.Wishes as Scan
open import CA33S.Counted
open import CA33S.Settled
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

  not-just : {X : Set} {e : E} → nothing ≡ just e → X
  not-just ()

------------------------------------------------------------------------
-- 1. The wishes of one session are about the version that it has.

its-version : (n k : Nat) (T : Index (Member A)) (all : List (Member A)) (M : Member A) → All (λ U → find T (path (called U)) ≡ just U) all → find T (path n) ≡ just M → Holds n k all → entry-of M ≡ just k
its-version n k T all M th f h with held-found n k T all th h
... | U , (g , e) = trans (cong entry-of (just-is (trans (sym f) g))) e

private
  only-its : (n j : Nat) (T : Index (Member A)) (all : List (Member A)) (ws : List Wish) (M : Member A) → All (λ U → find T (path (called U)) ≡ just U) all → Bound ws all
           → find T (path n) ≡ just M → entry-of M ≡ just j → Only-about n j ws
  only-its n j T all ws M th B f e = all-map (λ w h a → just-is (trans (sym (its-version n (Wish.version w) T all M th f (subst (λ m → Holds m (Wish.version w) all) (sym (==-reads n (Wish.who w) a)) h))) e)) ws (Bound.held B)

  -- A session without an index has no wish.
  has-none : (n : Nat) (T : Index (Member A)) (all : List (Member A)) (ws : List Wish) (M : Member A) → All (λ U → find T (path (called U)) ≡ just U) all → Bound ws all
           → find T (path n) ≡ just M → entry-of M ≡ nothing → without n ws ≡ ws
  has-none n T all ws M th B f e = none-lost n ws (all-map (λ w h → by w h (n == Wish.who w) refl) ws (Bound.held B))
    where
    by : (w : Wish) → Of all w → (b : Bool) → (n == Wish.who w) ≡ b → b ≡ false
    by w h false _ = refl
    by w h true  a = not-just (trans (sym e) (its-version n (Wish.version w) T all M th f (subst (λ m → Holds m (Wish.version w) all) (sym (==-reads n (Wish.who w) a)) h)))

  -- What goes with the version needn't go before it.
  beyond-enough : (n j : Nat) (ws : List Wish) → Only-about n j ws → beyond j (without n ws) ≡ beyond j ws
  beyond-enough n j []       h        = refl
  beyond-enough n j (w ∷ ws) (h , hs) = by (n == Wish.who w) refl
    where
    rest = beyond-enough n j ws hs
    by : (b : Bool) → (n == Wish.who w) ≡ b → beyond j (kept-unless b w (without n ws)) ≡ beyond j (w ∷ ws)
    by false _ = cong (kept-unless (j == Wish.version w) w) rest
    by true  a = trans rest (sym (cong (λ c → kept-unless c w (beyond j ws)) (trans (cong (j ==_) (h a)) (==-self j))))

  forgotten : (n : Nat) (T : Index (Member A)) (all : List (Member A)) (W : Wishes) (ws : List Wish) (M : Member A) → All (λ U → find T (path (called U)) ≡ just U) all → Bound ws all
            → find T (path n) ≡ just M → Shows W ws → Shows (forget-of (entry-of M) (path n) W) (without n ws)
  forgotten n T all W ws M th B f H = by (entry-of M) refl
    where
    by : (e : Maybe Nat) → entry-of M ≡ e → Shows (forget-of e (path n) W) (without n ws)
    by nothing  e = subst (Shows W) (sym (has-none n T all ws M th B f e)) H
    by (just j) e = shows-forget n j W ws (only-its n j T all ws M th B f e) (Bound.apart B) H

------------------------------------------------------------------------
-- 2. Opening, forks, lookups and releases, without the wishes

Pools-same : (s b : Nat) → Done A → Told A → Set
Pools-same s b ((o , P) , L) (o′ , Q) = (o ≡ o′) × Σ Table (λ t → Linked (Grouped.groups P) L (Grouped.pool P) t × Same s b (Grouped.pool P) t Q)

each-same : (s b : Nat) (c : Command A) (P : Grouped A) (L : Ledger) (t : Table) (Q : Commons A) → Linked (Grouped.groups P) L (Grouped.pool P) t → Same s b (Grouped.pool P) t Q → Pools-same s b (by-family (each c) P L) (told c Q)
each-same s b c (grouped P F) L t Q Z Y = by (by-family (each c) (grouped P F) L) (indexed (each c) P t) (step-follows (each c) P F L t Z (Right.once (Same.rows Y))) (act-same s b (each c) P t Q Y)
  where
  by : (r : Done _) (v : _) → Follows r v → CA32S.Agree.Tells s b v (told c Q) → Pools-same s b r (told c Q)
  by ((o , grouped P′ F′) , L′) ((o′ , .P′) , t′) (e , (refl , Z′)) (e′ , Y′) = trans e e′ , t′ , (Z′ , Y′)

private
  -- The number of the next version is the same one.
  same-next : {s b : Nat} {P : Named A} {t : Table} {Q : Commons A} → Same s b P t Q → Named.fresh-id P ≡ Commons.fresh-id Q
  same-next {P = named _ _ _ _ _ _} {Q = commons _ _ _ _ _} Y = snd (snd (snd (fst (Same.beside Y))))

  Alike-ones : Member A → Member A → Set
  Alike-ones M U = Alike (Member.session M) (Member.session U)

  -- The content of a session, for another one with the same version
  its-content : (n₀ : Nat) (q : Question A) (S : Bounded A (Question.width q)) (j f : Nat) (U : Member A)
              → Alike (tagged (live n₀ q S) (just j)) (Member.session U) → Akin (member (tagged (live n₀ q S) (just j)) f) U → Content j q S f U
  its-content n₀ q S j f U a k e = trans (cong (λ d → member (tagged (Tagged.on (Member.session U)) d) (Member.family U)) e)
    (trans (cong (λ h → member (tagged (Tagged.on (Member.session U)) (just j)) h) (sym (Akin.one-family k j refl e)))
      (cong (λ c → member (tagged (live (called U) (fst c) (snd c)) (just j)) f) (sym (a j refl e))))

------------------------------------------------------------------------
-- 3. One command

module _ {A : Set} (s b x i m : Nat) (T : Index (Member A)) (F : Index Group) (L : Ledger) (t : Table) (all : List (Member A)) (W : Wishes) (ws : List Wish)
         (Z : Linked F L (named s b x i m T) t) (Y : Same s b (named s b x i m T) t (commons s b x i all)) (B : Bound ws all) (H : Shows W ws) where

  private
    P : Commons A
    P = commons s b x i all
    PF : Grouped A
    PF = grouped (named s b x i m T) F
    stand : Stands x T all
    stand = snd (snd (Same.beside Y))
    Found : Set
    Found = Maybe (Member A × List (Member A))

    with-wishes-too : {r : Done A} {u : Told A} {V : Wishes} {vs : List Wish} → Pools-same s b r u → Shows V vs → Follow s b (with-these V r) (fst u , wishing vs (snd u))
    with-wishes-too {((o , grouped _ _) , L′)} (e , (t′ , (Z′ , Y′))) H′ = e , matched t′ Z′ Y′ H′

  open-same : (q : Question A) → Follow s b (by-wish (open-new q) (heeding PF W) L) (Scan.step (open-new q) (wishing ws P))
  open-same q = with-wishes-too (each-same s b (open-new q) PF L t P Z Y) H

  fork-same : (n : Nat) → Follow s b (by-wish (fork n) (heeding PF W) L) (Scan.step (fork n) (wishing ws P))
  fork-same n = with-wishes-too (each-same s b (fork n) PF L t P Z Y) H

  lookup-same : (n k : Nat) → Follow s b (by-wish (lookup n k) (heeding PF W) L) (Scan.step (lookup n k) (wishing ws P))
  lookup-same n k = by (taken called n all) (taken-is s b x i T all t stand n) (each-same s b (lookup n k) PF L t P Z Y)
    where
    Goal : Maybe (Member A) → Found → Set
    Goal g r = Follow s b (on-look i (path n) g W (on-lookup s b x i m k T F g L)) (Scan.after-lookup ws i n r (Shared.on-lookup s b x i k all r))
    by : (r : Found) → Taken s b x i T all t stand n r → Pools-same s b (on-lookup s b x i m k T F (find T (path n)) L) (Shared.on-lookup s b x i k all r) → Goal (find T (path n)) r
    by nothing         (e , _) K = subst (λ g → Goal g nothing) (sym e) (with-wishes-too (subst (λ g → Pools-same s b (on-lookup s b x i m k T F g L) (Shared.on-lookup s b x i k all nothing)) e K) H)
    by (just (M , Ms)) (e , _) K = subst (λ g → Goal g (just (M , Ms))) (sym e)
        (go (on-lookup s b x i m k T F (just M) L) (Shared.on-lookup s b x i k all (just (M , Ms))) (subst (λ g → Pools-same s b (on-lookup s b x i m k T F g L) (Shared.on-lookup s b x i k all (just (M , Ms)))) e K))
      where
      -- The version is replaced or not, and the wishes agree in both cases.
      told-wishes : (c : Bool) → Shows (replaced-if {A} c (entry-of M) (path n) W) (Scan.replaced-if c (entry-of M) (without n ws))
      told-wishes false = forgotten n T all W ws M (Stands.there stand) B e H
      told-wishes true  = gone (entry-of M) refl
        where
        gone : (d : Maybe Nat) → entry-of M ≡ d → Shows (forget-all d W) (Scan.replaced-if true d (without n ws))
        gone nothing  h = subst (Shows W) (sym (has-none n T all ws M (Stands.there stand) B e h)) H
        gone (just j) h = subst (Shows (forget-all (just j) W)) (sym (beyond-enough n j ws (only-its n j T all ws M (Stands.there stand) B e h))) (shows-beyond j W ws H)
      go : (r : Done A) (u : Told A) → Pools-same s b r u → Follow s b (on-look i (path n) (just M) W r) (Scan.after-lookup ws i n (just (M , Ms)) u)
      go ((o , grouped N F′) , L′) (o′ , Q) K@(_ , (t′ , (_ , Y′))) =
        with-wishes-too K (subst (λ y → Shows (replaced-if {A} (i < Named.fresh-id N) (entry-of M) (path n) W) (Scan.replaced-if (i < y) (entry-of M) (without n ws))) (same-next Y′) (told-wishes (i < Named.fresh-id N)))

  release-same : (n : Nat) → Follow s b (by-wish (release n) (heeding PF W) L) (Scan.step (release n) (wishing ws P))
  release-same n = by (taken called n all) (taken-is s b x i T all t stand n) (each-same s b (release n) PF L t P Z Y) (found-asking s b x i n all (Same.wise Y)) (found-named n all) (found-bound n ws all B)
    where
    Goal : Maybe (Member A) → Found → Set
    Goal g r = Follow s b (on-leave (path n) g W (on-release s b x i m (path n) T F g L)) (Scan.on-leave ws s b x i n all r)
    by : (r : Found) → Taken s b x i T all t stand n r → Pools-same s b (on-release s b x i m (path n) T F (find T (path n)) L) (Shared.on-release s b x i all r)
       → Before.Asks s b x i r → Is-named n r → Bound-found ws r → Goal (find T (path n)) r
    by nothing (e , _) K _ _ _ = subst (λ g → Goal g nothing) (sym e) (with-wishes-too (subst (λ g → Pools-same s b (on-release s b x i m (path n) T F g L) (Shared.on-release s b x i all nothing)) e K) H)
    by (just (M@(member (tagged (live n₀ q S) nothing) f) , Ms)) (e , _) K Q c B′ = subst (λ g → Goal g (just (M , Ms))) (sym e)
      (with-wishes-too (subst (λ g → Pools-same s b (on-release s b x i m (path n) T F g L) (Shared.on-release s b x i all (just (M , Ms)))) e K) (forgotten n T all W ws M (Stands.there stand) B e H))
    by (just (M@(member (tagged (live n₀ q S) (just j)) f) , Ms)) (e , _) K Q c B′ = subst (λ g → Goal g (just (M , Ms))) (sym e)
      (go (subst (λ g → Pools-same s b (on-release s b x i m (path n) T F g L) (Shared.on-release s b x i all (just (M , Ms)))) e K))
      where
      go : Pools-same s b (on-release s b x i m (path n) T F (just M) L) (released , commons s b x i Ms) → Goal (just M) (just (M , Ms))
      go (_ , (t′ , (Z′ , Y′))) = settle-same s b x i _ (drop (path n) T) (leave f (path n) F) (one-less (just j) L) t′ Ms (forget j (path n) W) (without n ws) j Z′ Y′
        (rest-bound n ws M Ms c B′) (forgotten n T all W ws M (Stands.there stand) B e H) q S f (contents Ms (fst (Asking.alike Q)) (fst (Asking.kin Q))) released
        where
        contents : (Us : List (Member A)) → All (Alike-ones M) Us → All (Akin M) Us → All (Content j q S f) Us
        contents []       _        _        = tt
        contents (U ∷ Us) (a , as) (k , ks) = its-content n₀ q S j f U a k , contents Us as ks

  clear-same : (n : Nat) (bs : List Bool) → Follow s b (by-wish (clear n bs) (heeding PF W) L) (Scan.step (clear n bs) (wishing ws P))
  clear-same n bs = by (taken called n all) (taken-is s b x i T all t stand n) (taken-same s b n all (Same.wise Y)) (found-asking s b x i n all (Same.wise Y)) (found-named n all) (found-bound n ws all B)
    where
    Goal : Maybe (Member A) → Found → Set
    Goal g r = Follow s b (on-wish (path n) bs g PF L W) (Scan.on-wish ws s b x i bs all r)
    -- The one that was found comes to the front of the list.
    in-front : (M : Member A) (Ms : List (Member A)) → Taken s b x i T all t stand n (just (M , Ms)) → Same-bare all (just (M , Ms)) → Asking s b x i M Ms → Same s b (named s b x i m T) t (commons s b x i (M ∷ Ms))
    in-front M Ms (e , (K , (th , un))) h Q = same ((refl , refl , refl , refl) , trans (fst (snd (Same.beside Y))) (trans (sym (ones all)) (trans (Part.sum-is K (λ _ → 1)) (cong suc (ones Ms)))) , front-stands x n T all M Ms stand e K th un)
      (reorder (bare all) (Member.session M) (bare Ms) t h (Same.rows Y)) (asking-sound s b x i M Ms Q)
    by : (r : Found) → Taken s b x i T all t stand n r → Same-bare all r → Before.Asks s b x i r → Is-named n r → Bound-found ws r → Goal (find T (path n)) r
    by nothing (e , _) _ _ _ _ = subst (λ g → Goal g nothing) (sym e) (refl , matched t Z Y H)
    by (just (M@(member (tagged (live n₀ q S) nothing) f) , Ms)) X@(e , _) h Q _ _ = subst (λ g → Goal g (just (M , Ms))) (sym e) (refl , matched t Z (in-front M Ms X h Q) H)
    by (just (M@(member (tagged (live n₀ q S) (just j)) f) , Ms)) X@(e , _) h Q c B′ = subst (λ g → Goal g (just (M , Ms))) (sym e)
      (subst (λ y → Follow s b (settle cleared j q S f PF L (remember j (path n) bs (forget j (path n) W))) (cleared , Scan.settle (wish y j bs ∷ without y ws) j (commons s b x i (M ∷ Ms)))) (==-reads n n₀ c)
        (settle-same s b x i m T F L t (M ∷ Ms) (remember j (path n) bs (forget j (path n) W)) (wish n j bs ∷ without n ws) j Z (in-front M Ms X h Q) now-bound
          (shows-remember n j bs (forget j (path n) W) (without n ws) (all-map (λ w → snd) (without n ws) (CA33L.Bound.unless-all (λ w → n == Wish.who w) ws (Bound.held B))) (forgotten n T all W ws M (Stands.there stand) B e H)) q S f ((λ _ → refl) , contents Ms (fst (Asking.alike Q)) (fst (Asking.kin Q))) cleared))
      where
      contents : (Us : List (Member A)) → All (Alike-ones M) Us → All (Akin M) Us → All (Content j q S f) Us
      contents []       _        _        = tt
      contents (U ∷ Us) (a , as) (k , ks) = its-content n₀ q S j f U a k , contents Us as ks
      rest = rest-bound n ws M Ms c B′
      now-bound : Bound (wish n j bs ∷ without n ws) (M ∷ Ms)
      now-bound = CA33L.Bound.bound (inl (sym (==-reads n n₀ c) , refl) , all-map (λ _ → inr) (without n ws) (Bound.held rest))
        (all-map (λ w → snd) (without n ws) (CA33L.Bound.unless-all (λ w → n == Wish.who w) ws (Bound.held B)) , Bound.apart rest)

command-same : (s b : Nat) (c : Command A) (V : Heeding A) (L : Ledger) (Q : Wishing A) → Matched s b V L Q → Fine-state s b Q → Follow s b (by-wish c V L) (Scan.step c Q)
command-same s b c (heeding (grouped (named s′ b′ x i m T) F) W) L (wishing ws (commons s″ b″ x′ i′ all)) (matched t Z Y H) K = by (fst (Same.beside Y)) (CA30K.Charge.Kept.limits (Sound.as-one (Fine-state.pool-sound K)))
  where
  by : (s′ ≡ s″) × (b′ ≡ b″) × (x ≡ x′) × (i ≡ i′) → (s″ ≡ s) × (b″ ≡ b) → Follow s b (by-wish c (heeding (grouped (named s′ b′ x i m T) F) W) L) (Scan.step c (wishing ws (commons s″ b″ x′ i′ all)))
  by (refl , refl , refl , refl) (refl , refl) = each-one c
    where
    each-one : (c : Command _) → Follow s b (by-wish c (heeding (grouped (named s′ b′ x i m T) F) W) L) (Scan.step c (wishing ws (commons s″ b″ x′ i′ all)))
    each-one (open-new q)  = open-same s b x i m T F L t all W ws Z Y (Fine-state.all-bound K) H q
    each-one (fork n)     = fork-same s b x i m T F L t all W ws Z Y (Fine-state.all-bound K) H n
    each-one (lookup n k) = lookup-same s b x i m T F L t all W ws Z Y (Fine-state.all-bound K) H n k
    each-one (release n)  = release-same s b x i m T F L t all W ws Z Y (Fine-state.all-bound K) H n
    each-one (clear n bs) = clear-same s b x i m T F L t all W ws Z Y (Fine-state.all-bound K) H n bs

------------------------------------------------------------------------
-- 4. Any history

onward-is : (next : Heeding A → Ledger → List (Said A)) (r : Said A) → onward next r ≡ r ∷ next (snd (fst r)) (snd r)
onward-is next ((o , heeding (grouped P F) W) , L) = trans (numbers P L) (trans (groups F) (asked-too W))
  where
  asked-too : (W : Wishes) → with-asks next o (grouped P F) W L ≡ ((o , heeding (grouped P F) W) , L) ∷ next (heeding (grouped P F) W) L
  asked-too leaf         = refl
  asked-too (node _ _ _) = refl
  groups : (F : Index Group) → with-families next o P F W L ≡ with-asks next o (grouped P F) W L
  groups leaf         = refl
  groups (node _ _ _) = refl
  numbers : (P : Named _) (L : Ledger) → with-numbers next o P F W L ≡ with-families next o P F W L
  numbers (named s b x i zero T)    (ledger R zero)    = refl
  numbers (named s b x i zero T)    (ledger R (suc c)) = refl
  numbers (named s b x i (suc m) T) (ledger R zero)    = refl
  numbers (named s b x i (suc m) T) (ledger R (suc c)) = refl

-- Two histories of one length, command by command. What CA33L knows of its state goes along.
Along : (s b : Nat) → List (Said A) → List (Outcome A × Wishing A) → Set
Along s b []       []       = ⊤
Along s b []       (_ ∷ _)  = ⊥
Along s b (_ ∷ _)  []       = ⊥
Along s b (r ∷ rs) (u ∷ us) = (Follow s b r u × Fine-state s b (snd u)) × Along s b rs us

side-by-side : (s b : Nat) (cs : List (Command A)) (V : Heeding A) (L : Ledger) (Q : Wishing A) → Matched s b V L Q → Fine-state s b Q → Along s b (wished cs V L) (Scan.steps cs Q)
side-by-side s b []       V L Q Z K = tt
side-by-side s b (c ∷ cs) V L Q Z K = subst (λ rs → Along s b rs (Scan.steps (c ∷ cs) Q)) (sym (onward-is (wished cs) (by-wish c V L)))
  (subst (Along s b (by-wish c V L ∷ wished cs (snd (fst (by-wish c V L))) (snd (by-wish c V L)))) (sym (with-same (Wishing.wishes (snd (Scan.step c Q))) _))
    ((now , fine) , side-by-side s b cs (snd (fst (by-wish c V L))) (snd (by-wish c V L)) (snd (Scan.step c Q)) (snd now) fine))
  where
  now  = command-same s b c V L Q Z K
  fine = fst (step-sound s b c Q K)

private
  read : (s b : Nat) {X : Set} (f : Said A → X) (g : Outcome A × Wishing A → X) → ((r : Said A) (u : Outcome A × Wishing A) → Follow s b r u → f r ≡ g u) → (rs : List (Said A)) (us : List (Outcome A × Wishing A)) → Along s b rs us → map f rs ≡ map g us
  read s b f g h []       []       _              = refl
  read s b f g h (r ∷ rs) (u ∷ us) ((k , _) , ks) = two _∷_ (h r u k) (read s b f g h rs us ks)

  every : (s b : Nat) {X : Said A → Set} → ((r : Said A) (u : Outcome A × Wishing A) → Follow s b r u → Fine-state s b (snd u) → X r) → (rs : List (Said A)) (us : List (Outcome A × Wishing A)) → Along s b rs us → All X rs
  every s b h []       []       _              = tt
  every s b h (r ∷ rs) (u ∷ us) ((k , w) , ks) = h r u k w , every s b h rs us ks

  charge-is : (s b : Nat) (r : Said A) (u : Outcome A × Wishing A) → Follow s b r u → Ledger.charged (snd r) ≡ charge (bare (Commons.members (Wishing.pool (snd u))))
  charge-is s b r u (_ , matched t Z Y _) = trans (Rows-alike.amount-same (Linked.alike-rows Z)) (total-is-charge (bare (Commons.members (Wishing.pool (snd u)))) t (Same.rows Y))

at-first : (s b : Nat) → Matched {A} s b (nobody-asks s b) no-entries (no-wishes s b)
at-first {A} s b = matched no-rows (linked (none-fit {A}) (λ n _ → refl) (alike (λ j → refl) refl)) (same ((refl , refl , refl , refl) , refl , empty-stands) CA31K.Rows.nothing-yet (Before.none-sound s b)) shows-none

-- A fact about each two states that belong together
Beside-each : (s b : Nat) → (Said A → Outcome A × Wishing A → Set) → List (Said A) → List (Outcome A × Wishing A) → Set
Beside-each s b X []       []       = ⊤
Beside-each s b X []       (_ ∷ _)  = ⊥
Beside-each s b X (_ ∷ _)  []       = ⊥
Beside-each s b X (r ∷ rs) (u ∷ us) = X r u × Beside-each s b X rs us

from-along : (s b : Nat) {X : Said A → Outcome A × Wishing A → Set} → ((r : Said A) (u : Outcome A × Wishing A) → Follow s b r u → Fine-state s b (snd u) → X r u) → (rs : List (Said A)) (us : List (Outcome A × Wishing A)) → Along s b rs us → Beside-each s b X rs us
from-along s b h []       []       _              = tt
from-along s b h (r ∷ rs) (u ∷ us) ((k , w) , ks) = h r u k w , from-along s b h rs us ks

module _ {A : Set} (s b : Nat) (cs : List (Command A)) where

  private
    R : List (Said A)
    R = wished cs (nobody-asks s b) no-entries
    H : List (Outcome A × Wishing A)
    H = Scan.steps cs (no-wishes s b)

  alongside : Along s b R H
  alongside = side-by-side s b cs (nobody-asks s b) no-entries (no-wishes s b) (at-first s b) (fine-none s b)

  told-same : map (λ r → fst (fst r)) R ≡ map fst H
  told-same = read s b _ _ (λ r u h → fst h) R H alongside

  charge-same : map (λ r → Ledger.charged (snd r)) R ≡ map (λ u → charge (bare (Commons.members (Wishing.pool (snd u))))) H
  charge-same = read s b _ _ (charge-is s b) R H alongside

  charge-within : All (λ r → Ledger.charged (snd r) ≤ b) R
  charge-within = every s b (λ r u h w → subst (_≤ b) (sym (charge-is s b r u h)) (Kept.enough (Sound.as-one (Fine-state.pool-sound w)))) R H alongside

  -- What is remembered: as many wishes as in the list, so no more than there are sessions
  wishes-few : All (λ r → all-wishes (Heeding.wishes (snd (fst r))) ≤ Named.count (Grouped.pool (Heeding.state (snd (fst r))))) R
  wishes-few = every s b (λ r u h w → by (Heeding.state (snd (fst r))) (Wishing.pool (snd u)) (snd h) w) R H alongside
    where
    by : {L : Ledger} {W : Wishes} {ws : List Wish} (P : Grouped A) (Q : Commons A) → Matched s b (heeding P W) L (wishing ws Q) → Fine-state s b (wishing ws Q) → all-wishes W ≤ Named.count (Grouped.pool P)
    by {ws = ws} (grouped (named _ _ _ _ _ _) _) (commons _ _ _ _ all) (matched _ _ Y K) w = subst₂ _≤_ (sym (Shows.all-same K)) (sym (fst (snd (Same.beside Y)))) (few-wishes ws all (Fine-state.all-bound w))
      where
      subst₂ : {X Y : Set} (P : X → Y → Set) {a a′ : X} {b b′ : Y} → a ≡ a′ → b ≡ b′ → P a b → P a′ b′
      subst₂ P refl refl h = h

  as-in-CA31L : (b′ : Nat) → map (λ r → seen (fst (fst r))) R ≡ Before.seen-in cs (none-yet s b′)
  as-in-CA31L b′ = trans (read s b _ _ (λ r u h → cong seen (fst h)) R H alongside) (Wise.as-in-CA31L s b b′ cs)
