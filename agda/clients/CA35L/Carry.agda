{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35L, the part that runs: CA33S's pool, but a wish outlives its version. In CA33S and
-- CA34L all wishes about a version end when a sibling's lookup replaces it by a longer one. Here
-- they are asked again for the longer one, in their sessions' names, right after that lookup.
-- The session that looks up uses its index, so its own wish ends, as before.
--
-- Nothing else is new: a wish is asked again by CA33S's own `clear`, so a history of this pool
-- is a history of CA33S's for a longer list of commands. While the asker of the lookup, or of
-- the command to come, has the version and no wish, such a clear gives nothing back.
--
-- A way is noted down for an index (`CA35L.Noted`), which takes one walk. There are two times
-- for it:
--   at-once     when it is asked, and again for each longer index
--   when-asked  only when all other sessions with the version have wished, so that the parts
--               are compared. Then all ways about the version are noted, and the version is
--               marked, so that none of them is noted twice for one index.
-- No proof is here.
module CA35L.Carry where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _==_)
open import CA14C.Program using (map)
open import CA27G.Index using (Session ; session)
open import CA28Q.Bounded using (Bounded)
open import CA30K.Pool using (live ; tagged ; Command ; open-new ; fork ; lookup ; release ; clear)
open import CA31L.Common using (Member ; member ; entry-of)
open import CA32K.Laws using (back)
open import CA33S.Wished
open import CA34L.Tidy using (walk-in)
open import CA35L.Noted using (noted)

private variable
  A E : Set

------------------------------------------------------------------------
-- 1. Ways

note-in : {m : Nat} → Session A m → List Bool → List Bool
note-in {m = m} (session _ _ fs t) bs = noted m fs t bs

note-for : Member A → List Bool → List Bool
note-for (member (tagged (live _ _ S) _) _) bs = note-in (Bounded.index S) bs

data When : Set where
  at-once when-asked : When

------------------------------------------------------------------------
-- 2. Wishes that are asked again

-- What a map holds, each with the name that its path stands for
listed : Index E → List (Nat × E)
listed {E} T = go (λ p → p) T []
  where
  here : Maybe E → Nat → List (Nat × E) → List (Nat × E)
  here nothing  n z = z
  here (just e) n z = (n , e) ∷ z
  go : (Path → Path) → Index E → List (Nat × E) → List (Nat × E)
  go to leaf         z = z
  go to (node l x r) z = here x (back (to [])) (go (λ p → to (false ∷ p)) l (go (λ p → to (true ∷ p)) r z))

-- The wishes about version j, but for that of the session with this path
others : Nat → Path → Wishes → List (Nat × List Bool)
others j p W = listed (drop p (Asks.parts (asks-of j W)))

-- With `true` they are noted for the index of M. With `false` they are left as they are, and a
-- compiled program doesn't keep the index for them.
again : Bool → Member A → List (Nat × List Bool) → List (Command A)
again b     M []              = []
again true  M ((n , bs) ∷ ws) = clear n (note-for M bs) ∷ again true M ws
again false M ((n , bs) ∷ ws) = clear n bs ∷ again false M ws

-- Nobody is told what these say.
quietly : List (Command A) → Heeding A → Ledger → Heeding A × Ledger
quietly []       V L = V , L
quietly (c ∷ cs) V L = go (by-wish c V L)
  where
  go : Said _ → Heeding _ × Ledger
  go ((_ , V′) , L′) = quietly cs V′ L′

------------------------------------------------------------------------
-- 3. Before a command, and after it

-- The versions whose wishes are all noted for the index as it is now
Marks : Set
Marks = Index ⊤

marked : Nat → Marks → Bool
marked j K = is-there (find K (path j))
  where
  is-there : Maybe ⊤ → Bool
  is-there nothing  = false
  is-there (just _) = true

record Plan (A : Set) : Set where
  constructor plan
  field
    before : List (Command A)
    own    : Command A
    marks  : Marks

-- Has everybody else with version j wished?
all-others : Nat → Path → Wishes → Ledger → Bool
all-others j p W L = go (asks-of j W)
  where
  less : Nat → Maybe (List Bool) → Nat
  less c nothing  = c
  less c (just _) = c - 1
  go : Asks → Bool
  go (asks c P) = holders-by j L == suc (less c (find P p))

module _ {A : Set} where

  on-demand : (is-marked all-asked : Bool) → (version : Nat) → Path → Member A → (as-it-is as-noted : Command A) → Wishes → Marks → Plan A
  on-demand true  _     j p M c c′ W K = plan [] c′ K
  on-demand false true  j p M c c′ W K = plan (again true M (others j p W)) c′ (put (path j) tt K)
  on-demand false false j p M c c′ W K = plan [] c K

  planned-for : When → Path → (as-it-is : Command A) → (Member A → Command A) → Maybe (Member A) → Heeding A → Marks → Ledger → Plan A
  planned-for w          p c g nothing                              V            K L = plan [] c K
  planned-for w          p c g (just (member (tagged S nothing) f))  V            K L = plan [] c K
  planned-for at-once    p c g (just M@(member (tagged S (just j)) f)) V             K L = plan [] (g M) K
  planned-for when-asked p c g (just M@(member (tagged S (just j)) f)) (heeding P W) K L = on-demand (marked j K) (all-others j p W L) j p M c (g M) W K

  who : Nat → Heeding A → Maybe (Member A)
  who n (heeding P _) = find (Named.sessions (Grouped.pool P)) (path n)

  planned : When → Command A → Heeding A → Marks → Ledger → Plan A
  planned w (clear n bs) V K L = planned-for w (path n) (clear n bs) (λ M → clear n (note-for M bs)) (who n V) V K L
  planned w (release n)  V K L = planned-for w (path n) (release n) (λ _ → release n) (who n V) V K L
  planned w (open-new q) V K L = plan [] (open-new q) K
  planned w (fork n)     V K L = plan [] (fork n) K
  planned w (lookup n k) V K L = plan [] (lookup n k) K

  noted-now : When → Bool
  noted-now at-once    = true
  noted-now when-asked = false

  -- The version was j, and is another one now: the wishes about j are asked again.
  if-replaced : When → Bool → (version : Nat) → Path → Member A → Wishes → List (Command A)
  if-replaced w true  j p M W = []
  if-replaced w false j p M W = again (noted-now w) M (others j p W)

  since : When → Path → (was is : Maybe (Member A)) → Wishes → List (Command A)
  since w p (just (member (tagged _ (just j)) _)) (just M@(member (tagged _ (just i)) _)) W = if-replaced w (i == j) j p M W
  since w p _                                     _                                       W = []

  -- `V` is from before the command, and `V′` is as the command left it.
  afterwards : When → Command A → (V V′ : Heeding A) → List (Command A)
  afterwards w (lookup n k) V V′ = since w (path n) (who n V) (who n V′) (Heeding.wishes V)
  afterwards w (open-new _) V V′ = []
  afterwards w (fork _)     V V′ = []
  afterwards w (release _)  V V′ = []
  afterwards w (clear _ _)  V V′ = []

  -- A version without wishes has no mark.
  unmarked : Maybe Nat → Wishes → Marks → Marks
  unmarked nothing  W K = K
  unmarked (just j) W K = go (asks-of j W)
    where
    go : Asks → Marks
    go (asks zero _)    = drop (path j) K
    go (asks (suc _) _) = K

  entry-by : Maybe (Member A) → Maybe Nat
  entry-by nothing  = nothing
  entry-by (just M) = entry-of M

  swept : Command A → (V V′ : Heeding A) → Marks → Marks
  swept (open-new _) V V′ K = K
  swept (fork _)     V V′ K = K
  swept (lookup n _) V V′ K = unmarked (entry-by (who n V)) (Heeding.wishes V′) K
  swept (release n)  V V′ K = unmarked (entry-by (who n V)) (Heeding.wishes V′) K
  swept (clear n _)  V V′ K = unmarked (entry-by (who n V)) (Heeding.wishes V′) K

------------------------------------------------------------------------
-- 4. The pool

  told-by : When → Command A → Heeding A → Marks → Said A → Said A × Marks
  told-by w c V K ((o , V₁) , L₁) = go (quietly (afterwards w c V V₁) V₁ L₁)
    where
    go : Heeding A × Ledger → Said A × Marks
    go (V₂ , L₂) = ((o , V₂) , L₂) , swept c V V₂ K

  carry-step : When → Command A → Heeding A → Marks → Ledger → Said A × Marks
  carry-step w c V K L = go (planned w c V K L)
    where
    go : Plan A → Said A × Marks
    go (plan bs c′ K′) = then (quietly bs V L)
      where
      then : Heeding A × Ledger → Said A × Marks
      then (V₀ , L₀) = told-by w c V K′ (by-wish c′ V₀ L₀)

  -- The marks are made up before the next command too.
  onward-marked : (Heeding A → Marks → Ledger → List (Said A)) → Said A × Marks → List (Said A)
  onward-marked next (r , leaf)           = onward (λ V L → next V leaf L) r
  onward-marked next (r , K@(node _ _ _)) = onward (λ V L → next V K L) r

  carry : When → List (Command A) → Heeding A → Marks → Ledger → List (Said A)
  carry w []       V K L = []
  carry w (c ∷ cs) V K L = onward-marked (carry w cs) (carry-step w c V K L)

  carried-pool : When → (slots budget : Nat) → List (Command A) → List (Said A)
  carried-pool w s b cs = carry w cs (nobody-asks s b) leaf no-entries

------------------------------------------------------------------------
-- 5. What the noting of ways costs: for each way that is noted, the places that its walk passes

  passed : Member A → List Bool → Nat
  passed (member (tagged (live _ _ S) _) _) bs = walk-in (Bounded.index S) bs

  each-passed : Member A → List (Nat × List Bool) → List Nat
  each-passed M ws = map (λ v → passed M (snd v)) ws

  -- Before a command. The last argument is the way of a clear.
  walks-before : When → Path → Maybe (Member A) → Heeding A → Marks → Ledger → List (List Bool) → List Nat
  walks-before w          p nothing                               V             K L own = []
  walks-before w          p (just (member (tagged _ nothing) _))  V             K L own = []
  walks-before at-once    p (just M@(member (tagged _ (just j)) _)) V             K L own = map (passed M) own
  walks-before when-asked p (just M@(member (tagged _ (just j)) _)) (heeding P W) K L own = by (marked j K) (all-others j p W L)
    where
    also : List Nat → List Nat
    also []       = map (passed M) own
    also (n ∷ ns) = n ∷ also ns
    by : Bool → Bool → List Nat
    by true  _     = map (passed M) own
    by false true  = also (each-passed M (others j p W))
    by false false = []

  walks-since : When → Path → (was is : Maybe (Member A)) → Wishes → List Nat
  walks-since at-once p (just (member (tagged _ (just j)) _)) (just M@(member (tagged _ (just i)) _)) W = by (i == j)
    where
    by : Bool → List Nat
    by true  = []
    by false = each-passed M (others j p W)
  walks-since _       p _                                     _                                       W = []

  -- `V′` is as the command left it.
  walks : When → Command A → (V V′ : Heeding A) → Marks → Ledger → List Nat
  walks w (open-new _) V V′ K L = []
  walks w (fork _)     V V′ K L = []
  walks w (clear n bs) V V′ K L = walks-before w (path n) (who n V) V K L (bs ∷ [])
  walks w (release n)  V V′ K L = walks-before w (path n) (who n V) V K L []
  walks w (lookup n _) V V′ K L = walks-since w (path n) (who n V) (who n V′) (Heeding.wishes V)
