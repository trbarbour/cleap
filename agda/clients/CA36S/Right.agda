{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36S, the theorems.
--
-- * After any answer the parts are again parts of all members. Each is apart from the others, and has the numbers of a fresh reading.
-- * So the limits from the parts are exactly CA36D's limits by region at the same state, after any solve.
-- * The states are CA35S's own, and the credit may come in any parts.

module CA36S.Right where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (Var)
open import CA15C.Finite using (size)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (everyone)
open import CA30R.Ledger using (Ledger ; pair-solved)
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31E.Resume using (meets)
open import CA31E.Splits using (sum)
open import CA31R.Splits using (onward-ledger)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA32P.Escape using (Order ; other-orders)
open import CA33F.Tail using (Known ; ledger ; Asked ; plain ; wanted ; question ; worth ; bounds-of ; in-round ; one-then-tail)
open import CA34H.Cliques using (apart ; names)
open import CA35K.Paid using (ledger-given)
open import CA35K.Record using (store)
open import CA35S.Probes using (Look ; told ; probe)
open import CA35S.Triples using (look-for)
open import CA36D.Client using (narrowed-by)
open import CA36D.Regions
open import CA36D.Resumed using (in-any-parts)
open import CA36S.Client
open import CA36S.Kept
open import CA36S.Mixed
open import CA36S.Writes

private variable
  n : Nat

------------------------------------------------------------------------
-- 1. One answer

-- `u` is `t` with an answer to this question. A triple may be stored under any orders of its members.
Answer-to : Question n → Ledger n → Ledger n → Set
Answer-to {n} (pair a b)         t u = Σ Nat λ v → u ≡ pair-solved t a b v
Answer-to {n} q@(triple a b c) t u = Σ Nat λ v → Σ (List (Order n)) λ os → (u ≡ store t v os) × ((ms : List (Var n)) → has-all ms q ≡ false → Elsewhere ms os)

module _ (which : {m : Nat} → Choice m) (ns : Family Nat n) where

  mixed-still : {t u : Ledger n} → Still t u → {xs ys zs : List (Var n)} → Mixed t xs ys zs → Mixed u xs ys zs
  mixed-still {t} {u} h = go
    where
    from-still : (i : Var n) (g : List (Var n)) → from-all t i g ≡ true → from-all u i g ≡ true
    from-still i []      e = refl
    from-still i (m ∷ g) e = let a , b = both-yes _ _ e in trans (cong (λ d → choose d (from-all u i g) false) (h m i a)) (from-still i g b)
    go : {xs ys zs : List (Var n)} → Mixed t xs ys zs → Mixed u xs ys zs
    go none        = none
    go (left {i} {ys = ys} e m)  = left (from-still i ys e) (go m)
    go (right {i} {xs = xs} e m) = right (from-still i xs e) (go m)

  again-right : (u : Ledger n) (q : Question n) (ms : List (Var n)) → Parts which ns u ms (again which ns u q ms)
  again-right u (pair a b)     ms = by (apart u a b)
    where
    by : (d : Bool) → Parts which ns u ms (choose d (split which ns u ms) (part-of which ns u ms ∷ []))
    by true  = cut-right which ns u (regions-of u ms) ms
    by false = part-right which ns u ms
  again-right u (triple _ _ _) ms = part-right which ns u ms

  -- If an answer changes nothing for lists without its members, renewing the others is enough.
  renew-right : {t u : Ledger n} (q : Question n) → Still t u → ((ms : List (Var n)) → has-all ms q ≡ false → On t u ms) →
                {ms : List (Var n)} {ps : List (Part n)} → Parts which ns t ms ps → Parts which ns u ms (renew which ns u q ps)
  renew-right {t} {u} q h o none = none
  renew-right {t} {u} q h o (one {xs} {k = k} {ps} m e p) = by (has-all xs q) refl
    where
    rest = renew-right q h o p
    by : (d : Bool) → has-all xs q ≡ d → Parts which ns u _ (choose d (again which ns u q xs ++ renew which ns u q ps) (held xs k ∷ renew which ns u q ps))
    by true  _ = parts-both which ns u (mixed-still h m) (again-right u q xs) rest
    by false d = one (mixed-still h m) (trans e (sym (tally-same (o xs d) which ns))) rest

  -- The parts of all members are again right after an answer, whatever it says.
  answered-right : {t u : Ledger n} (q : Question n) → Answer-to q t u → {ps : List (Part n)} →
                   Parts which ns t (names (everyone n)) ps → Parts which ns u (names (everyone n)) (answered which ns t u q ps)
  answered-right {t} q@(pair a b) (v , refl) {ps} p = by (apart t a b) (apart t b a) refl refl
    where
    u = pair-solved t a b v
    by : (d e : Bool) → apart t a b ≡ d → apart t b a ≡ e → Parts which ns u _ (choose (choose d true e) (all-parts which ns u) (renew which ns u q ps))
    by true  _     _ _ = cut-right which ns u (regions-of u (names (everyone n))) (names (everyone n))
    by false true  _ _ = cut-right which ns u (regions-of u (names (everyone n))) (names (everyone n))
    by false false d e = renew-right q (pair-still t a b v d e) (pair-elsewhere t a b v) p
  answered-right {t} q@(triple a b c) (v , os , refl , h) p = renew-right q (store-still t v os) (λ ms d → store-elsewhere t v os ms (h ms d)) p

------------------------------------------------------------------------
-- 2. The client

module _ (which : {m : Nat} → Choice m) (group : Nat) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where
  open Watching which group meet number xs ns steps period
  private
    asks    = worth ns
    limited = bounds-of which group ns
    rounds  = in-round which group ns
    latest  = one-then-tail which group ns

  learn-answers : (t : Known n) (q : Asked n) → Answer-to (question q) (ledger t) (ledger (learn t q))
  learn-answers t (plain (pair a b))     = _ , refl
  learn-answers t (plain (triple a b c)) = _ , ((a , b , c) ∷ []) , refl , λ ms h → h , tt
  learn-answers t (wanted _ _ a b c)     = _ , ((a , b , c) ∷ []) , refl , λ ms h → h , tt

  keep-answers : (t : Known n) (q : Asked n) → Answer-to (question q) (ledger t) (ledger (keep t q))
  keep-answers t (plain (pair a b))     = _ , refl
  keep-answers t (plain (triple a b c)) = _ , ((a , b , c) ∷ other-orders a b c) , refl , λ ms h → all-orders-elsewhere ms a b c h
  keep-answers t q@(wanted _ _ a b c)   = learn-answers t q

  -- What one solve does: a question is paid and its answer is in the ledger, or nothing is asked any more.
  data One (s : State) (r : State × Nat) : Set where
    paid-one : (q : Asked n) → snd r ≡ 0 → paid (fst r) ≡ q ∷ paid s → Answer-to (question q) (its-ledger s) (its-ledger (fst r)) → ((a : Nat) → spend (suc a) s ≡ spend a (fst r)) → One s r
    ended    : snd r ≡ 1 → its-ledger (fst r) ≡ its-ledger s → ((a : Nat) → spend (suc a) s ≡ (fst r , suc a)) → One s r

  one-solve : (s : State) → One s (spend 1 s)
  one-solve (state (waiting t k d q qs rs u o) p b m ps) =
    paid-one q refl refl (subst (λ l → Answer-to (question q) (ledger t) (ledger l)) (sym (onward-ledger asks limited rounds latest period learn rs qs (learn t q) k d u)) (learn-answers t q)) (λ a → refl)
  one-solve (state (done t k) p b m ps) = by b (meets k) (λ a → refl)
    where
    S : Nat → State
    S b = state (done t k) p b m ps
    looked : (b : Nat) (l : Look asks _ _ t) → ((a : Nat) → spend (suc a) (S (suc b)) ≡ probed-with a t k p b m ps l) → One (S (suc b)) (probed-with 0 t k p b m ps l)
    looked b (told _)       e = ended refl refl e
    looked b (probe q _ p′) e = paid-one q refl refl (subst (λ l → Answer-to (question q) (ledger t) (ledger l)) (sym (ledger-given asks limited rounds latest period learn keep (keep t q) (done t k))) (keep-answers t q)) e
    by : (b : Nat) (d : Bool) → ((a : Nat) → spend (suc a) (S b) ≡ probes a t k p b m ps d) → One (S b) (probes 0 t k p b m ps d)
    by b       true  e = ended refl refl e
    by zero    false e = ended refl refl e
    by (suc b) false e = looked b (look-for ns t p) e

  ----------------------------------------------------------------------
  -- 3. The parts stay right.

  Well : Watched → Set
  Well (watched s ps) = Parts which ns (its-ledger s) (names (everyone n)) ps

  watch-well : (a : Nat) (w : Watched) → Well w → Well (fst (watch a w))
  watch-well zero    w              h = h
  watch-well (suc a) (watched s ps) h = by (spend 1 s) (one-solve s)
    where
    by : (r : State × Nat) → One s r → Well (fst (after a s ps r))
    by (new , _) (paid-one q refl p g _) = watch-well a (watched new (newest s new (paid new) ps))
      (subst (λ qs → Parts which ns (its-ledger new) (names (everyone n)) (newest s new qs ps)) (sym p) (answered-right which ns (question q) g h))
    by (new , _) (ended refl e _)        = subst (λ l → Parts which ns l (names (everyone n)) ps) (sym e) h

  begin-well : (zs : Hints n) (b : Nat) → Well (begin-watched zs b)
  begin-well zs b = cut-right which ns (its-ledger (opening zs b)) (regions-of (its-ledger (opening zs b)) (names (everyone n))) (names (everyone n))

  -- The state is CA35S's, and so is what is left of the credit.
  watch-state : (a : Nat) (w : Watched) → (its-state (fst (watch a w)) , snd (watch a w)) ≡ spend a (its-state w)
  watch-state zero    (watched s ps) = refl
  watch-state (suc a) (watched s ps) = by (spend 1 s) (one-solve s)
    where
    by : (r : State × Nat) → One s r → (its-state (fst (after a s ps r)) , snd (after a s ps r)) ≡ spend (suc a) s
    by (new , _) (paid-one q refl p g e) = trans (watch-state a (watched new (newest s new (paid new) ps))) (sym (e a))
    by (new , _) (ended refl _ e)        = sym (e a)

  -- What is read from right parts is what CA36D reads from the ledger.
  well-limits : (w : Watched) → Well w → part-limits w ≡ regional (its-state w)
  well-limits (watched s ps) h = trans (cong (λ r → choose (meets k) k (narrowed r k)) (parts-total which ns (its-ledger s) h)) (cong (choose (meets k) k) (counted (regions (its-ledger s))))
    where
    k = limits s
    counted : (gs : List (List (Var n))) → narrowed (size gs , all-in which ns (its-ledger s) gs) k ≡ narrowed-by which ns (its-ledger s) gs k
    counted []           = refl
    counted (_ ∷ [])     = refl
    counted (_ ∷ _ ∷ _) = refl

  private
    -- For any state, so that Agda needn't compare what the clients do
    at-state : (w : Watched) (s : State) → its-state w ≡ s → Well w → part-limits w ≡ regional s
    at-state w s refl h = well-limits w h

    both-limits : (v w : Watched) → its-state v ≡ its-state w → Well v → Well w → part-limits v ≡ part-limits w
    both-limits v w e h k = trans (at-state v (its-state w) e h) (sym (well-limits w k))

    after-both : {w : Watched × Nat} {r : State × Nat} → (its-state (fst w) , snd w) ≡ r → (its-state (fst w) ≡ fst r) × (snd w ≡ snd r)
    after-both refl = refl , refl

  -- So after so many solves the parts give the same as a fresh reading of CA35S's state.
  agrees : (zs : Hints n) (b a : Nat) → part-limits (fst (watch a (begin-watched zs b))) ≡ regional (fst (spend a (opening zs b)))
  agrees zs b a = at-state (fst (watch a (begin-watched zs b))) (fst (spend a (opening zs b))) (fst (after-both {watch a (begin-watched zs b)} (watch-state a (begin-watched zs b)))) (watch-well a (begin-watched zs b) (begin-well zs b))

  -- And so they do for a credit in parts, which gives the same as the whole credit at once.
  private
    state-of : Watched × Nat → State × Nat
    state-of (w , rest) = its-state w , rest

  all-well : (as : List Nat) (w : Watched × Nat) → Well (fst w) → Well (fst (watch-all as w))
  all-well []       w          h = h
  all-well (a ∷ as) (w , rest) h = all-well as (watch (rest + a) w) (watch-well (rest + a) w h)

  all-state : (as : List Nat) (w : Watched × Nat) → state-of (watch-all as w) ≡ spend-all as (state-of w)
  all-state []       w          = refl
  all-state (a ∷ as) (w , rest) = trans (all-state as (watch (rest + a) w)) (cong (spend-all as) (watch-state (rest + a) w))

  in-parts : (zs : Hints n) (b : Nat) (as : List Nat) →
             (part-limits (fst (watch-all as (begin-watched zs b , 0))) ≡ part-limits (fst (watch (sum as) (begin-watched zs b)))) × (snd (watch-all as (begin-watched zs b , 0)) ≡ snd (watch (sum as) (begin-watched zs b)))
  in-parts zs b as = both-limits (fst (watch-all as (w , 0))) (fst (watch (sum as) w)) (fst both-ways) (all-well as (w , 0) (begin-well zs b)) (watch-well (sum as) w (begin-well zs b)) , snd both-ways
    where
    w = begin-watched zs b
    both-ways : (its-state (fst (watch-all as (w , 0))) ≡ its-state (fst (watch (sum as) w))) × (snd (watch-all as (w , 0)) ≡ snd (watch (sum as) w))
    both-ways = after-both {watch-all as (w , 0)} (trans (all-state as (w , 0)) (trans (in-any-parts which group meet number xs ns steps period b zs as) (sym (watch-state (sum as) w))))
