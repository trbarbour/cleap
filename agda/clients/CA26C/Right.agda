{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26C, for the landed clients: CA19F, CA20F and CA23Q, on the tree of the query. The
-- first question makes a report, and the second one settles the status from it. A client that
-- can't keep its report makes it again; that is `asked-anew`.
module CA26C.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types
open import Link.Places using (Curried; apply)
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx; Var; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import CA15E.Prune using (Report; Skip; Told; not-known; walked; skipped; visits; Hinted; erase; nothing-known; status-known; all-ample; ample) renaming (it-is to told-is)
open import CA15E.Sound using (Each; owing) renaming (nodes to count)
open import CA18B.Hints using (size; key; hinted; items-tree; items; Item; unit; at)
open import CA18B.Justified using (covered-value; items-justified; erased)
open import CA19F.Program
open import CA19F.Package using (package; Offer; checked; ordinary; Route; hints-for; plain; route; route-for; tree; report-at)
open import CA19F.Right using (numeral-right; at-the-test)
open import CA20F.Support using (support; read)
open import CA20F.Enough using (InItem; support-reads; all-covered)
open import CA20F.Judge using (Verdict; it-is; unknown; Why; why; too-little-fuel; Priced; ends; all-end; says; judge)
open import CA20F.Right using (items-front)
open import CA20F.Use using (Evidence; none; all-draws; the-sum's; priced; report-with)
open import CA22L.Cost using (Once; distinct-once)
open import CA22L.Level using (all-say)
open import CA22L.Judge using (has-fuel)
open import CA22L.Right using (items-drawn)
open import CA24M.Settle using (Client; as-19F; as-20F; from-told; quick-of; whole-of; ask-quick-of; ask-of)
open import CA24M.Right using (outcome-of)
open import CA26C.Lists
open import CA26C.Visits
import CA26C.Partition as Partition

private variable
  Δ : Ctx

------------------------------------------------------------------------
-- 1. What each client gives its solver, and what it counts

solver-keys : Client → Point → List ID
solver-keys as-19F     P = keys-of P
solver-keys (as-20F _) P = support P

counted : Client → Point → Priced
counted as-19F     P = just (keys-of P)
counted (as-20F v) P = priced v P

-- CA19F's own test is CA20F's, with the solver's keys.
same-verdict : (ks : List ID) (k : Nat) {A : Set} (R : Report (size ks) A) → from-told (status-known (size ks) (key ks) k R) ≡ judge (just ks) R
same-verdict ks k {A} R = by (walked R) (all-ample (size ks) (key ks) k (skipped R)) (all-end (just ks) (skipped R)) (same-test (skipped R))
  where
  open import CA15E.Prune using (tells)
  same-test : (us : List (Skip (size ks) A)) → all-ample (size ks) (key ks) k us ≡ all-end (just ks) us
  same-test []       = refl
  same-test (u ∷ us) = cong (ends (just ks) u &&_) (same-test us)
  by : (w : Status) (a b : Bool) → a ≡ b → from-told (tells w a) ≡ says {size ks} {A} w b too-little-fuel
  by cut       a     _ refl = refl
  by exhausted true  _ refl = refl
  by exhausted false _ refl = refl

------------------------------------------------------------------------
-- 2. The visits of a client

module _ (k m : Nat) (c : Client) where

  private
    module At (t : Nat) (P : Point) = Partition.Asked (size (solver-keys c P)) (key (solver-keys c P)) k m
      (hinted (Point.sum P) t (Point.numbers P) (Point.after P) (solver-keys c P)) (counted c P)

    R-of : (t : Nat) (P : Point) → Report (size (solver-keys c P)) (Nat × Nat)
    R-of t P = report-with k m (solver-keys c P) t P

  -- The first question, the second one from the same report, and both without it
  firsts seconds asked-anew : Route → Tree (Nat × Nat) → List Address
  firsts (hints-for t P) T = At.first-visits t P
  firsts plain           T = visited m [] T
  seconds (hints-for t P) T = At.second-visits t P
  seconds plain           T = []
  asked-anew r T = firsts r T ++ (firsts r T ++ seconds r T)

  private
    -- The verdict that the client tells is that of its report.
    told-by : (t : Nat) (P : Point) (T : Tree (Nat × Nat)) → snd (quick-of k m c (hints-for t P) T) ≡ judge (counted c P) (R-of t P)
    told-by t P T = by c
      where
      by : (c : Client) → snd (quick-of k m c (hints-for t P) T) ≡ judge (counted c P) (report-with k m (solver-keys c P) t P)
      by as-19F     = same-verdict (keys-of P) k (report-at k m t P)
      by (as-20F _) = refl

  -- 3. All skipped subtrees are covered, or none is. This is CA22L's theorem, here for either
  -- list of the solver.
  private
    Counts : Priced → Point → Set
    Counts nothing   P = ⊤
    Counts (just js) P = Once js × Each (InItem js (Point.numbers P)) (items (Point.sum P))

    counts : (P : Point) → Counts (counted c P) P
    counts P = by c
      where
      draws : Counts (just (keys-of P)) P
      draws = distinct-once (keysᴱ (Point.scope P) (Point.numbers P)) , each-in (items (Point.sum P))
        where
        each-in : (us : List (Item (Point.scope P))) → Each (InItem (keys-of P) (Point.numbers P)) us
        each-in []          = tt
        each-in (unit ∷ us) = tt , each-in us
        each-in (at x ∷ us) = covered-value (keys-of P) (Point.numbers P) (all-covered P) x , each-in us
      by : (c : Client) → Counts (counted c P) P
      by as-19F             = draws
      by (as-20F none)      = tt
      by (as-20F all-draws) = draws
      by (as-20F the-sum's) = distinct-once (read (Point.numbers P) (items (Point.sum P))) , support-reads P

  alike : (t : Nat) (P : Point) → Each (λ u → ends (counted c P) u ≡ has-fuel (counted c P) m) (skipped (R-of t P))
  alike t P = by (counted c P) (counts P)
    where
    ks = solver-keys c P
    γ  = Point.numbers P
    us = items (Point.sum P)
    by : (js : Priced) → Counts js P → Each (λ u → ends js u ≡ has-fuel js m) (skipped (R-of t P))
    by nothing   _          = always (skipped (R-of t P))
      where
      always : (us : List (Skip (size ks) (Nat × Nat))) → Each (λ u → false ≡ false) us
      always []       = tt
      always (_ ∷ us) = refl , always us
    by (just js) (once , h) = all-say (size ks) (key ks) k js once (at-most (size js) m) m
      (hinted (Point.sum P) t γ (Point.after P) ks) (items-tree γ ks (ret tt) (just t) us)
      (items-front γ ks (observePair (Point.after P)) (just t) us) (items-justified γ ks (ret tt) (just t) us) (items-drawn js ks γ (just t) us h) refl
      where open import CA15E.Prune using (at-most)

  -- So an unknown verdict has evidence for none.
  none-covered : (t : Nat) (P : Point) (y : Why) → judge (counted c P) (R-of t P) ≡ unknown y
               → (walked (R-of t P) ≡ exhausted) × Each (λ u → ends (counted c P) u ≡ false) (skipped (R-of t P))
  none-covered t P y e = by (walked R) (all-end js (skipped R)) refl e , go (has-fuel js m) refl
    where
    R  = R-of t P
    js = counted c P
    B = size (solver-keys c P)
    by : (w : Status) (b : Bool) → w ≡ w → says {B} {Nat × Nat} w b (why js) ≡ unknown y → w ≡ exhausted
    by cut       b     _ ()
    by exhausted b     _ e = refl
    to-false : (us : List (Skip B (Nat × Nat))) → has-fuel js m ≡ false → Each (λ u → ends js u ≡ has-fuel js m) us → Each (λ u → ends js u ≡ false) us
    to-false []       f _       = tt
    to-false (u ∷ us) f (p , h) = trans p f , to-false us f h
    passes : (us : List (Skip B (Nat × Nat))) → has-fuel js m ≡ true → Each (λ u → ends js u ≡ has-fuel js m) us → all-end js us ≡ true
    passes []       f _       = refl
    passes (u ∷ us) f (p , h) = trans (cong (_&& all-end js us) (trans p f)) (passes us f h)
    known-then : (w : Status) (b : Bool) → b ≡ true → says {B} {Nat × Nat} w b (why js) ≡ unknown y → ⊥
    known-then cut       b     _ ()
    known-then exhausted true  _ ()
    known-then exhausted false () _
    go : (b : Bool) → has-fuel js m ≡ b → Each (λ u → ends js u ≡ false) (skipped R)
    go true  f = ⊥-elim (known-then (walked R) (all-end js (skipped R)) (passes (skipped R) f (alike t P)) e)
    go false f = to-false (skipped R) f (alike t P)

  ----------------------------------------------------------------------
  -- 4. For every offer

  module _ {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

    private
      r = route o s γ
      T = tree o s γ

    -- The hints are on the query's own tree.
    OnTree : Route → Tree (Nat × Nat) → Set
    OnTree (hints-for t P) T = (ks : List ID) → erase (hinted (Point.sum P) t (Point.numbers P) (Point.after P) ks) ≡ T
    OnTree plain           T = ⊤

    its-tree : (t : Nat) (P : Point) → r ≡ hints-for t P → (ks : List ID) → erase (hinted (Point.sum P) t (Point.numbers P) (Point.after P) ks) ≡ T
    its-tree t P q = subst (λ r → OnTree r T) q (by o)
      where
      by : (o : Offer e f) → OnTree (route o s γ) (tree o s γ)
      by (ordinary _)              = tt
      by (checked (package Q x _ E)) = go (numeral? (valueᴸ x γ)) (numeral-right (valueᴸ x γ))
        where
        p = at-test Q s γ
        go : (n : Maybe Nat) → ((j : Nat) → n ≡ just j → valueᴸ x γ ≡ numᴸ j) → OnTree (route-for n p) (observePair (apply Δ (f s) γ))
        go (just n) h ks = trans (erased (Point.sum p) (Point.supply p) n (Point.numbers p) (Point.after p) ks)
          (trans (sym (at-the-test Q x n s γ (h n refl))) (cong observePair (sym (E s γ))))
        go nothing  h = tt

    -- No node of the query's tree is visited twice.
    never-twice : Unique (firsts r T ++ seconds r T)
    never-twice = by r
      where
      by : (r : Route) → Unique (firsts r T ++ seconds r T)
      by (hints-for t P) = At.never-twice t P
      by plain           = subst Unique (sym (++-nil (visited m [] T))) (Partition.no-node-twice m [] T)

    -- So the two questions visit at most what the ordinary search visits,
    at-most-once : length (firsts r T) + length (seconds r T) ≤ count m [] T
    at-most-once = by r refl
      where
      by : (r′ : Route) → r ≡ r′ → length (firsts r′ T) + length (seconds r′ T) ≤ count m [] T
      by (hints-for t P) q = subst (λ T → length (At.first-visits t P) + length (At.second-visits t P) ≤ count m [] T) (its-tree t P q (solver-keys c P)) (At.at-most-once t P)
      by plain           q = subst (_≤ count m [] T) (length-++ (visited m [] T) [])
        (subst (λ as → length as ≤ count m [] T) (sym (++-nil (visited m [] T))) (subst (_≤ count m [] T) (sym (Partition.as-counted m [] T)) (refl-≤ (count m [] T))))
        where
        refl-≤ : (n : Nat) → n ≤ n
        refl-≤ zero    = tt
        refl-≤ (suc n) = refl-≤ n

    -- and a report that is made again adds its own nodes once more.
    twice-asked : length (asked-anew r T) ≡ length (firsts r T) + (length (firsts r T) + length (seconds r T))
    twice-asked = trans (length-++ (firsts r T) (firsts r T ++ seconds r T)) (cong (length (firsts r T) +_) (length-++ (firsts r T) (seconds r T)))

    -- A known verdict needs no second search.
    known-needs-none : (x : Status) → snd (ask-quick-of k m c o s γ) ≡ it-is x → seconds r T ≡ []
    known-needs-none x = by r
      where
      by : (r : Route) → snd (quick-of k m c r T) ≡ it-is x → seconds r T ≡ []
      by (hints-for t P) v = At.known-needs-none t P x (trans (sym (told-by t P T)) v)
      by plain           v = refl

    -- An unknown one that settles as `exhausted` does all the work that was put off. Then the
    -- two questions together visit exactly the nodes of the ordinary search.
    splits : (y : Why) → snd (ask-quick-of k m c o s γ) ≡ unknown y → status (ask-of k m c o s γ) ≡ exhausted → (firsts r T ++ seconds r T) ~ visited m [] T
    splits y v x = by r refl v
      where
      reference-ends : exhausted ≡ status (search m [] T)
      reference-ends = trans (sym x) (cong status (outcome-of k m o s γ c))
      by : (r′ : Route) → r ≡ r′ → snd (quick-of k m c r′ T) ≡ unknown y → (firsts r′ T ++ seconds r′ T) ~ visited m [] T
      by (hints-for t P) q v = subst (λ T → (At.first-visits t P ++ At.second-visits t P) ~ visited m [] T) (its-tree t P q ks)
        (At.splits t P (fst fine) (snd fine) owes)
        where
        ks   = solver-keys c P
        h    = hinted (Point.sum P) t (Point.numbers P) (Point.after P) ks
        fine = none-covered t P y (trans (sym (told-by t P T)) v)
        open import CA15E.Sound using (module Same; begin-same)
        open import CA18B.Justified using (justified)
        S = begin-same (size ks) (key ks) k m h (justified (Point.sum P) t (Point.numbers P) (Point.after P) ks)
        owes : owing (skipped (R-of t P)) ≡ exhausted
        owes = snd-ends (walked (R-of t P)) (owing (skipped (R-of t P))) (trans (Same.status-same S) (trans (cong (λ T → status (search m [] T)) (its-tree t P q ks)) (sym reference-ends)))
          where
          snd-ends : (a b : Status) → both a b ≡ exhausted → b ≡ exhausted
          snd-ends exhausted b e = e
          snd-ends cut       b ()
      by plain           q v = ⊥-elim (nothing-left c v)
        where
        nothing-left : (c : Client) → snd (quick-of k m c plain T) ≡ unknown y → ⊥
        nothing-left as-19F     ()
        nothing-left (as-20F _) ()

------------------------------------------------------------------------
-- 5. CA23Q makes one test for all skipped subtrees, and where it fails it settles each of
-- them. That visits the same nodes.

module _ {n : Nat} {A : Set} (js : Priced) (m : Nat) where

  second-one : Bool → Status → List (Address × Skip n A) → List Address
  second-one true  w ps = []
  second-one false w ps = second nothing w ps

  same-second : (w : Status) (ps : List (Address × Skip n A)) → Each (λ p → ends js (snd p) ≡ has-fuel js m) ps → second-one (has-fuel js m) w ps ≡ second js w ps
  same-second cut       ps h = by (has-fuel js m)
    where
    by : (b : Bool) → second-one b cut ps ≡ []
    by true  = refl
    by false = refl
  same-second exhausted ps h = by (has-fuel js m) ps h
    where
    by : (b : Bool) (ps : List (Address × Skip n A)) → Each (λ p → ends js (snd p) ≡ b) ps → second-one b exhausted ps ≡ settling js ps
    by true  []       _       = refl
    by true  (p ∷ ps) (e , h) = trans (by true ps h) (cong (λ b → settling-one b js p ps) (sym e))
    by false []       _       = refl
    by false (p ∷ ps) (e , h) = trans (cong (λ as → within p ++ unless-cut {n} {A} (status (search (Skip.fuel (snd p)) (Skip.decisions (snd p)) (erase (Skip.subtree (snd p))))) as) (by false ps h))
      (cong (λ b → settling-one b js p ps) (sym e))
