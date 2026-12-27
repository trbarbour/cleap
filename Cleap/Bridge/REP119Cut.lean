import Cleap.Bridge.REP94Faces
import Cleap.Bridge.REP94Marks

/-!
# Cleap.Bridge.REP119Cut: the tight parts of a set of tails with two extra lists (step REP119)

doc/TASK-LEAN-AFTER-1147.md. Two lists `p` and `q` are more than a set of tails `ws` needs. Their fields can only matter for a
part of the fields that has all of `p` or all of `q`.

* **`Cut ws xs p q`: the premise.** For every other part of the fields the tails over that part are a tight table. This is
  taken as a hypothesis here, and so is the order of the fields.
* **`Cut.faces`**: so the face without a common field is tight.
* **`cut_of`**: and these faces, with the parts that lack two fields, are enough to have all of the premise.
* `Faces.words`: when the pairs run forwards, each face is one of the known tables as it stands.
* **`Faces.apart`**: two faces can't both be tight, if for each two tables some demand has different tails in them.
* `Piece`: a part of the fields with the table that is to be there, for the check in the kernel (`Piece.tight`).
-/

namespace Cleap.Trace.Obs.FieldsEnv.Absent

section
variable {α : Type} [DecidableEq α]

/-- **Tight wherever neither list fits.** -/
def Cut (ws : List (List α)) (xs p q : List α) : Prop :=
  ∀ ys : List α, (∀ y ∈ ys, y ∈ xs) → (¬ ∀ x ∈ p, x ∈ ys) → (¬ ∀ x ∈ q, x ∈ ys) → Tight (keep ys ws) ys

/-- **The faces without a common field are tight.** -/
theorem Cut.faces {ws : List (List α)} {xs p q ms : List α} (h : Cut ws xs p q) (over : ∀ v ∈ ws, ∀ x ∈ v, x ∈ xs)
    (hp : ∀ x ∈ p, x ∈ xs) (hm : ∀ m ∈ ms, m ∈ p ∧ m ∈ q) : Faces ws xs ms where
  over := over
  only m h := hp m (hm m h).1
  tight m h' := h _ (fun _ hy => (mem_without.mp hy).1) (fun a => (mem_without.mp (a m (hm m h').1)).2 rfl)
    fun a => (mem_without.mp (a m (hm m h').2)).2 rfl

/-- **Faces and parts without two fields are enough.** -/
theorem cut_of {ws : List (List α)} {xs p q : List α} (hp : ∀ x ∈ p, x ∈ xs) (hq : ∀ x ∈ q, x ∈ xs)
    (one : ∀ m ∈ p, m ∈ q → Tight (keep (without m xs) ws) (without m xs))
    (two : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → Tight (keep (without y (without x xs)) ws) (without y (without x xs))) :
    Cut ws xs p q := fun ys hs np nq => by
  have pick {l : List α} (h : ¬ ∀ x ∈ l, x ∈ ys) : ∃ x ∈ l, x ∉ ys := by
    refine Decidable.byContradiction fun no => h fun x hx => Decidable.byContradiction fun h => no ⟨x, hx, h⟩
  have down {zs : List α} (h : ∀ y ∈ ys, y ∈ zs) (T : Tight (keep zs ws) zs) : Tight (keep ys ws) ys :=
    keep_keep h ▸ T.keep h
  obtain ⟨x, hx, nx⟩ := pick np
  obtain ⟨y, hy, ny⟩ := pick nq
  by_cases e : x = y
  · subst e
    exact down (fun z hz => mem_without.mpr ⟨hs z hz, fun (e : z = x) => nx (e ▸ hz)⟩) (one x hx hy)
  · exact down (fun z hz => mem_without.mpr ⟨mem_without.mpr ⟨hs z hz, fun (e : z = x) => nx (e ▸ hz)⟩,
      fun (e : z = y) => ny (e ▸ hz)⟩) (two x (hp x hx) y (hq y hy) e)

end

/-! ## Faces that can't go together -/

section
variable {ts : List (Tree Word)} {n : Nat} {ws : List Word} {ms : List Nat}

/-- **Each face is one of the tables as it stands**, when the pairs of all fields run forwards. -/
theorem Faces.words (C : Complete ts n) (F : Faces ws (Upto n) ms) (R : Runs ws (Upto n)) {m : Nat} (hm : m ∈ ms) :
    ∃ b < ts.length, ∀ i, Kind.word ts n m b i ∈ ws := by
  have T := F.tight m hm
  obtain ⟨q, b, p, r, hb, hq⟩ := face_of C (upto.mp (F.only m hm)) T
  have R' : Runs (keep (without m (Upto n)) ws) (without m (Upto n)) := List.Pairwise.imp_of_mem (fun hx hy h =>
    mem_keep.mpr ⟨h, fun z hz => (List.mem_cons.mp hz).elim (· ▸ hx) fun hz => List.mem_singleton.mp hz ▸ hy⟩)
    (R.sublist List.filter_sublist)
  cases T.runs_unique p (fun x hx => p.mem_iff.mp hx) r R'
  exact ⟨b, hb, fun i => by unfold Kind.word; rw [era_eq]; exact (mem_keep.mp (hq i)).1⟩

/-- The tails that serve the demand of `u` with the field `m`, in the face without `i` when it is the table `b`. -/
def serving (ts : List (Tree Word)) (n size i b m : Nat) (u : Word) : List Word :=
  ((List.range size).map (Kind.word ts n i b)).filter fun v => same (era m v) u

/-- In the tables `a` and `b` the demand has different tails. -/
def splits (ts : List (Tree Word)) (n size i j a b : Nat) (d : Nat × Word) : Bool :=
  Nat.ble d.1 n && !Nat.beq j d.1 && !has j d.2 &&
    (serving ts n size i a d.1 d.2).any fun v => (serving ts n size j b d.1 d.2).any fun v' => !same v v'

/-- For each two tables one of the demands `ds` has different tails. -/
def parted (ts : List (Tree Word)) (n size i j : Nat) (ds : List (Nat × Word)) : Bool :=
  (List.range ts.length).all fun a => (List.range ts.length).all fun b => ds.any (splits ts n size i j a b)

/-- **Then the faces without `i` and without `j` aren't both tight.** -/
theorem Faces.apart (C : Complete ts n) (F : Faces ws (Upto n) ms) (R : Runs ws (Upto n)) {size i j : Nat}
    {ds : List (Nat × Word)} (ok : parted ts n size i j ds = true) (hi : i ∈ ms) (hj : j ∈ ms) : False := by
  obtain ⟨a, ha, A⟩ := F.words C R hi
  obtain ⟨b, hb, B⟩ := F.words C R hj
  obtain ⟨⟨m, u⟩, _, h⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp ok a (List.mem_range.mpr ha)) b (List.mem_range.mpr hb))
  obtain ⟨h, h₄⟩ := and_iff.mp h
  obtain ⟨h, h₃⟩ := and_iff.mp h
  obtain ⟨h₁, h₂⟩ := and_iff.mp h
  obtain ⟨v, hv, h₄⟩ := List.any_eq_true.mp h₄
  obtain ⟨v', hv', ne⟩ := List.any_eq_true.mp h₄
  obtain ⟨hv, e⟩ := List.mem_filter.mp hv
  obtain ⟨hv', e'⟩ := List.mem_filter.mp hv'
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv
  obtain ⟨k', _, rfl⟩ := List.mem_map.mp hv'
  have e := same_iff.mp e
  have e' := same_iff.mp e'
  rw [era_eq] at e e'
  have jm : j ≠ m := fun e => by
    subst e
    rw [show Nat.beq j j = true from Nat.beq_refl j] at h₂
    cases h₂
  refine not_same ne (F.once (upto.mpr (Nat.le_of_ble_eq_true h₁)) hj jm (A k) (B k') (e.trans e'.symm) fun hv => ?_)
  have e : without m (Kind.word ts n i a k) = u := e
  have : has j (m, u).2 = true := has_iff.mpr (e ▸ mem_without.mpr ⟨hv, jm⟩ : j ∈ u)
  rw [this] at h₃
  cases h₃

end

/-! ## Parts that do go together -/

/-- The part of the fields without `miss`. The tails over it are to be those of a table for the first `names.length - 1`
fields, renamed by `names`. -/
structure Piece where
  miss : List Nat
  table : Nat
  names : Word

/-- The fields of the piece. -/
def Piece.part (n : Nat) (k : Piece) : Word := (Upto n).filter fun x => !has x k.miss

/-- The table of the piece: the tails `ws` for the fields below `n`, renamed. -/
def Piece.tails (n : Nat) (ws : List Word) (k : Piece) : List Word :=
  keep (k.part n) (ws.map (List.map (move (Upto n) k.names)))

/-- The names are those of all fields, the table has a name for each field of the part, and the tails over the part are its
tails, each once. -/
def Piece.ok (n : Nat) (t ws : List Word) (k : Piece) : Bool :=
  Nat.beq k.names.length (n + 1) && decide k.names.Nodup && (Upto n).all (has · k.names) && k.names.all (Nat.ble · n) &&
    (k.part n).all (has · ((List.range n).map (move (Upto n) k.names))) &&
    (fun v t => fresh (n + 1) 0 v && within (n + 1) v t && within (n + 1) t v) (keep (k.part n) ws) (k.tails n t)

/-- **So the part is tight**, if the table is. -/
theorem Piece.tight {n : Nat} {t ws : List Word} {k : Piece} (hn : 0 < n) (T : Tight t (List.range n))
    (h : k.ok n t ws = true) : Tight (keep (k.part n) ws) (k.part n) := by
  obtain ⟨h, h₆⟩ := and_iff.mp h
  obtain ⟨h, h₅⟩ := and_iff.mp h
  obtain ⟨h, h₄⟩ := and_iff.mp h
  obtain ⟨h, h₃⟩ := and_iff.mp h
  obtain ⟨_, h₂⟩ := and_iff.mp h
  obtain ⟨a, a₃⟩ := and_iff.mp h₆
  obtain ⟨a₁, a₂⟩ := and_iff.mp a
  have P : (Upto n).Perm k.names := perm_of (range_nodup _) (of_decide_eq_true h₂) fun x =>
    ⟨fun hx => has_iff.mp (List.all_eq_true.mp h₃ x hx),
      fun hx => upto.mpr (Nat.le_of_ble_eq_true (List.all_eq_true.mp h₄ x hx))⟩
  have K := (T.map (move_inj P (of_decide_eq_true h₂))).keep (ys := k.part n) fun y hy =>
    has_iff.mp (List.all_eq_true.mp h₅ y hy)
  have b : 1 < n + 1 := Nat.succ_lt_succ hn
  exact tight_same K (fresh_iff a₁).1 fun w => ⟨within_iff b a₂ w, within_iff b a₃ w⟩

end Cleap.Trace.Obs.FieldsEnv.Absent
