import Lean

/-!
# A structure whose universe may be 0, on the target version

`Pair` is declared as Lean 4.38 declares `PProd`: in `Sort (max u v)`, not `Sort (max 1 u v)`. The kernel of
4.37.1 accepts its projections. (The `structure` command refuses it, so it is sent to the kernel directly.) This file has nothing to do with the replay. It is here because one of the
independent checkers refuses it, and refuses the replays that use such a projection for the same reason.
-/

open Lean in
run_meta
  let u := mkLevelParam `u
  let v := mkLevelParam `v
  let pair := mkConst `Pair [u, v]
  addDecl <| .inductDecl [`u, `v] 2
    [{ name := `Pair
       type := mkForall `α .default (mkSort u) (mkForall `β .default (mkSort v) (mkSort (mkLevelMax u v)))
       ctors := [{ name := `Pair.mk
                   type := mkForall `α .implicit (mkSort u) <| mkForall `β .implicit (mkSort v) <|
                     mkForall `fst .default (mkBVar 1) <| mkForall `snd .default (mkBVar 1) <|
                     mkApp2 pair (mkBVar 3) (mkBVar 2) }] }] false
  addDecl <| .defnDecl
    { name := `Pair.first, levelParams := [`u, `v], hints := .abbrev, safety := .safe
      type := mkForall `α .implicit (mkSort u) <| mkForall `β .implicit (mkSort v) <|
        mkForall `p .default (mkApp2 pair (mkBVar 1) (mkBVar 0)) (mkBVar 2)
      value := mkLambda `α .implicit (mkSort u) <| mkLambda `β .implicit (mkSort v) <|
        mkLambda `p .default (mkApp2 pair (mkBVar 1) (mkBVar 0)) (mkProj `Pair 0 (mkBVar 0)) }

theorem maybe_prop (n : Nat) : Pair.first (Pair.mk n n) = n := rfl
