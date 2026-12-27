#!/usr/bin/env python3
"""Step M135, second part, after the run and outside its plan: the kernel's check of `2c·a = 2c·b + c` for c = 10ᵏ, with no real limit on the length of a number. Prints a Lean file, to be run as run.sh does."""
print("import Probe\nopen Cleap.Std (N)\nopen Cleap.Bridge Cleap.Bridge.NegTable Cleap.Bridge.NegFind\nopen Lean Meta Elab\n")
for k in (150, 300, 1000, 3000):
    c = 10**k
    print(f"""@[logic] def z{k} : N :=
  let a : N := free; let b : N := free; atom!({2 * c} * a = {2 * c} * b + {c}) &> a
#logic_graph z{k}
#logic_neg_table z{k} rules [guardAtom, letFree]
run_elab do
  let a ← NegShow.ask (← `(z{k}.replyAny (Request.any z{k}.input) (⟨0, Cleap.Bridge.defaultSchedule, 2⟩ : RunReport z{k}.ctx z{k}.L))) findCmd
  withOptions NegShow.options do
    let t ← Target.of a
    let k ← t.known
    let some (n, gs) ← read? (Nat × List LeastPoint.Con) (← mkAppM ``rows #[k.nums, t.body, k.value]) | throwError "rows"
    let w ← M135Probe.way t k n gs ["b", "a"] "wide" {{ limits with caps := {{ limits.caps with table := 100000, rounds := 100000, final := 100000 }} }}
    IO.println s!"WAY {k} {{(toJson w).compress}}"
""")
