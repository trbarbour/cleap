#!/usr/bin/env python3
"""Step CA12F: how the derivation of a call grows with its arity. Not part of the check.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca12f/arity.py'      (Python 3 on the PATH)

For each arity n it writes a function of n numbers that returns the last, and the caller

    bind x <= coin inn last_n x (suc x) x (suc x) ...

has the unchanged generator lift and certify both, and has `derive-any` prove both translations. It works on a copy.
It prints, for the caller, the nodes of the proposed derivation: rules (rules, certificates and variables of the
source) and places (`left`, `right` and the supply variable). Agda computes these counts from the proposal itself, and
accepts the file only if each derivation checks. `ms` is what Agda's own profile gives for checking the caller's
derivation, once, on a machine that wasn't reserved: an indication and no measurement.
"""
import argparse, os, re, shutil, subprocess, sys, tempfile
from pathlib import Path

AGDA = Path(__file__).resolve().parent.parent
HEAD = """{-# OPTIONS --safe --cubical-compatible #-}
module CA12F.Arity where
open import Kics.Base
open import Kics.Source
open import Kics.Runtime using (left; right)
open import Kics.Lift using (_>>=_)
open import Kics.Examples using (coin; links)
open import Link.Certify using (Registry; certify)
open import Link.Derive using (Certificates)
open import Link.Places using (TranslatesFor)
open import Coverage using (known)
open import CA12F.Derive
open import Agda.Builtin.Reflection renaming (nat to natural)
open import Agda.Builtin.Reflection using () renaming (primQNameEquality to _is_)

-- Rules and source variables first, then what stands for places.
nodes : Term → Nat × Nat
nodes* : List (Arg Term) → Nat × Nat
nodes (def f as) with f is quote left | f is quote right | nodes* as
... | false | false | m , n = suc m , n
... | _     | _     | m , n = m , suc n
nodes (con c as) with nodes* as
... | m , n = suc m , n
nodes (var x as) = 0 , 1
nodes (lam v (abs x t)) = nodes t
nodes _ = 0 , 0
nodes* [] = 0 , 0
nodes* (arg (arg-info visible _) a ∷ as) with nodes a | nodes* as
... | m , n | k , l = (m + k) , (n + l)
nodes* (_ ∷ as) = nodes* as

macro
  size : Certificates → Registry → Name → Term → TC ⊤
  size cs R f hole = proposal cs R f >>= λ t → quoteTC (nodes t) >>= λ q → normalise q >>= unify hole

R0 : Registry
R0 = links
"""

def program(arities):
    out, before = [HEAD], "R0"
    for n in arities:
        xs = [f"x{i}" for i in range(n)]
        args = " ".join("x" if i % 2 == 0 else "(suc x)" for i in range(n))
        out.append(f"""
last{n} : {'Nat → ' * n}Nat
last{n} {' '.join(xs)} = x{n - 1}
caller{n} : Nat
caller{n} = bind x ⇐ coin inn last{n} {args}
unquoteDecl last{n}ᴸ last{n}ᴱ A{n} = certify {before} (quote last{n}) last{n}ᴸ last{n}ᴱ A{n}
unquoteDecl caller{n}ᴸ caller{n}ᴱ R{n} = certify A{n} (quote caller{n}) caller{n}ᴸ caller{n}ᴱ R{n}
last{n}ᵗ : TranslatesFor R{n} last{n}
last{n}ᵗ = derive-any known R{n} last{n}
caller{n}ᵗ : TranslatesFor R{n} caller{n}
caller{n}ᵗ = derive-any ((quote last{n}ᴱ , quote last{n}ᵗ) ∷ known) R{n} caller{n}
size{n} : Nat × Nat
size{n} = size ((quote last{n}ᴱ , quote last{n}ᵗ) ∷ known) R{n} caller{n}
_ : size{n} ≡ (@{n}@)
_ = refl
""")
        before = f"R{n}"
    return "".join(out)

def expected(n):
    """Nodes of the proposal for `caller_n`: found by hand from the places, and checked by Agda."""
    # bind⁺ s (call-of (left s) no-args coinᵗ) (call-of (right s) spine last_nᵗ)
    succs = n // 2
    rules = 1 + 3 + 2 + (n + 1) + 2 * n + succs   # bind⁺; the call of coin; the call of last_n; its spine; var⁺ and `here` for each; suc⁺
    # A place with k turns is k + 1 nodes. Argument i is at left (right^(i+1) (right s)), and below suc⁺ one further.
    places = 1 + 2 + 2
    for i in range(n):
        places += i + 4
        if i % 2: places += i + 5
    return rules, places

def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("arities", nargs="*", type=int, default=[1, 2, 3, 4, 6, 8, 12, 16])
    arities = parser.parse_args().arities
    with tempfile.TemporaryDirectory() as tmp:
        for d in ("src", "clients"):
            shutil.copytree(AGDA / d, Path(tmp) / d)
        shutil.copy(AGDA / "cleap-agda.agda-lib", tmp)
        if (AGDA / "_build").is_dir():
            shutil.copytree(AGDA / "_build", Path(tmp) / "_build")
        (Path(tmp) / "test/refused").mkdir(parents=True)
        text = program(arities)
        for n in arities:
            text = text.replace(f"@{n}@", "%d , %d" % expected(n))
        (Path(tmp) / "clients/CA12F/Arity.agda").write_text(text, encoding="utf-8")
        run = subprocess.run(["agda", "--profile=definitions", "clients/CA12F/Arity.agda"], cwd=tmp, text=True, encoding="utf-8",
                             capture_output=True, env={**os.environ, "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8"})
    if run.returncode:
        sys.exit(run.stdout + run.stderr)
    spent = {k: int(v.replace(",", "")) for k, v in re.findall(r"CA12F\.Arity\.(\S+)\s+([\d,]+)ms", run.stdout)}
    print("arity  rules  places     ms")
    for n in arities:
        print("%5d  %5d  %6d  %5s" % (n, *expected(n), spent.get(f"caller{n}ᵗ", "-")))

if __name__ == "__main__":
    main()
