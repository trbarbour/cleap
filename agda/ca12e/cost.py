#!/usr/bin/env python3
"""Step CA12E: what it costs to check a derived translation, against one written by hand.

    python3 agda/ca12e/cost.py <samples> <raw.csv>

It needs the pinned `agda` on the PATH (nix-shell agda/toolchain.nix). It works on a copy and leaves nothing in the
checkout but the file of samples. Each variant is one module that proves the same four statements about the matches of
Kics.Examples. The imports are checked beforehand, and each module's interface is removed before each run. One warm-up
round, then <samples> rounds in which the variants take turns. `empty` has the imports alone.
"""
from __future__ import annotations

import csv
import os
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

AGDA = Path(__file__).resolve().parent.parent

HEAD = """{-# OPTIONS --safe --cubical-compatible #-}
module %s where
open import Kics.Base
open import Kics.Runtime
open import Kics.Examples hiding (one)
open import Link.Read
open import Link.Translate
open import Link.Places
open import Link.Certify hiding (empty)
open import Meaning.Demand hiding (join)
open import CA12E.Quiet
open import CA12E.Produce
"""

# The rule's equations, regions and places, as in src/Translated.agda.
RULE = """rec⁺ s (%s) %s (%s) (λ _ → nowhere)
  record { at-zero = λ _ _ → refl ; at-suc = λ _ _ _ → refl ; at-choice = λ _ _ _ _ _ → refl ; at-fail = λ _ _ → refl }
  (λ s → %s) (λ s → %s) (λ s i ()) (λ s i _ ())"""
TWO = "sucᵗ (λ _ → refl) (sucᵗ (λ _ → refl) (varᵗ here λ _ → refl))"
HAND = {
    "_+_": RULE % ("λ { s n (_ , m) → (s +ᴸ n) m }", "(there here)", "false ∷ false ∷ []", "var⁺ s here", "sucᵗ (λ _ → refl) (varᵗ here λ _ → refl)"),
    "twice": RULE % ("λ s n _ → twiceᴸ s n", "here", "false ∷ false ∷ false ∷ []", "zero⁺ s", TWO),
    "weigh": RULE % ("λ { s n ((_ , a) , _) → weighᴸ s a n }", "here", "false ∷ false ∷ false ∷ []", "suc⁺ s (var⁺ (left s) (there here))", TWO),
    "isZero": RULE % ("λ s n _ → isZeroᴸ s n", "here", "false ∷ []", "suc⁺ s (zero⁺ (left s))", "zeroᵗ λ _ → refl"),
}
NAMES = {"_+_": ("+ᴱ", "_+ᴸ_"), "twice": ("twiceᴱ", "twiceᴸ"), "weigh": ("weighᴱ", "weighᴸ"), "isZero": ("isZeroᴱ", "isZeroᴸ")}


def variant(name: str) -> str:
    text = HEAD % name
    for i, (f, (source, program)) in enumerate(NAMES.items()):
        plain, registered = f"Translates {source} {program}", f"TranslatesFor links {f}"
        if name == "ByHand":
            text += f"t{i} : {plain}\nt{i} s = {HAND[f]}\n"
        elif name == "Derived":
            text += f"t{i} : {plain}\nt{i} = stepwise-for [] [] {program} {source}\n"
        elif name == "ByHandRegistered":
            text += f"t{i} : {registered}\nt{i} s = {HAND[f]}\n"
        elif name == "DerivedRegistered":
            text += f"t{i} : {registered}\nt{i} = stepwise [] [] links {f}\n"
        else:
            assert name == "Empty", name
    return text


VARIANTS = ["Empty", "ByHand", "Derived", "ByHandRegistered", "DerivedRegistered"]


def agda(root: Path, file: Path, env: dict[str, str]) -> float:
    start = time.perf_counter()
    done = subprocess.run(["agda", str(file)], cwd=root, env=env, capture_output=True, text=True, check=False)
    took = time.perf_counter() - start
    if done.returncode != 0:
        sys.exit(f"cost: {file.name} is not accepted:\n{done.stdout}{done.stderr}")
    return took


def main() -> None:
    if len(sys.argv) != 3 or not sys.argv[1].isdigit() or int(sys.argv[1]) < 1:
        sys.exit(__doc__)
    samples, raw = int(sys.argv[1]), Path(sys.argv[2]).resolve()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp) / "agda"
        root.mkdir()
        for name in ["src", "clients"]:
            shutil.copytree(AGDA / name, root / name)
        shutil.copy(AGDA / "cleap-agda.agda-lib", root)
        shutil.rmtree(root / "_build", ignore_errors=True)
        (root / "test" / "refused").mkdir(parents=True)
        env = {k: v for k, v in os.environ.items() if k not in ("AGDA_DIR", "AGDA_EXEC_OPTIONS")}
        files = {name: root / "clients" / f"{name}.agda" for name in VARIANTS}
        for name, file in files.items():
            file.write_text(variant(name), encoding="utf-8")
        taken: dict[str, list[float]] = {name: [] for name in VARIANTS}
        for round_ in range(samples + 1):
            for name, file in files.items():
                for interface in root.rglob(f"{name}.agdai"):
                    interface.unlink()
                took = agda(root, file, env)
                if round_ > 0:
                    taken[name].append(took)
    with raw.open("w", newline="", encoding="utf-8") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(["variant", "sample", "seconds"])
        for name, times in taken.items():
            writer.writerows([name, i + 1, f"{t:.3f}"] for i, t in enumerate(times))
    base = statistics.median(taken["Empty"])
    for name, times in taken.items():
        middle = statistics.median(times)
        print(f"{name:18} median {middle:6.2f} s  range {min(times):6.2f} to {max(times):6.2f}  above empty {middle - base:6.2f}")


if __name__ == "__main__":
    main()
