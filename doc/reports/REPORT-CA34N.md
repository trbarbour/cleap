# Report: step CA34N (a faster fuel check in the way back from a saved place)

29 December 2026 · Claude for Timothy Barbour · Brief CA34N in [`doc/TASK-AGDA-CA34.md`](https://github.com/trbarbour/cleap/pull/1439) (PR 1439) · Builds on [CA33N](REPORT-CA33N.md), [CA32I](REPORT-CA32I.md) and [CA33I](REPORT-CA33I.md) · Trace [`doc/trace/CA34N.md`](../trace/CA34N.md) · Base `792233c3` · Sources [`agda/clients/CA34N/`](../../agda/clients/CA34N), [`agda/test/refused/CA34N/`](../../agda/test/refused/CA34N), [`agda/ca34n/`](../../agda/ca34n)

## 1. Answer

**Going on from a saved place with a fuel of 10^9 takes 5 ms instead of about 10 s,** and every text gets the same reply as before. This holds for CA32I's texts of one place and for CA33I's texts of several.

**That the replies are the same is proved for every request and every text,** also for damaged and foreign ones, without a premise.

**No comparison unit by unit is left.** The old function isn't among those that the new code can reach. For a fuel of 3·10^9 no function is entered more often than for 10^9.

**The adoption would be one definition in one file.** I tried it on a disposable copy: `same-nat` in `CA31I.Place` becomes `_==_`. All 40 modules that depend on that file are accepted with no other change, and all 23 of their refused files are still refused for the stated reason. Tim decides whether to adopt it.

## 2. What is new

`CA31I.Place.same-nat` compares the fuel of a text with the fuel of the request. It takes one off both numbers until one is zero, so it walks as far as the smaller of the two. Two functions call it: CA31I's `admit`, which CA32I uses, and CA33I's `same-run`.

[`Restore`](../../agda/clients/CA34N/Restore.agda) has private versions of the functions between that comparison and the text. They use the builtin `_==_`. The reading, the comparison of plans, the way back into the plan and all types are CA32I's and CA33I's own.

| Statement | Name in `Right` |
| --- | --- |
| **`restore` gives CA32I's reply for every text:** the same refusal or the same state | `same-restored` |
| **`opened` gives CA33I's reply for every text** | `same-opened` |
| The next answers from there are the same | `same-onward` |
| The own text gives its state back, and another run is refused | `own`, `another-run` |
| Whatever text is accepted, the search comes by that state | `reachable`, `all-reachable` |

The first two rest on CA33N's `same-nat-is`. The last two rows are CA32I's and CA33I's theorems, carried over.

## 3. Controls

- **Closed cases in Agda with 10^9 and its neighbours,** accepted and refused, for one place and for two. The new check can be computed there in no time.
- **Two refused files,** each with an accepted neighbour: a text for 10^9 − 1 taken for one of 10^9, and a text with the right fuel but one more first decision.
- **62,597 texts,** right and changed, each with the old and the new way back. All 125,194 replies are those of the accounts in Python that CA32I and CA33I came with, which have their own strict readers.
- **8,550 texts with fuels of 0, 1, 10^9 − 1, 10^9 and 10^9 + 1,** each against each, with the new ways back.

## 4. Compiled

**The calls.** From the old ways back the generated code can reach `same-nat`, and from the new ones it can't. GHC's counts for one request of each kind:

| Way back | Fuels | Entered more often for the larger one |
| --- | --- | --- |
| CA32I, CA33I | 1,000 and 3,000 | `same-nat`, 1,001 and 3,001 times |
| This step, one place or several | 10^9 and 3·10^9 | Nothing |

The same holds if the text's fuel is one larger than the request's.

**Time.** Median milliseconds of seven rounds in mixed order after a warm-up, for a whole process. One process without a request takes 5.1. The block has one name and two answers.

| | Fuel 1,000 | 10^6 | 10^9 | 10^9, the text has one more | 10^9, the text has 0 |
| --- | ---: | ---: | ---: | ---: | ---: |
| One place, CA32I | 5.4 | 16.4 | **8,608** | 10,309 | 5.2 |
| One place, this step | 4.9 | 5.3 | **5.2** | 4.8 | 5.5 |
| Two places, CA33I | 5.2 | 15.9 | **10,372** | 10,076 | 5.0 |
| Two places, this step | 5.5 | 4.8 | **5.4** | 5.8 | 5.2 |

**Where the time goes,** at 10^9 with equal fuels:

| Part | ms |
| --- | ---: |
| Only reading the text of one place | 4.9 |
| Reading and going on, with no comparison of the run | 5.1 |
| `same-nat` alone | 9,525 |
| `_==_` alone | 4.6 |

So the comparison is all of it. Reading, and the search from the place, can't be told from the start of the process.

- **The old comparison allocates 32 bytes for each unit,** 32 GB at 10^9. Nearly all of it is garbage at once: the most live data was the same small amount for both ways.
- **With the usual fuel of 1,000 I see no difference.** In the largest requests of CA32I's and CA33I's own times, five equal ones in a process, the medians are 66.1 and 60.2, 12.2 and 13.1, 232 and 187, and 118 and 119 ms for the old and the new way. Each new median is inside the old range, and the allocation differs by 0.2 MB at most.
- **The times at 10^9 scatter,** from 8.0 to 14.8 s. Nothing else of mine was running. The size of the effect doesn't depend on that.

[`measured.txt`](../../agda/ca34n/measured.txt) has all ranges, the allocation and the live data, [`recorded.txt`](../../agda/ca34n/recorded.txt) the calls, counts and comparisons, and [`raw.csv`](../../agda/ca34n/raw.csv) every sample. No run was stopped by the limits of 300 s and 2 GB. Live data was measured apart, with `-A64k -G1`, so that every collection sees all of it.

## 5. Proposal for adoption

```diff
--- agda/clients/CA31I/Place.agda
+open import Agda.Builtin.Nat using (_==_)
 same-nat : Nat → Nat → Bool
-same-nat zero    zero    = true
-same-nat zero    (suc _) = false
-same-nat (suc _) zero    = false
-same-nat (suc a) (suc b) = same-nat a b
+same-nat = _==_
```

**Who gets it:**

| Caller | Through |
| --- | --- |
| CA31I's slips, and its program | `admit` |
| CA32I's `restore`, and CA32T's `restored`, which goes on by row numbers | `admit` |
| CA33I's `opened`. CA33T writes such texts and proves what `opened` makes of them | `same-run` |

- **No proof changes.** The builtin has the same equations, so the proofs by recursion about `same-nat` are accepted as they are.
- **The format and all replies stay.** Texts that were stored before are read as before.
- **On the copy the generated function is `eqInt`,** one comparison.
- **`_==_` is no new builtin in these studies.** CA32I compares its version number with it.
- **The gain is only for large fuels.** Below about 10^5 nobody would notice. The reason to do it is that a large fuel is the natural way to say "as much as you need".

I made no shared change in this step.

## 6. Limits

- The list of functions that the generated code can reach depends on this version of Agda. The counts are for one small request of each kind.
- CA32N's shelf has its own comparison, which CA33N replaced in a private copy. It isn't touched here or in the proposal.
- On the copy I checked the modules and the refused files, and looked at the generated function. I didn't measure the copy.

## 7. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca34n/roots.txt)`: exit 0.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca34n/run.py check'`: about ten minutes, most of it for compiling. `run.py measure 7 <raw.csv>` takes about 25 minutes, `run.py live` about ten, and `run.py table agda/ca34n/raw.csv` prints the recorded times. I recorded the files with the functions of `run.py` on two builds of these sources that I had kept.
- `python3 agda/caf3/gate.py inventory --base 792233c37b65f754441c27bf58c994f6867b4e09`: passed.
- `CLEAP_AGDA_BASE=792233c37b65f754441c27bf58c994f6867b4e09 agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Times: an Intel Xeon at 2.10 GHz.
