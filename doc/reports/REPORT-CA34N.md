# Report: step CA34N (a faster fuel check in the way back from a saved place)

29 December 2026 · Claude for Timothy Barbour · Brief CA34N in [`doc/TASK-AGDA-CA34.md`](https://github.com/trbarbour/cleap/pull/1439) (PR 1439) · Builds on [CA33N](REPORT-CA33N.md), [CA32I](REPORT-CA32I.md) and [CA33I](REPORT-CA33I.md) · Trace [`doc/trace/CA34N.md`](../trace/CA34N.md) · Base `792233c3` · Sources [`agda/clients/CA34N/`](../../agda/clients/CA34N), [`agda/test/refused/CA34N/`](../../agda/test/refused/CA34N), [`agda/ca34n/`](../../agda/ca34n)

## 1. Answer

**Going on from a saved place with a fuel of 10^9 takes 5 ms instead of about 10 s,** and every text gets the same reply as before. This holds for CA32I's texts of one place and for CA33I's texts of several.

**It is adopted.** Tim agreed on 29 December to change the shared definition: `same-nat` in `CA31I.Place` is now the builtin `_==_`. So every client of saved places has the fast check, and this step's own ways back are no faster than CA32I's and CA33I's any more. Section 5 has the details.

**That the replies are the same is proved for every request and every text,** also for damaged and foreign ones, without a premise.

**No comparison unit by unit is left.** For a fuel of 3·10^9 no function is entered more often than for 10^9, in the old ways back or in the new ones.

## 2. What is new

This section says how the step began. `CA31I.Place.same-nat` compares the fuel of a text with the fuel of the request. It took one off both numbers until one was zero, so it walked as far as the smaller of the two. That definition is now `unit-by-unit` in [`Before`](../../agda/clients/CA34N/Before.agda). Two functions call it: CA31I's `admit`, which CA32I uses, and CA33I's `same-run`.

[`Restore`](../../agda/clients/CA34N/Restore.agda) has private versions of the functions between that comparison and the text. They use the builtin `_==_`. The reading, the comparison of plans, the way back into the plan and all types are CA32I's and CA33I's own.

| Statement | Name in `Right` |
| --- | --- |
| **`restore` gives CA32I's reply for every text:** the same refusal or the same state | `same-restored` |
| **`opened` gives CA33I's reply for every text** | `same-opened` |
| The next answers from there are the same | `same-onward` |
| **CA31I's `same-nat`, as it is now, answers as the former one did,** for all numbers | `same-as-before` in `Before` |
| The own text gives its state back, and another run is refused | `own`, `another-run` |
| Whatever text is accepted, the search comes by that state | `reachable`, `all-reachable` |

The first two rest on CA33N's `same-nat-is`. The last two rows are CA32I's and CA33I's theorems, carried over.

## 3. Controls

- **Closed cases in Agda with 10^9 and its neighbours,** accepted and refused, for one place and for two. The new check can be computed there in no time.
- **Two refused files,** each with an accepted neighbour: a text for 10^9 − 1 taken for one of 10^9, and a text with the right fuel but one more first decision.
- **62,597 texts,** right and changed, each with the old and the new way back. All 125,194 replies are those of the accounts in Python that CA32I and CA33I came with, which have their own strict readers.
- **8,550 texts with fuels of 0, 1, 10^9 − 1, 10^9 and 10^9 + 1,** each against each. Since the adoption the old ways back are asked too, which makes 17,100 replies.

## 4. Compiled

Everything here was measured again after the adoption, but for the columns "before".

**The calls.** In the generated code `same-nat` is now `eqInt`. GHC's counts for one request of each kind:

| What | Fuels | Entered more often for the larger one |
| --- | --- | --- |
| CA32I, CA33I, before | 1,000 and 3,000 | `same-nat`, 1,001 and 3,001 times |
| CA32I, CA33I, now | 10^9 and 3·10^9 | Nothing |
| This step, one place or several | 10^9 and 3·10^9 | Nothing |
| `unit-by-unit` alone | 1,000 and 3,000 | Itself, 1,001 and 3,001 times |

The same holds if the text's fuel is one larger than the request's.

**Time.** Median milliseconds of seven rounds in mixed order after a warm-up, for a whole process. The block has one name and two answers. A process without a request took 5.1 before and takes 3.8 now, so the two columns differ a little for a reason that isn't the change.

| | Fuel | Before | Now |
| --- | --- | ---: | ---: |
| One place, CA32I | 1,000 | 5.4 | 4.3 |
| | 10^6 | 16.4 | 4.4 |
| | 10^9 | **8,608** | **4.0** |
| | 10^9, the text has one more | 10,309 | 4.3 |
| | 10^9, the text has 0 | 5.2 | 4.4 |
| Two places, CA33I | 1,000 | 5.2 | 4.3 |
| | 10^6 | 15.9 | 4.2 |
| | 10^9 | **10,372** | **4.0** |
| | 10^9, the text has one more | 10,076 | 4.0 |
| | 10^9, the text has 0 | 5.0 | 4.1 |

This step's own ways back take 4.0 to 4.7 ms in all these cases.

**Where the time went,** at 10^9 with equal fuels, now measured beside each other:

| Part | ms |
| --- | ---: |
| Only reading the text of one place | 4.6 |
| Reading and going on, with no comparison of the run | 3.9 |
| The former comparison alone | 8,885 |
| `_==_` alone | 3.8 |

So the comparison was all of it. Reading, and the search from the place, can't be told from the start of the process.

- **The former comparison allocates 32 bytes for each unit,** 32 GB at 10^9. Nearly all of it is garbage at once: its most live data is no more than that of a process without a request.
- **With the usual fuel of 1,000 I see no difference.** In the largest requests of CA32I's and CA33I's own times, five equal ones in a process, the shared change saves 0.1 to 0.2 MB of the 16 to 499 that are allocated. The times differ by less than their scatter.

[`measured.txt`](../../agda/ca34n/measured.txt) has all ranges, the allocation and the live data, [`recorded.txt`](../../agda/ca34n/recorded.txt) the calls, counts and comparisons, and [`raw.csv`](../../agda/ca34n/raw.csv) every sample. The files of the first measurement are in commit `ab4cfea4`. No run was stopped by the limits of 300 s and 2 GB. Live data was measured apart, with `-A64k -G1`, so that every collection sees all of it.

## 5. The adopted change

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

- **No proof changes.** The builtin has the same equations, so the proofs by recursion about `same-nat` are accepted as they are. All 44 modules that depend on `CA31I.Place` are accepted with no other change, and their 25 refused files are still refused for the stated reason.
- **The format and all replies stay.** Texts that were stored before are read as before.
- **The generated function is `eqInt`,** one comparison.
- **`_==_` is no new builtin in these studies.** CA32I compares its version number with it.
- **The gain is only for large fuels.** Below about 10^5 nobody would notice. The reason to do it is that a large fuel is the natural way to say "as much as you need".

CA33N's audit lists the functions that walk through a number. `same-nat` has left that list, so its `run.py` and `recorded.txt` are changed too.

## 6. Limits

- The list of functions that the generated code can reach depends on this version of Agda. The counts are for one small request of each kind.
- CA32N's shelf has its own comparison, which CA33N replaced in a private copy. It isn't touched here.
- The columns "before" and "now" come from two sessions on the same kind of machine.

## 7. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca34n/roots.txt)`: exit 0.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca34n/run.py check'`: a few minutes, most of it for compiling. `run.py measure 7 <raw.csv>` and `run.py live` take a few minutes each, and `run.py table agda/ca34n/raw.csv` prints the recorded times.
- `python3 agda/caf3/gate.py inventory --base <base>`: passed, with `792233c3` for the step and `261c2961` for the adoption.
- `agda/scripts/check.sh` runs in CI and is what both land on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Times: an Intel Xeon at 2.10 GHz.
