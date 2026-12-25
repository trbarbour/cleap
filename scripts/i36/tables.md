# Step I36: every table, written by scripts/i36/study.py

100 draws for each line with failures.

### Against the formula

| Size | 5% | 10% | 20% | failing sets | most runs |
|---|---:|---:|---:|---:|---:|
| 4 | 1.761 | 2.448 | 3.621 | 16 | 7 |
| 8 | 3.195 | 5.035 | 7.906 | 256 | 15 |

### Calibration

| Lean landings | number | build job, seconds: least / median / three quarters / most |
|---|---:|---|
| built ahead | 12 | 129 / 161 / 170 / 281 |
| not built ahead | 26 | 111 / 225 / 269 / 751 |

| Route | landings | run, seconds: least / median / most | main's run after it, runner minutes: median |
|---|---:|---|---:|
| Lean | 33 | 385 / 488 / 1001 | 21 |
| Agda | 35 | 372 / 445 / 639 | 32 |
| both | 5 | 406 / 475 / 606 | 52 |

Around a run the queue spent 173 s at the median in the reviewed round, 100 s after it.

### The stop rule "two red batches out of ten", for full batches of four

| Chance that a change fails | a batch is red | two or more of ten are |
|---:|---:|---:|
| 1% | 4% | 6% |
| 2% | 8% | 18% |
| 5% | 19% | 58% |
| 10% | 34% | 91% |

2 failures in 140 are 1.4%; at 95% confidence the chance is under 4.4%.

### The reviewed round, 45 changes, nothing fails

| Policy | Runs | Batches formed (size×number) | Left out once | Wait: median / 95% / longest | Within 15 / 45 | Later than one at a time | Landed per busy hour | Runner min per landing: queue + main + own head |
|---|---:|---|---:|---|---|---:|---:|---|
| one at a time | 45 | 1×45 | 0 | 147 / 260 / 281 | 3 / 8 | 0 | 5.4 | 27 + 27 + 27 |
| 4, no wait, no condition | 23 | 4×6, 3×2, 1×15 | 5 | 46 / 71 / 75 | 4 / 22 | 2 | 8.8 | 18 + 18 + 27 |
| pilot: 4, no wait, four ready | 24 | 4×7, 1×17 | 6 | 48 / 80 / 84 | 4 / 20 | 2 | 8.5 | 18 + 18 + 27 |
| pilot, four that may share | 24 | 4×7, 1×17 | 6 | 48 / 80 / 84 | 4 / 20 | 2 | 8.5 | 18 + 18 + 27 |
| pilot, four that fit together | 24 | 4×7, 1×17 | 6 | 48 / 80 / 84 | 4 / 20 | 2 | 8.5 | 18 + 18 + 27 |
| pilot, never Lean with Agda | 29 | 4×3, 3×1, 2×5, 1×20 | 23 | 68 / 145 / 149 | 4 / 14 | 1 | 7.2 | 17 + 17 + 27 |
| pilot, but the generated lists may be shared | 23 | 4×7, 2×1, 1×15 | 5 | 46 / 73 / 76 | 4 / 21 | 2 | 8.8 | 18 + 18 + 27 |
| I35's widest: 8, 5 min, shared lists, stacks, audit entries | 16 | 8×1, 6×2, 4×1, 3×3, 2×3, 1×6 | 3 | 37 / 58 / 60 | 4 / 30 | 2 | 10.6 | 15 + 15 + 27 |

### The whole day, 73 changes, nothing fails

| Policy | Runs | Batches formed (size×number) | Left out once | Wait: median / 95% / longest | Within 15 / 45 | Later than one at a time | Landed per busy hour | Runner min per landing: queue + main + own head |
|---|---:|---|---:|---|---|---:|---:|---|
| one at a time | 73 | 1×73 | 0 | 226 / 324 / 428 | 3 / 7 | 0 | 5.4 | 28 + 29 + 28 |
| 4, no wait, no condition | 41 | 4×9, 3×2, 2×1, 1×29 | 9 | 48 / 81 / 150 | 6 / 33 | 2 | 8.3 | 20 + 20 + 28 |
| pilot: 4, no wait, four ready | 43 | 4×10, 1×33 | 9 | 55 / 102 / 150 | 6 / 30 | 2 | 8.0 | 20 + 20 + 28 |
| pilot, four that may share | 43 | 4×10, 1×33 | 9 | 55 / 102 / 150 | 6 / 30 | 2 | 8.0 | 20 + 20 + 28 |
| pilot, four that fit together | 43 | 4×10, 1×33 | 9 | 55 / 102 / 150 | 6 / 30 | 2 | 8.0 | 20 + 20 + 28 |
| pilot, never Lean with Agda | 49 | 4×5, 3×2, 2×5, 1×37 | 32 | 84 / 184 / 239 | 3 / 18 | 1 | 7.1 | 18 + 19 + 28 |
| pilot, but the generated lists may be shared | 39 | 4×11, 2×1, 1×27 | 7 | 46 / 76 / 150 | 6 / 34 | 2 | 8.5 | 19 + 20 + 28 |
| I35's widest: 8, 5 min, shared lists, stacks, audit entries | 29 | 8×1, 6×3, 4×3, 3×4, 2×5, 1×13 | 8 | 37 / 63 / 140 | 7 / 51 | 2 | 9.9 | 17 + 17 + 28 |

### Its 33 Lean changes alone, nothing fails

| Policy | Runs | Batches formed (size×number) | Left out once | Wait: median / 95% / longest | Within 15 / 45 | Later than one at a time | Landed per busy hour | Runner min per landing: queue + main + own head |
|---|---:|---|---:|---|---|---:|---:|---|
| one at a time | 33 | 1×33 | 0 | 36 / 137 / 150 | 5 / 22 | 0 | 5.2 | 20 + 21 + 21 |
| 4, no wait, no condition | 30 | 2×3, 1×27 | 2 | 31 / 137 / 150 | 7 / 29 | 2 | 5.5 | 19 + 19 + 21 |
| pilot: 4, no wait, four ready | 32 | 2×1, 1×31 | 2 | 35 / 137 / 150 | 6 / 25 | 2 | 5.3 | 20 + 20 + 21 |
| pilot, four that may share | 32 | 2×1, 1×31 | 2 | 35 / 137 / 150 | 6 / 25 | 2 | 5.3 | 20 + 20 + 21 |
| pilot, four that fit together | 33 | 1×33 | 0 | 36 / 137 / 150 | 5 / 22 | 0 | 5.2 | 20 + 21 + 21 |
| pilot, never Lean with Agda | 32 | 2×1, 1×31 | 2 | 35 / 137 / 150 | 6 / 25 | 2 | 5.3 | 20 + 20 + 21 |
| pilot, but the generated lists may be shared | 30 | 4×1, 1×29 | 0 | 27 / 137 / 150 | 6 / 26 | 1 | 5.5 | 19 + 19 + 21 |
| I35's widest: 8, 5 min, shared lists, stacks, audit entries | 22 | 3×2, 2×7, 1×13 | 3 | 24 / 140 / 140 | 4 / 29 | 9 | 6.6 | 14 + 14 + 21 |

### The same 33, all ready at once, nothing fails

| Policy | Runs | Batches formed (size×number) | Left out once | Wait: median / 95% / longest | Within 15 / 45 | Later than one at a time | Landed per busy hour | Runner min per landing: queue + main + own head |
|---|---:|---|---:|---|---|---:|---:|---|
| one at a time | 33 | 1×33 | 0 | 222 / 373 / 381 | 1 / 3 | 0 | 5.2 | 20 + 21 + 21 |
| 4, no wait, no condition | 29 | 4×1, 2×1, 1×27 | 17 | 197 / 343 / 352 | 1 / 5 | 2 | 5.6 | 18 + 19 + 21 |
| pilot: 4, no wait, four ready | 29 | 4×1, 2×1, 1×27 | 17 | 197 / 343 / 352 | 1 / 5 | 2 | 5.6 | 18 + 19 + 21 |
| pilot, four that may share | 29 | 4×1, 2×1, 1×27 | 17 | 197 / 343 / 352 | 1 / 5 | 2 | 5.6 | 18 + 19 + 21 |
| pilot, four that fit together | 30 | 4×1, 1×29 | 14 | 197 / 351 / 359 | 1 / 5 | 2 | 5.5 | 19 + 19 + 21 |
| pilot, never Lean with Agda | 29 | 4×1, 2×1, 1×27 | 17 | 197 / 343 / 352 | 1 / 5 | 2 | 5.6 | 18 + 19 + 21 |
| pilot, but the generated lists may be shared | 19 | 4×4, 3×1, 1×14 | 5 | 148 / 263 / 272 | 1 / 5 | 1 | 7.3 | 12 + 12 + 21 |
| I35's widest: 8, 5 min, shared lists, stacks, audit entries | 8 | 8×3, 4×1, 2×1, 1×3 | 25 | 134 / 191 / 191 | 0 / 8 | 2 | 10.4 | 5 + 6 + 21 |

### The whole day: the pilot, with failures and one transient failure

| Failures | Chance | Policy | Landed / returned / behind a returned one | Runs | Wait of the changes that land both ways: median / 95% | Wait of all arrivals: median / 90% | Verdict for all tested: median | Landed per busy hour | Runner min per landing | Later than one at a time | Slower median in |
|---|---:|---|---|---:|---|---|---:|---:|---:|---:|---:|
| each by itself | 0% | one at a time | 73.0 / 0.0 / 0.0 | 74.0 | 235 / 334 | 235 / 329 | 235 | 5.4 | 85 | - | - |
| each by itself | 0% | batches | 73.0 / 0.0 / 0.0 | 43.0 | 66 / 138 | 66 / 107 | 66 | 7.5 | 68 | 2.0 | 0% |
| each by itself | 2% | one at a time | 69.4 / 1.4 / 2.1 | 71.8 | 231 / 333 | 235 / 332 | 231 | 5.3 | 87 | - | - |
| each by itself | 2% | batches | 69.4 / 1.4 / 2.1 | 43.3 | 79 / 156 | 84 / 160 | 80 | 7.1 | 72 | 3.5 | 0% |
| each by itself | 5% | one at a time | 65.7 / 3.6 / 3.6 | 70.3 | 224 / 331 | 237 / 381 | 226 | 5.1 | 90 | - | - |
| each by itself | 5% | batches | 65.7 / 3.6 / 3.6 | 46.3 | 122 / 222 | 134 / 289 | 123 | 6.3 | 77 | 9.2 | 5% |
| each by itself | 10% | one at a time | 58.5 / 6.9 / 7.6 | 66.3 | 205 / 310 | 241 / never | 209 | 4.8 | 96 | - | - |
| each by itself | 10% | batches | 58.5 / 6.9 / 7.6 | 50.0 | 178 / 296 | 213 / never | 180 | 5.2 | 88 | 21.6 | 33% |
| three neighbours at a time | 0% | one at a time | 73.0 / 0.0 / 0.0 | 74.0 | 235 / 334 | 235 / 329 | 235 | 5.4 | 85 | - | - |
| three neighbours at a time | 0% | batches | 73.0 / 0.0 / 0.0 | 43.0 | 66 / 138 | 66 / 107 | 66 | 7.5 | 68 | 2.0 | 0% |
| three neighbours at a time | 2% | one at a time | 69.2 / 1.4 / 2.4 | 71.5 | 231 / 334 | 235 / 330 | 231 | 5.3 | 87 | - | - |
| three neighbours at a time | 2% | batches | 69.2 / 1.4 / 2.4 | 42.5 | 73 / 148 | 74 / 115 | 73 | 7.2 | 71 | 3.2 | 0% |
| three neighbours at a time | 5% | one at a time | 65.1 / 3.6 / 4.3 | 69.7 | 223 / 329 | 236 / 395 | 227 | 5.1 | 91 | - | - |
| three neighbours at a time | 5% | batches | 65.1 / 3.6 / 4.3 | 43.8 | 82 / 165 | 88 / 224 | 85 | 6.6 | 76 | 6.3 | 3% |
| three neighbours at a time | 10% | one at a time | 59.7 / 6.7 / 6.6 | 67.3 | 205 / 318 | 241 / never | 213 | 4.8 | 96 | - | - |
| three neighbours at a time | 10% | batches | 59.7 / 6.7 / 6.6 | 46.3 | 114 / 233 | 144 / never | 120 | 5.7 | 84 | 11.4 | 14% |
| each by itself, and one pair that fails only together | 0% | one at a time | 71.9 / 1.0 / 0.1 | 73.9 | 231 / 334 | 236 / 332 | 235 | 5.3 | 85 | - | - |
| each by itself, and one pair that fails only together | 0% | batches | 71.9 / 1.0 / 0.1 | 45.0 | 74 / 174 | 75 / 150 | 74 | 7.1 | 70 | 2.5 | 0% |
| each by itself, and one pair that fails only together | 2% | one at a time | 68.4 / 2.3 / 2.3 | 71.7 | 231 / 333 | 236 / 333 | 231 | 5.2 | 88 | - | - |
| each by itself, and one pair that fails only together | 2% | batches | 68.4 / 2.3 / 2.3 | 45.5 | 96 / 203 | 107 / 204 | 102 | 6.6 | 74 | 4.4 | 0% |
| each by itself, and one pair that fails only together | 5% | one at a time | 64.8 / 4.5 / 3.7 | 70.2 | 224 / 329 | 237 / 410 | 225 | 5.0 | 91 | - | - |
| each by itself, and one pair that fails only together | 5% | batches | 64.8 / 4.5 / 3.7 | 48.4 | 134 / 249 | 143 / 363 | 133 | 5.9 | 79 | 10.9 | 7% |
| each by itself, and one pair that fails only together | 10% | one at a time | 57.8 / 7.6 / 7.6 | 66.3 | 205 / 310 | 243 / never | 209 | 4.7 | 97 | - | - |
| each by itself, and one pair that fails only together | 10% | batches | 57.8 / 7.6 / 7.6 | 51.9 | 190 / 321 | 229 / never | 192 | 4.9 | 90 | 24.7 | 42% |

### The reviewed round: the pilot, with failures and one transient failure

| Failures | Chance | Policy | Landed / returned / behind a returned one | Runs | Wait of the changes that land both ways: median / 95% | Wait of all arrivals: median / 90% | Verdict for all tested: median | Landed per busy hour | Runner min per landing | Later than one at a time | Slower median in |
|---|---:|---|---|---:|---|---|---:|---:|---:|---:|---:|
| each by itself | 0% | one at a time | 45.0 / 0.0 / 0.0 | 46.0 | 147 / 270 | 147 / 267 | 147 | 5.3 | 82 | - | - |
| each by itself | 0% | batches | 45.0 / 0.0 / 0.0 | 24.0 | 57 / 107 | 57 / 100 | 57 | 7.8 | 64 | 2.1 | 0% |
| each by itself | 2% | one at a time | 43.5 / 0.9 / 0.6 | 45.4 | 147 / 270 | 151 / 269 | 147 | 5.1 | 83 | - | - |
| each by itself | 2% | batches | 43.5 / 0.9 / 0.6 | 25.3 | 73 / 116 | 73 / 139 | 73 | 7.2 | 67 | 3.7 | 2% |
| each by itself | 5% | one at a time | 41.7 / 2.3 / 1.0 | 45.0 | 147 / 269 | 157 / 273 | 147 | 5.0 | 86 | - | - |
| each by itself | 5% | batches | 41.7 / 2.3 / 1.0 | 28.2 | 103 / 174 | 109 / 199 | 103 | 6.3 | 72 | 7.8 | 15% |
| each by itself | 10% | one at a time | 38.1 / 4.5 / 2.4 | 43.6 | 147 / 269 | 165 / never | 147 | 4.7 | 90 | - | - |
| each by itself | 10% | batches | 38.1 / 4.5 / 2.4 | 32.0 | 119 / 250 | 148 / never | 120 | 5.2 | 82 | 14.4 | 38% |

### The whole day: the pilot, never Lean with Agda, with failures and one transient failure

| Failures | Chance | Policy | Landed / returned / behind a returned one | Runs | Wait of the changes that land both ways: median / 95% | Wait of all arrivals: median / 90% | Verdict for all tested: median | Landed per busy hour | Runner min per landing | Later than one at a time | Slower median in |
|---|---:|---|---|---:|---|---|---:|---:|---:|---:|---:|
| each by itself | 0% | one at a time | 73.0 / 0.0 / 0.0 | 74.0 | 235 / 334 | 235 / 329 | 235 | 5.4 | 85 | - | - |
| each by itself | 0% | batches | 73.0 / 0.0 / 0.0 | 50.0 | 98 / 205 | 98 / 172 | 98 | 6.8 | 65 | 1.1 | 0% |
| each by itself | 2% | one at a time | 69.4 / 1.4 / 2.1 | 71.8 | 231 / 333 | 235 / 332 | 231 | 5.3 | 87 | - | - |
| each by itself | 2% | batches | 69.4 / 1.4 / 2.1 | 50.8 | 106 / 216 | 113 / 217 | 110 | 6.4 | 68 | 2.6 | 0% |
| each by itself | 5% | one at a time | 65.7 / 3.6 / 3.6 | 70.3 | 224 / 331 | 237 / 381 | 226 | 5.1 | 90 | - | - |
| each by itself | 5% | batches | 65.7 / 3.6 / 3.6 | 53.2 | 150 / 248 | 164 / 308 | 153 | 5.9 | 73 | 7.8 | 7% |
| each by itself | 10% | one at a time | 58.5 / 6.9 / 7.6 | 66.3 | 205 / 310 | 241 / never | 209 | 4.8 | 96 | - | - |
| each by itself | 10% | batches | 58.5 / 6.9 / 7.6 | 54.2 | 176 / 277 | 206 / never | 177 | 5.2 | 82 | 15.2 | 21% |

### The whole day: I35's widest rule, with failures and one transient failure

| Failures | Chance | Policy | Landed / returned / behind a returned one | Runs | Wait of the changes that land both ways: median / 95% | Wait of all arrivals: median / 90% | Verdict for all tested: median | Landed per busy hour | Runner min per landing | Later than one at a time | Slower median in |
|---|---:|---|---|---:|---|---|---:|---:|---:|---:|---:|
| each by itself | 0% | one at a time | 73.0 / 0.0 / 0.0 | 74.0 | 235 / 334 | 235 / 329 | 235 | 5.4 | 85 | - | - |
| each by itself | 0% | batches | 73.0 / 0.0 / 0.0 | 28.4 | 42 / 87 | 42 / 72 | 42 | 9.1 | 59 | 3.3 | 0% |
| each by itself | 2% | one at a time | 69.4 / 1.4 / 2.1 | 71.8 | 231 / 333 | 235 / 332 | 231 | 5.3 | 87 | - | - |
| each by itself | 2% | batches | 69.4 / 1.4 / 2.1 | 30.8 | 56 / 125 | 63 / 128 | 58 | 8.1 | 62 | 6.2 | 0% |
| each by itself | 5% | one at a time | 65.7 / 3.6 / 3.6 | 70.3 | 224 / 331 | 237 / 381 | 226 | 5.1 | 90 | - | - |
| each by itself | 5% | batches | 65.7 / 3.6 / 3.6 | 37.1 | 136 / 239 | 150 / 294 | 139 | 6.5 | 70 | 16.3 | 18% |
| each by itself | 10% | one at a time | 58.5 / 6.9 / 7.6 | 66.3 | 205 / 310 | 241 / never | 209 | 4.8 | 96 | - | - |
| each by itself | 10% | batches | 58.5 / 6.9 / 7.6 | 47.4 | 244 / 364 | 276 / never | 244 | 4.7 | 85 | 35.6 | 64% |

### What the pilot saves over the whole day, in minutes: costs low

| Chance | median wait | 95% wait | busy time | runner minutes | without main's runs | slower median in |
|---|---:|---:|---:|---:|---:|---:|
| 0% | +183 | +245 | +273 | +1126 | +553 | 0% |
| 5% | +123 | +145 | +187 | +830 | +305 | 3% |
| 10% | +62 | +67 | +98 | +500 | +41 | 16% |
| 15% | +16 | -0 | +22 | +196 | -193 | 43% |
| 20% | -29 | -57 | -43 | -57 | -387 | 64% |
| 25% | -64 | -119 | -111 | -321 | -588 | 83% |
| 30% | -98 | -168 | -163 | -507 | -732 | 95% |
| 40% | -148 | -257 | -257 | -857 | -1004 | 99% |

Nothing saved from about: median wait 17%; 95% wait 15%; busy time 17%; runner minutes 19%; without main's runs 11%.

### What the pilot saves over the whole day, in minutes: costs middle

| Chance | median wait | 95% wait | busy time | runner minutes | without main's runs | slower median in |
|---|---:|---:|---:|---:|---:|---:|
| 0% | +166 | +196 | +236 | +1199 | +588 | 0% |
| 5% | +91 | +94 | +136 | +859 | +312 | 5% |
| 10% | +25 | +9 | +37 | +505 | +38 | 33% |
| 15% | -25 | -64 | -47 | +198 | -197 | 62% |
| 20% | -72 | -124 | -115 | -58 | -389 | 84% |
| 25% | -110 | -190 | -187 | -321 | -588 | 95% |
| 30% | -145 | -242 | -241 | -508 | -733 | 99% |
| 40% | -199 | -338 | -341 | -857 | -1004 | 100% |

Nothing saved from about: median wait 13%; 95% wait 11%; busy time 12%; runner minutes 19%; without main's runs 11%.

### What the pilot saves over the whole day, in minutes: costs high

| Chance | median wait | 95% wait | busy time | runner minutes | without main's runs | slower median in |
|---|---:|---:|---:|---:|---:|---:|
| 0% | +97 | +81 | +134 | +1303 | +638 | 0% |
| 5% | +6 | -33 | +2 | +903 | +330 | 41% |
| 10% | -68 | -133 | -114 | +514 | +40 | 77% |
| 15% | -125 | -219 | -211 | +196 | -198 | 89% |
| 20% | -176 | -289 | -289 | -58 | -389 | 97% |
| 25% | -219 | -365 | -369 | -321 | -588 | 98% |
| 30% | -260 | -426 | -430 | -508 | -733 | 100% |
| 40% | -315 | -533 | -540 | -857 | -1004 | 100% |

Nothing saved from about: median wait 5%; 95% wait 4%; busy time 5%; runner minutes 19%; without main's runs 11%.

### What the pilot saves over the whole day, in minutes: costs middle, with today's queue and I37's 72 s

| Chance | median wait | 95% wait | busy time | runner minutes | without main's runs | slower median in |
|---|---:|---:|---:|---:|---:|---:|
| 0% | +93 | +125 | +164 | +1017 | +501 | 0% |
| 5% | +54 | +64 | +104 | +823 | +319 | 8% |
| 10% | +16 | +4 | +35 | +546 | +94 | 32% |
| 15% | -20 | -51 | -30 | +257 | -136 | 64% |
| 20% | -53 | -96 | -87 | -3 | -338 | 84% |
| 25% | -80 | -146 | -145 | -261 | -538 | 95% |
| 30% | -103 | -182 | -185 | -439 | -678 | 99% |
| 40% | -139 | -254 | -266 | -799 | -955 | 100% |

Nothing saved from about: median wait 12%; 95% wait 10%; busy time 13%; runner minutes 20%; without main's runs 12%.

### What the pilot, never Lean with Agda, saves over the whole day, in minutes: costs low

| Chance | median wait | 95% wait | busy time | runner minutes | without main's runs | slower median in |
|---|---:|---:|---:|---:|---:|---:|
| 0% | +152 | +152 | +192 | +1402 | +694 | 0% |
| 5% | +90 | +95 | +124 | +1104 | +500 | 3% |
| 10% | +48 | +51 | +68 | +861 | +342 | 15% |
| 15% | +19 | +11 | +23 | +668 | +215 | 34% |
| 20% | -12 | -25 | -19 | +499 | +102 | 60% |
| 25% | -35 | -62 | -59 | +337 | -8 | 74% |
| 30% | -56 | -93 | -92 | +206 | -97 | 86% |
| 40% | -96 | -156 | -161 | -72 | -285 | 99% |

Nothing saved from about: median wait 18%; 95% wait 17%; busy time 18%; runner minutes 37%; without main's runs 25%.

### What the pilot, never Lean with Agda, saves over the whole day, in minutes: costs middle

| Chance | median wait | 95% wait | busy time | runner minutes | without main's runs | slower median in |
|---|---:|---:|---:|---:|---:|---:|
| 0% | +136 | +131 | +173 | +1434 | +709 | 0% |
| 5% | +71 | +73 | +98 | +1094 | +495 | 7% |
| 10% | +31 | +28 | +43 | +858 | +341 | 21% |
| 15% | +2 | -13 | -3 | +666 | +214 | 47% |
| 20% | -28 | -49 | -45 | +501 | +102 | 67% |
| 25% | -51 | -85 | -85 | +340 | -7 | 82% |
| 30% | -72 | -117 | -119 | +208 | -96 | 95% |
| 40% | -114 | -181 | -189 | -74 | -286 | 99% |

Nothing saved from about: median wait 15%; 95% wait 13%; busy time 15%; runner minutes 37%; without main's runs 25%.

### What the pilot, never Lean with Agda, saves over the whole day, in minutes: costs high

| Chance | median wait | 95% wait | busy time | runner minutes | without main's runs | slower median in |
|---|---:|---:|---:|---:|---:|---:|
| 0% | +80 | +79 | +98 | +1345 | +667 | 0% |
| 5% | +25 | +13 | +29 | +1071 | +485 | 26% |
| 10% | -13 | -36 | -27 | +853 | +339 | 61% |
| 15% | -43 | -77 | -74 | +670 | +215 | 74% |
| 20% | -77 | -118 | -119 | +502 | +102 | 87% |
| 25% | -101 | -156 | -163 | +337 | -9 | 96% |
| 30% | -124 | -190 | -198 | +204 | -99 | 99% |
| 40% | -170 | -258 | -270 | -78 | -288 | 100% |

Nothing saved from about: median wait 8%; 95% wait 6%; busy time 8%; runner minutes 37%; without main's runs 25%.

### What the pilot, never Lean with Agda, saves over the whole day, in minutes: costs middle, with today's queue and I37's 72 s

| Chance | median wait | 95% wait | busy time | runner minutes | without main's runs | slower median in |
|---|---:|---:|---:|---:|---:|---:|
| 0% | +84 | +102 | +125 | +1258 | +625 | 0% |
| 5% | +46 | +45 | +75 | +1059 | +479 | 11% |
| 10% | +19 | +11 | +31 | +854 | +338 | 26% |
| 15% | -6 | -20 | -8 | +666 | +210 | 53% |
| 20% | -28 | -47 | -42 | +499 | +100 | 73% |
| 25% | -45 | -71 | -74 | +335 | -8 | 82% |
| 30% | -63 | -95 | -101 | +199 | -98 | 97% |
| 40% | -92 | -140 | -155 | -66 | -276 | 100% |

Nothing saved from about: median wait 14%; 95% wait 12%; busy time 14%; runner minutes 38%; without main's runs 25%.

### ... at 5%, by the cost of a further member (other costs middle)

| Minutes each | median wait | 95% wait | busy time | runner minutes | without main's runs | slower median in |
|---|---:|---:|---:|---:|---:|---:|
| 1 | +91 | +94 | +136 | +859 | +312 | 5% |
| 2 | +68 | +56 | +98 | +878 | +320 | 11% |
| 3 | +41 | +21 | +60 | +885 | +323 | 19% |
| 5 | -10 | -52 | -19 | +905 | +331 | 54% |
| 7 | -62 | -126 | -99 | +906 | +332 | 79% |
| 10 | -141 | -239 | -218 | +906 | +332 | 100% |

### ... the same, never Lean with Agda

| Minutes each | median wait | 95% wait | busy time | runner minutes | without main's runs | slower median in |
|---|---:|---:|---:|---:|---:|---:|
| 1 | +71 | +73 | +98 | +1094 | +495 | 7% |
| 2 | +53 | +49 | +71 | +1092 | +493 | 10% |
| 3 | +35 | +27 | +45 | +1080 | +489 | 22% |
| 5 | -1 | -22 | -6 | +1073 | +486 | 48% |
| 7 | -37 | -73 | -58 | +1075 | +487 | 68% |
| 10 | -90 | -149 | -135 | +1070 | +484 | 99% |

### ... at 5%, one cost at a time (the others middle)

| Cost | median wait | 95% wait | busy time | runner minutes | without main's runs | slower median in |
|---|---:|---:|---:|---:|---:|---:|
| neither | +111 | +124 | +168 | +846 | +312 | 4% |
| mixed run 0 s longer | +99 | +105 | +147 | +855 | +314 | 5% |
| mixed run 189 s longer | +73 | +64 | +107 | +876 | +319 | 8% |
| no early build: 0 s | +102 | +111 | +154 | +848 | +310 | 5% |
| no early build: 142 s | +76 | +70 | +110 | +868 | +316 | 7% |
| both at their most | +57 | +41 | +80 | +884 | +323 | 14% |

### ... at 5%, when the same changes arrive over a longer time

| Times as long | median wait | 95% wait | busy time | runner minutes | without main's runs | slower median in |
|---|---:|---:|---:|---:|---:|---:|
| 1 | +91 | +94 | +136 | +859 | +312 | 5% |
| 1.25 | +66 | +71 | +122 | +840 | +321 | 7% |
| 1.5 | +50 | +62 | +117 | +770 | +292 | 7% |
| 2 | +24 | +22 | +82 | +535 | +206 | 4% |
| 3 | +2 | -4 | +26 | +131 | +36 | 6% |

### ... at 5%, for the Lean changes alone

| Traffic | median wait | 95% wait | busy time | runner minutes | without main's runs | slower median in |
|---|---:|---:|---:|---:|---:|---:|
| as recorded | +2 | -1 | +3 | +34 | +16 | 7% |
| all ready at once | +22 | +18 | +17 | +136 | +65 | 10% |
