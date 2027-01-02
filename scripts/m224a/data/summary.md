# Step M224A: the tables that `scripts/m224/tables.py` makes

## adopted

| Case | Now, ms | Quick, ms | Paired difference | Range | Faster rounds | Control | Round 0 | Verdict |
| --- | ---: | ---: | ---: | --- | ---: | --- | ---: | --- |
| bakery-24, lines, right | 193 | 215 | +9 | -1 to +55 | 1 of 4 | +32 (-27 to +57) | -14 | within 100 ms |
| bakery-24, lines, first | 94 | 62 | -28 | -46 to -13 | 4 of 4 | +7 (-42 to +33) | -34 | within 100 ms |
| bakery-24, lines, middle | 194 | 69 | -125 | -133 to -101 | 4 of 4 | -32 (-63 to +75) | -106 | faster |
| bakery-24, lines, last | 470 | 97 | -374 | -434 to -283 | 4 of 4 | +73 (-51 to +192) | -337 | faster |
| dense-9-8, lines, right | 143 | 156 | +22 | -26 to +41 | 1 of 4 | -9 (-102 to +28) | -13 | within 100 ms |
| dense-9-8, lines, first | 60 | 36 | -24 | -32 to -6 | 4 of 4 | +17 (+1 to +25) | -23 | within 100 ms |
| dense-9-8, lines, middle | 150 | 69 | -71 | -129 to -64 | 4 of 4 | +13 (-99 to +37) | -108 | within 100 ms |
| dense-9-8, lines, last | 245 | 103 | -140 | -184 to -113 | 4 of 4 | -23 (-131 to +45) | -183 | faster |
| dense-28-40, lines, right | 348 | 313 | -51 | -130 to +17 | 3 of 4 | -17 (-70 to +152) | +40 | within 100 ms |
| dense-28-40, lines, first | 198 | 71 | -127 | -141 to -126 | 4 of 4 | -3 (-81 to +76) | -125 | faster |
| dense-28-40, lines, middle | 645 | 146 | -500 | -537 to -418 | 4 of 4 | -104 (-186 to +180) | -556 | faster |
| dense-28-40, lines, last | 1,039 | 236 | -777 | -979 to -592 | 4 of 4 | -133 (-219 to +187) | -594 | faster |
| dense-56-95, lines, right | 905 | 985 | +68 | -125 to +385 | 1 of 4 | +249 (+20 to +405) | +155 | within 100 ms |
| dense-56-95, lines, first | 728 | 176 | -552 | -593 to -411 | 4 of 4 | +101 (-209 to +378) | -384 | faster |
| dense-56-95, lines, middle | 2,474 | 456 | -1,945 | -2,193 to -1,593 | 4 of 4 | -122 (-701 to -5) | -1,620 | faster |
| dense-56-95, lines, last | 3,709 | 681 | -3,010 | -3,178 to -2,773 | 4 of 4 | +1,072 (-294 to +1,101) | -2,610 | faster |
| fill-26-25, lines, right | 294 | 233 | -64 | -80 to +89 | 3 of 4 | +55 (+22 to +101) | -2 | within 100 ms |
| fill-26-25, lines, first | 116 | 63 | -53 | -71 to -45 | 4 of 4 | -0 (-52 to +39) | -34 | within 100 ms |
| fill-26-25, lines, middle | 282 | 98 | -182 | -213 to -169 | 4 of 4 | -24 (-91 to +127) | -140 | faster |
| fill-26-25, lines, last | 560 | 166 | -372 | -447 to -312 | 4 of 4 | -19 (-220 to +231) | -299 | faster |
| bakery-160, lines, right | 2,232 | 2,252 | -70 | -352 to +587 | 2 of 4 | -456 (-868 to -55) | +263 | within 100 ms |
| bakery-160, lines, first | 961 | 1,028 | -40 | -212 to +371 | 2 of 4 | +42 (-86 to +206) | +191 | within 100 ms |
| bakery-160, lines, middle | 1,323 | 1,429 | +22 | -316 to +451 | 2 of 4 | -78 (-842 to +225) | +493 | within 100 ms |
| bakery-160, lines, last | 1,688 | 1,583 | -68 | -438 to +218 | 3 of 4 | -218 (-766 to +581) | +295 | within 100 ms |
| exams-11, lines, right | 3,635 | 3,317 | -411 | -874 to +379 | 3 of 4 | +51 (-416 to +637) | +215 | open |
| exams-11, lines, first | 1,160 | 1,078 | -82 | -681 to +215 | 2 of 4 | -229 (-458 to +486) | +169 | within 100 ms |
| exams-11, lines, middle | 9,632 | 2,711 | -6,755 | -8,401 to -6,547 | 4 of 4 | -1,972 (-3,258 to -794) | -7,136 | faster |
| exams-11, lines, last | 9,326 | 3,190 | -6,472 | -7,307 to -5,417 | 4 of 4 | -1,557 (-2,371 to -788) | -8,234 | faster |
- over 100 ms slower: dense-56-95, lines, right, round 0: +155 ms, control +59
- over 100 ms slower: dense-56-95, lines, right, round 2: +120 ms, control +405
- over 100 ms slower: dense-56-95, lines, right, round 4: +385 ms, control +20
- over 100 ms slower: bakery-160, lines, right, round 0: +263 ms, control +316
- over 100 ms slower: bakery-160, lines, right, round 4: +587 ms, control -55
- over 100 ms slower: bakery-160, lines, first, round 0: +191 ms, control +396
- over 100 ms slower: bakery-160, lines, first, round 4: +371 ms, control +18
- over 100 ms slower: bakery-160, lines, middle, round 0: +493 ms, control +61
- over 100 ms slower: bakery-160, lines, middle, round 2: +175 ms, control +225
- over 100 ms slower: bakery-160, lines, middle, round 4: +451 ms, control -105
- over 100 ms slower: bakery-160, lines, last, round 0: +295 ms, control +287
- over 100 ms slower: bakery-160, lines, last, round 4: +218 ms, control -766
- over 100 ms slower: exams-11, lines, right, round 0: +215 ms, control +262
- over 100 ms slower: exams-11, lines, right, round 4: +379 ms, control +30
- over 100 ms slower: exams-11, lines, first, round 0: +169 ms, control +281
- over 100 ms slower: exams-11, lines, first, round 2: +215 ms, control +486
- over 100 ms slower: exams-11, lines, first, round 4: +129 ms, control -458

| Case | Way | syntax | request | evidence | check | reason | words | theorem_ | end | display | Sum | Whole | Sum less whole |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| bakery-24, lines, right | now | 4 | 0 | 11 | 100 |  |  | 6 | 0 | 72 | 193 | 187 | +2 |
| bakery-24, lines, right | quick | 5 | 1 | 13 | 101 |  |  | 7 | 0 | 82 | 212 | 215 | -8 |
| bakery-24, lines, first | now | 4 | 0 | 10 | 31 | 32 | 0 |  | 1 | 0 | 80 | 91 | -3 |
| bakery-24, lines, first | quick | 4 | 1 | 12 | 39 | 5 | 0 |  | 0 | 0 | 63 | 62 | -2 |
| bakery-24, lines, middle | now | 5 | 0 | 11 | 49 | 106 | 0 |  | 4 | 0 | 178 | 177 | -1 |
| bakery-24, lines, middle | quick | 4 | 0 | 10 | 49 | 4 | 0 |  | 0 | 0 | 67 | 69 | -1 |
| bakery-24, lines, last | now | 4 | 0 | 10 | 87 | 328 | 0 |  | 14 | 0 | 438 | 433 | +7 |
| bakery-24, lines, last | quick | 4 | 0 | 11 | 85 | 5 | 0 |  | 0 | 0 | 105 | 97 | +7 |
| dense-9-8, lines, right | now | 3 | 0 | 8 | 87 |  |  | 5 | 0 | 44 | 148 | 140 | +3 |
| dense-9-8, lines, right | quick | 3 | 0 | 9 | 87 |  |  | 4 | 0 | 49 | 153 | 156 | -8 |
| dense-9-8, lines, first | now | 3 | 0 | 7 | 17 | 22 | 0 |  | 1 | 0 | 50 | 52 | -2 |
| dense-9-8, lines, first | quick | 3 | 0 | 7 | 16 | 2 | 0 |  | 0 | 0 | 28 | 36 | -1 |
| dense-9-8, lines, middle | now | 3 | 0 | 9 | 43 | 84 | 0 |  | 3 | 0 | 142 | 137 | -1 |
| dense-9-8, lines, middle | quick | 3 | 0 | 9 | 51 | 3 | 0 |  | 0 | 0 | 68 | 69 | -1 |
| dense-9-8, lines, last | now | 3 | 0 | 8 | 74 | 143 | 0 |  | 5 | 0 | 236 | 238 | -1 |
| dense-9-8, lines, last | quick | 4 | 0 | 11 | 92 | 3 | 0 |  | 0 | 0 | 112 | 103 | -5 |
| dense-28-40, lines, right | now | 4 | 0 | 11 | 232 |  |  | 7 | 0 | 84 | 343 | 319 | -1 |
| dense-28-40, lines, right | quick | 5 | 1 | 15 | 219 |  |  | 5 | 0 | 60 | 306 | 313 | +9 |
| dense-28-40, lines, first | now | 6 | 0 | 18 | 62 | 128 | 0 |  | 4 | 0 | 214 | 221 | -1 |
| dense-28-40, lines, first | quick | 5 | 0 | 16 | 46 | 7 | 0 |  | 0 | 0 | 74 | 71 | -2 |
| dense-28-40, lines, middle | now | 5 | 1 | 15 | 173 | 428 | 0 |  | 16 | 0 | 638 | 650 | +6 |
| dense-28-40, lines, middle | quick | 4 | 0 | 12 | 127 | 7 | 0 |  | 0 | 0 | 151 | 146 | +4 |
| dense-28-40, lines, last | now | 6 | 0 | 18 | 296 | 674 | 0 |  | 27 | 0 | 1,021 | 1,050 | -8 |
| dense-28-40, lines, last | quick | 4 | 0 | 12 | 216 | 7 | 0 |  | 1 | 0 | 239 | 236 | +2 |
| dense-56-95, lines, right | now | 6 | 1 | 20 | 633 |  |  | 12 | 1 | 118 | 793 | 897 | -8 |
| dense-56-95, lines, right | quick | 6 | 0 | 26 | 633 |  |  | 14 | 1 | 178 | 948 | 985 | -35 |
| dense-56-95, lines, first | now | 8 | 0 | 25 | 119 | 530 | 0 |  | 18 | 0 | 698 | 643 | +10 |
| dense-56-95, lines, first | quick | 7 | 1 | 28 | 116 | 40 | 0 |  | 1 | 0 | 194 | 176 | +1 |
| dense-56-95, lines, middle | now | 7 | 1 | 26 | 393 | 1,704 | 0 |  | 92 | 0 | 2,219 | 2,513 | -203 **claim 1 fails** |
| dense-56-95, lines, middle | quick | 5 | 0 | 20 | 349 | 38 | 0 |  | 1 | 0 | 413 | 456 | -23 |
| dense-56-95, lines, last | now | 6 | 0 | 23 | 674 | 2,749 | 0 |  | 157 | 0 | 3,752 | 3,539 | +226 **claim 1 fails** |
| dense-56-95, lines, last | quick | 6 | 0 | 27 | 687 | 44 | 0 |  | 1 | 0 | 768 | 681 | +9 |
| fill-26-25, lines, right | now | 6 | 1 | 16 | 171 |  |  | 8 | 0 | 109 | 321 | 285 | +4 |
| fill-26-25, lines, right | quick | 6 | 0 | 12 | 142 |  |  | 5 | 0 | 73 | 240 | 233 | +3 |
| fill-26-25, lines, first | now | 7 | 1 | 16 | 50 | 48 | 0 |  | 2 | 0 | 125 | 117 | -2 |
| fill-26-25, lines, first | quick | 5 | 0 | 12 | 44 | 4 | 0 |  | 0 | 0 | 65 | 63 | +5 |
| fill-26-25, lines, middle | now | 6 | 0 | 14 | 96 | 176 | 0 |  | 6 | 0 | 300 | 300 | -1 |
| fill-26-25, lines, middle | quick | 5 | 0 | 12 | 73 | 4 | 0 |  | 0 | 0 | 95 | 98 | -3 |
| fill-26-25, lines, last | now | 7 | 1 | 18 | 181 | 321 | 0 |  | 12 | 0 | 536 | 544 | -6 |
| fill-26-25, lines, last | quick | 5 | 0 | 12 | 137 | 4 | 0 |  | 0 | 0 | 158 | 166 | -3 |
| bakery-160, lines, right | now | 106 | 1 | 281 | 1,132 |  |  | 239 | 5 | 378 | 2,212 | 2,204 | -191 **claim 1 fails** |
| bakery-160, lines, right | quick | 121 | 1 | 295 | 1,207 |  |  | 329 | 7 | 478 | 2,454 | 2,252 | +93 |
| bakery-160, lines, first | now | 110 | 1 | 234 | 464 | 141 |  |  | 8 | 0 | 983 | 945 | +20 |
| bakery-160, lines, first | quick | 123 | 1 | 287 | 533 | 97 | 0 |  | 7 | 0 | 1,047 | 1,028 | +11 |
| bakery-160, lines, middle | now | 106 | 1 | 220 | 730 | 143 |  |  | 9 | 0 | 1,208 | 1,241 | +5 |
| bakery-160, lines, middle | quick | 161 | 1 | 291 | 827 | 91 | 0 |  | 7 | 0 | 1,378 | 1,429 | -2 |
| bakery-160, lines, last | now | 115 | 1 | 282 | 1,248 | 189 |  |  | 10 | 0 | 1,856 | 1,643 | +2 |
| bakery-160, lines, last | quick | 139 | 1 | 286 | 991 | 129 | 0 |  | 7 | 0 | 1,555 | 1,583 | +4 |
| exams-11, lines, right | now | 151 | 1 | 358 | 2,598 |  |  | 284 | 7 | 447 | 3,815 | 3,586 | +48 |
| exams-11, lines, right | quick | 134 | 1 | 295 | 2,359 |  |  | 245 | 5 | 379 | 3,421 | 3,317 | +94 |
| exams-11, lines, first | now | 129 | 1 | 298 | 549 | 221 | 0 |  | 12 | 0 | 1,213 | 1,349 | +13 |
| exams-11, lines, first | quick | 126 | 1 | 290 | 518 | 151 | 0 |  | 7 | 0 | 1,092 | 1,078 | +14 |
| exams-11, lines, middle | now | 158 | 1 | 385 | 1,984 | 7,760 |  |  | 333 | 0 | 10,644 | 10,077 | +162 |
| exams-11, lines, middle | quick | 133 | 1 | 289 | 1,974 | 169 | 0 |  | 7 | 0 | 2,597 | 2,711 | -97 |
| exams-11, lines, last | now | 138 | 1 | 353 | 2,305 | 7,159 |  |  | 337 | 0 | 10,238 | 9,109 | +411 |
| exams-11, lines, last | quick | 160 | 1 | 382 | 2,383 | 145 | 0 |  | 5 | 0 | 3,075 | 3,190 | +18 |
- other words: bakery-160, lines, first: [#: this evidence is refused, but the reason can't be read:\nmaximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_opti … and quick: [#: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0 …
- other words: bakery-160, lines, middle: [#: this evidence is refused, but the reason can't be read:\nmaximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_opti … and quick: [#: this evidence is refused: line 80 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0 …
- other words: bakery-160, lines, last: [#: this evidence is refused, but the reason can't be read:\nmaximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_opti … and quick: [#: this evidence is refused: line 160 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, 0, 0, 0, 0,  …
- other words: exams-11, lines, middle: [#: this evidence is refused, but the reason can't be read:\nmaximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_opti … and quick: [#: this evidence is refused: line 90 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, 2, 0, 0, 0, 0 …
- other words: exams-11, lines, last: [#: this evidence is refused, but the reason can't be read:\nmaximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_opti … and quick: [#: this evidence is refused: line 180 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, 0, 0, 0, 0,  …

The same words: 23 of 28 cases.
