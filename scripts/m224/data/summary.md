# Step M224: the tables that `tables.py` makes

The words of each answer are cut to 180 characters in these files. The tables are the same from the whole ones.

## exams

| Case | Now, ms | Quick, ms | Paired difference | Range | Faster rounds | Control | Round 0 | Verdict |
| --- | ---: | ---: | ---: | --- | ---: | --- | ---: | --- |
| exams-10, one, right | 1,960 | 2,095 | +138 | -442 to +633 | 2 of 8 | +14 (-798 to +766) | -384 | open |
| exams-10, one, first | 613 | 570 | -45 | -185 to +1 | 7 of 8 | +20 (-269 to +39) | -140 | within 100 ms |
| exams-10, one, middle | 5,810 | 1,281 | -4,547 | -5,248 to -4,221 | 8 of 8 | +189 (-962 to +3,062) | -4,147 | faster |
| exams-10, one, last | 9,537 | 1,618 | -7,919 | -9,768 to -7,484 | 8 of 8 | -6 (-4,449 to +641) | -8,138 | faster |
| exams-10, lines, right | 1,997 | 1,964 | +19 | -601 to +870 | 4 of 8 | -24 (-752 to +136) | +393 | within 100 ms |
| exams-10, lines, first | 714 | 571 | -103 | -414 to +247 | 6 of 8 | +65 (-360 to +334) | -228 | open |
| exams-10, lines, middle | 6,156 | 1,499 | -4,802 | -5,604 to -3,904 | 8 of 8 | -21 (-2,546 to +2,795) | -5,209 | faster |
| exams-10, lines, last | 10,029 | 1,692 | -8,120 | -10,426 to -7,617 | 8 of 8 | -106 (-3,563 to +940) | -7,929 | faster |
- over 100 ms slower: exams-10, one, right, round 1: +633 ms, control +766
- over 100 ms slower: exams-10, one, right, round 2: +122 ms, control -16
- over 100 ms slower: exams-10, one, right, round 4: +258 ms, control -19
- over 100 ms slower: exams-10, one, right, round 6: +154 ms, control +234
- over 100 ms slower: exams-10, one, right, round 7: +233 ms, control +45
- over 100 ms slower: exams-10, lines, right, round 0: +393 ms, control +270
- over 100 ms slower: exams-10, lines, right, round 2: +610 ms, control -221
- over 100 ms slower: exams-10, lines, right, round 7: +870 ms, control +136
- over 100 ms slower: exams-10, lines, first, round 2: +147 ms, control -236
- over 100 ms slower: exams-10, lines, first, round 7: +247 ms, control -25

| Case | Way | syntax | request | evidence | check | reason | words | theorem_ | end | display | Sum | Whole | Sum less whole |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| exams-10, one, right | now | 64 | 1 | 146 | 1,394 |  |  | 112 | 3 | 237 | 1,955 | 1,948 | +12 |
| exams-10, one, right | quick | 69 | 0 | 150 | 1,393 |  |  | 114 | 3 | 243 | 1,997 | 2,095 | -77 |
| exams-10, one, first | now | 64 | 1 | 148 | 266 | 129 | 0 |  | 7 | 0 | 624 | 620 | -2 |
| exams-10, one, first | quick | 65 | 0 | 150 | 273 | 80 | 0 |  | 4 | 0 | 574 | 570 | +16 |
| exams-10, one, middle | now | 65 | 1 | 149 | 954 | 4,301 | 0 |  | 243 | 0 | 5,745 | 5,819 | +89 |
| exams-10, one, middle | quick | 66 | 1 | 151 | 949 | 82 | 0 |  | 4 | 0 | 1,280 | 1,281 | -33 |
| exams-10, one, last | now | 67 | 1 | 150 | 1,321 | 8,139 |  |  | 408 | 0 | 10,451 | 9,622 | +34 |
| exams-10, one, last | quick | 69 | 1 | 152 | 1,313 | 90 | 0 |  | 4 | 0 | 1,626 | 1,618 | +5 |
| exams-10, lines, right | now | 68 | 1 | 153 | 1,360 |  |  | 123 | 3 | 241 | 2,002 | 1,992 | -11 |
| exams-10, lines, right | quick | 65 | 0 | 150 | 1,343 |  |  | 112 | 3 | 237 | 1,934 | 1,964 | -31 |
| exams-10, lines, first | now | 67 | 1 | 152 | 268 | 131 | 0 |  | 7 | 0 | 640 | 644 | +14 |
| exams-10, lines, first | quick | 66 | 1 | 158 | 268 | 77 | 0 |  | 4 | 0 | 575 | 571 | +9 |
| exams-10, lines, middle | now | 64 | 1 | 152 | 966 | 4,296 | 0 |  | 240 | 0 | 5,726 | 5,758 | +16 |
| exams-10, lines, middle | quick | 64 | 0 | 155 | 1,094 | 102 | 0 |  | 5 | 0 | 1,422 | 1,499 | +3 |
| exams-10, lines, last | now | 66 | 1 | 148 | 1,331 | 7,795 |  |  | 416 | 0 | 9,833 | 9,857 | -13 |
| exams-10, lines, last | quick | 68 | 1 | 157 | 1,294 | 88 | 0 |  | 4 | 0 | 1,608 | 1,692 | -13 |
- other words: exams-10, one, last: [#: this evidence is refused, but the reason can't be read:\nmaximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_opti … and quick: [#: this evidence is refused: line 144 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, 0, 0, 0, 0,  …
- other words: exams-10, lines, last: [#: this evidence is refused, but the reason can't be read:\nmaximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_opti … and quick: [#: this evidence is refused: line 144 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, 0, 0, 0, 0,  …

The same words: 6 of 8 cases.

## right

| Case | Now, ms | Quick, ms | Paired difference | Range | Faster rounds | Control | Round 0 | Verdict |
| --- | ---: | ---: | ---: | --- | ---: | --- | ---: | --- |
| exams-10, one, right | 1,964 | 1,909 | -56 | -607 to +674 | 12 of 16 | -2 (-756 to +510) |  | within 100 ms |
- over 100 ms slower: exams-10, one, right, round 6: +674 ms, control +43

| Case | Way | syntax | request | evidence | check | reason | words | theorem_ | end | display | Sum | Whole | Sum less whole |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| exams-10, one, right | now | 66 | 1 | 147 | 1,347 |  |  | 111 | 3 | 236 | 1,917 | 1,947 | +7 |
| exams-10, one, right | quick | 64 | 1 | 149 | 1,349 |  |  | 110 | 3 | 235 | 1,925 | 1,909 | +22 |

The same words: 1 of 1 cases.

## days

| Case | Now, ms | Quick, ms | Paired difference | Range | Faster rounds | Control | Round 0 | Verdict |
| --- | ---: | ---: | ---: | --- | ---: | --- | ---: | --- |
| bakery-300, one, right | 6,220 | 5,856 | -184 | -610 to +70 | 3 of 4 | -447 (-1,706 to -261) |  | open |
| bakery-300, one, first | 2,599 | 2,753 | +190 | -394 to +211 | 1 of 4 | -193 (-1,316 to +10) |  | open |
| bakery-300, one, middle | 3,260 | 3,185 | -1 | -1,849 to +120 | 2 of 4 | -67 (-550 to +731) |  | within 100 ms |
| bakery-300, one, last | 3,763 | 3,918 | +116 | -79 to +355 | 2 of 4 | +81 (-5 to +531) |  | open |
| bakery-300, lines, middle | 3,326 | 3,160 | -174 | -1,334 to +367 | 2 of 4 | +195 (-68 to +1,423) |  | open |
| bakery-300, lines, last | 3,945 | 3,877 | -153 | -309 to +177 | 3 of 4 | -366 (-829 to -84) |  | open |
| bakery-300, lines, right | 5,903 | 6,772 | +481 | +44 to +2,416 | 0 of 4 | -136 (-1,480 to +179) |  | slower |
| bakery-300, lines, first | 2,617 | 2,548 | -50 | -401 to -6 | 4 of 4 | -4 (-768 to +218) |  | within 100 ms |
- over 100 ms slower: bakery-300, one, first, round 1: +185 ms, control +10
- over 100 ms slower: bakery-300, one, first, round 4: +211 ms, control -340
- over 100 ms slower: bakery-300, one, first, round 5: +195 ms, control -46
- over 100 ms slower: bakery-300, one, middle, round 1: +120 ms, control -550
- over 100 ms slower: bakery-300, one, last, round 1: +236 ms, control -5
- over 100 ms slower: bakery-300, one, last, round 4: +355 ms, control +42
- over 100 ms slower: bakery-300, lines, middle, round 6: +367 ms, control -68
- over 100 ms slower: bakery-300, lines, middle, round 7: +119 ms, control +61
- over 100 ms slower: bakery-300, lines, last, round 7: +177 ms, control -84
- over 100 ms slower: bakery-300, lines, right, round 6: +890 ms, control -1,480
- over 100 ms slower: bakery-300, lines, right, round 7: +2,416 ms, control +179

| Case | Way | syntax | request | evidence | check | reason | words | theorem_ | end | display | Sum | Whole | Sum less whole |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| bakery-300, one, right | now | 342 | 1 | 653 | 2,667 |  |  | 1,101 | 16 | 1,226 | 6,039 | 6,018 | +25 |
| bakery-300, one, right | quick | 345 | 1 | 661 | 2,564 |  |  | 1,026 | 16 | 1,214 | 5,787 | 5,856 | -66 |
| bakery-300, one, first | now | 374 | 1 | 671 | 1,298 | 242 |  |  | 19 | 0 | 2,622 | 2,527 | +58 |
| bakery-300, one, first | quick | 349 | 1 | 679 | 1,333 | 262 | 0 |  | 18 | 0 | 2,716 | 2,753 | -68 |
| bakery-300, one, middle | now | 346 | 1 | 689 | 1,931 | 234 |  |  | 20 | 0 | 3,262 | 3,157 | +28 |
| bakery-300, one, middle | quick | 355 | 1 | 717 | 1,975 | 279 | 0 |  | 18 | 0 | 3,367 | 3,185 | +63 |
| bakery-300, one, last | now | 353 | 1 | 668 | 2,521 | 242 |  |  | 20 | 0 | 3,801 | 3,750 | +65 |
| bakery-300, one, last | quick | 376 | 1 | 684 | 2,509 | 329 | 0 |  | 16 | 0 | 3,933 | 3,918 | +15 |
| bakery-300, lines, middle | now | 367 | 1 | 672 | 2,003 | 242 |  |  | 21 | 0 | 3,458 | 3,261 | +15 |
| bakery-300, lines, middle | quick | 355 | 1 | 661 | 1,902 | 274 | 0 |  | 17 | 0 | 3,216 | 3,160 | +56 |
| bakery-300, lines, last | now | 361 | 1 | 722 | 2,672 | 235 |  |  | 20 | 0 | 4,023 | 3,781 | +82 |
| bakery-300, lines, last | quick | 359 | 1 | 882 | 2,814 | 335 | 0 |  | 17 | 0 | 4,582 | 3,877 | +704 **claim 1 fails** |
| bakery-300, lines, right | now | 349 | 1 | 657 | 2,688 |  |  | 1,043 | 16 | 1,223 | 6,029 | 5,924 | +169 |
| bakery-300, lines, right | quick | 349 | 1 | 686 | 2,650 |  |  | 1,063 | 17 | 1,237 | 6,035 | 6,772 | -640 **claim 1 fails** |
| bakery-300, lines, first | now | 347 | 1 | 654 | 1,312 | 238 |  |  | 20 | 0 | 2,596 | 2,619 | -19 |
| bakery-300, lines, first | quick | 345 | 1 | 688 | 1,314 | 259 | 0 |  | 18 | 0 | 2,628 | 2,548 | +82 |
- other words: bakery-300, one, first: [#: this evidence is refused, but the reason can't be read:\nmaximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_opti … and quick: [#: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0 …
- other words: bakery-300, one, middle: [#: this evidence is refused, but the reason can't be read:\nmaximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_opti … and quick: [#: this evidence is refused: line 150 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, 0, 0, 0, 0,  …
- other words: bakery-300, one, last: [#: this evidence is refused, but the reason can't be read:\nmaximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_opti … and quick: [#: this evidence is refused: line 300 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, 0, 0, 0, 0,  …
- other words: bakery-300, lines, middle: [#: this evidence is refused, but the reason can't be read:\nmaximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_opti … and quick: [#: this evidence is refused: line 150 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, 0, 0, 0, 0,  …
- other words: bakery-300, lines, last: [#: this evidence is refused, but the reason can't be read:\nmaximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_opti … and quick: [#: this evidence is refused: line 300 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, 0, 0, 0, 0,  …
- other words: bakery-300, lines, first: [#: this evidence is refused, but the reason can't be read:\nmaximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_opti … and quick: [#: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0 …

The same words: 2 of 8 cases.

## long

| Case | Now, ms | Quick, ms | Paired difference | Range | Faster rounds | Control | Round 0 | Verdict |
| --- | ---: | ---: | ---: | --- | ---: | --- | ---: | --- |
| bakery-300, one, first | 2,516 | 2,490 | -33 | -865 to +121 | 7 of 12 | -72 (-407 to +887) |  | within 100 ms |
| bakery-300, one, right | 5,835 | 5,864 | -75 | -1,205 to +1,968 | 8 of 12 | -11 (-2,148 to +434) |  | within 100 ms |
- over 100 ms slower: bakery-300, one, first, round 1: +121 ms, control -78
- over 100 ms slower: bakery-300, one, right, round 1: +108 ms, control +139
- over 100 ms slower: bakery-300, one, right, round 3: +231 ms, control +18
- over 100 ms slower: bakery-300, one, right, round 9: +1,968 ms, control +25
- over 100 ms slower: bakery-300, one, right, round 12: +1,362 ms, control -2,148

| Case | Way | syntax | request | evidence | check | reason | words | theorem_ | end | display | Sum | Whole | Sum less whole |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| bakery-300, one, first | now | 358 | 1 | 669 | 1,326 | 243 |  |  | 19 | 0 | 2,600 | 2,525 | +84 |
| bakery-300, one, first | quick | 331 | 1 | 636 | 1,232 | 256 | 0 |  | 18 | 0 | 2,461 | 2,490 | +7 |
| bakery-300, one, right | now | 346 | 1 | 654 | 2,629 |  |  | 1,050 | 16 | 1,221 | 5,916 | 5,889 | -5 |
| bakery-300, one, right | quick | 333 | 1 | 654 | 2,539 |  |  | 968 | 15 | 1,203 | 5,718 | 5,864 | -40 |
- other words: bakery-300, one, first: [#: this evidence is refused, but the reason can't be read:\nmaximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_opti … and quick: [#: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0 …

The same words: 1 of 2 cases.

## held

| Case | Now, ms | Quick, ms | Paired difference | Range | Faster rounds | Control | Round 0 | Verdict |
| --- | ---: | ---: | ---: | --- | ---: | --- | ---: | --- |
| bakery-100, one, right | 892 | 887 | -36 | -146 to +29 | 3 of 4 | -8 (-241 to +43) | -33 | within 100 ms |
| bakery-100, one, first | 420 | 330 | -77 | -171 to -69 | 4 of 4 | -39 (-220 to +24) | -56 | within 100 ms |
| bakery-100, one, middle | 1,797 | 473 | -1,324 | -1,363 to -1,214 | 4 of 4 | +21 (-56 to +281) | -1,317 | faster |
| bakery-100, one, last | 3,566 | 572 | -2,974 | -3,368 to -2,895 | 4 of 4 | -62 (-712 to +135) | -2,894 | faster |
| dense-56-40, one, right | 545 | 536 | -17 | -37 to +36 | 3 of 4 | -20 (-80 to +25) | -13 | within 100 ms |
| dense-56-40, one, first | 382 | 122 | -254 | -279 to -238 | 4 of 4 | -6 (-28 to +107) | -231 | faster |
| dense-56-40, one, middle | 1,112 | 261 | -857 | -875 to -808 | 4 of 4 | -7 (-58 to +71) | -801 | faster |
| dense-56-40, one, last | 1,695 | 418 | -1,295 | -1,421 to -1,237 | 4 of 4 | +8 (-182 to +42) | -1,281 | faster |
| dense-90-95, one, right | 1,150 | 1,189 | +14 | -36 to +193 | 2 of 4 | -46 (-147 to -6) | -8 | within 100 ms |
| dense-90-95, one, first | 597 | 267 | -331 | -341 to -321 | 4 of 4 | +0 (-12 to +36) | -327 | faster |
| dense-90-95, one, middle | 987 | 650 | -336 | -364 to -9 | 4 of 4 | -14 (-350 to -1) | -328 | faster |
| dense-90-95, one, last | 1,387 | 1,021 | -358 | -412 to -320 | 4 of 4 | +22 (-194 to +357) | -318 | faster |
| fill-60-14, one, right | 269 | 271 | -8 | -18 to +32 | 3 of 4 | -10 (-17 to +46) | -36 | within 100 ms |
| fill-60-14, one, first | 152 | 82 | -71 | -73 to -67 | 4 of 4 | +3 (-14 to +17) | -55 | within 100 ms |
| fill-60-14, one, middle | 396 | 120 | -281 | -428 to -267 | 4 of 4 | -14 (-21 to +204) | -279 | faster |
| fill-60-14, one, last | 733 | 174 | -561 | -572 to -555 | 4 of 4 | -53 (-76 to +12) | -558 | faster |
| exams-12, one, right | 3,623 | 3,612 | +4 | -121 to +27 | 2 of 4 | -118 (-262 to +78) | -44 | within 100 ms |
| exams-12, one, first | 1,062 | 1,112 | +56 | -6 to +79 | 1 of 4 | -23 (-54 to +33) | +31 | within 100 ms |
| exams-12, one, middle | 2,290 | 2,377 | +91 | +43 to +141 | 0 of 4 | -108 (-144 to +10) | +59 | within 100 ms |
| exams-12, one, last | 2,947 | 3,010 | +32 | -467 to +116 | 2 of 4 | -84 (-941 to -30) | -143 | within 100 ms |
- over 100 ms slower: dense-90-95, one, right, round 3: +193 ms, control -6
- over 100 ms slower: exams-12, one, middle, round 1: +141 ms, control +10
- over 100 ms slower: exams-12, one, middle, round 4: +100 ms, control -91
- over 100 ms slower: exams-12, one, last, round 1: +116 ms, control -30

| Case | Way | syntax | request | evidence | check | reason | words | theorem_ | end | display | Sum | Whole | Sum less whole |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| bakery-100, one, right | now | 39 | 1 | 82 | 473 |  |  | 67 | 2 | 238 | 903 | 895 | +5 |
| bakery-100, one, right | quick | 38 | 0 | 82 | 460 |  |  | 68 | 2 | 235 | 888 | 887 | +14 |
| bakery-100, one, first | now | 39 | 0 | 85 | 175 | 94 | 0 |  | 4 | 0 | 401 | 393 | -4 |
| bakery-100, one, first | quick | 39 | 1 | 85 | 175 | 34 | 0 |  | 3 | 0 | 339 | 330 | +4 |
| bakery-100, one, middle | now | 39 | 1 | 84 | 327 | 1,280 | 0 |  | 41 | 0 | 1,774 | 1,777 | -12 |
| bakery-100, one, middle | quick | 38 | 0 | 88 | 326 | 34 | 0 |  | 3 | 0 | 489 | 473 | +3 |
| bakery-100, one, last | now | 39 | 1 | 83 | 418 | 2,876 |  |  | 134 | 0 | 3,547 | 3,588 | -51 |
| bakery-100, one, last | quick | 39 | 0 | 86 | 428 | 39 | 0 |  | 2 | 0 | 594 | 572 | +2 |
| dense-56-40, one, right | now | 5 | 0 | 15 | 399 |  |  | 9 | 0 | 105 | 534 | 535 | +1 |
| dense-56-40, one, right | quick | 5 | 0 | 15 | 396 |  |  | 9 | 0 | 104 | 530 | 536 | -6 |
| dense-56-40, one, first | now | 5 | 0 | 15 | 85 | 258 | 0 |  | 9 | 0 | 371 | 374 | +1 |
| dense-56-40, one, first | quick | 5 | 0 | 16 | 84 | 16 | 0 |  | 0 | 0 | 121 | 122 | -0 |
| dense-56-40, one, middle | now | 5 | 0 | 15 | 224 | 799 | 0 |  | 39 | 0 | 1,078 | 1,106 | -17 |
| dense-56-40, one, middle | quick | 5 | 0 | 15 | 231 | 16 | 0 |  | 1 | 0 | 272 | 261 | +7 |
| dense-56-40, one, last | now | 5 | 0 | 15 | 375 | 1,265 | 0 |  | 65 | 0 | 1,731 | 1,703 | +25 |
| dense-56-40, one, last | quick | 5 | 0 | 15 | 378 | 17 | 0 |  | 0 | 0 | 417 | 418 | -9 |
| dense-90-95, one, right | now | 7 | 0 | 24 | 923 |  |  | 14 | 1 | 159 | 1,128 | 1,135 | -4 |
| dense-90-95, one, right | quick | 7 | 0 | 23 | 939 |  |  | 14 | 1 | 160 | 1,146 | 1,189 | -43 |
| dense-90-95, one, first | now | 7 | 0 | 24 | 161 | 408 |  |  | 12 | 0 | 612 | 597 | +12 |
| dense-90-95, one, first | quick | 7 | 0 | 23 | 160 | 74 | 0 |  | 1 | 0 | 264 | 267 | +2 |
| dense-90-95, one, middle | now | 7 | 0 | 24 | 534 | 402 |  |  | 11 | 0 | 986 | 980 | -2 |
| dense-90-95, one, middle | quick | 7 | 0 | 24 | 538 | 77 | 0 |  | 1 | 0 | 648 | 650 | -8 |
| dense-90-95, one, last | now | 7 | 0 | 23 | 894 | 404 |  |  | 11 | 0 | 1,335 | 1,343 | +4 |
| dense-90-95, one, last | quick | 7 | 0 | 24 | 911 | 75 | 0 |  | 1 | 0 | 1,021 | 1,021 | -4 |
| fill-60-14, one, right | now | 4 | 0 | 10 | 173 |  |  | 7 | 0 | 80 | 274 | 268 | +3 |
| fill-60-14, one, right | quick | 4 | 0 | 10 | 170 |  |  | 7 | 0 | 82 | 273 | 271 | +9 |
| fill-60-14, one, first | now | 4 | 0 | 10 | 63 | 73 | 0 |  | 2 | 0 | 151 | 150 | +0 |
| fill-60-14, one, first | quick | 4 | 0 | 10 | 62 | 5 | 0 |  | 0 | 0 | 81 | 82 | -1 |
| fill-60-14, one, middle | now | 4 | 0 | 10 | 98 | 277 | 0 |  | 10 | 0 | 400 | 399 | -3 |
| fill-60-14, one, middle | quick | 4 | 0 | 10 | 98 | 5 | 0 |  | 0 | 0 | 118 | 120 | +3 |
| fill-60-14, one, last | now | 4 | 0 | 10 | 154 | 543 | 0 |  | 21 | 0 | 734 | 747 | -7 |
| fill-60-14, one, last | quick | 4 | 0 | 10 | 151 | 5 | 0 |  | 0 | 0 | 170 | 174 | -2 |
| exams-12, one, right | now | 137 | 1 | 302 | 2,501 |  |  | 298 | 6 | 372 | 3,605 | 3,613 | -8 |
| exams-12, one, right | quick | 133 | 0 | 299 | 2,514 |  |  | 293 | 6 | 371 | 3,627 | 3,612 | +15 |
| exams-12, one, first | now | 135 | 1 | 295 | 525 | 126 |  |  | 10 | 0 | 1,097 | 1,065 | +34 |
| exams-12, one, first | quick | 131 | 0 | 296 | 522 | 166 | 0 |  | 8 | 0 | 1,129 | 1,112 | +5 |
| exams-12, one, middle | now | 134 | 1 | 294 | 1,760 | 127 |  |  | 9 | 0 | 2,328 | 2,242 | +29 |
| exams-12, one, middle | quick | 137 | 1 | 299 | 1,767 | 180 | 0 |  | 7 | 0 | 2,396 | 2,377 | +12 |
| exams-12, one, last | now | 137 | 1 | 298 | 2,389 | 128 |  |  | 9 | 0 | 2,963 | 2,932 | +10 |
| exams-12, one, last | quick | 134 | 1 | 297 | 2,401 | 202 | 0 |  | 7 | 0 | 3,038 | 3,010 | +55 |
- other words: bakery-100, one, last: [#: this evidence is refused, but the reason can't be read:\nmaximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_opti … and quick: [#: this evidence is refused: line 100 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, 0, 0, 0, 0,  …
- other words: dense-90-95, one, first: [#: this evidence is refused, but the reason can't be read:\nmaximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_opti … and quick: [#: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [13, 10, 6, 1, 14, 14, 14, 12, …
- other words: dense-90-95, one, middle: [#: this evidence is refused, but the reason can't be read:\nmaximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_opti … and quick: [#: this evidence is refused: line 10 is the first that doesn't follow: what follows is another row: [75, 48, 53, 62, 71, 57, 66,  …
- other words: dense-90-95, one, last: [#: this evidence is refused, but the reason can't be read:\nmaximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_opti … and quick: [#: this evidence is refused: line 19 is the first that doesn't follow: what follows is another row: [110, 99, 92, 99, 118, 103, 1 …
- other words: exams-12, one, first: [#: this evidence is refused, but the reason can't be read:\nmaximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_opti … and quick: [#: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, …
- other words: exams-12, one, middle: [#: this evidence is refused, but the reason can't be read:\nmaximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_opti … and quick: [#: this evidence is refused: line 110 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, 7, 0, 0, 0,  …
- other words: exams-12, one, last: [#: this evidence is refused, but the reason can't be read:\nmaximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_opti … and quick: [#: this evidence is refused: line 220 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, 0, 0, 0, 0,  …

The same words: 13 of 20 cases.

## editor

| Case | Now, ms | Quick, ms | Paired difference | Range | Faster rounds | Control | Round 0 | Verdict |
| --- | ---: | ---: | ---: | --- | ---: | --- | ---: | --- |
| exams-10, one, right | 2,884 | 2,707 | -96 | -292 to +524 | 4 of 6 | +103 (-479 to +603) | +84 | within 100 ms |
| exams-10, one, first | 1,436 | 1,518 | +14 | -175 to +448 | 2 of 6 | +20 (-349 to +337) | -21 | within 100 ms |
| exams-10, one, middle | 6,567 | 2,200 | -4,225 | -5,152 to -4,084 | 6 of 6 | -2 (-2,417 to +570) | -4,172 | faster |
| exams-10, one, last | 10,260 | 2,448 | -7,876 | -8,879 to -7,127 | 6 of 6 | +319 (-376 to +1,436) | -7,252 | faster |
| exams-10, lines, right | 2,188 | 2,087 | -94 | -143 to +76 | 4 of 6 | +23 (-217 to +448) | -12 | within 100 ms |
| exams-10, lines, first | 845 | 806 | -2 | -112 to +91 | 3 of 6 | +23 (-84 to +327) | -95 | within 100 ms |
| exams-10, lines, middle | 5,917 | 1,447 | -4,410 | -5,006 to -4,088 | 6 of 6 | +51 (-625 to +628) | -4,204 | faster |
| exams-10, lines, last | 9,925 | 1,843 | -8,194 | -8,959 to -7,263 | 6 of 6 | +315 (-1,161 to +3,435) | -7,385 | faster |
- over 100 ms slower: exams-10, one, right, round 5: +524 ms, control -479
- over 100 ms slower: exams-10, one, right, round 6: +506 ms, control +603
- over 100 ms slower: exams-10, one, first, round 4: +448 ms, control +156
- over 100 ms slower: exams-10, one, first, round 6: +245 ms, control +337
- other words: exams-10, one, last: #: this evidence is refused, but the reason can't be read: … and quick: #: this evidence is refused: line 144 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0 …
- other words: exams-10, lines, last: #: this evidence is refused, but the reason can't be read: … and quick: #: this evidence is refused: line 144 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0 …

The same words: 6 of 8 cases.

## pieces

| Piece, ms | first | middle | last |
| --- | ---: | ---: | ---: |
| quick: the evidence's head | 0.2 | 0.0 | 0.0 |
| quick: the lines as data | 30.5 | 27.2 | 27.7 |
| quick: the table's entries | 0.8 | 0.2 | 0.2 |
| quick: the public numbers | 0.2 | 0.2 | 0.2 |
| quick: the query as data | 28.8 | 27.3 | 31.5 |
| quick: the check, compiled | 17.8 | 24.0 | 35.0 |
| now: the refusal as a term | 0.3 | 0.2 | 0.3 |
| now: the lines, worked out by reduction | 124.5 | 4,268.8 | 12,144.8 |
| now: all of the reason from its reduced form | 0.8 | 0.9 | 0.7 |
