| Request | Layout | Characters | Notes | Names | parsing | evidence, without notes | evidence, with notes | check | statement and message | findReferences | findReferences, shared | findModuleRefs |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| bakery-100 | one | 34,765 | 11,930 | 408 | 50 | 67 | 129 | 701 | 108 | 125 | 85 | 130 |
| bakery-100 | lines | 34,765 | 11,930 | 408 | 47 | 60 | 140 | 689 | 109 | 8 | 83 | 16 |
| bakery-100 | narrow | 34,765 | 11,930 | 408 | 58 | 64 | 132 | 707 | 108 | 6 | 82 | 13 |
| exams-10 | one | 49,797 | 17,375 | 854 | 55 | 66 | 119 | 1,356 | 113 | 225 | 96 | 229 |
| exams-10 | lines | 49,797 | 17,375 | 854 | 55 | 66 | 122 | 1,386 | 115 | 7 | 96 | 12 |
| exams-10 | narrow | 49,797 | 17,375 | 854 | 56 | 66 | 120 | 1,340 | 109 | 6 | 94 | 11 |
| exams-13 | one | 146,997 | 50,375 | 1,748 | 171 | 182 | 330 | 3,474 | 535 | 1,392 | 317 | 1,355 |
| exams-13 | lines | 146,997 | 50,375 | 1,748 | 155 | 174 | 341 | 3,250 | 440 | 17 | 315 | 29 |
| exams-13 | narrow | 146,997 | 50,375 | 1,748 | 156 | 172 | 319 | 3,348 | 450 | 17 | 314 | 27 |
| dense-5-60 | one | 18,788 | 5,970 | 245 | 19 | 23 | 42 | 1,047 | 32 | 25 | 23 | 27 |
| dense-5-60 | lines | 18,788 | 5,970 | 245 | 17 | 22 | 42 | 1,060 | 34 | 2 | 22 | 4 |
| dense-5-60 | narrow | 18,788 | 5,970 | 245 | 18 | 25 | 44 | 1,066 | 33 | 2 | 22 | 4 |
| dense-25-60 | one | 21,406 | 6,013 | 245 | 30 | 45 | 81 | 2,192 | 54 | 40 | 42 | 44 |
| dense-25-60 | lines | 21,406 | 6,013 | 245 | 28 | 46 | 79 | 2,125 | 55 | 4 | 40 | 8 |
| dense-25-60 | narrow | 21,406 | 6,013 | 245 | 29 | 45 | 84 | 2,153 | 49 | 4 | 42 | 8 |
| dense-50-60 | one | 23,381 | 6,092 | 245 | 18 | 27 | 46 | 1,947 | 32 | 29 | 25 | 31 |
| dense-50-60 | lines | 23,381 | 6,092 | 245 | 17 | 27 | 46 | 1,932 | 33 | 2 | 23 | 4 |
| dense-50-60 | narrow | 23,381 | 6,092 | 245 | 17 | 27 | 48 | 1,905 | 32 | 2 | 23 | 3 |
| dense-100-60 | one | 25,255 | 6,230 | 245 | 18 | 37 | 54 | 2,565 | 38 | 34 | 32 | 38 |
| dense-100-60 | lines | 25,255 | 6,230 | 245 | 18 | 34 | 54 | 2,760 | 38 | 2 | 25 | 4 |
| dense-100-60 | narrow | 25,255 | 6,230 | 245 | 18 | 34 | 53 | 2,620 | 40 | 2 | 24 | 5 |
| dense-25-30 | one | 10,332 | 3,020 | 125 | 7 | 12 | 20 | 666 | 15 | 7 | 10 | 7 |
| dense-25-30 | lines | 10,332 | 3,020 | 125 | 8 | 11 | 20 | 657 | 15 | 1 | 10 | 1 |
| dense-25-30 | narrow | 10,332 | 3,020 | 125 | 8 | 11 | 20 | 654 | 16 | 1 | 10 | 1 |
| dense-25-120 | one | 46,558 | 11,980 | 485 | 36 | 48 | 82 | 2,798 | 75 | 112 | 53 | 116 |
| dense-25-120 | lines | 46,558 | 11,980 | 485 | 34 | 43 | 96 | 2,827 | 86 | 7 | 57 | 8 |
| dense-25-120 | narrow | 46,558 | 11,980 | 485 | 42 | 62 | 83 | 3,547 | 92 | 5 | 79 | 8 |

Milliseconds, medians. First rounds of `findModuleRefs`, one line and lines:
- bakery-100: 95 and 8
- exams-10: 232 and 11
- exams-13: 1,358 and 30
- dense-5-60: 31 and 4
- dense-25-60: 48 and 3
- dense-50-60: 30 and 4
- dense-100-60: 33 and 4
- dense-25-30: 7 and 1
- dense-25-120: 114 and 7

From an edit to the end of the check, medians in ms, and the first edit in brackets:

| Request | now, one | now, lines | now, narrow | blind, one | blind, lines | hidden, one |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| bakery-100 | 1,160 (1,118) | 1,000 (927) | 1,036 (1,112) | 937 (866) | 958 (1,013) | 1,016 (992) |
| exams-10 | 2,520 (2,527) | 2,098 (2,121) | 1,924 (1,931) | 1,864 (1,781) | 1,946 (1,840) | 1,990 (1,986) |
| exams-13 | 7,404 (8,154) | 4,556 (4,603) | 4,578 (4,862) | 4,358 (4,603) | 4,552 (4,353) | 4,728 (5,154) |
| dense-5-60 | 1,262 (1,247) | 1,210 (1,202) | 1,222 (1,194) | 1,180 (1,118) | 1,168 (1,109) | 1,226 (1,157) |
| dense-25-60 | 1,740 (1,772) | 1,699 (1,693) | 1,692 (1,661) | 1,629 (1,615) | 1,651 (1,618) | 1,672 (1,674) |
| dense-50-60 | 2,138 (2,092) | 2,080 (2,372) | 2,161 (2,072) | 2,020 (2,058) | 2,056 (2,002) | 2,104 (2,186) |
| dense-100-60 | 2,756 (2,657) | 2,702 (2,571) | 2,708 (2,592) | 2,626 (2,486) | 2,574 (2,529) | 2,706 (2,584) |
| dense-25-30 | 1,018 (1,022) | 1,004 (1,165) | 992 (1,094) | 970 (971) | 964 (995) | 1,001 (969) |
| dense-25-120 | 3,516 (3,665) | 3,298 (3,313) | 3,310 (3,304) | 3,272 (3,256) | 3,199 (3,191) | 3,406 (3,502) |

First hover after an edit, medians in ms, and the first edit in brackets:

| Request | now, one | now, lines | now, narrow | blind, one | blind, lines | hidden, one |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| bakery-100 | 21 (20) | 23 (21) | 22 (19) | 1 (1) | 1 (1) | 20 (23) |
| exams-10 | 32 (28) | 32 (38) | 33 (32) | 1 (1) | 1 (1) | 27 (28) |
| exams-13 | 79 (87) | 76 (85) | 68 (78) | 1 (2) | 1 (1) | 58 (74) |
| dense-5-60 | 11 (9) | 12 (10) | 12 (11) | 1 (1) | 1 (2) | 10 (10) |
| dense-25-60 | 12 (11) | 12 (11) | 12 (11) | 1 (1) | 1 (1) | 10 (10) |
| dense-50-60 | 11 (12) | 12 (12) | 11 (13) | 1 (1) | 1 (1) | 11 (11) |
| dense-100-60 | 12 (11) | 11 (11) | 12 (10) | 1 (1) | 1 (1) | 12 (9) |
| dense-25-30 | 7 (7) | 7 (6) | 7 (6) | 1 (1) | 1 (1) | 6 (6) |
| dense-25-120 | 22 (173) | 22 (181) | 22 (170) | 1 (1) | 1 (1) | 18 (173) |

The same as `now` on one line, of all places asked, or of the constructors for uses:

| Request | What | now, one | now, lines | now, narrow | blind, one | blind, lines | hidden, one |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| bakery-100 | the same hover and range | 227 of 227 | 227 of 227 | 227 of 227 | 0 of 227 | 0 of 227 | 227 of 227 |
| bakery-100 | the same definition | 227 of 227 | 227 of 227 | 227 of 227 | 0 of 227 | 0 of 227 | 227 of 227 |
| bakery-100 | the same uses | 5 of 5 | 5 of 5 | 5 of 5 | 0 of 5 | 0 of 5 | 0 of 5 |
| exams-10 | the same hover and range | 146 of 146 | 146 of 146 | 146 of 146 | 0 of 146 | 0 of 146 | 146 of 146 |
| exams-10 | the same definition | 146 of 146 | 146 of 146 | 146 of 146 | 0 of 146 | 0 of 146 | 146 of 146 |
| exams-10 | the same uses | 5 of 5 | 5 of 5 | 5 of 5 | 0 of 5 | 0 of 5 | 0 of 5 |
| exams-13 | the same hover and range | 156 of 156 | 156 of 156 | 156 of 156 | 0 of 156 | 0 of 156 | 156 of 156 |
| exams-13 | the same definition | 156 of 156 | 156 of 156 | 156 of 156 | 0 of 156 | 0 of 156 | 156 of 156 |
| exams-13 | the same uses | 5 of 5 | 5 of 5 | 5 of 5 | 0 of 5 | 0 of 5 | 0 of 5 |
| dense-5-60 | the same hover and range | 152 of 152 | 152 of 152 | 152 of 152 | 0 of 152 | 0 of 152 | 152 of 152 |
| dense-5-60 | the same definition | 152 of 152 | 152 of 152 | 152 of 152 | 0 of 152 | 0 of 152 | 152 of 152 |
| dense-5-60 | the same uses | 4 of 4 | 4 of 4 | 4 of 4 | 0 of 4 | 0 of 4 | 0 of 4 |
| dense-25-60 | the same hover and range | 167 of 167 | 167 of 167 | 167 of 167 | 0 of 167 | 0 of 167 | 167 of 167 |
| dense-25-60 | the same definition | 167 of 167 | 167 of 167 | 167 of 167 | 0 of 167 | 0 of 167 | 167 of 167 |
| dense-25-60 | the same uses | 4 of 4 | 4 of 4 | 4 of 4 | 0 of 4 | 0 of 4 | 0 of 4 |
| dense-50-60 | the same hover and range | 172 of 172 | 172 of 172 | 172 of 172 | 0 of 172 | 0 of 172 | 172 of 172 |
| dense-50-60 | the same definition | 172 of 172 | 172 of 172 | 172 of 172 | 0 of 172 | 0 of 172 | 172 of 172 |
| dense-50-60 | the same uses | 4 of 4 | 4 of 4 | 4 of 4 | 0 of 4 | 0 of 4 | 0 of 4 |
| dense-100-60 | the same hover and range | 173 of 173 | 173 of 173 | 173 of 173 | 0 of 173 | 0 of 173 | 173 of 173 |
| dense-100-60 | the same definition | 173 of 173 | 173 of 173 | 173 of 173 | 0 of 173 | 0 of 173 | 173 of 173 |
| dense-100-60 | the same uses | 4 of 4 | 4 of 4 | 4 of 4 | 0 of 4 | 0 of 4 | 0 of 4 |
| dense-25-30 | the same hover and range | 159 of 159 | 159 of 159 | 159 of 159 | 0 of 159 | 0 of 159 | 159 of 159 |
| dense-25-30 | the same definition | 159 of 159 | 159 of 159 | 159 of 159 | 0 of 159 | 0 of 159 | 159 of 159 |
| dense-25-30 | the same uses | 4 of 4 | 4 of 4 | 4 of 4 | 0 of 4 | 0 of 4 | 0 of 4 |
| dense-25-120 | the same hover and range | 175 of 175 | 175 of 175 | 175 of 175 | 0 of 175 | 0 of 175 | 175 of 175 |
| dense-25-120 | the same definition | 175 of 175 | 175 of 175 | 175 of 175 | 0 of 175 | 0 of 175 | 175 of 175 |
| dense-25-120 | the same uses | 4 of 4 | 4 of 4 | 4 of 4 | 0 of 4 | 0 of 4 | 0 of 4 |

The same answers to five edits in all six files, and refused exactly where it has to be:
- bakery-100: yes
- exams-10: yes
- exams-13: yes
- dense-5-60: yes
- dense-25-60: yes
- dense-50-60: yes
- dense-100-60: yes
- dense-25-30: yes
- dense-25-120: yes

Memory of the file's process, MB:
- bakery-100: now, one 240, now, lines 241, now, narrow 237, blind, one 241, blind, lines 242, hidden, one 241
- exams-10: now, one 241, now, lines 240, now, narrow 241, blind, one 237, blind, lines 239, hidden, one 242
- exams-13: now, one 456, now, lines 450, now, narrow 458, blind, one 447, blind, lines 440, hidden, one 461
- dense-5-60: now, one 200, now, lines 203, now, narrow 198, blind, one 203, blind, lines 204, hidden, one 200
- dense-25-60: now, one 214, now, lines 214, now, narrow 210, blind, one 213, blind, lines 215, hidden, one 211
- dense-50-60: now, one 221, now, lines 221, now, narrow 220, blind, one 227, blind, lines 225, hidden, one 220
- dense-100-60: now, one 236, now, lines 238, now, narrow 236, blind, one 240, blind, lines 238, hidden, one 238
- dense-25-30: now, one 202, now, lines 202, now, narrow 203, blind, one 202, blind, lines 203, hidden, one 201
- dense-25-120: now, one 231, now, lines 228, now, narrow 229, blind, one 243, blind, lines 233, hidden, one 233
