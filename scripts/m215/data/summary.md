
## command

| Request | What | Before, ms | Now, ms | Difference | Slower rounds | Control | First round | Verdict |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| bakery-300 | right | 4,515 | 4,712 | +86 | 5 of 8 | +252 (-403 to +2,702) | -166 | no loss |
| bakery-100 | last line wrong | 3,104 | 3,147 | +20 | 5 of 8 | -83 (-159 to +44) | +16 | no loss |
| exams-10 | last line wrong | 8,118 | 8,118 | +219 | 5 of 8 | -92 (-1,353 to +1,383) | +231 | open |
| bakery-110 | last line wrong | 3,463 | 3,447 | +5 | 4 of 8 | -20 (-259 to +783) | +7 | no loss |
| exams-7 | last line wrong | 1,983 | 2,012 | +18 | 6 of 8 | +42 (-107 to +173) | +43 | no loss |

Rounds over 100 ms slower, 0 is the one that isn't counted:
- bakery-300, right, round 3: +112 ms, control -403
- bakery-300, right, round 4: +670 ms, control +490
- bakery-300, right, round 6: +478 ms, control +470
- bakery-300, right, round 8: +398 ms, control +376
- exams-10, last line wrong, round 0: +231 ms, control -290
- exams-10, last line wrong, round 2: +131 ms, control -85
- exams-10, last line wrong, round 3: +308 ms, control +253
- exams-10, last line wrong, round 4: +639 ms, control +768
- exams-10, last line wrong, round 6: +637 ms, control -997
- exams-10, last line wrong, round 8: +340 ms, control -344
- bakery-110, last line wrong, round 2: +135 ms, control -50
- exams-7, last line wrong, round 4: +338 ms, control +161

## check

| Request | What | Before, ms | Now, ms | Difference | Slower rounds | Control | First round | Verdict |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| bakery-300 | right | 2,995 | 2,866 | -117 | 0 of 8 | +48 (-238 to +376) | -17 | no loss |
| bakery-100 | right | 563 | 545 | -6 | 3 of 8 | -11 (-214 to +42) | +11 | no loss |
| exams-10 | right | 1,354 | 1,394 | +56 | 6 of 8 | -50 (-126 to +797) | +39 | no loss |
| bakery-110 | right | 750 | 763 | +13 | 6 of 8 | +9 (-27 to +16) | +6 | no loss |
| exams-7 | right | 338 | 346 | +11 | 7 of 8 | +5 (-15 to +17) | +1 | no loss |

Rounds over 100 ms slower, 0 is the one that isn't counted:
- exams-10, right, round 8: +278 ms, control +797

| Request | Before, objects | Now | Now / before |
| --- | ---: | ---: | ---: |
| bakery-300, right | 14,896,327 | 14,875,557 | 0.999 |
| bakery-100, right | 2,916,693 | 2,917,453 | 1.000 |
| exams-10, right | 7,839,457 | 7,849,658 | 1.001 |
| bakery-110, right | 3,312,782 | 3,312,905 | 1.000 |
| exams-7, right | 2,353,833 | 2,378,735 | 1.011 |

## wrong

| Request | What | Before, ms | Now, ms | Difference | Slower rounds | Control | First round | Verdict |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| bakery-300 | last line wrong | 2,829 | 2,859 | +21 | 5 of 8 | -5 (-260 to +339) | -251 | no loss |
| bakery-100 | last line wrong | 413 | 420 | +6 | 6 of 8 | +3 (-11 to +26) | +21 | no loss |
| exams-10 | last line wrong | 1,431 | 1,472 | +39 | 7 of 8 | -21 (-456 to +50) | +98 | no loss |
| bakery-110 | last line wrong | 496 | 502 | +6 | 5 of 8 | +6 (-28 to +142) | +8 | no loss |
| exams-7 | last line wrong | 327 | 343 | +14 | 8 of 8 | -2 (-34 to +18) | -3 | no loss |

Rounds over 100 ms slower, 0 is the one that isn't counted:
- bakery-110, last line wrong, round 8: +121 ms, control +142

| Request | Before, objects | Now | Now / before |
| --- | ---: | ---: | ---: |
| bakery-300, last line wrong | 14,228,327 | 14,236,980 | 1.001 |
| bakery-100, last line wrong | 2,701,850 | 2,712,320 | 1.004 |
| exams-10, last line wrong | 7,469,536 | 7,494,578 | 1.003 |
| bakery-110, last line wrong | 3,076,235 | 3,086,805 | 1.003 |
| exams-7, last line wrong | 2,216,923 | 2,247,699 | 1.014 |

## switch

| Request | What | Before, ms | Now, ms | Difference | Slower rounds | Control | First round | Verdict |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 20 rows, 15 lines | right | 24 | 24 | +0 | 4 of 8 | -0 (-1 to +4) | +4 | no loss |
| 20 rows, 16 lines | right | 24 | 27 | +2 | 8 of 8 | +0 (-7 to +4) | +2 | no loss |
| 20 rows, 17 lines | right | 24 | 27 | +3 | 7 of 8 | -0 (-7 to +2) | +3 | no loss |
| 20 rows, 18 lines | right | 25 | 27 | +3 | 7 of 8 | +0 (-1 to +9) | +2 | no loss |
| 20 rows, 20 lines | line 14 wrong | 23 | 22 | -1 | 1 of 8 | +0 (-3 to +1) | -1 | no loss |
| 20 rows, 20 lines | line 15 wrong | 22 | 22 | -1 | 0 of 8 | +0 (-1 to +1) | +0 | no loss |
| 20 rows, 20 lines | line 16 wrong | 27 | 31 | +4 | 8 of 8 | -1 (-9 to +5) | +4 | no loss |
| 20 rows, 20 lines | line 17 wrong | 24 | 27 | +3 | 8 of 8 | +0 (-0 to +11) | +5 | no loss |
| 20 rows, 32 lines | right | 28 | 31 | +3 | 8 of 8 | +1 (-1 to +3) | +5 | no loss |
| 200 rows, 15 lines | right | 202 | 207 | +5 | 7 of 8 | +1 (-3 to +69) | +2 | no loss |
| 200 rows, 16 lines | right | 142 | 158 | +15 | 8 of 8 | -1 (-4 to +2) | +15 | no loss |
| 200 rows, 17 lines | right | 155 | 162 | +11 | 7 of 8 | -0 (-50 to +33) | +0 | no loss |
| 200 rows, 18 lines | right | 148 | 168 | +20 | 8 of 8 | -4 (-24 to +9) | +3 | no loss |
| 200 rows, 20 lines | line 14 wrong | 135 | 76 | -58 | 0 of 8 | +1 (-7 to +5) | -60 | no loss |
| 200 rows, 20 lines | line 15 wrong | 136 | 82 | -56 | 0 of 8 | -2 (-19 to +7) | -55 | no loss |
| 200 rows, 20 lines | line 16 wrong | 136 | 146 | +10 | 8 of 8 | -1 (-13 to +4) | +10 | no loss |
| 200 rows, 20 lines | line 17 wrong | 145 | 156 | +12 | 8 of 8 | +1 (-18 to +14) | +11 | no loss |
| 200 rows, 32 lines | right | 152 | 161 | +9 | 7 of 8 | +1 (-24 to +14) | +13 | no loss |
| 1000 rows, 15 lines | right | 784 | 752 | -23 | 2 of 8 | +10 (-426 to +183) | +47 | no loss |
| 1000 rows, 16 lines | right | 745 | 803 | +53 | 5 of 8 | -52 (-262 to +23) | +110 | no loss |
| 1000 rows, 17 lines | right | 772 | 758 | +9 | 5 of 8 | -17 (-196 to +29) | -53 | no loss |
| 1000 rows, 18 lines | right | 680 | 697 | +16 | 7 of 8 | -27 (-63 to +6) | -30 | no loss |
| 1000 rows, 20 lines | line 14 wrong | 672 | 78 | -595 | 0 of 8 | -17 (-259 to +112) | -837 | no loss |
| 1000 rows, 20 lines | line 15 wrong | 690 | 87 | -596 | 0 of 8 | +18 (-18 to +103) | -621 | no loss |
| 1000 rows, 20 lines | line 16 wrong | 655 | 648 | -4 | 2 of 8 | -5 (-157 to +27) | +29 | no loss |
| 1000 rows, 20 lines | line 17 wrong | 667 | 681 | +9 | 7 of 8 | +6 (-120 to +95) | -4 | no loss |
| 1000 rows, 32 lines | right | 680 | 681 | +5 | 5 of 8 | -0 (-47 to +31) | -18 | no loss |

Rounds over 100 ms slower, 0 is the one that isn't counted:
- 1000 rows, 16 lines, right, round 0: +110 ms, control +30
- 1000 rows, 18 lines, right, round 4: +148 ms, control -26

| Request | Before, objects | Now | Now / before |
| --- | ---: | ---: | ---: |
| 20 rows, 15 lines, right | 208,047 | 200,398 | 0.963 |
| 20 rows, 16 lines, right | 212,758 | 224,885 | 1.057 |
| 20 rows, 17 lines, right | 217,297 | 229,192 | 1.055 |
| 20 rows, 18 lines, right | 221,872 | 233,885 | 1.054 |
| 20 rows, 20 lines, line 14 wrong | 206,487 | 192,219 | 0.931 |
| 20 rows, 20 lines, line 15 wrong | 209,807 | 195,942 | 0.934 |
| 20 rows, 20 lines, line 16 wrong | 213,124 | 226,654 | 1.063 |
| 20 rows, 20 lines, line 17 wrong | 216,438 | 229,976 | 1.063 |
| 20 rows, 32 lines, right | 253,654 | 272,771 | 1.075 |
| 200 rows, 15 lines, right | 1,215,152 | 1,199,613 | 0.987 |
| 200 rows, 16 lines, right | 1,220,531 | 1,274,741 | 1.044 |
| 200 rows, 17 lines, right | 1,225,309 | 1,259,931 | 1.028 |
| 200 rows, 18 lines, right | 1,230,126 | 1,264,794 | 1.028 |
| 200 rows, 20 lines, line 14 wrong | 1,213,802 | 643,233 | 0.530 |
| 200 rows, 20 lines, line 15 wrong | 1,217,384 | 685,314 | 0.563 |
| 200 rows, 20 lines, line 16 wrong | 1,220,956 | 1,257,374 | 1.030 |
| 200 rows, 20 lines, line 17 wrong | 1,224,564 | 1,260,982 | 1.030 |
| 200 rows, 32 lines, right | 1,298,302 | 1,331,985 | 1.026 |
| 1000 rows, 15 lines, right | 5,674,047 | 5,530,388 | 0.975 |
| 1000 rows, 16 lines, right | 5,679,695 | 5,811,548 | 1.023 |
| 1000 rows, 17 lines, right | 5,684,714 | 5,715,156 | 1.005 |
| 1000 rows, 18 lines, right | 5,689,776 | 5,720,281 | 1.005 |
| 1000 rows, 20 lines, line 14 wrong | 5,672,434 | 643,233 | 0.113 |
| 1000 rows, 20 lines, line 15 wrong | 5,676,261 | 685,314 | 0.121 |
| 1000 rows, 20 lines, line 16 wrong | 5,680,082 | 5,712,578 | 1.006 |
| 1000 rows, 20 lines, line 17 wrong | 5,683,936 | 5,716,436 | 1.006 |
| 1000 rows, 32 lines, right | 5,766,268 | 5,793,660 | 1.005 |

## beats

| Request | Before, least limit | Now | Now / before |
| --- | ---: | ---: | ---: |
| dense-20-45, least limit | 194,750 | 199,125 | 1.022 |
| fill-40-19, least limit | 150,500 | 155,000 | 1.030 |
| bakery-28, least limit | 83,062 | 85,812 | 1.033 |
| exams-5, least limit | 111,625 | 117,375 | 1.052 |
| exams-7, least limit | 343,250 | 349,000 | 1.017 |
| dense-8-5, least limit | 55,718 | 60,187 | 1.080 |
| dense-32-25, least limit | 235,000 | 239,375 | 1.019 |
| dense-64-5, least limit | 192,125 | 196,500 | 1.023 |
| fill-16-15, least limit | 62,187 | 64,250 | 1.033 |
| fill-64-15, least limit | 194,750 | 196,750 | 1.010 |
| fill-64-31, least limit | 334,500 | 338,750 | 1.013 |
| bakery-45, least limit | 149,125 | 151,250 | 1.014 |
| bakery-70, least limit | 266,750 | 267,750 | 1.004 |
| bakery-91, least limit | 384,000 | 384,750 | 1.002 |
| exams-6, least limit | 203,125 | 209,750 | 1.033 |
| exams-8, least limit | 541,500 | 546,500 | 1.009 |
| dense-12-35, least limit | 114,375 | 118,812 | 1.039 |
| fill-80-19, least limit | 286,750 | 291,250 | 1.016 |
| bakery-40, least limit | 128,625 | 130,750 | 1.017 |
| bakery-82, least limit | 331,500 | 332,250 | 1.002 |
| bakery-110, least limit | 501,500 | 502,000 | 1.001 |
| dense-44-70, least limit | 469,500 | 474,000 | 1.010 |
| dense-84-90, least limit | 993,500 | 998,000 | 1.005 |
| fill-60-24, least limit | 220,750 | 225,125 | 1.020 |
| bakery-300, least limit | 2,508,000 | 2,502,000 | 0.998 |

## days

| Request | Before, at 200 thousand | Now | Now / before |
| --- | ---: | ---: | ---: |
| bakery-40, at 200 thousand | 1 | 1 | 1.000 |
| bakery-41, at 200 thousand | 1 | 1 | 1.000 |
| bakery-42, at 200 thousand | 1 | 1 | 1.000 |
| bakery-43, at 200 thousand | 1 | 1 | 1.000 |
| bakery-44, at 200 thousand | 1 | 1 | 1.000 |
| bakery-45, at 200 thousand | 1 | 1 | 1.000 |
| bakery-46, at 200 thousand | 1 | 1 | 1.000 |
| bakery-47, at 200 thousand | 1 | 1 | 1.000 |
| bakery-48, at 200 thousand | 1 | 1 | 1.000 |
| bakery-49, at 200 thousand | 1 | 1 | 1.000 |
| bakery-50, at 200 thousand | 1 | 1 | 1.000 |
| bakery-51, at 200 thousand | 1 | 1 | 1.000 |
| bakery-52, at 200 thousand | 1 | 1 | 1.000 |
| bakery-53, at 200 thousand | 1 | 1 | 1.000 |
| bakery-54, at 200 thousand | 1 | 1 | 1.000 |
| bakery-55, at 200 thousand | 1 | 1 | 1.000 |
| bakery-56, at 200 thousand | 1 | 1 | 1.000 |
| bakery-57, at 200 thousand | 1 | 1 | 1.000 |
| bakery-58, at 200 thousand | 1 | 1 | 1.000 |
| bakery-59, at 200 thousand | 1 | 1 | 1.000 |
| bakery-60, at 200 thousand | 1 | 1 | 1.000 |
| bakery-61, at 200 thousand | 1 | 1 | 1.000 |
| bakery-62, at 200 thousand | 1 | 1 | 1.000 |
| bakery-63, at 200 thousand | 1 | 1 | 1.000 |
| bakery-64, at 200 thousand | 1 | 1 | 1.000 |
| bakery-65, at 200 thousand | 1 | 1 | 1.000 |
| bakery-66, at 200 thousand | 1 | 1 | 1.000 |
| bakery-67, at 200 thousand | 1 | 1 | 1.000 |
| bakery-68, at 200 thousand | 1 | 1 | 1.000 |
| bakery-69, at 200 thousand | 1 | 1 | 1.000 |
| bakery-70, at 200 thousand | 1 | 1 | 1.000 |
