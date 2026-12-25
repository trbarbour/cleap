
### 24 December: 73 changes with code, 33 of them Lean only

21 Lean changes needn't be tested alone. Pairs of these that waited together and may share a run: 35 with the lists apart, 103 with them shared.

A further member costs 0 s; 0% of the changes fail.

| Rule | Batches | of Lean | Lean changes in them | Runs | Queue busy, min | Wait of all, median / longest | of Lean, median |
|---|---:|---:|---:|---:|---:|---|---:|
| one at a time | 0 | 0 | 0 | 73 | 687 | 138 / 306 | 171 |
| four ready, lists apart | 9 | 3 | 6 | 52 | 526 | 40 / 145 | 49 |
| two ready, lists apart | 11 | 3 | 6 | 52 | 526 | 39 / 145 | 46 |
| four ready, lists shared | 11 | 5 | 14 | 48 | 495 | 30 / 145 | 37 |
| two ready, lists shared | 13 | 5 | 14 | 46 | 479 | 29 / 145 | 32 |

A further member costs 60 s; 0% of the changes fail.

| Rule | Batches | of Lean | Lean changes in them | Runs | Queue busy, min | Wait of all, median / longest | of Lean, median |
|---|---:|---:|---:|---:|---:|---|---:|
| one at a time | 0 | 0 | 0 | 73 | 687 | 138 / 306 | 171 |
| four ready, lists apart | 10 | 3 | 6 | 52 | 547 | 47 / 151 | 66 |
| two ready, lists apart | 10 | 3 | 6 | 51 | 541 | 49 / 146 | 57 |
| four ready, lists shared | 10 | 4 | 13 | 47 | 513 | 37 / 145 | 45 |
| two ready, lists shared | 14 | 5 | 14 | 45 | 500 | 36 / 145 | 40 |

A further member costs 0 s; 2% of the changes fail (means of 100 draws).

| Rule | Batches | of Lean | Lean changes in them | Runs | Queue busy, min | Wait of all, median / longest | of Lean, median |
|---|---:|---:|---:|---:|---:|---|---:|
| one at a time | 0.0 | 0.0 | 0.0 | 70.8 | 666 | 135 / 284 | 163 |
| four ready, lists apart | 9.7 | 2.9 | 5.8 | 51.8 | 523 | 47 / 144 | 62 |
| two ready, lists apart | 11.0 | 2.8 | 5.7 | 51.6 | 522 | 46 / 143 | 59 |
| four ready, lists shared | 10.7 | 4.5 | 13.3 | 47.3 | 491 | 38 / 136 | 46 |
| two ready, lists shared | 12.6 | 4.8 | 13.9 | 45.5 | 478 | 36 / 135 | 41 |

A further member costs 0 s; 10% of the changes fail (means of 100 draws).

| Rule | Batches | of Lean | Lean changes in them | Runs | Queue busy, min | Wait of all, median / longest | of Lean, median |
|---|---:|---:|---:|---:|---:|---|---:|
| one at a time | 0.0 | 0.0 | 0.0 | 65.4 | 612 | 122 / 233 | 144 |
| four ready, lists apart | 9.8 | 2.4 | 4.7 | 53.8 | 541 | 78 / 176 | 98 |
| two ready, lists apart | 10.3 | 2.4 | 4.9 | 53.7 | 541 | 77 / 177 | 98 |
| four ready, lists shared | 10.1 | 3.5 | 10.6 | 51.1 | 537 | 78 / 182 | 90 |
| two ready, lists shared | 11.4 | 4.2 | 12.1 | 50.1 | 530 | 77 / 181 | 88 |

### 25 December: 79 changes with code, 35 of them Lean only

21 Lean changes needn't be tested alone. Pairs of these that waited together and may share a run: 12 with the lists apart, 26 with them shared.

A further member costs 0 s; 0% of the changes fail.

| Rule | Batches | of Lean | Lean changes in them | Runs | Queue busy, min | Wait of all, median / longest | of Lean, median |
|---|---:|---:|---:|---:|---:|---|---:|
| one at a time | 0 | 0 | 0 | 79 | 906 | 58 / 133 | 44 |
| four ready, lists apart | 4 | 0 | 0 | 71 | 831 | 25 / 78 | 20 |
| two ready, lists apart | 7 | 1 | 2 | 68 | 805 | 25 / 78 | 20 |
| four ready, lists shared | 5 | 1 | 2 | 70 | 823 | 25 / 78 | 20 |
| two ready, lists shared | 9 | 3 | 7 | 65 | 781 | 24 / 74 | 19 |

A further member costs 60 s; 0% of the changes fail.

| Rule | Batches | of Lean | Lean changes in them | Runs | Queue busy, min | Wait of all, median / longest | of Lean, median |
|---|---:|---:|---:|---:|---:|---|---:|
| one at a time | 0 | 0 | 0 | 79 | 906 | 58 / 133 | 44 |
| four ready, lists apart | 4 | 0 | 0 | 71 | 839 | 27 / 82 | 20 |
| two ready, lists apart | 8 | 1 | 2 | 67 | 808 | 27 / 87 | 20 |
| four ready, lists shared | 5 | 1 | 2 | 70 | 832 | 27 / 82 | 20 |
| two ready, lists shared | 9 | 3 | 7 | 65 | 795 | 25 / 75 | 19 |

A further member costs 0 s; 2% of the changes fail (means of 100 draws).

| Rule | Batches | of Lean | Lean changes in them | Runs | Queue busy, min | Wait of all, median / longest | of Lean, median |
|---|---:|---:|---:|---:|---:|---|---:|
| one at a time | 0.0 | 0.0 | 0.0 | 78.8 | 903 | 58 / 132 | 44 |
| four ready, lists apart | 4.1 | 0.1 | 0.2 | 70.9 | 833 | 27 / 85 | 22 |
| two ready, lists apart | 7.2 | 1.1 | 2.1 | 68.0 | 808 | 27 / 86 | 22 |
| four ready, lists shared | 5.0 | 1.1 | 2.4 | 69.8 | 824 | 26 / 84 | 21 |
| two ready, lists shared | 9.0 | 2.9 | 7.0 | 65.2 | 786 | 25 / 81 | 21 |

A further member costs 0 s; 10% of the changes fail (means of 100 draws).

| Rule | Batches | of Lean | Lean changes in them | Runs | Queue busy, min | Wait of all, median / longest | of Lean, median |
|---|---:|---:|---:|---:|---:|---|---:|
| one at a time | 0.0 | 0.0 | 0.0 | 78.2 | 897 | 57 / 130 | 43 |
| four ready, lists apart | 5.1 | 0.4 | 0.8 | 71.9 | 878 | 43 / 148 | 33 |
| two ready, lists apart | 7.7 | 1.2 | 2.4 | 69.6 | 853 | 38 / 132 | 32 |
| four ready, lists shared | 5.8 | 1.4 | 4.0 | 70.2 | 860 | 39 / 134 | 30 |
| two ready, lists shared | 9.2 | 2.6 | 6.8 | 67.5 | 837 | 37 / 128 | 29 |
