# Six remaining fields in REP46

[Review](REVIEW-LEAN-AFTER-754.md) · [REP53 brief](TASK-LEAN-AFTER-754.md#rep53)

This is untrusted input, in increasing order of the indices a through f (0 through 5). Each whitespace-separated token below is one tail. `epsilon` denotes the empty list. For fewer remaining fields reuse the landed REP46 candidate. Do not restrict this list by deleting symbols to obtain the smaller tables.

```text
epsilon
ab ac ad ae af bc bd be bf cd ce cf
de df ef
cba dba dca dcb eba eca ecb eda edb edc fba fca
fcb fda fdb fdc fea feb fec fed
acbd acbe acbf adbc adbe adbf adce adcf aebc aebd aebf aecd
aecf aedf afbc afbd afbe afcd afce afde bcad bcae bcaf bdac
bdae bdaf bdce bdcf beac bead beaf becd becf bedf bfac bfad
bfae bfcd bfce bfde cdab cdae cdaf cdbe cdbf ceab cead ceaf
cebd cebf cefd cfab cfad cfae cfbd cfbe dcfe deab deac deaf
debc debf defc dfab dfac dfae dfbc dfbe ecdf efab efac efad
efbc efbd fcde
abced abcef abcfd abdec abdef abdfc abfec abfed acdeb acdfb acdfe acfeb
adfeb aefdc baedc baefc baefd bafdc bcdea bcdfa bcdfe bcfea bdfea befdc
cadef caedb caefb cafdb cafed cbade cbadf cbafe cbdef cbeda cbefa cbfda
cbfed cedfa cedfb cfdea cfdeb dacef daecb daefb dafcb dafec dbace dbacf
dbafe dbcef dbeca dbefa dbfca dbfec dcabe dcabf dceba dcfba decfa decfb
dfcea dfceb eacfd eadcb eadfc eafcb eafdb ebacd ebacf ebadf ebcfd ebdca
ebdfc ebfca ebfda ecabd ecabf ecdba ecfba edabc edabf edcaf edcbf edfba
efcda efcdb faced fadcb fadec faecb faedb fbacd fbace fbade fbced fbdca
fbdec fbeca fbeda fcabd fcabe fcdba fceba fdabc fdabe fdcae fdcbe fdeba
feabc feabd fecad fecbd fedac fedbc
acbedf acbfde acefdb adbecf adbfce adcebf adcfbe adefcb aebdcf aebfcd aecdbf aecfbd
aedfbc afbdce afbecd afcdbe afcebd afdebc afedcb bacdef bacfed badfec bcaedf bcafde
bcefda bdaecf bdafce bdceaf bdcfae bdefca beadcf beafcd becdaf becfad bedfac bfadce
bfaecd bfcdae bfcead bfdeac bfedca cabdfe cabefd cdaebf cdafbe cdbeaf cdbfae cdefba
cdfeab ceadbf ceafbd cebdaf cebfad cfadbe cfaebd cfbdae cfbead cfedba dabcfe dabefc
dcafeb dcbaef dcbfea dcefab deacbf deafbc debcaf debfac dfacbe dfaebc dfbcae dfbeac
dfecba eabcdf eabfdc ecadfb ecbafd ecbdfa ecfdab edacfb edbafc edbcfa edfcab efacbd
efadbc efbcad efbdac efdcba fabcde fabedc fcadeb fcbaed fcbdea fcedab fdaceb fdbaec
fdbcea fdecab feacdb febadc febcda
```

I sought a zero-one solution with one variable per injective word over six letters. For every letter m and every injective word u over the other five, the sum of variables for u and for all insertions of m into u must be one. I fixed the empty word, removed singletons and restricted pairs to ascending order for this search. This is a construction choice. I claim no reduction theorem for those restrictions.

SciPy MILP (HiGHS) returned the candidate. I checked it separately by enumeration in Python and JavaScript. A verifier needs no optimiser. Reject invalid tokens and repeats. Check the histogram by length against [1, 0, 15, 20, 75, 114, 101]. For each m, erase it from every word and compare the sorted list with all injective words on the other five, including empty. Also check the empty tail and every required membership. See REP46 for the precise predicate and exceptions below two fields.
