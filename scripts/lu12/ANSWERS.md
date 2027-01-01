# Answers: your own first query

**1. 2, 3 and 4.** Teams of 1 or 2 give 2 or 4 players, and with the host 2 or 3. So 5 is one that isn't there.

```sh
cat >> "$work/Own.lean" <<'LEAN'
#logic_neg_find evening.reply (Request.value (evening.input 2) (.ofNat 3)) runEvening
#logic_neg_find evening.reply (Request.value (evening.input 2) (.ofNat 4)) runEvening
#logic_neg_find evening.reply (Request.value (evening.input 2) (.ofNat 5)) runEvening
LEAN
lake env lean "$work/Own.lean"
```

```text
has a result: 3, by alternative 2 of 2, with n = 2
```

```text
has a result: 4, by alternative 1 of 2, with n = 2
```

```text
alternative 2 of 2, since these can't hold together:
  guard 2: n ≤ 2
  the requested value: 5 ≤ n + 1
```

Each of these questions is about one number. That 2, 3 and 4 are **all** results is your own argument.

**2. One seat more:** two teams of 5.

```sh
cat >> "$work/Own.lean" <<'LEAN'
#logic_neg_find (changing := seats) evening.reply (Request.value (evening.input 4) (.ofNat 10)) runEvening
#logic_neg_find evening.reply (Request.value (evening.input 5) (.ofNat 10)) runEvening
LEAN
lake env lean "$work/Own.lean"
```

```text
seats, for the result 10: exactly 1 more is enough (5), by alternative 1 of 2
```

```text
has a result: 10, by alternative 1 of 2, with n = 5
```

**3. Yes**, 4 against 3. With two names there are two choices:

```sh
cat >> "$work/Own.lean" <<'LEAN'

@[logic] def mixed : N :=
  let seats : N := free
  let team : N := free
  let other : N := free
  atom!(1 ≤ team) &> atom!(team ≤ seats) &> atom!(1 ≤ other) &> atom!(other ≤ seats) &> add team other

#logic_graph mixed public seats
#logic_neg_table mixed rules [guardAtom, letFree, valueGuard, guardsClash, alternatives]
def runMixed : RunReport mixed.ctx mixed.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_neg_find mixed.reply (Request.value (mixed.input 4) (.ofNat 7)) runMixed
LEAN
lake env lean "$work/Own.lean"
```

```text
has a result: 7, with team = 4 and other = 3
```
