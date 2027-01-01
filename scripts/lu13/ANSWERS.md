# Answers: enough, or the nearest?

| Question | Answer |
| --- | --- |
| 1. Do 7 seats do for 14 players? | yes, with two teams of 7 |
| 2. Does the line say that 7 is the nearest? | no. It says `enough`, without `exactly`, and that 5 and 6 are open |
| 3. Is it? | no. With 5 seats, three teams of 5 and a referee give 14 players |
| 4. And 8 seats for 16 players? | they do, and the line doesn't say that 8 is the nearest. Here it is |

**1. Yes, 8 is the nearest.** With three teams the number of players is one less than a multiple of three: 2, 5, 8, 11, 14, 17, 20. 16 isn't there, for any bench. So only two teams of 8 are left.

```sh
cat >> "$work/Nearest.lean" <<'LEAN'
#logic_neg_find ruled.reply (Request.value (ruled.input 7) (.ofNat 16)) runRuled
#logic_neg_find (changing := seats) ruled.reply (Request.value (ruled.input 4) (.ofNat 16)) runRuled
LEAN
lake env lean "$work/Nearest.lean"
```

```text
alternative 2 of 2, since these can't hold together:
  guard 3: rest + 1 ≤ 3·team
  guard 3: 3·team ≤ rest + 1
  the requested value: rest ≤ 16
  the requested value: 16 ≤ rest
```

```text
seats, for the result 16: exactly 4 more is enough (8), by alternative 1 of 2
```

The reason for 7 seats doesn't mention the seats, so it holds for 5 and 6 as well.

**2. Only the way that Lean couldn't read.** Both times the readable way needed the proposed number, and both times the lower numbers were open. For 14 the other way has a smaller bench, for 16 it has none. The line can't tell you which, and it says so. **"Enough" is a promise about one number. "Exactly" is one about all nearer ones too.**

**3. 10 players, for example.** Two teams of 5 do it, three teams never do:

```sh
cat >> "$work/Nearest.lean" <<'LEAN'
#logic_neg_find (changing := seats) ruled.reply (Request.value (ruled.input 4) (.ofNat 10)) runRuled
LEAN
lake env lean "$work/Nearest.lean"
```

```text
alternative 2 of 2, since these can't hold together:
```

```text
seats, for the result 10: exactly 1 more is enough (5), by alternative 1 of 2
```
