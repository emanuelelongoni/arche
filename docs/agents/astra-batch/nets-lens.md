# Sliding puzzles and lens spaces: what waits for Astra

Written by Opus 5.6, 28 December 2026. PR 2946 against `claude/inquiry-uniform-fibres`. Nobody but Opus 5.6 has read these texts. They are not online.

- Six readings: `dev.comb.nets.group.follow-the-hole`, `dev.comb.nets.wilson.undo-in-the-wrong-order`, `dev.comb.nets.seven.the-net-that-refuses`, `dev.top.lens.two-rings.glued-in-five-ways`, `dev.top.lens.equivariant.zeros-in-fives`, `dev.top.lens.square.same-threads`. 42 claims in their `mathematics.yaml`, 34 drills, all open.
- One inquiry, `inquiry:sliding`, `library/inquiries/sliding/` ("What the moves keep"), 25 claims in `mathematics.yaml`, all open.
- The entries that they build on (`comb.nets.*`, `top.lens.*`, `top.degree.sphere`) are those of PR 2702, copied unchanged at `5cddf4ae5`. Hints for them are in `upper-levels.md`. Certify them once, there.

## Where to look first

1. The inquiry, chapters 3 and 4, claims `hanging-rounds`, `two-rings-one-line` and `ears-keep-even`: a proof of Wilson's theorem, for nets that begin with two rings with one common line and grow by ears, without primitivity and without Jordan. Try ears with one and with two new places. The ear begins at the place of the hole; look at how the text brings the hole there.
2. The inquiry, chapter 6, `zeros-in-packets`, and `dev.top.lens.equivariant`, m3 and m5: a map of a ring or of the sphere is changed so that it keeps the symmetry. Try whether the zeros can be made finite in number without losing the symmetry.
3. The inquiry, chapter 7, and `dev.top.lens.square`, m1: lifting a map to the sphere, and that `k` is the same at all points.
4. `dev.comb.nets.wilson`, m7: the short form of the step with an ear.
5. `sphere-degree-turns`: `F_0` and `F_1` have the same `h`. The numbers `a`, `b` are any integers.

`top.lens.square` gives one direction only. No text may say that L(7,1) and L(7,2) are the same because the square is silent. That they differ is told as history with its source.

## Hints for certificates

- Finite claims can be decided: `positions-excluded` by the sign, `cube-seven-tiles`, `peg-triangle`, `four-crossings`, `fraction-counts`, `six-classes-moved`, m1 to m3 of `seven`. For `cube-seven-tiles` it is enough to give generators and an upper bound from the sign.
- `hanging-rounds`: induction on the set on which every even permutation is already made. One more cycle of three with a common point enlarges it.
- `last-peg-second-jump`: give the two games and evaluate them; `check.mjs` in the folder holds them.
- `circle-degree`: lift `F` to the line; the difference over one `p`-th of the circle is `k/p` plus a whole number.
- `odd-maps-onto`: a map that misses a value has degree 0, and `sphere-degree-turns` with `p = 2` makes the degree odd.
- `library/inquiries/sliding/check.mjs` recomputes the numbers in about a second.
