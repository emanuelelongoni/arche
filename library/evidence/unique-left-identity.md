# Can the identity change sides?

M004 · #174 · [Open the exercise](../study/unique-left-identity.html) in a browser.
The first hint asks when uniqueness can be used. The second asks how to
compare two products. Both point into the same independent solution.

## What appears on the page

Steven Roman, *Abstract Algebra, A Comprehensive Introduction*, volume 3,
*Ring Theory*, 2.0.0, chapter 1. The [source map](../sources/R.x1.6.json)
gives the edition digest. Rendered PDF pages 36–38 correspond to printed
pages 25–27. Exercise 5 continues across the first page break. On PDF 37,
the black heading 6 (191.3 points from the top) is followed by a blue 7
(215.3 points), then black 8 (265.7 points) and its own blue 8. There is
no independent black 7 in this run. Keep one exercise start here. The
provisional tally of 27 in chapter 1 needs no increment for that blue label.

The [single task](../atoms/ring-identities/x.ring.unique-left-identity.yaml)
names the unique left identity e. The blue argument uses precisely this
uniqueness after testing a proposed left identity on arbitrary a. Its variable
b occurs in the right product be that the task needs to determine. Neither
the preceding inverse problem nor the following sequence problem asks for
that law. This is the editorial reason for the pairing. It does not imply
the printed argument is sound or tell us how the mistakes arose.

## Check the mathematics

Roman's default convention on printed page 2 includes a multiplicative
identity. This exercise expressly relaxes that assumption. See the
[one-sided laws](../atoms/ring-identities/ring.one-sided-identity.yaml). In
[the Lean file](../../lean/Arche/Lessons/Rings/LeftIdentity.lean),
`NonUnitalRing R` permits a unit without supplying one. In particular
there is no nontriviality restriction. The hypotheses give a specific e
with its left law and uniqueness among **all** elements satisfying that
law. Both solutions return both laws for this e, for arbitrary b.

| Draft | Declaration in `Arche.LeftIdentity` | Decisive steps |
| --- | --- | --- |
| [Independent solution](../atoms/ring-identities/x.ring.unique-left-identity.solution.yaml) | `twoSided` | `difference` expands (b − be)a and reassociates. `candidate` tests e + d on every a. `same` uses uniqueness. `vanishes` cancels additively. |
| [First claim](../atoms/ring-identities/ring.left-identity.false-test.yaml) and [integer test](../atoms/ring-identities/ring.left-identity.false-test.witness.yaml) | `integerTest` | With e = 1 and b = 0, the product at a = 1 is −1. |
| [Final inference](../atoms/ring-identities/ring.left-identity.false-inference.yaml) and [parity test](../atoms/ring-identities/ring.left-identity.false-inference.witness.yaml) | `parityTest` | `premise` and `works` grant even the proposed left law modulo two. `result` gives be = 0 ≠ e. |
| [Suggested repair](../atoms/ring-identities/x.ring.unique-left-identity.repair.yaml) | `repair` | `candidate` checks be − b + e in the printed term order with the sign changed. `same` and `cancel` give be = b. |

Only the two examples start with a unit. In each, `one_mul` supplies the left
law and `fixesOne` supplies uniqueness by evaluating at 1. This is the
[monoid argument](../atoms/foundations/grp.foundations.identity-and-inverse-unique-left-identity.proof.yaml)
at its full scope. Its existing linked certificate specialises to groups.
Neither main proof assumes a multiplicative monoid. The hints refer to the
arbitrary test element in `candidate` and to reassociation in `difference`.

## Replay

From the repository root, use the [study preview setup](../study/README.md)
for Node and Playwright. The two public source lookups need no private book.
When a matching copy is available, append `--copy "$PDF"` to either lookup to
resolve both physical positions. No book, image or private path is distributed.

```sh
python3 tools/source.py R.x1.6
python3 tools/source.py R.x1.6.answer
python3 tools/source.py x.ring.unique-left-identity.solution
python3 tools/source.py ring.left-identity.false-inference
python3 tools/validate_atoms.py --report
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests
NODE_PATH="$PWD/build/study/node_modules" node --test tests/unique-left-identity.test.cjs
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
lake env lean --stdin < ../tests/unique_left_identity.lean
```

The [public import test](../../tests/unique_left_identity.lean) checks full
types and axiom dependencies. Both solutions and the integer test use
`propext`. The parity test also reports `Classical.choice` and `Quot.sound`.
The monoid calculation needs none. The two solutions share a type. Reading
the actual proof terms against their named steps remains a separate check.

## Handoff

For M037, `R.x1.6` in `R.p037-040` has no other subparts. The draft covers
`M037/R.x1.6/identity/direct` and `M037/R.x1.6/pairing/source` with the
repair above. The allocation simulation in the tests is fictional.
[Continue with M037](https://github.com/emanuelelongoni/arche/issues/200)
for the surrounding passage, the other starts, later uses and the wider
ring conventions. The next black heading here is `R.x1.8`. For `M037/R.x1.8/subrings/direct`
retain its three parts together and compare them to the separate blue 8.
`M037/R.p037-040/survey/source` still needs the passage inventory, including
the answer to `R.x1.5` from PDF 36. Prerequisite
readiness, independent mathematical and teaching review, and owner acceptance
are separate from these writer checks.
