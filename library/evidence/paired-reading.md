# What can I still discover on the return?

M099 · [#269](https://github.com/emanuelelongoni/arche/issues/269) · **Spoilers for both lessons**

The most consequential difference for exercise 11 was when I opened the
answer. If I waited, the desk gave me a reason to vary the source. If I
opened it first, the closing paragraph supplied the idea for the next
challenge. For orbit counting, following a single column let me see why
writing a matrix can leave the argument unchanged. I had to change basis
to read the count a different way.

**Reading record.** Codex, independent pedagogical reader of the assembled
returns at `a1044ad42af6960bde3f3c8a84ebd9189a992043`, author of this
comparison. I read the two entry screens and challenges, inspected the
archived lessons and followed the arguments, hints and detours in offline
Chromium. I already knew the results, had the commission’s examples and
saw both writers’ solutions. The histories below are simulations auditing
what the page supplies. There were no blind attempts or learner data.
A second rendering checks navigation, never independent discovery.

## Repeat the reading

Run `python3 tools/paired_reading.py --archive`. Open the printed local
page. It checks both entire lessons against the [migration digests](../migration/revision.json)
and extracts the selected lines without changing the files. Both Astra
routes are rebuilt **from the checkout**. To reproduce a historical
judgement, use that revision’s returns. To evaluate an edit, record the
new SHA and read the changed joins again. Do not compare typography or
elapsed time between raw Markdown and rendered prose.

With no historical Git object the command fails. Running without
`--archive` provides the current draft extracts in a separately labelled
page. Citations may differ, as in part 3 of the fixing-pairs lemma. That
run cannot establish the historical reading. In either version keep the
working tabs open. Reloading discards notes. Browser Find may open closed
answers with scripting disabled.

For the surrounding Fable passages use these locators at
`376511c977fee306c899b705f2258dd47a11c44e`. The [draft lesson introduction](https://github.com/emanuelelongoni/arche/blob/376511c977fee306c899b705f2258dd47a11c44e/lessons/README.md)
describes the cluster writing sessions. The last lesson revisions are
`754efa03` and `3b48a1b6` respectively, recorded under Claude. “Fable” is
the project’s designation for that writing. No model version is inferred.

```sh
git show 376511c9:lessons/groups/products/01-direct-product.md | nl -ba | sed -n '15,16p;45,50p;191,197p;293,330p;804,826p'
git show 376511c9:lessons/groups/actions/10-orbit-counting.md | nl -ba | sed -n '82,132p;175,245p;444,463p'
```

Astra’s [product](product-return.md) and [orbit](orbit-return.md) returns
reuse these group arguments. The new teaching includes the desk, scripts,
navigation, comparison by diagonal entry and guided work on the two bases.
The matched reading page, pauses and orbit prompt are my editorial
arrangement. Fable wrote a theorem and optional Proof C, with no matching
interactive challenge or return link. Comparing those extra facilities
as if both authors had been asked to build them would be misleading.

**Before opening answers**, write down the next move and its warrant,
any clue already visible, the first point needing outside help, and the
question you expect to return to. Record which hints, solutions and
equivalent arguments you subsequently saw. Try each side first with a
different reader if collecting fresh attempts. Use direct links for the
matched comparison, then test the longer journeys separately.

## Pair 1 · Which proof would you hand in?

In both readings use [exercise 11](../atoms/products/x.grp.products.direct-product.11.yaml)
(line 805, answer 810–824) and `product-return.html#groups`. Rename
K, α, β, ψ to S, a, b, u. Preserve every group and every pair of
homomorphisms, the subgroup for injectivity, ℤ for surjectivity and
the prohibition on constructing a map back from G × H. Neither the
two-composite proof (313–325) nor Astra’s integer-only test is a matched
answer. Even a correct proof can miss that brief.

* **Direct visit.** Assume groups, subgroups, composition, homomorphisms and
  coordinatewise multiplication. Skip all examples. Fable’s answer
  immediately cites part (a). Without that page I must supply the pairing
  check myself. Lines 293–305 resolve it. Astra spells out the check
  and tells me which arrow to apply first. Both then rely on a fact absent
  from this history when they use the kernel as a subgroup. At the end
  of injectivity Fable goes straight from the trivial kernel to the
  conclusion. Astra names the criterion. I still need to know it.
  Integer power laws enter at the two maps from ℤ. Fable flags them in
  the lesson assumptions and cites them again. Astra’s original start
  understates this cost, and direct entry bypasses even that start.
* **Return.** Give both sides the pairing result, kernels, the injectivity
  criterion and integer power laws. Withhold both solutions. No unsupported
  inference remained for me. I could check the direction of uniqueness
  by identifying the inclusion and the trivial map, then the direction
  of existence at the value 1. Fable’s line 820 was the most economical
  explanation of why the proof uses two sources. Its comparison with
  the earlier proof costs a visit to 313–325 if that was skipped.

**Choice and practice.** Fable’s original exercise supplies the two sources
but leaves the subgroup and competing maps to me. Its single disclosure
keeps that difficulty intact. Astra’s closed hint titles already suggest
uniqueness and one preimage at a time. Hint 1 asks for two maps. Hint 2
identifies the subgroup by its elements. Hint 3 asks for the values at 1.
The costs of opening them differ. I would keep the exercise comparison
with the integer-only test behind a separate invitation for readers who
still want to propose a source. This is an editorial preference.

Write in the exercise, visit the desk, try a source, follow the proof,
attempt the mixed readings and return to the exercise. My writing survived
and the solution stayed closed. Visiting the proof gives away the power
maps. Reading exercise 11 first has already suggested ℤ. The desk on
this journey asks me to explain a choice I have already encountered.
The mixed task changes the maps and asks where commutativity matters,
but names the test. It gives practice applying it. Fable’s line 824
points onwards without setting a fresh task. Neither yields a score.

## Pair 2 · Where did one orbit contribute one unit?

Use the finite left action and the same exact [formula](../atoms/actions/grp.actions.orbit-counting.yaml)
(126–132) on each side. Ask for the role of one orbit before reading any
proof. A and C are separate comparisons. Do not match the difficulty of
a column count against that of linear algebra.

* **Direct visit.** Give both sides finite sums, action notation, orbit
  partition and finite orbit–stabiliser. Use lines 115–123, 176–184,
  190–198 against `orbit-return.html#table` and Proof A. No extra
  inference was missing at that level. Fable makes me unpack part 3 of
  a lemma before I can see the weight. Astra keeps the row, column and
  reciprocal in view and explains why division is safe. Its two-row
  table invites me to compare a moving pair with a singleton immediately.
  The marks are already entered. The first hint largely repeats the
  diagram and the second supplies the grouping. Fable’s square and
  three-point cases (91–101) give totals and orbit counts before asking
  for a reason. Opening 104–108 reveals the key idea. So does reading
  the lemma first. Record either as help.
* **Return.** Supply rational linear algebra, trace linearity and
  invariance, bases of subspaces and direct sums, kernels, dimension,
  the orbit partition and familiarity with averaging onto fixed vectors.
  Withhold the table and orbit–stabiliser on both sides. Compare 220–240
  with `orbit-return.html#projection`. Fable reveals the point basis
  immediately in the idea, computes rank, then returns to the diagonal.
  Astra asks which action to use. Its first hint gives away that choice and
  its second directs attention to coordinates on an orbit. Starting
  with the diagonal made the second reading of the trace feel necessary
  to me. Neither proof needed a stabiliser calculation or an unsupported
  inference given this background. If joining bases is missing, Fable
  explicitly assumes it at 224. Astra lets me leave at the exact step
  and check spanning and independence separately.

**Change one assumption.** From the table choose *Try a projection instead*
with the same linear algebra but no prior averaging example. At the
reviewed revision “Start with a projection you know” and “again” presume
a previous encounter this path never supplied. The later proof does
establish the projection. The defect is in the transition. Open C, follow
the basis question, return to the two lists and then to the original
attempt. Both positions and the writing were recoverable.

**Practice and limits.** Fable’s exercise 1 (445–461) asks for an average
and an independent check by listing orbits. Its unordered pairs make
swapping the two corners a live trap. Astra’s diagonal comparison asks
whether the proof changed. It made me locate the last use of
orbit–stabiliser. The sign line asks what survives without points, with
a direct check at the end. These extend different skills. Revisiting
the same counters under three moduli is useful for separating division
from integer recovery. At 3 keep the restriction to the trace and the
stated bound alone. Counting the known orbits would evade the question.
Compare Fable’s more general discussion in 245. The reused counters
cannot stand for fresh transfer.

## Revision checks and boundaries

I replayed `ef5db789` and the integrated `a1044ad4` in Chromium.
From `#basis`, write a line, then select *Read Proof C*. The old link
read “Return to undefined”. After `a40f96f6` it names the basis argument.
Direct `#fields` now tells me how to draw the table before referring to
it. To rebuild the old version separately, run the following in a fresh
output directory inside the checkout.

```sh
mkdir -p build/study/m099-ef5db789
git archive ef5db789 library/study tools/product_reading.py tools/orbit_reading.py | tar -xf - -C build/study/m099-ef5db789
python3 build/study/m099-ef5db789/tools/orbit_reading.py
```

Open `build/study/m099-ef5db789/build/study/orbit-return.html` with
each fragment in a fresh tab. The [browser checks](../../tests/paired-reading.test.cjs)
also exercise matched prompts, distinct disclosures, the evidence for C
and explicit failure without the archive. They do not measure learning.

## Second reading after both author repairs

I reopened both routes at `0123b933c1f2e54ecb890b02dab5066731e93854`
against the same Fable extracts. The returns and their builders are
unchanged through `139f9ece`. I rebuilt both HTML files at the earlier
revision and checked that the later outputs matched byte for byte.
The two missing transitions are **resolved for these histories**. I
still knew the answers from the first reading. I completed this rereading
before requesting the independent mathematical assessment below.

**Product, `c99cd041`.** I assumed familiarity with the meaning of
subgroup on both sides, since the prompt requires choosing one. I
withheld the kernel facts and power laws on direct entry. In the menu,
at `#groups` and in the standalone
[exercise](../study/one-probe.html#exercise-11), I could see what I
would need before committing to a proof. I could not find “kernel”
in the assembled exercise before asking for help.

* Opening the first reminder tells me which subgroup to suspect.
  It supplies both the subgroup fact and the direction of the injectivity
  criterion I need. I still have to choose two maps and show that their
  composites agree. Opening the second makes the power maps easier to
  find. Both are help. The solution now explains why N can serve as S
  and checks the addition law even with both reminders closed.
* On the return I left the reminders shut. I could start at `#probe`,
  skip the introduction, read the integer proof and then choose
  *Take on exercise 11*. The same orientation survived. That journey
  supplies surjectivity in advance. It leaves the subgroup argument
  to me. In the other direction I left the exercise, tried ℤ at the
  desk and came back to the same writing with the help folded away.

Fable’s lines 810–820 remain an economical answer for a reader who
knows the quoted facts. Astra’s reminders now let the less prepared
reader choose what to bring in. Neither gives a first course on subgroups.
My preference for deferring the integer-test comparison still stands.

**Orbit counting, `2920240b`.** I first stopped at A with the table
background alone. It still needs no linear algebra. I then supplied the
linear prerequisites but withheld the previous averaging example. I
could leave the table attempt or start afresh at `#projection`, including
the build without the optional example. Both ways, the new question
defines P over ℚ and asks me to try applying it twice and to compare
its image with the fixed vectors. I no longer have to remember studying
this map. The title of C still suggests the answer to the yes/no part.
It leaves the choice of action and the proof to me. The header alone
is therefore a clue, as is the prompt about the image.

Returning with the projection familiar, I could go straight to the
choice of action. The excursion to joining bases restored my position
at the exact question, then my projection notes and, on the table
journey, my original attempt. Fable’s line 222 makes the choice up
front. It serves a reader seeking the plan of a proof particularly well.
For a reader trying to invent the action I would pause before that line.

**Independent mathematics.** Astra (merge170h), a separate mathematical
reader, rederived the arguments before seeing this report or the authors’
repair notes. Their comparison of `0123b933` against `376511c9` covered
product lines 805–820 and orbit lines 114–130, 175–201 and 220–245.
They found no blocking mathematical defect in either revised transition.
Their targeted declaration-body check and reading distinguished these
points.

* Exercise 11 uses uniqueness on the kernel and existence at ℤ.
  The integer-only argument builds a multiplicative inverse and fails
  the required method. Both reminders now expose the applicable facts.
* A covers the three fixing-pair counts, including the empty-set
  boundary. C uses left translation, fixed coordinates on orbits and a
  basis completed by kernel vectors. The order of the trace calculations
  changes across versions. Only the column shortcut still needs
  orbit–stabiliser among the two matrix arguments.
* In the [four-counter task](orbit-return.md), 2 defeats division, 3
  leaves 0 and 3 indistinguishable by trace and bound alone, and 5
  distinguishes the count. The reader separately checked the stronger
  sufficient bound for recovering equality of the integer totals.
  Nonemptiness would resolve the ambiguity at 3. That extra information
  lies outside the question’s permitted data.

This was a scoped review of the two lessons. The mathematical reader
also reported a pinned build, nine scoped Lean imports and three Sage
replays at `0525f697`, with the same lesson and Lean inputs. Those
checks belong to that revision. They do not certify every inherited
result, this comparison or any learner’s success.

## Reproduce the changed transitions

To keep the earlier and repaired standalone returns side by side,
run the following from the repository root with both commits available.

```sh
for rev in a1044ad4 0123b933; do
  out="build/study/m099-$rev"
  mkdir -p "$out"
  git archive "$rev" library/study tools/product_reading.py tools/orbit_reading.py | tar -xf - -C "$out"
  python3 "$out/tools/product_reading.py"
  python3 "$out/tools/orbit_reading.py"
done
```

Open each copy under `build/study/m099-<rev>/build/study/`. These
small copies omit the evidence files. Follow evidence links from a
complete checkout of the corresponding revision. Compare the
closed and opened reminders at `product-return.html#groups`, then the
first question at `orbit-return.html#projection` and upon leaving the
table. The [product](../../tests/product-return.test.cjs) and
[orbit](../../tests/orbit-return.test.cjs) browser tests cover these
regressions on the current checkout. The paired page also keeps the
prior encounter folded so the new question can be attempted first.

With the [browser dependencies](../study/README.md) installed, repeat
the paired checks with the historical passages explicitly selected.

```sh
ARCHE_M099_ARCHIVE=1 NODE_PATH="$PWD/build/study/node_modules" node --test tests/paired-reading.test.cjs
```

The ordinary browser suite uses the current drafts. Both modes also
deny access to the archive in one isolated failure test. On the M099
checkout after integrating `139f9ece`, the catalogue, frozen graph and
anchor checks passed, as did 163 Python tests and 106 browser tests.
The four paired browser tests also passed with archive selection.
I did not run Lean or Sage for this editorial comparison.

The source lessons and draft atoms are unchanged. Any future change
to either prompt, reminder, proof or transition needs a new reading of
that part. Independent review of the comparison itself and owner
acceptance are separate decisions.
