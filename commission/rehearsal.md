# Can the teams work apart? · M098

[Try the comparison](../library/study/gluing.html) first. Write an idea,
ask for a hint and try each construction in its own tab. Close that tab
and use *Return to my comparison*. Your writing stays in the original tab
until you leave or reload it. There is no assessment or save. Without
scripts the disclosures still work, though browser Find can open them.

## Reproduce the merge

Run from the root of a checkout. No Git history, private book, running
service or existing work journal is needed.

```sh
python3 tools/work.py rehearse | python3 -m json.tool
```

The [journal](../tests/fixtures/work/merge-simulation.jsonl) is a simulation.
Its actors, timings, branches and allocations are fictional. The issues,
work units and lesson revisions are real. The two simulated authors claim
one argument each, leaving the rest of each survey open. No new review
or work disposition is entered. The command uses a disposable directory
for the combined files and the journal copy. It runs no Git commands.

| Contribution | Review recorded in [the integration log](https://github.com/emanuelelongoni/arche/pull/271) | Expected result |
| --- | --- | --- |
| #193 · L PDF 108, Roman I Theorem 2.33 and the surrounding basis lesson | `3ff5bfaa` integrated at `a080b134`. Independent source round trips and study checks. | 24 drafts, six recorded public imports, two practice solutions |
| #226 · B PDF 81–83 and 86, §4.3.3 and §4.4 | `92b4d1d0` integrated at `93516381`. Independent checks of the elementary routes, typed legs, extrema and gluing. | 34 drafts, eight recorded public imports, two practice solutions |

The rehearsal projects just these five source maps into one catalogue.
The fingerprints in [the command](../tools/work_rehearsal.py) use the
[coverage digest](coverage/README.md) over the maps, their successor
atoms, coverage notes, lesson pages, proof guides, Lean modules and public
import tests at the named commits. A change to this material requires
fresh review. Cluster inventories are derived again. The separate public
import checks also depend on the current toolchain and Lake pins. The
command compares records and does not run Lean.

The current pages open local evidence separately to preserve unsaved notes.
The rehearsal checks the exact bytes of each current page, then undoes just
that link change in its temporary copy to check the original fingerprint.
It restores the current pages before following links. The
`offline_page` entry keeps each current digest and its review status
separate from the historical review.

For each projected edition, inspect the public allocator and coverage
report directly with the same simulation in the current checkout.

```sh
demo=tests/fixtures/work/merge-simulation.jsonl
python3 tools/work.py replay "$demo" --unit L.p105-108 --unit B.p079-082
python3 tools/work.py coverage "$demo" --edition L --unit L.p105-108
python3 tools/work.py coverage "$demo" --edition B --unit B.p079-082
```

Both branches must name the shared reading, and each claim must survive
in its own coverage row. The rehearsal recomputes 58 drafts, 14 proof
imports and four practice solutions. Those totals exclude the existing
technique. The full edition commands may include later work. Neither
report counts a release or owner acceptance.

<details>
<summary>Scope of the new comparison · includes answers</summary>

The reading uses
[carry over by analogy](../library/atoms/techniques/tech.carry-over-by-analogy.yaml)
once across two steps. The linear argument at
[glue](../library/atoms/linear-maps/lin.maps.glue.proof.yaml) tests a rival
on the joined basis. At
[unique](../library/atoms/top-limits/top.limits.pushout.factor.proof.yaml)
the topology argument takes a representative of each class. Inspect
`Arche.BasisExtension.glue` and `Arche.TopologyTests.pushDesc` with
the [basis](../library/evidence/basis-extension.md) and
[topology](../library/evidence/topology.md) guides. The cross-cluster
citation is an invitation to compare. It makes no claim of equivalence or
prerequisite credit. The new reading needs its own independent review.

</details>

## Reject a duplicate proposal

In a disposable copy, give the topological argument the same proposed
statement ID as the linear argument.

```sh
journal="$(mktemp)"
sed '/"id":"quotient"/s/top.limits.pushout.factor/lin.maps.glue/' \
  tests/fixtures/work/merge-simulation.jsonl > "$journal"
python3 tools/work.py rehearse "$journal"
```

Expect exit 2 with both work keys and both statements. An allocation
winner cannot resolve the disagreement over hypotheses. Keep the
candidates separate until an independent reader settles identity.
Use `python3 -m pytest -q tests/test_rehearsal.py` for conflicting
counts, a lost assignment or solution, a changed hypothesis, broken
links, a stale Lean declaration and substitution of a different proof
step. The [browser checks](../library/study/README.md#reproduce-the-checks)
include the combined reading.

Next, read the join independently and replay the integrated build.
The general finite-family argument and Corollary 2.34 remain with #193.
The unmapped occurrences and printed exercises remain with #226.
