# Where does the source argument stop?

The [study route](../../library/study/finite-towers.html) keeps the answer
hidden. The work report below reveals the disputed steps.

Run from the root with Python 3, PyYAML and jsonschema. Start with the short
edition report, then narrow the list to physical pages 212–215.

```sh
python3 tools/work.py coverage --edition F --summary | python3 -m json.tool
python3 tools/work.py coverage --edition F --passage F.p212-215 | python3 -m json.tool
```

Follow `F.x11.18` in `rows`. One of its solutions starts with a
simple extension. The other repairs the printed argument. To reconstruct the printed argument on PDF 215, show that
every irreducible over F has a root and splits in the union. Try n = 1 to
keep the base F. If you choose a larger coefficient field, can you still use
irreducibility there? Open `detail` first on the whole exercise and then on
that step. It names the drafts to compare with your argument. `unsolved`
lists any part that still has no argument.

The citation of Theorem 2.24 belongs to Theorem 11.17 on PDF 213. Read its
normality criterion on PDF 74 carefully. It concerns irreducibles that
already have a root in the extension. Where would the first root come from?

```sh
python3 tools/work.py coverage --edition F --passage F.p212-215 --unit F.x11.18
python3 tools/work.py coverage --edition F --passage F.p212-215 --unit F.x11.18 --part splitting-field
```

For the next exercise try `--unit F.x11.19 --part closure`. Compare the
disputed size argument with the `generator` step in the witness. The draft
uses a quoted primitive element theorem. Its teaching proof is a separate
demand. Inspect `--part field` to see the common-stage argument serving the
prompt and the supplied answer. The match covers just that part.

The focused report keeps the same list in `rows`. Drop `--unit` and `--part`
or replay the options in `return_to` with the same journal to return. Add
`--summary` to omit the list. To print just the step in a shell, pipe the
focused output to `python3 -c 'import json,sys; print(json.load(sys.stdin)["detail"]["step"])'`.

## Work and evidence

Try the [isolated simulation](../../tests/fixtures/work/simulation.jsonl).
All assignments and checks in this journal are fictional.

```sh
python3 tools/work.py coverage tests/fixtures/work/simulation.jsonl --cluster actions --unit G.actions.030
python3 tools/work.py coverage tests/fixtures/work/simulation.jsonl --edition R --passage R.p037-040 --unit R.x1.6 --sources R
```

A hold blocks the whole actions batch. In the ring exercise the allocation
for one argument has finished and the pairing is still open. Remove
`--sources R` to withhold local access. Its source map is still public.
Use the [shared journal instructions](../README.md) and `replay --unit` for
claims, their checkpoints and the precise task text. An omitted journal
means the initial frontier. Check issues and branches before claiming.

Every count labelled `of` uses the population named next to it.

| View | Population and limits |
| --- | --- |
| Source | Numbered starts in the selected blocks, prompts with a printed answer, and passage blocks with any public map. A partial block still needs a survey. Informal prompts like `S.p132-135.q01` stay with their passage. For a legacy cluster compare the original IDs against live files and list deltas separately. |
| Blueprint | Whole-cluster anchors or technique family IDs for the clusters encountered. Direct matches, crosswalk aliases and planned residuals measure the index. They say nothing about mathematical completeness. |
| Mathematics | Distinct mapped successors, or the union of baseline and current cluster IDs. Named parts include intact tasks, their subproblems and explicit additional demands. A missing step can coexist with a solution file. |
| Practice | Distinct live problem IDs with at least one exact `solves` target in the selection. This measures written material. It cannot assess attempts or correctness. |
| Formal | Distinct `proof` atoms, with Lean links and separately indexed historical public imports. The two counts overlap. The second denominator counts explicitly matched occurrence uses. Solutions, witnesses and embedded arguments need their own checks. |
| Review | Scope-limited readings with their revision and the integration revision. Unassessed means there is no indexed reading here. A machine check supplies no independent verdict. |
| Release | Original selected units. There are no unit release records in this input. All remain unassessed and owner acceptance stays separate. |
| Allocation | Original surveys plus every journal descendant. `finished` is the recorded work disposition only. |

## Reproduce the boundaries

[11.18](F.x11.18.json) adds the splitting-field demand from the
[proof guide](../../library/evidence/finite-towers.md). Its status is recorded
by hand. It is a draft with no independent reading.
[11.19](F.x11.19.json) links two actual steps and records one example import
and two scoped readings from [the integration record](https://github.com/emanuelelongoni/arche/pull/271).
The public import was recorded at `f2df63e5`. It was repeated at `f3b4ac90`, as
[the guide](../../library/evidence/finite-towers.md) records. The two statement rechecks concern
`c19d10d7` integrated at `e66d5a7b`. This small index leaves other checks
unassessed. It does not rerun Lean or certify that any proof follows the
taught route.

Source maps work without companion notes. Add a companion under the unit ID
only for an explicit residual, match or evidence record. Preserve the
recorded scope. Record an import result as `passed`, `failed` or `interrupted` and a
reading role as `independent` or `writer-briefed`. The report cannot
authenticate those observations. The digest is SHA-256 over sorted relative UTF-8 filenames,
each followed by a zero byte and the raw SHA-256 of that file. A reading
covers its atom. A match covers the source map, problem, exact solutions,
proof including the step output, and target statement. For a match, append
the compact UTF-8 JSON object with keys `argument` (proof ID), `id` (step ID)
and `matches` (the occurrence reasons), sorting keys at every level and
preserving Unicode. An import covers its proof, target, Lean module, public test, toolchain,
Lake manifest and lakefile in `sha256`. For certificates that import other
project modules, `local_imports` version 1 separately fingerprints the
transitive set of imported `Arche` files by the same sorted-path rule.
The report requires a route from the test’s actual project imports
to the certificate. Removing that route makes the check stale. A change to
an unrelated entry in the public index leaves a reachable certificate alone.
External packages are covered by the pins.

The revision records when Lean checked the module and test. The direct
digest also binds the declaration to the indexed YAML statement and proof.
Those drafts can postdate the recorded run. Lean did not read the YAML or
judge correspondence with the exposition. That requires independent review.

Read `formal.checks[proof].current_inputs` before and after the pinned
import. Record those same fields only when they agree and you have the
actual result, revision, scope and evidence. A missing input, changed
digest or unsupported version leaves the historical result visible as
`stale`. An old direct digest alone suffices only for modules without
local imports. The initial version 1 additions match each dependency
byte for byte against its recorded revision. They report no new builds.
Rebuild on the proposed revision before recording fresh evidence.

Run `python3 -m pytest -q tests/test_coverage.py` to see removal of a solution,
loss of a proof step, a changed hypothesis and a stale pin in disposable
copies. The next work includes an independent reading of the splitting-field route, the
other starts on these pages, and independent checks of the route joins.
M012 owns recovery, M098 merge rehearsal and M100 the complete programme
test. This report covers one selected edition or return cluster at a time.
