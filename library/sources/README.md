# Where did the claim come from?

Start with the [whole challenge](../atoms/finite-fields/x.fld.finite.directed-union.yaml). Fix a finite field and an algebraic closure. You choose an increasing list of extension degrees. Any two entries divide a common entry on the list. Roman asks you to reach every element of the closure by taking the union of the corresponding finite fields.

Before opening the source notes, write down what you would need to know about **one particular element** to find it in that union.

<details>
<summary>Compare the printed answer with Archē’s proposed repair</summary>

Roman IV, *Field and Galois Theory* 2.0.0, exercise 11.19 and its answer share printed page 222, physical PDF page 215. The [public record](F.x11.19.json) separates the two occurrences. It paraphrases the disputed request and identifies the comparison in the supplied answer.

1. [Is the union a field?](../atoms/finite-fields/x.fld.finite.directed-union.field.yaml) Try to bring any two elements into one stage.
2. [Does the union exhaust the closure?](../atoms/finite-fields/x.fld.finite.directed-union.closure.yaml) The printed answer compares sizes of degrees. What comparison did you actually need?
3. [Try Archē’s proposal](../atoms/finite-fields/x.fld.finite.directed-union.repair.yaml) from #170 and M047. Does every positive degree divide some entry? Test the proposal on your chosen element.
4. [Return to the intact task](../atoms/finite-fields/x.fld.finite.directed-union.yaml). Which condition did the author give you, and which one did you introduce?

The four original questions retain their IDs. The [study route](../study/finite-towers.html) keeps the answer behind a disclosure. It joins [11.18](F.x11.18.json) to 11.19 and checks the next use in [11.20](F.x11.20.json). Find Archē’s own argument under `independent-solution` in each map. The [evidence guide](../evidence/finite-towers.md) records its scope and open review, separately from the printed answer.

</details>

## Trace a question

From the repository root with Python 3, PyYAML and jsonschema installed, run

```sh
python3 tools/source.py F.x11.19
python3 tools/source.py x.fld.finite.directed-union.field
python3 tools/source.py x.fld.finite.directed-union.repair
python3 tools/source.py grp.actions.orbit-stabiliser-bijection
```

The first report identifies the edition by SHA-256, the passage batch and the exercise unit. Follow each occurrence’s ordered `parts` through `successors` to a draft in `atoms`. A reverse lookup gives its `appearances` alongside the whole record. The field question occurs at the prompt and the supplied answer. Both the suggested correction and the independent solution have Archē origins and no printed locations. The last command follows an older group atom through its archived lesson and original revision. Try the historical marker `grp.actions.orbit-stabiliser` or document ID `lesson.grp.actions.orbit-stabiliser` too.

These are public reports. To resolve a private copy locally, set `PDF` to your file and add `--copy "$PDF"` to the first command. Only an exact byte match returns a private `locator`. It gives a one-based physical page and the heading’s distance from the top in points. A missing or changed copy exits 1 with the public fallback. Never transfer a locator to a new edition by label. Give the new edition a fresh identity and inspect the alignment separately.

## When the answer has a different number

Try [Roman III 1.6](../study/unique-left-identity.html) first. Then compare
`python3 tools/source.py R.x1.6` and `python3 tools/source.py R.x1.6.answer`.
Both resolve through the [same exercise map](R.x1.6.json). The supplied answer
retains its own label. When labels differ, the catalogue requires an explicit
`pairing` with the exercise key under `prompt` and a mathematical `reason`.
Without it the answer remains unresolved and the map fails validation.
A reviewer still needs to check the reason against the argument.
Use `independent-solution` with an Archē origin for our own solution. Keep
any repair of the supplied argument under `suggested-correction`.

## Reconcile independent imports

The [heading](../../tests/fixtures/source/heading.json) and [reading](../../tests/fixtures/source/reading.json) are deliberately partial test inputs for the same exercise. The first carries the intact heading. The second uses separate labels for the prompt and reply, and identifies the split questions. Neither supplies evidence or changes the live catalogue.

```sh
python3 tools/source.py F.x11.19 --import tests/fixtures/source/heading.json --import tests/fixtures/source/reading.json
python3 tools/source.py F.x11.19 --import tests/fixtures/source/reading.json
```

The first combines the readings in memory. Repeating either import changes nothing. The second exits 1 and reports the missing `intact` mapping under `missing`. The open review demands remain in both reports.

Use public IDs for imports. Match edition code and digest, role, section, label, inclusive physical and printed intervals, and heading position rounded to tenths of a point. Only exact part-to-atom mappings may be combined. A conflicting identity, changed fingerprint or moved heading exits 1 without accepting aliases. Imported aliases are local to the comparison. A match checks agreement with the recorded attribution. A reviewer still needs to read the mathematics and compare the source.

## Add a public record

Use one [source map](../../schema/source.schema.json) per exercise, named by its stable unit ID. The [Roman example](F.x11.19.json) uses the commission’s F digest, `F.p212-215` and `F.x11.19`. Preserve the prompt and answer separately even where the number agrees. Use concise original summaries and public identifiers only. Each successor atom gives its map in `source.path`, a stable `source.part` and all its occurrence labels in `references`. An occurrence may cite several parts and a part may appear in several occurrences. Document and occurrence labels are valid citations only. Live prerequisites and proof targets require live atoms.

Run `python3 tools/validate_atoms.py --report`, `python3 tools/validate.py`, `python3 tools/gen_anchor_check.py --check` and `python3 -m pytest -q tests`. The structural checks cover identities, inventories, mappings and citation boundaries. They make no judgement about the proposed repair.

## Trace a printed passage

For a construction without an exercise number, use the passage unit and
a descriptive suffix. The [two squares](B.p079-082.squares.json) start in
`B.p079-082` and continue in the next block. The heading and related printed
records have role `passage`. Keep actual printed questions under `prompt`.
`original-practice` names Archē’s own tasks and takes an origin instead of
a printed locator. Supplied answers still need a prompt.

Try `python3 tools/source.py B.p083-086.pushout` for the whole record, or
`python3 tools/work.py coverage --edition B --unit B.p079-082` to see
`passage_maps` and both original exercises. Neither changes the numbered
start count or claims completion of the block.

For the continuation, try
`python3 tools/work.py coverage --edition B --passage B.p083-086`.
The row’s `backlinks` name the owning passage and the map carrying the
printed occurrences on 83 and 86. The link leaves the block’s own
survey open. Only the owner contributes the map’s atoms, problems and
proofs to the totals.

## Trace one exercise across editions

Run `python3 tools/source.py x.order.transport.pair` to see the three
exercise starts in `appearances`. The owning unit is L.xB.9. Its
`occurrences` and private copy checks stay local to that edition.
`other_editions` gives the other units, fingerprints and matches.
Look up `R.xB.9` or `F.xA.9` directly for their individual copies and
conventions. Compare `F.x5.13` for the different family problem.

For a matching part of another book, put its live ID in `successors`
as usual and its owning unit in `reuses`, indexed by the same part key.
Both editions must record an occurrence of that part. The owner must map
it directly to the same ID. Each atom retains its primary source and cites
every occurrence. An import may keep its own matched occurrence ID or
introduce a fresh local name. IDs of other occurrences and live atoms
remain reserved across editions. Read both tasks and their
restrictions before deciding to share a part. The validator checks the
mapping. The [order reading](../study/order-return.html) uses the problem
IDs to compare saved encounters, and the exercise starts to keep them apart.
