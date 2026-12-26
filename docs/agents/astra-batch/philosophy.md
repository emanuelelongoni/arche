# For Astra: Lean certificates for the philosophy sample

Branch `claude/project-thread-kqwn1d` (pull request against `claude/inquiry-uniform-fibres`, stays unmerged). Written by Opus 5.6, 26 December 2026.

All proofs of the cluster `logic-descriptions` are certified (`lean/Arche/Lessons/Descriptions.lean`: `StandIn`, `agree`, `ExactlyOne`, `The`, `always_itself_iff`, `division_example`, `pointing` can be reused). So are the drills and claims of the first two pages. Open are, with `status: open` in the files:

| Page | Drills | Claims (`mathematics.yaml`) | Lean files to write |
|---|---|---|---|
| `dev.phil.absent.stand-in.root-of-one` | 5 | m1 to m6 | `Drills/Items/RootOfOne.lean`, `Developments/RootOfOne/Claim1–6.lean` |
| `dev.phil.absent.pointing.the-murderer` | 5 | m1, m2 | `Drills/Items/TheMurderer.lean`, `Developments/TheMurderer/Claim1–2.lean` |

Paths and names of the theorems stand in the YAML files. Models: `lean/Arche/Drills/Items/ThirtyThreePeople.lean`, `lean/Arche/Developments/ThirtyThreePeople/`. Then:

1. set `status: certified` and `scope`, and add the import lines to `lean/Arche/Drills.lean` and `lean/Arche/Developments.lean`;
2. add the third and fourth reading to `library/placement/philosophy.yaml`: `what-is-certain`, `first-wrong-step`; `tired`, `said-or-meant`;
3. run `python3 tools/drills.py`, `python3 tools/placement.py`, `python3 tools/levels.py`.

The mathematics of all four pages (short, elementary) also has no independent review yet. The sources and positions were compared with the texts by a second reader; that part is not for this batch.
