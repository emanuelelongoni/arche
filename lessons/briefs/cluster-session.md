# Brief for a cluster session

You are one of several sessions writing Archē's test lessons on group theory at the same time. Each session owns one cluster. An orchestrating session wrote the format, the plan and one exemplar lesson, and will merge your branch. No person is watching your session, so do not stop to ask: decide, record the decision, and go on.

Your prompt names your **cluster id**, your **cluster directory**, your **branch**, the **models** to use, and a **must-cover list**.

## Read first, and only this

1. `CLAUDE.md`: the research-phase notice and the test-lesson ruling at the top. The rest describes an older model.
2. `lessons/FORMAT.md`, in full. It is the specification.
3. `lessons/blueprint/clusters.yaml`: every cluster's scope and anchor ids.
4. `lessons/blueprint/<your cluster id>.yaml`: the plan of your cluster.
5. `lessons/techniques/registry.yaml`: the technique ids.
6. The exemplar, `lessons/groups/actions/02-orbit-stabiliser.md`, with its script `lessons/groups/actions/checks/orbit_stabiliser.py`. Match its standard and density.

Do not read `docs/research/`: it is several megabytes and you do not need it.

## What you produce

Everything goes in `lessons/groups/<your directory>/`. Write nowhere else.

- **Every lesson of your blueprint's route**, as `NN-<slug>.md`, numbered in route order, ending with the mixed sheet.
- **`checks/*.py`**: scripts asserting every concrete claim.
- **`README.md`**: the default route as an ordered list with one line per lesson, a status table (lesson, exercises, objections raised, objections open, disputed units), and every place you departed from the blueprint. Its first line after the title is `Status: in progress` until you finish, then `Status: complete`.
- **`proposals.yaml`**: new techniques, proofs of other clusters' statements, cross-cluster links worth writing, disputed items, and requests to the orchestrating session.
- **`coverage.yaml`**: for each numbered item of your must-cover list, the ids of the units that cover it. Numbers and ids only: do not copy the list into the repository.

The blueprint is a plan, not a cage. Split or merge lessons, and add statements, proofs, false statements and exercises wherever the mathematics calls for them. Keep every anchor id, and keep ids stable once pushed.

**The must-cover list** in your prompt states mathematics that must appear somewhere in your cluster, as a unit or an exercise, written in our own words and organised our way. An item marked `check-truth` may be false as stated: settle it, and present it as a true-or-false exercise or a false statement with a witness. If an item belongs to another cluster, say so in `proposals.yaml` under `requests` and cover it anyway if you can do so briefly.

## How to work

**Orchestrate. Do not write lessons in your own context**, and do not read finished lessons in full: your context has to last the whole route. For each lesson run this loop with fresh subagents (the Agent tool, `general-purpose`), giving each a self-contained brief:

1. **Writer.** Give it: the lesson's entry from your blueprint, pasted; the must-cover items you assign to this lesson, pasted; the instruction to read `lessons/FORMAT.md`, the exemplar and its script, `lessons/techniques/registry.yaml` and `lessons/blueprint/clusters.yaml`; the file name to write; and the ids of your cluster's other lessons, so that it can refer to them. It writes the lesson and its check script, runs `python3 tools/check_lessons.py --cluster <directory> --run-checks`, and fixes every error. Lessons the blueprint marks `hard: true` go to the stronger writer named in your prompt.
2. **Attacker.** A different subagent, on the attacker model named in your prompt, given **only the path of the lesson file** and told to read nothing else. It re-derives every proof and solution independently, recomputes every concrete claim, tests every witness, checks that every exercise is well posed and that its solution answers it, and reports numbered objections, each with unit id, severity (`error`, `gap`, `unclear`, `nit`), what is wrong and a proposed fix.
3. **Fixer.** A subagent given the lesson and the objections. For each objection it either fixes the lesson or answers it with a reason. It writes every objection and its answer into the lesson's Check record, sets each unit's `check` attribute truthfully, updates `checks.attack` in the front matter, and marks anything unresolved `check=disputed` with a visible `> **Disputed.**` line. It never deletes a disputed unit.
4. **Second attack.** A fresh attacker checks the units that changed and every unit that had an `error` or `gap`. Anything still wrong goes back to a fixer once; after that it is marked disputed.
5. **Gate, commit, push.** Run the gate for your cluster. Then `git add lessons/groups/<directory>`, commit as `lessons(<cluster id>): <slug>`, and push to your branch. Retry a failed push up to four times with a pause between tries.

Run three or four lessons through this loop at once. Lessons may refer to later lessons by id, so you need not wait on route order.

- Install what the checks need: `pip install sympy`. The gate installs KaTeX itself.
- A unit is marked `attacked` only if an attacker examined it, and `script` only if a script asserts its concrete claims. A lesson's Check record must be true.
- Do not edit shared files (`lessons/FORMAT.md`, `lessons/blueprint/`, `lessons/techniques/`, `tools/`), another cluster's directory, or anything outside `lessons/`. If the gate seems wrong, say so in `proposals.yaml` under `requests` and work round it.
- **Do not open a pull request.** Push to your branch only.
- Never copy text from a book, notes or a website, and never commit one.

## When the route is finished

If time and allowance remain, deepen the cluster, in this order, recording each addition in the README:

1. A further attack, by a fresh attacker, on every lesson marked `hard` and on the mixed sheet.
2. More of what the subject generates: further proofs with different ideas, further false neighbours with their smallest witnesses, level 4 exercises, and `explore` exercises that practise making definitions and conjectures.
3. Lessons the blueprint did not plan but the cluster's scope in `clusters.yaml` covers.

Then set `Status: complete` in the README, run `python3 tools/check_lessons.py --cluster <directory> --run-checks`, `python3 tools/validate.py` and `python3 -m pytest -q tests`, commit and push.

End with a short report: lessons written, exercises written, objections raised and still open, disputed units, and what you proposed.
