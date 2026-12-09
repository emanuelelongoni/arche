# Brief for a cluster session

You are one of several sessions writing Archē's test lessons on group theory at the same time. Each session owns one cluster. An orchestrating session wrote the format, the plan and one exemplar lesson, and will merge your branch. No person is watching your session, so do not stop to ask: decide, record the decision, and go on.

Your prompt names your **cluster id**, your **cluster directory**, your **branch**, the **models** to use, and a **must-cover list**.

## Models and checking (from 9 December 2026)

The owner set these on 9 December 2026. Where they differ from anything below, including the second-run rules, they win.

- **Writing: Fable 5.2 at medium effort.** Every writer and every fixer is started with the Agent tool as `model: "fable"`, `effort: "medium"`. This includes lessons marked `hard: true`: there is no separate stronger writer.
- **Checking: Opus 5.5 at medium effort, with a computer algebra system.** Every attacker and every second attacker is started as `model: "opus"`, `effort: "medium"`.
- Never leave `model` or `effort` unset on any subagent, and do not write the model names into any lesson.
- **The computer algebra system.** The checker installs it first, outside the repository:

  ```sh
  pip install sympy passagemath-gap
  python3 -c "from sage.all__sagemath_gap import libgap; print(libgap.SmallGroup(8, 3))"
  ```

  This is GAP, called from Python as `libgap` (for example `libgap.SymmetricGroup(4).Size()`, `libgap.SmallGroup(16, 3)`, `libgap.NrSmallGroups(16)`); sympy is there as well. If the install fails, the checker uses sympy alone and says so in its report.
- **Conventions.** Before comparing GAP's output with a lesson, the checker reads `lessons/audit/cas/README.md`, sections "Conventions" and "Procedure for one cluster". GAP composes permutations left to right and conjugates on the right, and `DihedralGroup(2*n)` is the lessons' $D_n$. Most false alarms come from these differences. In `libgap` the same functions are called as methods, for example `libgap.DihedralGroup(8)`.
- **How the checker uses it.** The checker still sees only the lesson file, never the writer's script. It writes its own scripts in its scratchpad, outside the repository, and recomputes with them every concrete claim: orders, counts, lists of subgroups and classes, class equations, isomorphism types, and every witness to a false statement. Each objection says whether it was found by computation or by reading. Its report ends with the list of units whose claims it recomputed by machine.
- **What is committed does not change.** Scripts in `checks/` stay plain Python with sympy, since that is what the gate is known to run. The fixer records in the Check record which units the attacker recomputed with the computer algebra system. The `check=` marks keep their meaning in `lessons/FORMAT.md`.

## Second run (from 5 December 2026)

The first run was cut short on 4 December with work in flight, and what had not been pushed was lost. Its pushed lessons are merged. Where these rules differ from the rest of this brief, they win.

- **Models.** Every subagent, of every kind (planners, writers, attackers, fixers and checkers alike), runs on the one model named in your prompt; never leave the model unset. Call no advisor or reviewer tool other than these subagents.
- **Start from what is there.** Your directory may already hold lessons, check scripts, a README, `proposals.yaml` and a `plan.yaml` from the first run. Keep their file names and every id in them. Your prompt lists the lessons already written and whether each has been attacked.
- **Attack what was not attacked.** Every lesson in your directory whose Check record says it has not been attacked goes through steps 2 to 5 of the loop below. Start these at once, alongside the first new lessons.
- **Push early and often.** The run can be cut off at any moment. Commit and push after the writer, after the fixer and after the second attack, each time with a true Check record, not only when a lesson is finished. A lesson pushed before its attack says so.
- **The gate before every commit.** A lesson that does not pass `python3 tools/check_lessons.py --cluster <directory> --run-checks` yet is committed under `lessons/groups/<directory>/drafts/`, with its script beside it in `drafts/`, not under its `NN-` name or in `checks/`. Move it back when it passes. Never push an `NN-` lesson or a script in `checks/` that fails the gate.
- **Two at a time.** Keep two lessons in the loop at once, not three or four, and take each through attack, fix, second attack and gate before starting another. A cut-off then loses less.
- **Your namespace only.** Define units only with ids of your own cluster. A proof of another cluster's statement, or a unit another cluster should own, goes in `proposals.yaml` (`cross_cluster_proofs` or `requests`), not into a lesson.
- **The attack record.** A lesson not yet attacked has `attack: {date: null, objections: 0, open: 0, note: "not yet attacked"}`. After its attacks, `note` says how many rounds there were and what each examined, for example `"two rounds: round 1 read the whole lesson; round 2 the 14 changed units"`.
- **Coverage as you go.** Write `coverage.yaml` now from the lessons already in your directory, and update it in the same commit as every lesson. It is a mapping from each item number of your must-cover list to the list of unit ids that cover it, with `[]` for an item not yet covered: `12: [grp.cosets.lagrange, x.grp.cosets.lagrange.04]`. To see what a lesson covers without reading it in full, list its units with `grep -n -A2 '<!-- unit:' <file>`. Item numbers and unit ids only.
- **Citing other clusters.** An id resolves if it is an anchor in `clusters.yaml`, an id in a blueprint file or in a cluster's own `plan.yaml`, or a unit of a merged lesson. An id you need that exists in none of these goes in `proposals.yaml` under `requests`, not into a lesson.
- **Stay current.** Before each new batch, run `git fetch origin claude/optimistic-davinci-si3bfk && git merge --no-edit FETCH_HEAD`.
- **Then stop.** In this run, the section "When the route is finished" below does not apply. When every lesson of your plan is written, attacked and fixed, every lesson listed in your prompt as not attacked has been attacked, and `coverage.yaml` is complete, set `Status: complete`, run the three checks, push, give the short report and stop.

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
