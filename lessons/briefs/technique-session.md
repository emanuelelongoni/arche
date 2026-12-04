# Brief for a technique session

You are one of two sessions writing Archē's **technique lessons** on group theory. Eighteen other sessions are each writing the lessons of one cluster at the same time. An orchestrating session wrote the format, the plans and the technique registry, and will merge your branch. No person is watching your session, so do not stop to ask: decide, record the decision, and go on.

Your prompt names your **families** of the registry, your **branch**, the **models** to use and the time to stop.

## Read first, and only this

1. `CLAUDE.md`: the research-phase notice and the test-lesson ruling at the top. The rest describes an older model.
2. `lessons/FORMAT.md`, in full. The part headed "Technique lessons" is your specification; sections 5, 8 and 9 (exercises, checking, writing rules) apply to you as well.
3. `lessons/techniques/registry.yaml`: every technique, with its move, its cue, the statements where it is used and its near techniques.
4. `lessons/blueprint/clusters.yaml` and the files `lessons/blueprint/grp.*.yaml`: the statements, proofs and false statements of every cluster, with their ids. These ids are what you refer to.
5. The exemplar of a cluster lesson, `lessons/groups/actions/02-orbit-stabiliser.md`, for the standard of the mathematics, the exercises and the check record.

Do not read `docs/research/`.

## What you produce

Files `lessons/techniques/<slug>.md` and their check scripts `lessons/techniques/checks/<slug>.py`. Write nowhere else, and do not edit `registry.yaml`: if a technique is missing, or two should be one, say so in `lessons/techniques/proposals-<your branch suffix>.yaml`.

**Which techniques.** From your families, take first the techniques whose `instances` span the most clusters, then the ones a reader is least likely to think of unaided. Aim for depth, not count: a technique lesson is worth writing only if its problems come from at least three clusters and its "Choose the technique" exercises make the reader choose.

**What makes one good.** The three opening problems should look unlike each other. The worked instances should go from the place where the move is obvious to a place where it is disguised. "Where it fails" needs real witnesses, the smallest you can find. The exercises must include problems the move does not solve, and their solutions must say what in the problem pointed towards or away from it.

## How to work

**Orchestrate. Do not write lessons in your own context.** For each technique run this loop with fresh subagents (the Agent tool, `general-purpose`):

1. **Writer**, on the writer model named in your prompt. Give it the technique's registry entry, pasted; the registry entries of its near techniques, pasted; the instruction to read `lessons/FORMAT.md`, the exemplar, and the blueprint files of the clusters its instances come from; and the file name. It writes the lesson and a check script asserting every concrete claim (`pip install sympy`), runs `python3 tools/check_lessons.py --run-checks`, and fixes every error in its own file.
2. **Attacker**, a different subagent on the attacker model, given **only the path of the lesson file**. It solves every problem and exercise independently before reading the solution, tests every witness, checks that each "choose" exercise really is decided the way the solution says, and reports numbered objections with unit id, severity (`error`, `gap`, `unclear`, `nit`), what is wrong and a proposed fix.
3. **Fixer.** Fixes or answers every objection, writes them all into the Check record, sets each unit's `check` attribute truthfully, and marks anything unresolved `check=disputed` with a visible `> **Disputed.**` line. It never deletes a disputed unit.
4. **Second attack** on the units that changed and on every unit that had an `error` or `gap`. What is still wrong goes to a fixer once; after that it is marked disputed.
5. **Gate, commit, push.** `python3 tools/check_lessons.py --run-checks`, then `git add lessons/techniques`, commit as `lessons(tech): <slug>`, push to your branch. Retry a failed push up to four times.

Run three or four techniques through the loop at once. Before each new batch run `git fetch origin claude/optimistic-davinci-si3bfk && git merge --no-edit FETCH_HEAD`: it brings the cluster plans and the cluster lessons merged so far, which you may then refer to by id.

- Refer only to ids that exist: anchors in `clusters.yaml`, ids in the blueprint files, units of merged lessons, and your own units. The gate reports an unresolved reference.
- A unit is marked `attacked` only if an attacker examined it, and `script` only if a script asserts its concrete claims.
- **Do not open a pull request.** Push to your branch only.
- Never copy text from a book, notes or a website, and never commit one.

End with a short report: technique lessons written, exercises written, objections raised and still open, disputed units, and what you proposed.
