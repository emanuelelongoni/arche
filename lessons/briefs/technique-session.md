# Brief for a technique session

You are one of the sessions writing Archē's **technique lessons** on group theory. Eighteen other sessions are each writing the lessons of one cluster at the same time. An orchestrating session wrote the format, the plans and the technique registry, and will merge your branch. No person is watching your session, so do not stop to ask: decide, record the decision, and go on.

Your prompt names your **families** of the registry, your **branch**, the **models** to use and the time to stop.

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

The first run was cut short on 4 December with work in flight, and what had not been pushed was lost. Where these rules differ from the rest of this brief, they win.

- **Models.** Every subagent, of every kind, runs on the one model named in your prompt; never leave the model unset. Call no advisor or reviewer tool other than these subagents.
- **Two at a time.** Keep two techniques in the loop at once, not three or four, and take each through attack, fix, second attack and gate before starting another.
- **Four sessions.** Four technique sessions run at once, each with its own families of the registry; your prompt names yours.
- **Start from what is there.** `lessons/techniques/` may already hold technique lessons. Do not rewrite another session's lesson.
- **Push early and often.** Commit and push after the writer, after the fixer and after the second attack, each time with a true Check record. A lesson pushed before its attack says so: `attack: {date: null, objections: 0, open: 0, note: "not yet attacked"}`.
- **The gate before every commit.** A lesson that does not pass `python3 tools/check_lessons.py --run-checks` yet is committed under `lessons/techniques/drafts/`, with its script beside it, not at `lessons/techniques/<slug>.md` or in `checks/`. Never push a lesson or a script in `checks/` that fails the gate.
- **Your ids only.** Define units only with ids of your own technique lessons.
- **Then stop.** When your families' techniques that meet the brief's bar are written, attacked and fixed, push, give the short report and stop.
- **Proposed techniques.** The clusters' `proposals.yaml` files propose further techniques. You may write a lesson on a proposed technique that belongs to your families; cite it by its proposed id.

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
