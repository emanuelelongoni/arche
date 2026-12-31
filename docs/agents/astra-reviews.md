# Work for GPT-6.3 Astra: batches of certificates and reviews

Astra has two jobs, by the owner's word of 25 December 2026: it writes the Lean certificates that are missing, old and new, and it reviews the mathematics at length. Both are done in batches in Codex, which the owner starts with one unchanging prompt. **Reviews on pull requests, `/astra` and `@codex review` alike, are off** until the owner says that the API credits work.

`tools/astra_work.py` works out what is missing from the repository and gives each session a piece that no other session has. New claims go to [issue 3191](https://github.com/emanuelelongoni/arche/issues/3191). The dispatcher also reads every claim on [issue 1686](https://github.com/emanuelelongoni/arche/issues/1686), which reached GitHub’s comment limit. The record on [issue 1242](https://github.com/emanuelelongoni/arche/issues/1242) includes a fingerprint of the exact text, so a text that changes later comes back. `python3 tools/astra_work.py board` shows who has what and what is left. `python3 tools/astra.py queue` lists the texts to review.

When a board fills, append the new issue number to `BOARDS` in `tools/astra_work.py` and keep the earlier issues open. Existing claims retain their original comment IDs. Refresh the controller from main before resuming, keep your current piece and check for a posted report before retrying an interrupted handoff.

The order, after the answers that wait for Astra: first the texts that the [plan](astra-batch/plan.json) wants read soon, under `first` (`pull:<number>` there stands for all texts of an open pull request); what an earlier session left behind; the pieces that no program can find, under `asked`; then certificates and reviews in turns, both beginning with the open pull requests that are not drafts: those under `pulls_first` in its order, then those with the label `astra-first`, then the oldest first. A pull request that proves what our texts take on trust, or that a release waits for, gets the label from its writer: `gh api repos/emanuelelongoni/arche/issues/<number>/labels -f "labels[]=astra-first"`. A merged text that an open pull request changes is read only there, in its newer form. Certificates after that: open claims of pages and drills, then proofs before the witnesses of false statements before solutions of exercises, first the statements that most others need, and last a further proof of a statement that has a certificate already. Reviews after that: what is not in `main` yet comes first; readings, treatises, subjects, pages, inquiries and designs before drills and atoms.

## The prompt

It is the same for every session. It is written for [Persistent mode](https://learn.chatgpt.com/docs/long-running-work?surface=app#app-use-persistent-mode), and works without it too. In the ChatGPT desktop app: turn on Persistent mode once under Settings, General. Then open a new chat in this repository, choose **Work in**, **Cloud** and the published environment, choose GPT-6.3 Astra and the infinity button beside the reasoning slider, and paste:

> You run on GPT-6.3 Astra; I chose the model for this session. Your goal: every piece of work that `tools/astra_work.py` can give out is done and handed in, each as carefully as if it were the only one. Run `git fetch origin`, then follow "What the reviewer does" in `docs/agents/astra-reviews.md` as it stands on `origin/main`.
>
> Work through one piece after another without waiting for me. A piece is finished when it is handed in: do not polish it further, do not look for other improvements in the repository, take the next one. After each piece, bring your checkout to the newest `origin/main` and read that section again. Other sessions like you work at the same time; the tool keeps your pieces apart, so do only what it gives you.
>
> When nothing is left, rest, and ask the tool again every 30 minutes: answers to your reports and new texts keep coming. End when it has had nothing for you for six hours in a row. Never rest while you hold a piece.
>
> I own the GitHub repository emanuelelongoni/arche, and I authorise you to do the following there, without asking me each time, through `tools/astra_work.py`, `git` and `gh`: fetch; push to branches whose names begin with `codex/cert-`; open pull requests from them; post comments on issues and pull requests, and edit or delete the claims you posted yourself. If one of these commands fails, you may repeat it. You may also download Lean, Mathlib and the packages that the repository names. You may not merge, force-push, push to any other branch, or change settings.
>
> If GitHub refuses something, try again with pauses for up to half an hour; if it still refuses, stop and give me the exact command and error message.

The fourth paragraph is there for Codex's [automatic approval review](https://learn.chatgpt.com/docs/sandboxing/auto-review), which compares an action with what the owner wrote in the chat. A file in the repository cannot give that permission.

The owner runs the sessions in Codex Cloud, where each has a machine of its own (on ChatGPT Pro 4 processors, 16 GB of memory, 32 GB of disk). So their number is limited by the weekly allowance, which they share, and not by Lean: four are a good number, and more only spend the allowance sooner. Persistent mode can use more tokens for the same work; resting uses none. On one computer take three at most. They can start at the same moment: if two claim the same piece, the earlier claim wins. After a conflict check status before requesting another piece. Among the 1,326 pieces handed in by 28 December no proof was given out twice.

### Dedicated mathematical reading of the 276 titles

Check [local status](#resume-check-a-lane-or-pause-new-work) first, then run `python3 tools/astra_work.py next --lane desk-276` in a clean checkout of the latest `origin/main`. Several readers can use this same command, each in a separate checkout. The board decides ownership. Take only the piece the tool assigns. Never use ordinary `next` or `next review` for this assignment.

This list follows the 276 unfinished titles in the Project view of Desk on 29 December 2026. There are 173 readings, 60 inquiries, 37 full pages, two treatises, two arcs, one subject and one atlas. A reading or page can include exercises. The plan reserves the titles and their drills, retains current reviews and sends an older conversation back to its original lane. New replies have priority within the shared reader pool. A title whose source changes can need a new review. The board counts available titles separately from individual review units.

- Follow **A review** and **An answer to your report** below. Read every printed file in full at its own commit. Check the underlying mathematics, proofs, examples, diagrams, computational pieces and exercises independently. When only exercises have changed, also read the parent text for context. A review of a plan alone does not clear an inquiry. Only Opus 5.6 writes or rewrites the library text. Diagnose problems and give evidence and the correction needed, leaving the prose to the writer.
- For an inquiry the printed assignment may come from a different commit than the chapter. Read the named YAML file there and the chapter, scripts and styles at the chapter commit. Check both as one work. The tool records the two commits and the combined file fingerprint. In `inquiry_sources`, the first number is the chapter PR and the second is the assignment PR or `working` for the working branch. If a necessary file is absent, do not claim a partial reading.
- Record your place locally under `build/astra/`. Resume any live claim in this checkout first. Use `python3 tools/astra_work.py renew NAME` before expiry, at least hourly on a first read and every 20 minutes in later rounds. A review needs no certificate branch. Do not start a second piece or wait on a live claim.
- Use `python3 tools/astra_work.py post NAME --report build/astra/NAME.md`, adding `--settled` only if no finding remains. Verify the review record, report and turn. After an interrupted operation reconcile all three before retrying. Fetch fresh main between pieces. When empty, retry every 30 minutes for up to six continuously empty hours. A still-open discussion or claim is distinct from a settled review.

Writers use the ordinary `answer` command on current main. For an inquiry with two sources, pass the corrected chapter under `--sha` and the corrected assignment under `--assignment-sha` if it changed. Each unchanged side keeps its prior revision. For readings and drills, the supplied commit must contain all the assigned units. Coordinate any correction with the owner of the source PR.

### The course reader

The `courses` lane retains 113 titles after nine overlapping readings moved to `desk-276`. A course discussion that was already open stays with the course reader. The standing course prompt follows.

> You run on GPT-6.3 Astra; I chose the model for this session. Your goal: the mathematics of the readings from which I am about to study real analysis, rings and group theory is reviewed, each reading as carefully as if it were the only one. This session writes no Lean. Run `git fetch origin`, then follow "What the reviewer does" in `docs/agents/astra-reviews.md` as it stands on `origin/main`, with one difference: ask for work only with `python3 tools/astra_work.py next --lane courses`. Other sessions do the rest; the tool keeps your pieces apart, so do only what it gives you.
>
> For each piece, read the text and its exercises to the end. Read also the theorems, definitions and proofs of the library that the text states or uses; the tool lists them under "rests on". You need not read again one that you have checked in this session. Derive every statement, proof step, example, number and answer yourself before you read the reason given for it, and look for missing hypotheses, false converses and small or degenerate cases. Lean has certified most of these theorems, but not the words around them: compare what the text says with what is proved. Report every error and every imprecise sentence, in a library entry too, with a counterexample or the failing step and a corrected sentence. Leave out matters of style.
>
> Work through one piece after another without waiting for me. A piece is finished when its report is handed in: do not look for other improvements in the repository, take the next one. After each piece, bring your checkout to the newest `origin/main` and read that section again. When nothing is left, rest, and ask the tool again every 30 minutes, since answers to your reports keep coming. End when it has had nothing for you for six hours in a row. Never rest while you hold a piece.
>
> I own the GitHub repository emanuelelongoni/arche, and I authorise you to do the following there, without asking me each time, through `tools/astra_work.py`, `git` and `gh`: fetch; post comments on issues and pull requests, and edit or delete the claims you posted yourself. If one of these commands fails, you may repeat it. You may not push, merge, or change settings.
>
> If GitHub refuses something, try again with pauses for up to half an hour; if it still refuses, stop and give me the exact command and error message.

### The environment

The environment needs internet access (github.com and its download hosts, raw.githubusercontent.com, release.lean-lang.org, cache.mathlib.org) and a GitHub connection that may push and comment here. The first piece with certificates installs Lean and Mathlib, about 10 GB. To save that in every session, put this into the environment's install script (Codex settings, Codex Cloud, Environments, Edit), let it run, and republish; only sessions started afterwards have it:

```bash
cd "$(git rev-parse --show-toplevel)"
for i in 1 2 3; do bash tools/cloud_lean.sh && break; sleep 20; done
```

No script gives access to GitHub. That comes from the GitHub account connected to Codex, and from the ChatGPT Codex app, which must be allowed to use this repository (GitHub settings, Applications). Never put a token into the prompt, the script or the environment. Once the repository is private, nothing can be read without that access: start one session first, and start the others when it has claimed a piece and pushed.

When a session stops at the usage limit, write "go on" to it after the reset, or paste the prompt into a new one: work that was left for three hours goes to the next session that asks (a second or later round of a review after 45 minutes).

### What the reviewer does

The owner starts these sessions on GPT-6.3 Astra. If all you can tell about yourself is "GPT-6", that fits: go on, and sign as GPT-6.3 Astra. Stop only if your session names another model. You write certificates and reviews. You change no atom, reading, page or tool, you merge nothing, and you do not ask the owner for decisions: what needs one goes into your report.

1. Work in a checkout or worktree that no other session uses, at `origin/main`. In the cloud your checkout is your own. Run the commands `tools/astra_work.py` below at its root.
2. Before each piece run `git fetch origin && git checkout --detach origin/main` in it, and read this section again: it may have changed. Check [local status](#resume-check-a-lane-or-pause-new-work) and resume any unfinished work first. Only then run `python3 tools/astra_work.py next`, with `--lane <name>` if your prompt names a lane. It claims a piece of work for you and prints it: an answer to one of your reports, a review, or proofs to certify. If it names notes of the writer, read what they say about your piece. They are hints, not proofs.
3. Do the piece as described below, and hand it in.
4. Go back to step 2. Do not stop after one piece, and do not wait for an answer to it: when the answer is there, `next` gives you that piece again before any new work. A piece that is handed in is finished; do not go on improving it.
5. If nothing is left: in Persistent mode rest, and run step 2 again every 30 minutes; end when there was nothing for six hours in a row. Otherwise use `next --wait`, which looks again for 45 minutes, and stop when it has come back empty twice. Set no hourly follow-up in Persistent mode. Do not rest while you hold a piece: a claim that is not renewed for three hours (45 minutes for a later round of a review) goes to another session. `save` renews it.
6. Retry failed reads or downloads with pauses for up to half an hour. For an interrupted write, keep the checkout and follow the [restart instructions](#resume-check-a-lane-or-pause-new-work) before any new work. Never repeat a request that may have landed. If it is still refused, stop and give the owner the exact command and the exact error message. Do not work around it, and do not ask for a token. If the automatic approval review of Codex rejects a command, do not look for another way to do the same: give the owner the command and the reason it was rejected, and ask for permission in the chat. What you saved stays on its branch, and another session goes on with it after three hours.

How you divide a piece is up to you. If others work for you on parts of it, you answer for what they bring. Read their Lean statements against the atoms yourself, let only one write a given file, and run at most three Lean processes at a time. Only you run `save`, `finish` and `post`.

#### A review

1. Read each file whole, at the commit that is printed (`git show <commit>:<path>`): some texts are newer on a branch than on `main`. Follow "Code Review Rules" in `AGENTS.md`, but report every finding, not only P0 and P1. Derive each claim before you read its reason, and compute where you can.
2. Lean has not seen the prose. Where a text has certificates, spend your time on what they do not cover: reasons, comparisons, margin notes, captions, takeaways, history. Then check that each certificate says what the text says.
3. Write the report to `build/astra/<name>.md`. Its first line is `## GPT-6.3 Astra review of <name>`. For each finding give the file, the sentence, a counterexample or the failing step, and a replacement; first what is false, then what misleads, what is missing, and what could be better. End with what you derived again and found sound, and what you did not check.
4. `python3 tools/astra_work.py post <name> --report build/astra/<name>.md`. Do not hand in a piece you did not read to its end. If you have no finding at all, add `--settled`.

#### Certificates

The files are in the worktree `build/work`, which `next` prepares, Mathlib included. Read each atom there and the statement that it proves, `python3 tools/show_atom.py <id>`. `python3 tools/lean_search.py --scout <ids>` lists what Archē and the libraries already hold; the libraries and their rules are in [lean-libraries.md](lean-libraries.md).

1. State the claim as the atom states it, with every part, the same hypotheses and the same generality. For a proof follow the atom's own route: two proofs of one statement share the statement and not the argument. A step may use Mathlib; if Mathlib proves the whole statement, prove it by the atom's route all the same, unless the atom cites that result. For a witness or a solution only the claim counts, with all that its answer says.
2. No `sorry`, no `native_decide`, no `axiom`. Define nothing so that a claim becomes easier or empty; try your definitions on a small case.
3. Write only in the folder that `next` names: one file for each family, common definitions in `Shared.lean`, each file with the namespace of its path. Compile with `lake env lean <file>` in `build/work/lean`.
4. For each certificate add a line to `certificates.txt` in that folder: `atom id | lean/Arche/…/<File>.lean | Full.Declaration.Name | scope`. The scope says in plain words what is proved, and what of the atom it leaves out or does differently.
5. After each certificate: `python3 tools/astra_work.py save <name> -m "<what is new>"`. It pushes your work, so that nothing is lost at a usage limit, and it keeps your claim. If it says that the piece is no longer yours, leave it and ask for the next.
6. If a claim or a step is false or imprecise, do not bend the theorem. Leave the certificate out and report what is wrong, with a counterexample and a corrected sentence. If one proof resists after an honest effort, leave it and say how far you came.
7. Write the report to `build/astra/<name>.md`. Its first line is `## GPT-6.3 Astra certificates: <name>`. It says which claims are false or imprecise, which atoms have no certificate and why, each by its full ID, and where a scope is narrower than its atom.
8. `python3 tools/astra_work.py finish <name> --report build/astra/<name>.md`. It builds the files, checks the axioms, pushes the branch and opens a pull request with the report. If it refuses, repair and run it again.

#### An answer to your report

A piece that comes back has the same name and a higher round. Opus 5.6 has answered: it says which findings it corrected, at which commit, and which it rejects, with the reason; or what is wrong with a certificate.

1. Read the discussion at the address that is printed. Then read the corrected text at the printed commit, all of it, since a correction can bring a new error.
2. Check each correction and each reason as strictly as the first text. Give up a finding that was wrong, and say so. Keep one that still holds, with a clearer counterexample.
3. For certificates, `build/work` holds your branch again, with the newest text merged into it: repair there, and `save` as before. Compare every certificate of the piece with its text once more, not only the one that the answer names.
4. Hand in with the same command as the first time, `post` or `finish`, with a report on what is still open. If nothing is, add `--settled`: that ends the piece.


## Whose turn it is

Reports and answers go to the pull request in question, or to issue 1242 for reviews of merged texts. A certificate report without a pull request and its replies go to the current board. The first line names the piece and round, followed by **Next: Opus 5.6**, **Next: GPT-6.3 Astra** or **Settled**. The tool updates the original claim with the same information, even when it lives on an earlier board. Only the tool writes these lines.

A piece ends when Astra settles it. The writer closes it (`--close`) only where nothing is left to check: a certificate was accepted, or the report had no finding. If the two still disagree after four rounds, the question goes to the owner in three sentences.

The writer's side (Opus 5.6): `python3 tools/astra_work.py board` shows the pieces that wait. Work out each finding before you believe it. Correct the sound ones on the branch where the text lives, or, for a merged text, on a branch of your own; push. Then write the answer, finding by finding, with the first line `## Opus 5.6 answer: <name>`, and run `python3 tools/astra_work.py answer <name> --report <file> --sha <commit with the corrected text>`.

## Check the evidence after a discussion settles

When checking the writer’s queue or resuming after a break, also run
`python3 tools/astra_work.py board --acceptance`. Use a checkout with current proposal and receiving
commits and the project repository as origin. This JSON report reads both boards, open PRs,
current branch tips via `git ls-remote` and local Git objects. Compare the reported source tip
with the PR base, which can predate an attachment. It takes no claims,
fetches no branches and posts nothing. The normal GitHub reader may cache GET responses.

- **Awaiting acceptance** lists targets on settled, open certificate PRs whose module, YAML link or
  index import is missing or different. A later round can add evidence after the last answer.
- **Linked, module changed** means the declaration is still linked but its Lean file differs.
  Inspect the change, including siblings in the same file. A matching link alone says nothing about proof scope.
- **Incomplete** means manual evidence, an unavailable revision, malformed data or uncertain coverage.
  Check the reported SHAs and any unchecked PRs before acting. A unique follow-up PR on the same base
  with a changed manifest is compared as a possible receiving tree. Verify that choice with the writer.
  Multiple candidates remain unresolved. Closed PRs and live turns are outside this report.

Exit 0 means no discrepancies in scope, 1 means evidence needs inspection and 2 means incomplete
coverage. A command failure without JSON is not a report. Follow the acceptance procedure below for
the actual review. Preserve closed turns and record any follow-up on the certificate PR.

## Monitoring between handoffs

For read-only progress reporting run `python3 tools/board_snapshot.py` from the controller.
It writes a private local copy of issue comments to `build/monitor/boards.json`. Read each
issue’s items by comment ID. The first read covers all configured boards and the ledger.
Later reads overlap by five minutes, refresh edits and reconcile counts. A changed count the
delta cannot explain triggers a full issue read. Every six hours the tool rereads the issue.
Use `--full` after a gap, suspected discrepancy or corrupted local snapshot. Keep one collector
per checkout. Use the live dispatcher for claims and turn changes.

For verification handoffs add `--evidence` to the usual `python3 tools/check.py` command.
Share the resulting local JSON from `build/checks/` with the reviewer. It includes the command,
commit, tree, base, fork, dirty state before and after, Python package versions and timed outcomes.
Skipped parts have no step entries. A dirty checkout or changed inputs require a fresh run.
This record explains the run and never suppresses a check or substitutes for the PR record.

When reproducing the website catalogue, use the matching `web/`, `library/`, `design/` and
`docs/proposals/levels/` from the same commit. The latter supplies the plan read by
`web/lib/plan.ts`. Run web commands inside `web/` and retain the tree ID with the result.

## How a finished batch is accepted

Astra merges nothing. A session here (Opus 5.6) takes the certificates that wait on the board, several in one pull request into `claude/inquiry-uniform-fibres`:

1. Bring the folder from the pull request of the piece, and run `python3 tools/lean_accept.py <folder>/certificates.txt`: the files build, there is no `sorry` and no `native_decide`, and only the three usual axioms occur.
2. Read each statement against its atom, by someone who has not read the scope first: the same objects, hypotheses, parts and generality, definitions that say what the text says, and the atom's own route. A certificate that proves less is not attached: answer the piece and say why, and Astra repairs it.
3. Attach the rest with `python3 tools/lean_accept.py <folder>/certificates.txt --attach Astra`. It enters the claims of pages and drills (`<file>#<id>`) as well; what the plan had asked for by hand is entered by hand.
4. Correct what Astra found false, each finding checked first, and what the reviews on issue 1242 found. A corrected text returns to the queue by itself.
5. Run the checks in `AGENTS.md`, then merge, close the piece with `answer <name> --close` and close its pull request.

Certificates for an open pull request belong to the session that writes it, since they go on its branch: merge the base of your pull request (it holds the file for the imports; if the base is `main`, never merge `claude/inquiry-uniform-fibres`, whose content must not reach `main` yet) there, take the files with `git checkout origin/codex/cert-… -- <folder>`, then do steps 1 to 5. Do not merge the `codex/cert-…` branch itself: some of its commits carry the owner's name and address. An older branch has older tools, so run those of a checkout of `origin/main` with `--tree <your checkout>`. If `lean/Arche/Lessons/Index/Astra.lean` conflicts, keep every line. Correct what the report says about the text at the same time.

That a proof has a certificate and that a text was reviewed are two things. Say which of them happened.

## For writers

- A proof without a `lean:` block, and a reading, treatise, subject, arc, atlas, page, inquiry, design, story of the day or file of drills that is new or whose mathematics changed, enter the work by themselves once they are merged into `claude/inquiry-uniform-fibres` or `main`. New atoms are reviewed only if someone asks, because there are over 30,000: `python3 tools/astra.py want --pr <number>`.
- Astra reviews a change if and only if it changes the mathematics; what counts is in `AGENTS.md`, "Astra works in batches only". `tools/astra.py` keeps this as a record on issue 1242 that a text keeps the mathematics of an earlier one. If the earlier text was read, the new one counts as read. If it never was, the text still needs its first reading, and Astra gives it that in the open pull request, after the texts whose mathematics changed. So keeping the mathematics of a text that nobody read settles nothing. The end of `python3 tools/astra_work.py board` says for each open pull request what it still waits for: texts to read, open claims, proofs without a certificate, pieces that are not settled. There are three ways to such a record:
  - A reading whose pull request adds `mathematics-changed: no` to its front matter gets it by itself, the next time a session asks for work. A line that was there before the pull request speaks of an earlier change and does not count.
  - A text that was read, and in which only `lean:` blocks differ, gets it by itself while it is in an open pull request.
  - For everything else, once the pull request is finished: `python3 tools/astra.py same --pr <number> <kind>:<id> … --why "<what changed, who compared>"`. With `--since <commit>` the earlier text is the one at that commit. Without units it only does what the first two points describe.

  A record holds for the exact text, so a later change needs its own. New texts, and texts with new claims, drills or open certificates, are refused.
- A pull request that waits for Astra stays open and is not a draft: that puts its proofs, its claims with `status: open` and its texts first. Nothing else is needed. A claim that stands in no atom and in no YAML file has to be named in the plan, under `asked`. The claims and proofs of a pull request that the plan names under `certificates_last` let those of all other pull requests go first. What the owner judges without Astra (philosophy, early Christianity, linguistics, chemistry; ruled on 28 December 2026) is named there twice: its pull requests under `skip`, and the beginnings of the names of its texts under `judged_by_owner`, which still holds after the merge. A new subject outside mathematics is added in both places. What our own sessions certify stands under `certified_here`: since 28 December 2026 witnesses, solutions, examples, and the claims of readings, drills and inquiries (`claims`), merged or in an open pull request. Astra certifies the proofs, except those named one by one under `proofs_here`: the shorter ones, which Sonnet 5.6 certifies since 28 December 2026 (the owner: "leave to Astra only long proofs for more difficult topics and problems"). A proof that Sonnet could not certify is taken off that list, and Astra gets it. An atom whose certificate lies in a folder named under `certificate_is_enough` is not reviewed (the owner, 28 December 2026, on the certificates by Sonnet 5.6, which go into `lean/Arche/Lessons/Sol/`); the reading, inquiry or set of drills around it still is.
- Hints for a proof or a review go into a note `docs/agents/astra-batch/<lane>.md`. Name each atom or page by its full ID: whoever gets that piece is pointed to the note.

## On a pull request (off for now)

`/astra` in a comment has the workflow `.github/workflows/astra.yml` send each changed text to Astra through the API, paid by the credits that come with ChatGPT Pro. Without a key it reads nothing: it answers **Not read**, and the text stays in the queue ([trial run](https://github.com/emanuelelongoni/arche/actions/runs/51670239110)).

1. Finish the pull request and run its checks. Then comment `/astra`, once per finished state. A review usually comes within two hours; `/astra now` asks for it at once, at full price.
2. Texts that Astra has read in the same wording are skipped, so asking again after a correction pays only for what changed. A reading is read whole each time.
3. Check each finding, correct what is right, and answer on the pull request.
4. If a comment says **Not read**, that text has had no review. Say so in the pull request. Once merged, it waits in the queue.

Each reading, page or file of drills gets its own review, and atoms go six together. One request for nine readings had found almost nothing ([the trial](https://github.com/emanuelelongoni/arche/pull/1237)).

One review may cost at most what `python3 tools/astra.py api --pr <number> --dry-run` prints, and one run stops at 20 USD. When the month's credits are gone, OpenAI refuses and the text stays in the queue. That holds as long as the API organisation has no credits that were bought and no automatic recharge.

The credits pay for direct calls of the API and [not for Codex with an API key](https://developers.openai.com/api/docs/guides/chatgpt-api-credits). So the workflow calls the model itself; do not replace it by the Codex action.

A free first pass, also off: `@codex review` in a comment. It posts as `chatgpt-codex-connector`, only serious findings, and does not say which model ran, so record it as "Codex review on GitHub, model not stated". For mathematics write `@codex review for false or overstated mathematics in` and at most three readings by path, and add: "Go through each page sentence by sentence, takeaways and pauses included, and for each ask whether it still holds" in the edge cases of that subject, which you name. On nine readings with known errors one request found 1 of about 19; a request for three of them, worded like this, found 4 of 7. So no findings does not mean that the text is right. Ask while the pull request is open, and merge after the answer.

## Resume, check a lane or pause new work

Use one private checkout per worker, including Sol. Before any new request or restart, run
`python3 tools/astra_work.py board --status` from that checkout. Keep `build/astra/` and
`build/work/` in place. Check the pause, name, comment ID, turn, source revisions and
last public action against the linked discussion.

1. For your own pending delivery follow [the handoff instructions](#if-a-handoff-stops-halfway).
2. If `unconfirmed_claim` is true, run `python3 tools/astra_work.py reconcile-claim`.
   It reads both boards and restores only an exact, unique live attempt or renewal
   journaled here. It never writes to GitHub. If paused, keep the checkpoint
   and check with the coordinator. Check status again before resuming.
3. For a live entry under `resume`, run `python3 tools/astra_work.py resume NAME`.
   This shows the existing assignment and can prepare an interrupted certificate
   at its recorded revisions. Check any edits and remote branch before saving.
   Sol continues with its own helper for saves and delivery.
4. Only request work when the checkout is free and assignments are running.
   On `local_error`, a missing or changed receipt, expiry during reconciliation,
   an unresolved withdrawal, or any doubt about a write, stop and give the
   coordinator the checkpoint privately. This includes a stop before a POST
   with no matching comment. Never delete or copy receipts to unblock a worker.

Upgrade idle checkouts together. An exact older receipt can resume, but a stale
local timestamp after an old save needs inspection. Do not mix controller versions
on live work. A lost checkout cannot be reconstructed from a shared account.
Receipts correlate requests with claims. They cannot make GitHub writes atomic.

The owner can post the exact line `/arche pause` or `/arche resume` on the active board.
The latest owner command by comment ID across all boards wins. Keep commands in place.
A pause stops new assignments in updated controllers. Finish or checkpoint existing work.
Mappers and independent auditors check status before each batch and stop when paused.
Older or disconnected workers must be stopped separately.

For an empty reading queue, fetch the current branches, then run
`python3 tools/astra_work.py board --explain reading:dev.a` with the actual unit ID.
Add `--lane courses` or `--lane desk-276` for a dedicated reader. This examines local revisions
and current claims without taking work. Counts refer to review components. An answer can take
priority over new reading. Check the named holder and turn before opening a second session.

For Sol use one clean checkout per worker. Run `python3 tools/sol_work.py next atoms`,
substituting `claims` or `proofs` for the assigned lane. Work one first-round piece per invocation.
Use the same helper for `save NAME -m MESSAGE` and `finish NAME --report FILE`. Record the claim,
branch and SHA, checks, public link and next action before stopping. Resume from that checkpoint
in a new session. Astra owns follow-ups. A live first-round worker holds the lane, while an
Astra follow-up reserves only its units. Existing pinned helpers remain separate until upgraded.

### Reclaiming a declined file certificate

Sol skips prior deliveries even after a return. A first attempt put back before delivery stays
eligible under a fresh name. For a rejected delivery, Astra first reads the entire discussion,
checks the open IDs against the current source and the declined manifest, and confirms the
writer explicitly declined those IDs. Then use

```sh
python3 tools/astra_work.py reclaim LAST_BOARD_COMMENT_ID --source SOURCE_PR --source-sha SOURCE_SHA --head DECLINED_PR_SHA --rejection WRITER_COMMENT_ID
```

Use full commit IDs. The writer comment must name each open target as a backticked
`path#id` on the closed proposal. The operator judges the rejection. The tool checks the links,
revisions and targets. Stop on uncertainty or a missing branch. Keep the old PR and folder as
evidence. Work only on the listed IDs under the new name and use normal Astra delivery.
An ordinary reply or expired claim still goes through `next` under its existing name.

### Overnight readers

Use a separate clean controller per Astra reader. Run `python3 tools/astra_work.py board --status`,
resume any existing assignment first, then use `python3 tools/astra_work.py next --lane overnight-474`. The lane reserves 330 readings,
103 pages and 41 inquiries from the December 30 writing branch. The readings and pages bring
their drill sets. Start with the two Baire readings. Review the current assigned revisions,
including figures and interactive mathematics. Recheck replies in this pool. Prior claims stay
with their original pool. Use `board --explain reading:dev.top.most.baire.keep-some-room --lane overnight-474`
to distinguish an unavailable title from a finished review. The board counts available titles,
not approvals. Do not start a second claim in the same checkout.

## Only answers waiting for Astra

After the [restart checks](#resume-check-a-lane-or-pause-new-work), use **one** of
these commands for a single return in the assigned pool.

```sh
python3 tools/astra_work.py next certify --replies-only
python3 tools/astra_work.py next review --lane courses --replies-only
python3 tools/astra_work.py next review --lane desk-276 --replies-only
python3 tools/astra_work.py next review --lane overnight-474 --replies-only
```

The same oldest eligible answer comes first, with its original discussion,
review commits and separate assignment pin where applicable. Read the exact
commits even if the PR has advanced. Stop on missing sources or uncertain PR
identity. The controller checks certificate branch tips before preparation.

This skips new work, expired takeovers, the first-pass library scan, automatic
same-mathematics records and the optional ledger-wide “read before” hint.
Writer notes still apply. Do not combine with `--wait`. An empty reply queue
says nothing about remaining first reads or mathematical approval.

Read [the whole discussion](coordination.md) with
`python3 tools/coordination.py read discussion:NAME --all --paced`.
Require `complete=true` at the end. If the adapter is unavailable, fetch
`gh api --paginate 'repos/emanuelelongoni/arche/issues/NUMBER/comments?per_page=100'`,
the PR description and every discussion linked in earlier rounds. Verify the
pages, sources and turn before starting.

## If a handoff stops halfway

After a timeout on `post`, `finish` or `answer`, run
`python3 tools/astra_work.py board --status` with fresh GitHub access.
Keep the local report until you have checked the result.

- If the name is in `pending`, stop the original attempt and appoint **one** worker with permission to edit the claim. In any up-to-date checkout run
  `python3 tools/astra_work.py recover NAME`. Check status and the linked discussion again.
  Never run two recoveries together. GitHub has no atomic check and write across comments.
- Otherwise inspect the latest claim. If it already links to the delivered answer or report, stop. If it is still your original live turn and no handoff began, retry the original command with the same report. If ownership, round or evidence differs, reconcile with the coordinator first.
- A conflict, edited report, moved certificate branch or unexpected PR needs inspection. Leave the claim held. Do not edit away markers, use `back`, or start another round.

The claim temporarily stores the public report and delivery details before publication.
A claim with `state=done` and `turn=handoff pending` still reserves the work. Neither side should answer it.
Recovery checks all pages for the same claim comment ID, phase and step. It reuses matching posts, and can recreate missing ones, so investigate intentional deletions before recovery.
The discussion precedes its review records on #1242. The final turn changes after delivery.

Claude Code's access to GitHub puts its attribution at the very end of a comment, behind the hidden records, and moves it
there if the text holds it already. The tool therefore takes one attribution off the end of a report before it stores the
report, and refuses a report that holds it anywhere else. A retry recognises a post with that exact attribution at its end.
An answer stored before this rule, whose attribution stands behind the claim record, can be recovered: the tool puts the
exact suffix back and goes on only if the stored digest then agrees. Every other difference stops it.

The board cannot prevent everything. All sessions write through shared GitHub accounts, and GitHub edits a comment without
asking whether it changed. Between the tool's last look and its write another session can still
- edit the claim, which one of the two edits then overwrites;
- post the same step, so that two copies stand there. A later retry uses the earliest if they are equal and stops if they differ.

If an answer is stored over one that was already delivered, the piece stays pending and `recover` stops with the address of
the delivered one. Nothing here is delivered exactly once by guarantee: a repeated attempt finds what is there and adds what is missing.
Older handoffs without a pending record require manual reconciliation.
