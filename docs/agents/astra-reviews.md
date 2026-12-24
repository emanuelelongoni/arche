# Reviews by GPT-6.3 Astra

**Only batches are in use (the owner, 24 December 2026).** Reviews on pull requests, `/astra` and `@codex review` alike, are off until the owner says that the API credits work. Without a key `/astra` reads nothing: it answers **Not read**, and the text stays in the queue ([trial run](https://github.com/emanuelelongoni/arche/actions/runs/51670239110)).

Astra can read our mathematics in two ways. Both leave a record on [issue 1242](https://github.com/emanuelelongoni/arche/issues/1242) with a fingerprint of the exact text that was read, and `python3 tools/astra.py queue` works out from the records what it has not read. Nobody keeps a list. A review that failed, was cut short or was never asked for leaves its text in the queue, and so does a later change to a text that was read.

| | On a pull request | In a batch |
|---|---|---|
| Asked for by | a comment `/astra` on the pull request | the owner, who pastes the prompt below into Codex |
| Reads | the readings, pages, drills and atoms it changes | the next texts in the queue |
| Paid by | the API credits that come with ChatGPT Pro | the Codex allowance of ChatGPT Pro |
| Runs in | GitHub Actions, `.github/workflows/astra.yml` | Codex, with Lean and the whole repository at hand |

## On a pull request (off for now)

1. Finish the pull request and run its checks. Then comment `/astra`, once per finished state. A review usually comes within two hours; `/astra now` asks for it at once, at full price.
2. Texts that Astra has read in the same wording are skipped, so asking again after a correction pays only for what changed. A reading is read whole each time.
3. Check each finding, correct what is right, and answer on the pull request.
4. If a comment says **Not read**, that text has had no review. Say so in the pull request. Once merged, it waits in the queue.

Each reading, page or file of drills gets its own review, and atoms go six together. One request for nine readings had found almost nothing ([the trial](https://github.com/emanuelelongoni/arche/pull/1237)).

One review may cost at most what `python3 tools/astra.py api --pr <number> --dry-run` prints, and one run stops at 20 USD. When the month's credits are gone, OpenAI refuses and the text stays in the queue. That holds as long as the API organisation has no credits that were bought and no automatic recharge.

The credits pay for direct calls of the API and [not for Codex with an API key](https://developers.openai.com/api/docs/guides/chatgpt-api-credits). So the workflow calls the model itself; do not replace it by the Codex action.

A free first pass, also off: `@codex review` in a comment. It posts as `chatgpt-codex-connector`, only serious findings, and does not say which model ran, so record it as "Codex review on GitHub, model not stated". For mathematics write `@codex review for false or overstated mathematics in` and at most three readings by path, and add: "Go through each page sentence by sentence, takeaways and pauses included, and for each ask whether it still holds" in the edge cases of that subject, which you name. On nine readings with known errors one request found 1 of about 19; a request for three of them, worded like this, found 4 of 7. So no findings does not mean that the text is right. Ask while the pull request is open, and merge after the answer.

## In a batch

Readings, pages and drills are in the queue as soon as they are merged. Atoms are there only if someone asks, because there are over 30,000: `python3 tools/astra.py want --pr <number>` asks for those that a pull request changes.

The prompt never changes. Paste it into a new Codex session on GPT-6.3 Astra, in this repository:

> Run `git fetch origin`, then follow "What the reviewer does" in `docs/agents/astra-reviews.md` as it stands on `origin/main`.

### What the reviewer does

You are GPT-6.3 Astra, the independent reviewer. If you are another model, stop and say so.

1. Work in a fresh worktree at `origin/main`. Run `python3 tools/astra.py batch`. It names the next six units, each with its commit, its files and what they rest on. Read the files at that commit (`git show <commit>:<path>`): some units are newer on a branch than on `main`.
2. Take one unit at a time and read all its files to the end. Follow "Code Review Rules" in `AGENTS.md`, but report every finding, not only P0 and P1. Derive each claim before you read its reason, and compute where you can.
3. Write the review to a file outside the repository. Begin it with `## GPT-6.3 Astra review of `, then the commit in backticks, a colon and the unit in backticks. Then give what is wrong, misleading, missing, and what could be better, each with the file, the sentence, a counterexample or the failing step, and a replacement. End with what you found sound and what you did not check.
4. Post it before you start the next unit: `python3 tools/astra.py post <unit> --sha <commit> --file <file>`. If you did not finish a unit, do not post it: it stays in the queue.
5. After the last unit, run `python3 tools/astra.py batch` again and go on, until the queue is empty or the allowance ends. Change no file in the repository.
