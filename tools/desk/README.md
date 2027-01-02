# The editor's desk

A set of tools for the owner of the library, on their own computer: read what is written and not online yet, comment on it, approve it, see the whole project, and find what Claude asks of them. Nothing here is published, and nothing runs on Vercel.

```sh
node tools/desk/desk.mjs        # or a double click on tools/desk/Desk.command
```

It opens http://localhost:4600/_desk/. The first start takes about five minutes, later ones a few seconds. A newer desk reaches your computer only with `git pull` in the checkout it was started from; Today says when one is merged. It needs a Mac, Linux or WSL, git 2.43 (an older one works, more slowly), Node 22 or later, Python 3.10 or later, about 9 GB of disk, and GitHub's command line, signed in (`gh auth login`).

## What it does

- **Gathers.** `prepare.mjs` merges the base branch, main and every open pull request, drafts too, into a throwaway checkout and builds the site there. Astra's `codex/` branches come in once they are merged, and pull requests that only show one text to Astra (base `claude/review-…`) stay out; `single.py` reads the reviews posted on them. The merging happens inside git's own store, and what was merged before is remembered (`merges.json`), so only files that differ are written. `collect.py` counts: every text that waits, what changed in those that are online, and every unit of the plan on its level, 0 to 6.
- **Keeps itself up to date.** While the desk or a page is open, it looks every ten minutes for what was pushed. The new site is built in a second copy, with low priority, and takes the place of the first when it answers, so reading never pauses. "Fetched …" at the top fetches at once, or turns this off. The desk sees only what is pushed to an open pull request.
- **Joins what many change at once.** Where two sides change the same lines, a text counts as its pull request has it, and in the code that the whole site shares the working branch counts. Review names the pull requests that lost lines in this way, since their pages may look different here. `imports.mjs` does this for modules; it also puts back an import that a merge lost and drops a function that only the merge doubled.
- **Leaves out what does not build.** If the build fails, the pull requests that hold a file named in the error wait outside until one of them is pushed again or the desk is started anew, and Review names them.
- **Serves the real site**, with all links, drills and scenes, and lays a bar over each page (`ui/bar.js`). Stories of the next nine days come from a second server whose clock is ahead (`later.cjs`).
- **Keeps** what the editor writes in `.desk/data`, one JSON file for each thing. The folder stands beside the main checkout, also when the desk is started from a worktree, and git ignores it. **The repository is public, so none of it belongs in a commit.**

- **Knows what is still to verify.** `verify.py` goes through every text that is online and every entry of the library, and `gaps.mjs` says what each lacks: Astra's review, or its review of the present wording; faults that are known and not mended online; certificates; answers of drills; what is taken on trust; recent papers. It runs by itself after each fetching. The first run takes about two minutes, later ones less. It also says which gaps close with the next release. The result stays in `.desk/`; **never commit it**.

## Finding your way

- "Still to verify" lists those texts, the gravest first, with a search and filters. "Ask Claude to do these first" and "This is settled" go into the hand-off.
- On the page of a text that is online, "Online" in the bar shows what that text still lacks.
- ⌘K, or Ctrl K, finds any text, assignment or view. `/` goes to the search field of the view.
- Changes to a text, levels and entries are loaded when you come to them, so that the desk opens at once.

## Rules (`store.mjs`)

- A comment always asks for a change. While one is open, Approve is locked, and the text can be sent back with its comments.
- A comment is settled by a reply of Claude's that says so. When all are settled, the text comes back to be read.
- An approval holds for the text as it was read (`mark`). If the text changes, it has to be read again. If it changed while its page was open, the desk refuses the approval and offers the new version.
- A text on a draft pull request can be commented on, not approved.
- A text that is being reworked does not wait for the editor (the owner, 27 December 2026). It can be read and commented on, not approved, and assignments leave it out. These are the readings whose front matter has no `raised: <day>` yet, and what [`resting.yaml`](resting.yaml) names, each with its reason. Whoever finishes a rework takes its line out there; once that is on an open pull request, the desk shows the text again.
- Each text shows what is certified in Lean and where Astra's review stands: `checks` in `store.mjs`. If a claim has no certificate, a theorem it takes from the library has none, or the review is not settled, the desk says so and asks before it takes an approval, for one text or for many.
- An inquiry in chapters (`library/inquiries/<name>/text.md`) is one text with all its chapters. Its plan is no longer listed. The atoms that prove it are read from its text and its `notes.md`. What it proves and no atom says stands in `mathematics.yaml` beside it, in the form of `library/pages/<id>.mathematics.yaml`; without that file it does not count as certified.
- A text that takes something on trust does not come to the editor until that is proved in a unit of its own (the owner, 28 December 2026). The desk finds the marks by itself; [`on-trust.yaml`](on-trust.yaml) adds what other words say, and names the rare exceptions. Review lists these texts under "Taken on trust". Their comments and approvals stay, and none goes into a release. What is online already is not held, so that corrections reach it.
- What lies beyond mathematics is judged by the editor alone (the owner, 28 December 2026: Astra does not check it, but it has a section of its own). [`beyond.yaml`](beyond.yaml) names the fields, their texts on the site, and pages under `docs/proposals` that are not on the site: Markdown, a page with its scripts, or a `build.py` that writes one page. The desk shows them under "Beyond mathematics", opens each with the bar, and asks for neither Astra's review nor the reading for the house style. An approval there is a judgement for Claude. It never puts a text into a release and does not allow a merge. To add a page, add its line on the pull request that holds it.
- What a release brings besides texts (families of entries, technique pages, the site itself) stands in "Review", at the bottom of "Passing without you", in the groups that `groups` in `tools/release_tree.py` gives. What the editor chooses there joins the list in "Going online". A group goes online only when they marked that list as ready, as the group was then (`offered`, `letGo`).
- "Going online" says for each text what it links to that is neither online nor on its way (`needs` in `collect.py`, `waits` in `store.mjs`).
- A text that the editor judged or commented on before comes back to them when it has changed, whatever its route.
- Many texts can be chosen in Review, approved together and taken back together.
- A text comes to the editor only when nothing is missing any more: its certificates, Astra's review, and the reading for the house style. (A text that the editor has approved goes on without that last one.) Its route ([docs/releases](../../docs/releases/README.md)) decides whether they are asked to read it. If they are, the page opens with the reason and the places to look at. "Passing without you" lists the others.
- "Going online" is the next release: what the editor approved, what passes with a batch whose drawn texts they approved, and what is automatic. One yes lets the whole list go, exactly as it was on the screen. A comment on a text takes it off the list, and stops its batch.
- "Published" shows `docs/releases/log.jsonl`: each publication with its route, its approval and what changed. An approval keeps how it was given: on the page (`read`) or from a list (`listed`).

## For Claude

The editor pastes what "Hand to Claude" copies. To give something back, write a JSON file and attach it; the editor drops it onto the desk. With access to the folder, write the same values straight into `.desk/data/<kind>/<name>.json` (`:` in a name becomes `~`).

```json
{
  "tasks": { "stories": { "order": 1, "kind": "read", "title": "…", "why": "…", "minutes": 20, "due": "Sunday evening",
                          "texts": ["story:Pair"], "steps": ["…"], "links": [{ "name": "…", "url": "https://…" }],
                          "options": [{ "label": "…", "says": "…" }], "ask": "…" } },
  "replies": { "<name of the comment>": { "words": "…", "settles": true, "at": "2026-12-27T09:00:00Z" } },
  "matters": { "<any name>": { "texts": ["reading:…"], "say": "What no record says, in one or two sentences." } },
  "board": { "board": { "thread": "https://…", "dates": [{ "day": "…", "what": "…" }], "costs": [{ "what": "…", "much": "…" }], "note": "…" } }
}
```

`kind` is `read`, `decide`, `check` or `do`; only `order`, `kind`, `title` and `why` are needed. An assignment whose `texts` are all being reworked rests until one of them is finished; one with `after`, a list of texts, rests until none of those is being reworked. A matter appears in "Still to verify" at each text it names until the editor settles it; with `"elsewhere": true` instead of `say`, it states that the faults on record concern something that is not online; `"reviews": { "reading:…": "<address of the review>" }` names the review, and a later one counts again. `null` instead of a value takes the thing away. A reply without `settles` asks back and leaves the comment open.

A finished text that nobody is asked to read, and that no batch carries, goes online only once the editor approves it, in "Review", under "Passing without you".

GitHub answers only so many requests an hour, and everything that works with this account shares them. The desk asks little: a question whose answer is still the same is not counted (`asked` in `tools/astra.py`), and while the limit is reached, git alone says what is new (`fromGit` in `prepare.mjs`), with Astra's verdicts as they were last known.

A hand-off names the commits that it was made from, since pull requests go on changing. `node tools/desk/again.mjs <file with the hand-off> <new folder>` makes the same state again: a commit for the texts and entries, and one for the site itself. The marks of the hand-off fit these two, whatever was pushed since.

## Safety

The server listens on this computer only, refuses any other host name, and accepts changes only from its own pages, so that another site open in the same browser can neither read nor write here.

Tests: `node --test tools/desk/store.test.mjs`.
