# From draft to published

The owner decided this process on 27 December 2026. Nothing goes online without their yes: either to the whole list of a release, or to the single text. They give it by handing off at the desk. Publishing without that yes is not allowed.

## When it goes online

The owner decided this on 28 December 2026.

- **Handing off publishes nothing at once.** Every day at 22:00 in Rome, everything that was handed off and is not online yet goes online in one release: the lists under "Release approved" and the texts under "Approved". If nothing waits, nothing is built.
- **Earlier only if the owner says so**, in the project and in plain words. A handoff is no such instruction.
- Before 22:00 the release is prepared and tested, but `online` stays where it is.
- A text that changed after the yes, or shows something that is not finished, stays behind and is taken up on a later evening. Tell the owner which ones, and why.

## Compare a prepared commit before publishing

Confirm the actual live commit on Vercel. Use a clean local object store containing both commits.
Run one of these read-only comparisons from the repository root. Save the JSON with the release notes.

```sh
python3 tools/compare_release.py LIVE CANDIDATE --feature FEATURE_BASE FEATURE_TIP
python3 tools/compare_release.py LIVE CANDIDATE --expected APPROVED_TREE --handoff desk.md
```

For a website-only change, supply the feature’s original base and tip. The selection includes only their web paths.
Inspect any file changed on both sides. Pin its reviewed result with `--resolved path=FULL_BLOB_ID` for each such file.
For a mixed release, use the tree from the independently approved assembly. Preserve the Desk handoff with its
approved fingerprints. Using the candidate as its own expected tree defeats the selection check.

Every deletion needs a separate `--remove exact/path` and must also belong to the selection. Resolve each mismatch
until the command exits zero. It checks the sole parent, paths, modes, objects and, for mixed releases, changed text
fingerprints. It cannot grant approval, validate the provenance of the inputs or replace the release checks below.

## The path of a text

1. **Written and merged** into the working branch, `claude/inquiry-uniform-fibres`, when the checks pass. That needs no approval and puts nothing online. While Astra is reviewing, the writer keeps the pull request open and answers there.
2. **Formalised.** Each claim has its Lean certificate, and so has each theorem that the text takes from the library.
3. **Reviewed.** Astra has settled the exact wording, or read an earlier one with the same mathematics.
4. **Read for the house style** by a session that did not write it, against [house-style.md](house-style.md). It repairs what it finds, declares that the mathematics is the same (`tools/astra.py same`), and leaves a note in `read/`.
5. **Triaged**: [routes.yaml](routes.yaml) gives each kind of text its route.
6. **Released** with everything it uses, and written into the log.

A text that changes after step 4 is read again, and its note renewed. If its mathematics changed, Astra reads it again too.

## What is taken on trust waits

The owner decided this on 28 December 2026: **a text that takes mathematics on trust is not shown to them until Archē proves it.** Except in rare cases, the desk does not offer such a text for reading or approval, and takes back those that it had offered. Their approvals and comments are kept.

- **Whoever has to write "on trust" gets the proof under way**: units on a lower level that prove it. Say what is missing, and which texts it holds back, to whoever keeps the list of what is still to be proved. When the units are there, link to them and take the mark away. A mark is never taken away for any other reason: words that hide the gap are worse than the mark.
- The desk finds the usual marks by itself: "on trust" in the text, `{T:…}` and `{T0:…}` above the inquiries, `trust` of a story. `tools/desk/on-trust.yaml` names the texts that say it in other words, and the rare exceptions, each with its reason.
- Not meant are a proof that stands in the library and is linked, what was observed or measured, and what history or a source reports.
- A text may tell of a theorem whose proof is out of reach here, as history and with its source (who proved it, and when), if none of its arguments leans on it. Such a sentence carries no mark and does not hold the text back.
- A text that is online stays there, and corrections still reach it. A yes that the owner has given stays valid for that version.

## The three routes

| Route | The owner |
|---|---|
| `yours` | reads it, or the places that its note marks |
| `lot` | reads the few texts of its batch that were drawn by lot; the others pass when those are approved |
| `automatic` | is not asked to read it |

A note can send any text to `yours`. It must do so if the text speaks about religion, living people or philosophical positions, or if Astra and Claude did not come to agree about it. A small correction of what is online goes automatically, but never on the route `yours`. A text that the owner has judged or commented on before comes back to them when it has changed, whatever its route. In a batch such a text needs its own approval before the batch passes.

A batch is drawn from finished texts only: `python3 tools/release.py draw --name "Raised readings, first batch" --n 7 texts.txt`. The draw spreads over the subjects, and anyone can repeat it from the day and the name. If a comment on a drawn text is of a general kind, search the whole batch, repair what has the same fault, and draw a small new lot. While a comment on any text of a batch is open, the batch does not pass.

## The note of a house reader

`read/<kind>~<name>.yaml`:

```yaml
text: 5e93e96e6b157fd6e0ab     # tools/astra.py fingerprint of the text as it now stands, all 20 characters
by: Opus 5.6
day: 2026-12-28
route: yours                    # only if it must go to the owner; then `why` says why
why: It retells an argument about God.
look:                           # two to four places, each with one question. Never "check the mathematics".
  - at: "The first words of the paragraph, as they stand on the page"
    ask: Does this opening earn its length?
found:                          # which rules of house-style.md it broke, and what was done
  - {rule: on-trust, did: "Proved the lemma in three lines."}
```

## The log

`log.jsonl` has one line for each release and one for each text that it published, changed or withdrew. Lines are only added, and only by the session that moves `online`:

```sh
python3 tools/release.py log --release <commit> --yes <file with what the desk copied> --at <time in UTC>
python3 tools/release.py show reading:<id>      # every publication of a text, with the command that shows what changed
python3 tools/release.py check
```

It refuses to write if any text changed without a yes for exactly that version. Each line holds the version and the one before, the route and its reason, what the owner was asked to look at, how it was approved, and what Lean and Astra had said. `approved` is one of

- `read`: approved on the page of the text;
- `listed`: approved from the list, for one text or many at once;
- `batch`: passed with its batch, not read by the owner;
- `automatic`: passed by rule, not read by the owner;
- `unrecorded`: before 27 December 2026, when nobody kept a log. Those lines were rebuilt from the history of the site.

`version` is the fingerprint of `tools/astra.py`. The commit of a release has the full text. Atoms are counted for each release, not listed; its groups stand there with their marks. A release whose `time` is `merge` has the minute of its merge, because the host no longer knows when it was online.

The repository is public: no line, note or batch quotes the owner's comments.

## Making a release

The site is one, but the owner approves single texts. So a release is a commit of its own on top of `online`:

```sh
python3 tools/release.py prepare --target <commit> --yes <file with what the desk copied>
```

`--target` is a commit with `main` and the working branch merged, whose checks have passed. An approved version can stand in an open pull request only, because the desk shows those too. Then gather the open pull requests as well, as `gather` in `tools/desk/prepare.mjs` does. They need not be merged for this, since each text without a yes stays out. A mark fits only until a file of its text or group changes, so gather at the time of the handoff, or use the state that was kept with it, and give the state of the site as `--site <commit>`. The release takes its site and its library, but

- each text without a yes stays as it is online, or away if it was never there;
- the stories that are online change together or not at all, because they share one list of days. A new one can wait by itself, and its day leads to a reading until then;
- an atom that claims something, is new or changed, and has no certificate stays as it is online, or away;
- each group without a yes stays as it is online, or away (next section);
- a new reading is named in the plan, with its question and no more, although the design of its inquiry waits, and `/next` asks only about what is there.

The command stops if an approved text shows or links to something that is held back. Approve that too, or wait. A plain link to a reading or a treatise does not stop it (the owner, 28 December 2026): at 22:00 whatever is finished and handed off gets its link, and for the rest the site shows the words of the link with "(to come)". The link comes by itself with the release that brings the reading or the treatise, and nothing has to be taken away by hand. The command lists these readings: name them to the owner. It also names the links of the site itself, such as the footer, that lead to a text which is held back: repair them in the release. Then, before `online` moves:

1. Check out the commit in a worktree, `npm ci`, `npm run build`, `npm start`, and `npm run check:pages`. It must end with 0 faults. The mixture is tested, not its two sources.
2. Try the log: `python3 tools/release.py log --release <commit> --yes <file> --dry-run`.
3. At 22:00, move `online` to the commit, once for the whole release. When the site is up, write the log and merge it into `main`.

### The target

Texts, tools and certificates also go online from open pull requests, so the working branch lacks some of what is online. A release made from it alone would take that away. Make the target like this, with the whole history in the checkout (`git fetch --unshallow`):

```sh
python3 tools/release.py target --work <the working branch with main merged>    # prints the commit; --list names each file
```

It compares both sides with the commit where they parted. What only the site has stays, and what only one side changed comes from that side. Where both changed a file, the side that went on from the other's version counts. If neither did, a text stays as it is online, and everything else comes from the working branch. The command names what deserves a look: entries where the working branch has words of its own (take one with `--ours <path>`), and files of the site that were changed online by themselves. A certificate never moves to other words by itself.

Give the same commit to `groups` and `prepare` twice, as `--target` and as `--site`. `prepare` stops if a tool that is online would vanish, and names every other file of the site that would.

### Without all certificates

Only if the owner says so for one release, in their own words: `prepare --unproved "<why>"` lets the atoms without a certificate go online too, and `log --unproved "<why>"` writes the reason and the number of these atoms into the log. The yes of a text then says that it was given before proofs and reviews were complete, and the texts go into the register of what is still to verify. The next release holds such atoms back again.

## What comes besides texts

The owner decided this on 28 December 2026: **everything goes through triage**, also what probably needs no attention from them. Whatever is no text stands at the bottom of the page "Going online" of the desk, in groups, and goes online only if they selected it and handed it off. A group is approved as a whole, in the same line as a text:

| Group | What it holds |
|---|---|
| `entries:<family>` | the new and changed entries of one family of `library/atoms/` |
| `entries:techniques` | the pages of the techniques, their overview and the practice |
| `site:web` | the look and the tools of the site. Only what is merged into `main` or the working branch |
| `site:plan` | the plan of what is written and what is to come |
| `site:next` | the questions, steps and paths of `/next` |

The route of every group is `automatic`: nobody asks the owner to read it. The desk says how many entries are new, how many changed, and in how many of these a statement or a definition now reads differently, which is what deserves a look. `python3 tools/release.py groups --target <commit>` prints the groups.

A mark covers the whole group. If one file of it changes after the yes, the group waits for the next evening. Two things come with an approved text and need no yes of their own: the tools which that text shows, and its place in the plan. What no reader sees, such as certificates and notes for agents, comes along unasked.

An approved text can need a group, for an entry that it links to or for the form of its page. `prepare` stops then and names the group. If the owner did not hand it off, the text waits too. A file of the site that had to be repaired in the release itself is named with `log --by-hand`.

## Questions called open

A question can be answered between the day a text is read and the day it goes online. So before you ask the owner for the yes, and on the same day, list each sentence that is new in the release and calls a question open:

```sh
python3 tools/open_questions.py <commit> --against origin/online
```

Compare each with [the catalogue of openai/math](https://github.com/openai/math/blob/main/CONTENTS.md) and with a search of the web; the results that the tool proposes are only a help. The sentences that are online already need the same from time to time: leave out `--against` and give `origin/online`. If something was claimed:

- Say that it was announced, when, and whether a proof assistant has checked it. Say "proved" only if experts have read and accepted the proof. The catalogue itself says that its results stand at different stages of verification, and that some may have issues.
- Compare what was claimed with what the text asks: a special case, a weaker form or another field may be left open.
- Leave the correction to the session that owns the text. It changes the mathematics, so Astra reads it, and a text that is online needs the owner's yes again.

A sentence stays true for longer if it carries its date: "in December 2026 no proof was known".

## When the owner raises something

1. Name the kind of problem. If [house-style.md](house-style.md) has it, the process failed: say there how, and sharpen the rule or its check.
2. If it is new, repair the text. When the kind comes up a second time, or at once if the owner says "everywhere", add it to the list with a check if a machine can see it, and to the guide of the writers it concerns.
3. Search every waiting and every published text for it. Repair each with the smallest edit that does it, never by writing the text anew. Keep the names of `:::write` and of stored answers.
4. Tell the owner the rule, how many texts it touched, and three examples of before and after.
