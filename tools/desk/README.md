# The editor's desk

A private page (a Claude artifact with its own database) where the editor reads what is not online yet, approves it, sends
it back or comments on it, finds assignments, and sees how the project stands. It is no part of the site. The link is in
the project's memory, not here.

| File | What it does |
|---|---|
| `gather.sh` | puts everything written into one throwaway checkout, builds the site there and serves it |
| `collect.py` | lists the texts that are not online, the state of each, the corrections to texts that are, and the numbers |
| `snap.mjs` | takes a still picture of each page, with its answers folded, and packs them |
| `index.html`, `page.html`, `frame.js` | the desk, and the frame that shows one picture |
| `approved.py` | compares the editor's verdicts with the texts as they are now: which may go online |

## Refresh it

```sh
tools/desk/gather.sh ../all                                 # about three minutes, most of it the build
mkdir -p ../desk && python3 tools/desk/collect.py ../all ../desk
NODE_PATH=$(npm root -g) node tools/desk/snap.mjs http://localhost:3100 ../desk/texts.json ../desk http://localhost:3101
```

Then update the artifact with `index.html`, `page.html`, `frame.js`, `site.css`, `texts.json`, `state.json` and every file
in `p/` (not `c/`). Without new texts, `texts.json` and `state.json` are enough.

## The database

Only the owner reads and writes it. Private matters belong there and never in this folder: the repository is public.

| Document | Fields | Written by |
|---|---|---|
| `tasks/<name>` | `order`, `kind` (read, decide, check, do), `title`, `why`, `minutes`, `due`, `steps`, `links` (`name`, `url`), `texts` (ids), `options` (`label`, `says`), `ask`, `status` (open, done), `asked`, `reply` | Claude |
| `answers/<task>` | `choice` (an option, `done` or `later`), `words`, `at`, `seen` | the page; Claude sets `seen` |
| `verdicts/<text>` | `text`, `title`, `say` (approve, changes, reject), `words`, `mark`, `at`, `seen`, `reply` | the page; Claude sets `seen`, `reply` |
| `notes/<id>` | `text` (or null), `quote`, `under`, `words`, `at`, `seen`, `reply` | the page; Claude sets `seen`, `reply` |
| `state/board` | `dates`, `costs`, `note`, `scenes`, `thread` | Claude |

To ask an answered question anew, set `asked` to the present time. Write tasks in plain words: what to do, why it matters,
how long it takes. Keep the list short: close one before adding one.

## The rule

A verdict carries the `mark` of the text it was given for. When the text changes, the approval no longer counts and the text
comes back to the desk. A text goes online when it is approved with its present mark and settled by Astra; `approved.py`
says which these are. An approval is no permission to merge or to move the branch `online` by any other rule than the one in
"Online" of [web/README.md](../../web/README.md).
