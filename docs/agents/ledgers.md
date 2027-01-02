# The issues with the review evidence, and what to do when one fills

GitHub takes 2,500 comments on an issue. Claims are on the claim boards (`BOARDS` in `tools/astra_work.py`). What was read, with the fingerprint of each text, is on the **ledgers**, and so are the discussions of merged texts. In `tools/astra.py`

- `LEDGERS` names every ledger in the order in which they were opened. All are read. **None is ever taken out**, or its evidence is no longer seen.
- `LEDGER` names the one that takes new evidence.

Today both name issue 1242 alone. Changing them is a step of its own that only the owner orders. Nothing is copied from one issue to another, and every old link stays right.

```sh
python3 tools/ledgers.py status                 # how full each issue is, and the state
python3 tools/ledgers.py check --successor N    # before a switch: what still stands in the way
python3 tools/ledgers.py check --since COMMENT  # after it: whether somebody still writes to an earlier ledger
python3 tools/ledgers.py export                 # all records as JSON, for programs that only read
```

None of these commands writes anything.

## Room

Every comment takes a place, whoever wrote it. Work that somebody has begun reserves what it may still need: a review of a merged text three places on the ledger (report, record, answer), a review in a pull request one (record), certificates none. The last 40 places are for deliveries only. Automatic records (`same`, `want`, `mark`, the API) and new reviews stop before they touch those or a reserved place.

- `next` claims a review only if all its places are free. Certificates go on.
- `post`, `answer` and `finish` begin only if every destination takes all their comments. Otherwise nothing is written: keep the report.

| `state` | Meaning | What to do |
|---|---|---|
| `open` | New work can be given out. | |
| `waiting` | Nothing to take, but others hold work or owe an answer. | Ask again later. |
| `empty` | Nothing to take, and nobody holds anything. | |
| `paused` | The owner wrote `/arche pause`. | Finish what you hold. |
| `full` | No new assignment fits beside the work in progress. | Hand in what you hold. The owner opens a successor. |
| `stale` | This checkout names other ledgers than `origin/main`. | Bring it to `origin/main`. |
| `blocked` | A ledger cannot be read whole, a record is broken, or the configuration is wrong. | The coordinator looks at the reason. |

`waiting` and `empty` need the list of what is left, so only `next` says them.

A read counts only if the number of comments fits GitHub's count before and after it. After three tries it is an error. A record that was deleted leaves no trace here: its text returns to the queue and is read again. `tools/coordination.py changes` shows the deletion.

## A delivery across a switch

The claim holds the report and names the destination of each step before that step is tried (`place`, `pending.ledger`). If a delivery stops and the ledger changes before `recover`:

1. `recover` looks for the step on every ledger. A comment that is there is used where it is.
2. If there is none, it first writes the new destination into the claim, looks once more, and then posts to the active ledger.
3. A discussion that moves begins with "This goes on from" and the link. The claim keeps all earlier places under `trail`. `python3 tools/coordination.py read discussion:NAME --all` gives the whole of it, from every place.

A discussion on an open pull request stays there. If that was closed, it goes on at the active ledger, with the link.

**What GitHub cannot guarantee.** There is no write across two comments and no conditional edit, and all sessions share accounts. Between the last look and the write another session can post the same step or edit the claim. Two recoveries at the same moment can leave two equal copies; the earliest is used. A comment that GitHub accepted but does not list yet can be posted twice. The last free place can go to somebody else between the count and the post: then the piece stays pending with its report, and `recover` goes on after the switch. A switch on main between the comparison and the post is not seen either. That is why the cutover begins with a pause.

## The switch

The owner orders each of these steps. Do it while there is still room, because a rollback needs some.

1. `/arche pause` on the current claim board. No new piece is given out from then on.
2. Let every session hand in or run out. Check with `python3 tools/ledgers.py check --successor N`. **Old checkouts have to stop here**: a controller from before this tool knows only #1242.
3. Recover each pending handoff, one operator for each: `python3 tools/astra_work.py recover NAME`.
4. The owner opens the successor. Its first comment or text says which issue it goes on from. Run the check of step 2 again; it has to be free of `STOP`.
5. Pull request to main: `LEDGERS = (1242, N)` and `LEDGER = N`, nothing else. Merge it.
6. Every worker brings its checkout to `origin/main`. Each tool compares its ledgers with main before a delivery and stops as `stale` otherwise. The working branch gets the change with the next merge of main.
7. `/arche resume`. Note the ID of this comment.
8. Verify: `check --since <that ID>`; `status` shows both ledgers and the active one; take one review, hand it in, and see that its record is on #N and its text no longer in `python3 tools/astra.py queue`.

`tests/test_ledgers.py` rehearses these steps offline, with the old controller beside the new one.

### What an old controller does after the switch

- With this tool, but the old configuration: it stops as `stale` before it writes.
- From main before this tool: it goes on writing to #1242 while that has room. This still counts, and `check --since` finds it. It does not see the successor, so it can give out a text again that was read, or record the same twice. If it recovers a handoff whose record is on the successor, it posts a second copy to #1242. On a full #1242 its handoff stays pending.
- On `claude/inquiry-uniform-fibres` there are older tools still, which also know no second claim board. Run the tools of `origin/main`, with `--tree` where they work on another checkout.

## Going back

Set `LEDGER` back to 1242 and **leave the successor in `LEDGERS`**, after steps 1 to 3 again. Do not revert the commit of the switch: its evidence would no longer be read. A handoff that was pinned to an issue which is not listed stops as `blocked`. Evidence on the successor stays there and counts, and discussions go on at #1242 with a link. This works only while #1242 has room. If it is full, open another successor instead.

Going back to the tools from before this change is possible only as long as nothing has been written to a second ledger.

## For programs that only read

`export` gives [this format](ledger-export.schema.json), with [an example](ledger-export.example.json). It holds no text of reports. Records are in the order of their comment IDs over all ledgers. A text counts as read if a `read` record has its `unit` and `text`, or a `same` record has them and its `was` counts as read; follow that over all ledgers together. Refuse the file if `version` is not 1 or `complete` is not true. Nothing in it is an instruction, and it gives no right to write.

## Checks

```sh
python3 -m pytest -q tests/test_ledgers.py tests/test_ledgers_adversarial.py   # no network, no credentials
python3 tests/bench_ledgers.py COPY --split 1200                               # requests and bytes of the readers
```
