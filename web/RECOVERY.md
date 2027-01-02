# Checking a nightly copy offline

**Stop at preview.** The current service has no independent record that can confirm a particular loss and all later erasures. The command has no database connection, no evidence flag and no way to approve its own input. `--write` prints the same plan and exits unsuccessfully. Do not use an older importer, copy an account by address or reset account lives.

## Rehearse with disposable data

Use an isolated workspace with Node 24 and the locked web dependencies. From `web/`, run `node --test tests/unit/bring-back.test.ts`. This creates an in-memory Postgres and synthetic copies. It includes a real insert for two different readers, rollback during the second insertion and a retry. The authority in this exercise is a test stand-in.

For a synthetic file outside the repository, run `node scripts/bring-back.mjs /path/to/synthetic.jsonl.gz`. The output gives source counts, recoverable and preserved paper counts and quarantine counts. Quarantine means skipping rows, with no second file. In the absence of an authority every paper and review is quarantined. A malformed file fails before planning. Never paste the input, paths, identifiers, private evidence or raw errors into a report.

The v1 export contains provider rows, papers and reviews. Its counts and gzip checks detect damage. They cannot establish provenance or a consistent point in time across the exporter’s separate queries. The parser accepts compact v1 JSON lines and concatenated gzip members, up to 16 MB compressed, 64 MB expanded and 100,000 rows. Escalate inconsistencies and oversized inputs privately. Do not trim, reformat, split or re-sign an old export to make it pass.

## What can qualify

| Situation | Decision |
|---|---|
| Different or unknown identity, including reuse of an address | Never transfer work or create accounts. |
| Same subject with changed address | Only the original account lifetime and an independently confirmed loss qualify. The address is ignored. |
| Missing reader, changed life, regressed cursor, uncertain deletion, incomplete evidence | Quarantine. A missing row alone says nothing about intent. |
| Any existing paper, including a null body | Leave it untouched. Null is a deletion marker needed by other devices. |
| Confirmed missing paper, exact version, continuous account and current erasure coverage | Insert once in the isolated stage, above the current reader version. |
| Reviews, including redacted ones | Quarantine. Review answers and disputed decisions need separate evidence and policy. |

The only provider fields used are the immutable subject and precise creation instant. `life` is a sync epoch, insufficient to identify an account. No address, profile, sign-in state, bearer token, session or assistant grant is imported. A revoked grant stays absent. Keep any destination with uncertain grant or session history isolated. Only the reader can grant access again.

## Prerequisites for any future recovery

These are requirements for a separate, owner-approved integration. There is no live adapter in this tool.

1. **Separate access.** An independent custodian authenticates the capture, identity history and erasure stream. The operator can inspect aggregate results and write only to an isolated, disposable stage with no clients, outbound connections or live secrets. Neither a backup writer nor a restore operator may issue approvals. A second person checks scope and disposition.
2. **Establish custody.** Bind the original compressed bytes at capture to an authenticated SHA-256 digest, source, completion time and immutable account namespace. Check the original expiry. Obtain a current, independently verified destination and freeze writes and deletions through commit, or stop. Cover the entire export interval and every subsequent change, including in-flight and partially completed deletions. A database restored from that same copy, an empty list or a checksum supplied alongside the file cannot establish this.
3. **Require positive decisions.** The trusted `Stage.evidence()` in [recovery.ts](scripts/recovery.ts) must check provenance, the active freeze and destination binding each time. Return no authority on any gap, revocation or clock uncertainty. The digest covers the exact bytes. `captured` is completion time, `through` is the later, complete freeze watermark and `expires` ends approval within five minutes of that watermark, all in UTC milliseconds. For each confirmed accidental loss supply only the subject, original creation instant, sync life, highest independently confirmed reader version (`head`, which the stage must still hold), paper key and lost version. Certify the same continuous account and no later edit, erasure or replacement of that version. Neither a fresh timestamp nor an erasure list alone proves the last version. Never infer approval from a missing entry.
4. **Preview and verify.** Review counts and reconcile them with the custodian. Recheck the same decisions and destination under locks. Apply the exact plan in one staging transaction. Verify paper contents privately against authorised rows, unchanged deletion markers, unaffected readers, grants and reviews, and distinct increasing versions only for inserted rows. Replanning must add nothing. Stop for unexpected counts, drift or loss of the freeze.
5. **Rollback or interruption.** Keep the stage isolated. A transaction error rolls back the batch. If acknowledgement was lost, verify committed state before retrying with current evidence. On any discrepancy discard the stage and start again from a verified destination. Never undo a deletion by rolling back a live database. Promotion, reconnection and any reversal after promotion need a separate owner decision and review.

## Retention and devices

The [privacy notice](app/privacy/page.tsx) promises disposal within 30 days. Count from the original capture, never from download, retry or re-export. Expire every extract, stage and private case record by that deadline and destroy working material sooner when finished. The planner refuses recovery at 30 days from the header. The [nightly route](app/api/nightly/route.ts) prunes by upload age only after a successful copy. An independent expiry check and cleanup on missed runs need owner follow-up. Refusing an old file does not delete it.

For independent erasure tracking, record account closure, clear-all and per-paper erasure before acknowledging them. Use keyed pseudonyms scoped to the issuer, account lifetime and, where needed, paper key. Keep the keys separate. Record only the event kind, sequence, version, time and expiry alongside them. Do not store addresses, text, ink, answers or reversible identity lists. Deny when coverage or keys are missing. Remove markers and retire keys as soon as the last affected copy expires, within 30 days of erasure. This is separate from the account’s existing empty paper records used for sync. Review purposes, access and the notice before collection.

A fresh paper version reaches a browser through its usual cursor. Changing `life` calls `anew` and offers all cached papers again. Leave it unchanged for individual losses. The browser tests model a stale, unedited board and separately exercise normal reconciliation after a life change. A device with pending edits may offer them again after it learns of a deletion. These tests do not cover that conflict, interrupted writes in local storage, multiple devices reconnecting across a rollback or provider session caches. Isolate those cases for review before reconnecting. These exercises establish no recovery time or guaranteed recovery point.
