# Reconcile prerequisite work

What belongs in a list is decided by [the rule](../../../library/PREREQUISITES.md). The proposals on
the four lanes were written before it, so check each against it.

Before a mapping batch, check the coordinator’s pause status. Fetch the working branch and all
four proposal branches. Use `python3 tools/map_lanes.py groups` (or `other`, `practice-a`,
`practice-b`) for candidates. Check existing proposals and prior answers before starting.

Run `python3 tools/prerequisite_inventory.py > build/inventory.json` from the repository root
with a local build directory. Use `--base COMMIT --refs GROUPS OTHER PRACTICE_A PRACTICE_B`
to replay fixed revisions. Each source row records its lane, proposal commit, file, line,
decision and atom blob. A missing packet stays unknown, including when a proposal references
an earlier discussion. The report covers p001 through p302. It makes no claims and edits no sources.

## Import prior work

Supply `--packets PRIVATE.json` when an authorized export is available. Keep both that file
and the generated report private. The input is an array with one record per known packet.
Preserve the original evidence path or accessible link and identify the responsible worker.
For an issued packet omit answers. For answered packets include each source revision and decision.

```json
[
  {"packet":"p001","status":"issued","owner":"lane","evidence":"archive/p001"},
  {"packet":"p002","status":"answered","owner":"lane","evidence":"archive/p002",
   "answers":[{"id":"grp.sample","path":"library/atoms/sample/grp.sample.yaml",
               "blob_sha":"FULL_ATOM_BLOB","decision":"none"}]}
]
```

Consult `previous` even for IDs with no proposed mapping. Compare unchanged answers before
repeating work. A blob match establishes source identity only. Reconcile conflicting answers
and inspect stale versions with the integrator.

## Integration

Inspect every problem and every uncertain or prior decision. The tool overlays definite edges
in memory and runs the catalogue’s prerequisite checks. It drops a failing edge only in the
diagnostic copy to expose other failures. Reported paths identify the source rows. Exit 1 means
a conflict was found. Exit 0 still leaves mathematical judgment and ordinary repository checks
with the integrator. Only apply decisions after resolving disputed edges with their owners.
