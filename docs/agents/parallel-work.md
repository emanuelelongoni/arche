# Parallel work on Archē

The five existing Astra sessions read issues 1686 and 3191 together and use 3191 for new claims. One uses the courses lane. The other four use the ordinary dispatcher on main. Keep the existing turn on each claim. No new session should take one of their pieces by hand.

Sol takes certificates for existing material only. On a clean checkout based on current main, run the two helper scripts from this branch alongside main's tools. Each session needs its own checkout. Use one worker per lane.

- `python3 tools/sol_work.py next claims` takes an open file of claims or drills.
- `python3 tools/sol_work.py next atoms` takes existing example, witness or solution atoms offered by the dispatcher.
- `python3 tools/sol_work.py next proofs` takes proofs named in proofs_here.
- Use `python3 tools/sol_work.py save NAME -m "progress"` and `python3 tools/sol_work.py finish NAME --report FILE`. Begin the report with `## Sol certificates`. Record the exact Lean statement that covers each assertion. Keep the namespace and folder printed by the tool. They belong to the acceptance pipeline. Attribution is Sol. The accepting writer or independent reviewer still checks the result.
- The wrapper uses main's normal claim and race check on the current board, filtered by main's current reservations. It excludes prior certificate pieces unless returned, avoids review records and never selects general Astra follow-ups. An Astra follow-up keeps its original Sol attribution. It reserves its IDs, leaving unrelated work available. Only a live first-round job occupies the whole Sol lane. Sol cannot save or finish later rounds. Save within the three-hour lease. Check for work already under way in other PRs before taking the next batch. No script can see private Claude work.

New Astra prerequisite sessions use `python3 tools/map_lanes.py LANE` for exactly one of `groups`, `other`, `practice-a`, `practice-b`. It reads the fetched working ref and emits commit and file for each candidate missing a top-level requires key. Practice families stay together. This inventory does not imply a missing prerequisite and does not include work waiting privately. Compare outstanding packets and branches first. One persistent session per lane, with one rolling draft branch per lane. Deliver proposed edges separately until reconciled. The mapping sessions never take queue items or change the shared plan.

Use Opus 5.6 alone for new mathematical or teaching content. Route a false source claim or an absent explanation to the writer with precise evidence. No approval or release is implied by any work in these lanes.
