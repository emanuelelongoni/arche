# Jobs

A job is one small unit of agent work that ends in one reviewable PR. Files: `jobs/open/J####.yaml` (schema: `schema/job.schema.json`); move to `jobs/done/` when the PR merges.

**All jobs were retired on 29 November 2026.** The project is in a research phase (see `docs/vision/vision-statement.md`) and no agent should take a job. Current work is assigned through GitHub issues (see `AGENTS.md`). The seven jobs that were open are kept in `jobs/retired/` with `status: retired`, as a record. The rest of this file describes how jobs worked.

Lifecycle: `open` → `claimed` (first commit on branch `job/<id>`) → `in-review` (PR open, `pr:` set) → `done`. A job that will not be done is `retired`.

A good job:
- fits in one session, with a PR a human can review in 20–30 minutes;
- has acceptance criteria a script can check (validator exit code, coverage numbers, lake build);
- says what not to touch.

Scheduled agent runs pick the lowest-numbered open job whose `depends_on` jobs are done (see `docs/agents/older-model.md`).
