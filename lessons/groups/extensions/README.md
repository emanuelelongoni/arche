# grp.extensions: Extensions, transfer and the reach of the theory

Status: in progress

## Route

The route is written in `plan.yaml`. No blueprint for this cluster existed in the repository when the session started (17:42 UTC, 4 December 2026), so a planning agent wrote the route from the cluster's scope and anchors in `lessons/blueprint/clusters.yaml`. If a blueprint appears later it is followed for lessons not yet started; ids already pushed are kept.

## Status

| Lesson | Exercises | Objections raised | Objections open | Disputed units |
|---|---|---|---|---|

## Departures from the blueprint

- No blueprint existed; the route in `plan.yaml` stands in for it.

## Decisions

- The session's prompt asked for a stronger model on hard-lesson writers and on every attacker. Its allowance ran out at about 18:20 UTC, so from then on every writer, attacker and fixer runs on the session's own model. An attack is still by a fresh agent given only the lesson file, but of the same model as the writer, which is a weaker check than the one planned.
- The orchestrating session reported that no blueprint will arrive for this cluster, so `plan.yaml` is the route.
- The cluster was given no must-cover list, so `coverage.yaml` is an empty mapping.
- Second run (5 December 2026): no lesson had been pushed in the first run, so the route starts again from lesson 01. Every writer, attacker and fixer runs on the one model named for the run; there is no stronger writer for lessons marked `hard`. Two lessons are kept in the loop at once.
- Each step is gated on its own lesson: the session gates the committed tree plus that lesson's files, so that a lesson in flight beside it cannot block a commit. A lesson that fails is committed under `drafts/`.
