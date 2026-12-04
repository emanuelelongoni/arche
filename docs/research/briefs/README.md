# Briefs to report sessions

The orchestrating session writes these. Each file is the full brief one report session was started with: where it works, the full text of its ticket at the time it started, what the report must contain, how to work, the rules and the finish signal. A session restarted after a stall is given the same brief.

Briefs are kept by round. A report session reads its own brief and changes no file here.

Round two (`round-2/`) holds the briefs for the follow-up sessions issued by the first synthesis. Each revises one round-one report in place, on a branch named `research/<slug>-r2`. Ranks 1 to 4 run first; ranks 5 to 10 run once the week's usage allows.

Round three (`round-3/`) holds the briefs for the follow-ups issued by the second synthesis (fields H and B). Each revises one report in place, on a branch named `research/<slug>-r3`.
