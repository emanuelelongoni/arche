"""Rehearse fictional handoffs on the public allocation and coverage routes."""
import json

from conftest import REPO, run_tool


FIELD = "M047/F.x11.19/survey/source"
PROOF = "fld.finite.union-field.proof"


def work(*args):
    result = run_tool("work.py", *args)
    assert result.returncode == 0, result.stderr
    return json.loads(result.stdout)


def record(path, *events):
    for event in events:
        work("record", str(path), json.dumps(event), "--sources", "F")


def replay(path, *args):
    return work("replay", str(path), "--unit", "F.x11.19", "--sources", "F", *args)


def claim(name, actor, role, at, revision="abc1234", key=FIELD, atom=PROOF, **extra):
    return dict(type="claim", id=name, actor=actor, key=key, role=role, at=at, issue=901,
                branch=f"codex/sim-{name}", revision=revision, ids=[atom],
                overlap="Simulated issue and branch check", **extra)


AUTHOR = claim("write", "Ada", "writer", 1)
SUBMIT = dict(type="submit", id="draft", actor="Ada", at=2, key=FIELD, claim="write",
              revision="abc1234", scope="Check the common multiple in step together",
              evidence="Simulation only, F 11.19 field part")


def test_handoff_offers_verification_of_the_exact_draft_through_the_same_key(tmp_path):
    path = tmp_path / "events"
    record(path, AUTHOR, SUBMIT)
    assert replay(path, "--role", "writer")["next"] == []
    offered = replay(path, "--role", "verifier")
    assert offered["next"] == [FIELD]
    assert offered["work"][FIELD]["head"] == SUBMIT
    assert offered["work"][FIELD]["intended_ids"] == [PROOF]
    record(path, claim("build", "Ben", "verifier", 3))
    assert replay(path)["assigned"] == {"Ben": [FIELD]}


def refuse(path, event, reason):
    result = run_tool("work.py", "record", str(path), json.dumps(event), "--sources", "F")
    assert result.returncode and reason in result.stderr, result.stderr


BUILD = claim("build", "Ben", "verifier", 3)
CHECK = dict(type="verify", id="check", actor="Ben", at=4, claim="build", key=FIELD,
             revision="abc1234", result="passed", scope="Lean import of unionField",
             evidence="Simulated public import only", exclusions="Route and assembled reading")
READ = claim("read", "Cy", "reviewer", 5)
REVIEW = dict(type="review", id="report", actor="Cy", at=6, claim="read", key=FIELD,
              revision="abc1234", result="passed", scope="Common multiple step",
              findings="Directed divisibility suffices, even without monotonicity",
              resolution="No changes in this simulation", exclusions="Exhaustion claim",
              evidence="Simulated reconstruction, replay and unordered degrees")


def test_writer_briefed_check_leaves_independent_reading_and_owner_decision_open(tmp_path):
    path = tmp_path / "events"
    record(path, AUTHOR, SUBMIT, BUILD, CHECK)
    for actor in ("Ada", "Ben", " ADA "):
        assert replay(path, "--actor", actor)["next"] == []
        refuse(path, dict(READ, actor=actor), "independent")
    offered = replay(path, "--actor", "Cy", "--role", "reviewer")
    assert offered["next"] == [FIELD]
    task = offered["work"][FIELD]
    assert task["writer_briefed"] == CHECK
    assert "independent_review" not in task
    record(path, READ)
    refuse(path, dict(REVIEW, type="finish"), "review")
    record(path, REVIEW)
    closed = replay(path)
    assert closed["next"] == []
    task = closed["work"][FIELD]
    assert task["independent_review"] == REVIEW
    assert task["owner_acceptance"] == "unassessed"
    assert task["writer_briefed"] == CHECK


def test_reviewer_supplied_repair_requires_a_fresh_build_and_another_reader(tmp_path):
    path = tmp_path / "events"
    findings = dict(REVIEW, result="changes", findings="Divisibility is missing in this simulation",
                    resolution="Repair the appeal to directedness")
    record(path, AUTHOR, SUBMIT, BUILD, CHECK, READ, findings)
    assert work("replay", str(path), "--sources", "AF", "--limit", "1")["next"] == [FIELD]
    assert replay(path, "--role", "writer")["work"][FIELD]["independent_review"] == findings
    repair = claim("repair", "Cy", "writer", 7)
    record(path, repair)
    revised = dict(SUBMIT, id="replacement", claim="repair", actor="Cy", at=8)
    refuse(path, revised, "new revision")
    record(path, dict(revised, revision="def5678"))
    reopened = replay(path, "--role", "verifier")
    assert reopened["next"] == [FIELD]
    task = reopened["work"][FIELD]
    assert task["stale"] == [CHECK, findings]
    assert "independent_review" not in task and "writer_briefed" not in task
    refuse(path, dict(BUILD, id="redo", at=9), "stale")
    record(path, claim("redo", "Ben", "verifier", 9, "def5678"),
           dict(CHECK, id="rechecked", claim="redo", at=10, revision="def5678"))
    for actor in ("Ada", "Ben", "Cy"):
        refuse(path, claim("again", actor, "reviewer", 11, "def5678"), "independent")
    record(path, claim("fresh", "Dee", "reviewer", 11, "def5678"))
    verdict = dict(REVIEW, id="reconsider", claim="fresh", actor="Dee", at=12)
    refuse(path, verdict, "stale")
    record(path, dict(verdict, revision="def5678"))
    assert replay(path)["work"][FIELD]["independent_review"]["actor"] == "Dee"


OTHER = "M047/F.x11.18/survey/source"
SECOND = claim("split", "Eve", "writer", 1, key=OTHER, atom="fld.finite.splitting-field.proof")
SECOND_HEAD = dict(SUBMIT, id="split-head", actor="Eve", key=OTHER, claim="split",
                   scope="Check n = 1 separately")
STOP = dict(type="checkpoint", actor="Ben", id="stop", key=FIELD, claim="build", at=4,
            revision="abc1234", expires=6, remaining="Rerun the interrupted pinned unionField build")
RECOVER = dict(type="recover", actor="Steward", id="recover", key=FIELD, claim="build", at=999,
               checkpoint="stop", claims_inactive=True, branch_inactive=True, build_inactive=True,
               checks="Simulation, checked issues, active branches and build processes")


def test_long_build_reserves_capacity_across_filters_until_loss_is_confirmed(tmp_path):
    path = tmp_path / "events"
    record(path, AUTHOR, SECOND, SUBMIT, SECOND_HEAD, BUILD, STOP)
    for field in ("claims_inactive", "branch_inactive", "build_inactive"):
        refuse(path, dict(RECOVER, **{field: False}), "inactive")
    other = claim("other", "Fay", "verifier", 998, key=OTHER, atom=SECOND["ids"][0])
    record(path, other)
    report = work("replay", str(path), "--sources", "F", "--unit", "F.x11.18", "--unit", "F.x11.17")
    assert report["active_build"] == BUILD
    assert report["work"][OTHER]["blocked_by"] == ["build"]
    assert report["conflicts"]["other"] == "build"
    assert report["next"] == ["M047/F.x11.17/survey/source"]
    record(path, RECOVER)
    assert replay(path, "--role", "verifier")["next"] == [FIELD]
    record(path, claim("retry", "Gia", "verifier", 1000),
           dict(CHECK, actor="Gia", at=1001, claim="retry"))
    task = replay(path)["work"][FIELD]
    assert task["recoveries"][0]["former_claim"] == BUILD
    assert task["checkpoints"] == [STOP]
    assert task["writer_briefed"]["actor"] == "Gia"
    assert replay(path, "--actor", "Ben")["next"] == []
    assert work("replay", str(path), "--sources", "F", "--role", "verifier")["next"] == [OTHER]


HEAD = dict(SUBMIT, type="head", id="changed", at=7, supersedes="draft", revision="def5678",
            evidence="Simulation, proof now names both divisibility hypotheses")


def test_changed_proof_invalidates_prior_verdict_and_stays_reserved_during_a_hold(tmp_path):
    path = tmp_path / "events"
    record(path, AUTHOR, SUBMIT, BUILD, CHECK, READ, REVIEW)
    refuse(path, dict(HEAD, actor="Cy"), "author")
    record(path, HEAD)
    reopened = replay(path)["work"][FIELD]
    assert reopened["stale"] == [CHECK, REVIEW]
    assert reopened["state"] == "open" and reopened["role"] == "verifier"
    refuse(path, dict(HEAD, id="older", at=8, revision="1234567"), "supersedes")
    hold = dict(type="hold", actor="Steward", id="dependency", at=8, issue=902, ids=[PROOF],
                reason="No usable inclusion lemma on the simulated replacement branch")
    record(path, hold)
    assert replay(path)["work"][FIELD]["blocked_by"] == ["dependency"]
    record(path, dict(type="release", actor="Steward", at=9, id="resolved", hold="dependency",
                      evidence="Rechecked the inclusion lemma on the replacement branch"))
    record(path, claim("copy", "Eve", "writer", 10, key=OTHER))
    both = replay(path, "--unit", "F.x11.18")
    assert both["next"] == [FIELD]
    assert both["work"][OTHER]["state"] == "blocked"
    assert both["conflicts"]["copy"] in {"write", "build", "read"}


def test_stale_live_review_cannot_accept_or_be_taken_over_by_age(tmp_path):
    path = tmp_path / "events"
    pause = dict(STOP, actor="Cy", claim="read", at=6, expires=8,
                 remaining="Check whether cofinality slipped into the proof")
    record(path, AUTHOR, SUBMIT, BUILD, CHECK, READ, pause, HEAD)
    for rev in ("abc1234", "def5678"):
        refuse(path, dict(REVIEW, at=10, revision=rev), "stale")
    record(path, claim("another", "Eve", "reviewer", 998, "def5678"))
    still_live = replay(path)
    assert still_live["assigned"] == {"Cy": [FIELD]}
    assert still_live["work"][FIELD]["stale_assignment"] == "read"
    record(path, dict(RECOVER, claim="read"))
    assert replay(path, "--role", "verifier")["next"] == [FIELD]
    record(path, claim("redo", "Ben", "verifier", 1000, "def5678"),
           dict(CHECK, id="rebuilt", claim="redo", at=1001, revision="def5678"),
           claim("replacement", "Dee", "reviewer", 1002, "def5678"))
    assert replay(path)["assigned"] == {"Dee": [FIELD]}


def test_active_verifier_can_stop_a_superseded_build_and_return_the_slot(tmp_path):
    path = tmp_path / "events"
    record(path, AUTHOR, SUBMIT, BUILD, HEAD)
    assert replay(path)["active_build"] == BUILD
    stop = dict(type="withdraw", actor="Ben", id="return", claim="build", at=8, key=FIELD,
                remaining="Restart on changed head", build_inactive=True)
    refuse(path, dict(stop, actor="Eve"), "belongs")
    refuse(path, dict(stop, build_inactive=False), "inactive")
    record(path, stop)
    live = replay(path)
    assert live["active_build"] is None
    assert live["next"] == [FIELD]
    assert live["work"][FIELD]["role"] == "verifier"


def test_shared_index_requires_coordination_without_blocking_disjoint_proofs(tmp_path):
    from concurrent.futures import ThreadPoolExecutor

    path = tmp_path / "events"
    index = "library/clusters/finite-fields.json"
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(lambda event: record(path, dict(event, indexes=[index])), [AUTHOR, SECOND]))
    both = replay(path, "--unit", "F.x11.18")
    assert both["assigned"] == {"Ada": [FIELD], "Eve": [OTHER]}
    shared = {index: {"codex/sim-write": [FIELD], "codex/sim-split": [OTHER]}}
    assert both["shared_indexes"] == shared
    record(path, SUBMIT, SECOND_HEAD, BUILD)
    assert replay(path)["shared_indexes"] == shared
    report = work("coverage", str(path), "--edition", "F", "--unit", "F.x11.19", "--part", "field")
    assert report["allocation"]["shared_indexes"] == shared
    assert report["detail"]["step"]["argument"] == PROOF
    assert report["release"]["owner_acceptance"] == "unassessed"


def test_verification_cannot_substitute_another_proof_or_revision(tmp_path):
    path = tmp_path / "events"
    record(path, AUTHOR, SUBMIT)
    refuse(path, dict(BUILD, ids=["fld.finite.inclusion.proof"]), "intended IDs")
    record(path, BUILD)
    refuse(path, dict(STOP, revision="def5678"), "revision")
    refuse(path, dict(CHECK, revision="def5678"), "stale")
    refuse(path, dict(CHECK, result="interrupted"), "result")
    refuse(path, dict(CHECK, result="passed", scope=""), "scope")
    refuse(path, dict(CHECK, type="review"), "verify")
    assert replay(path)["active_build"] == BUILD


def test_rehearsal_offers_one_exact_assignment_per_role_without_certifying_a_draft():
    path = "tests/fixtures/work/recovery-simulation.jsonl"
    focus = ("--unit", "F.x11.18", "--actor", "Quinn")
    field = "M047/F.x11.19/field/together"
    locate = "M047/F.x11.18/locate/degree"
    split = "M047/F.x11.18/splitting/irreducibles"
    assert replay(path, *focus)["next"] == [locate, field, split]
    for role, key in (("reviewer", locate), ("verifier", field), ("writer", split)):
        assert replay(path, *focus, "--role", role)["next"] == [key]
    tasks = replay(path, *focus)["work"]
    assert tasks[field]["head"]["revision"] == "sim-repair"
    assert tasks[field]["stale"][1]["result"] == "changes"
    assert tasks["M047/F.x11.19/closure/cubic"]["blocked_by"] == ["primitive"]
    report = work("coverage", path, "--edition", "F", "--unit", "F.x11.18",
                  "--part", "splitting-field")
    assert report["detail"]["status"] == "draft"
    assert report["release"]["completed"] == 0


def rehearsal(path, through):
    rows = (REPO / "tests/fixtures/work/recovery-simulation.jsonl").read_text().splitlines()
    events = {e["id"]: e for e in map(json.loads, rows)}
    path.write_text("\n".join(rows[:list(events).index(through) + 1]) + "\n")
    return events


def test_displaced_contributors_cannot_independently_review_the_winning_draft(tmp_path):
    path = tmp_path / "events"
    events = rehearsal(path, "long")
    will = dict(events["long"], id="will", actor="Will", issue=900, branch="codex/sim-will")
    cal_check = dict(events["pair-check"], id="cal-check", claim="long", actor="Cal", at=11)
    record(path, cal_check, will,
           dict(events["pair-check"], claim="will", actor="Will", at=12))
    assert replay(path)["displaced"]["long"] == [events["long"], cal_check]
    assert replay(path, "--role", "reviewer", "--actor", "Cal")["next"] == []
    refuse(path, dict(events["read"], actor="Cal"), "independent")
    record(path, events["read"])
    assert replay(path)["assigned"] == {"Fay": [events["pair"]["key"]]}


def test_displaced_writer_remains_ineligible_on_an_identical_submission(tmp_path):
    path = tmp_path / "events"
    winner = dict(AUTHOR, id="win", actor="Will", issue=900, branch="codex/sim-will")
    record(path, AUTHOR, SUBMIT, winner, dict(SUBMIT, id="same", actor="Will", claim="win"),
           BUILD, CHECK)
    assert replay(path)["displaced"]["write"] == [AUTHOR, SUBMIT]
    assert replay(path, "--actor", "Ada")["next"] == []
    refuse(path, dict(READ, actor="Ada"), "independent")


def test_displaced_checkpoint_blocks_new_builds_even_after_the_winner_finishes(tmp_path):
    path = tmp_path / "events"
    events = rehearsal(path, "pause")
    winner = dict(events["check-degree"], at=10, issue=900)
    record(path, winner, dict(events["degree-check"], at=12))
    report = replay(path, "--role", "verifier")
    assert report["displaced"]["long"] == [events["long"], events["pause"]]
    assert report["next"] == []
    assert report["active_build"] == events["long"]
    assert report["displaced_builds"]["long"]["checkpoint"] == events["pause"]
    record(path, dict(events["resume"], id="premature", at=13))
    assert replay(path)["conflicts"]["premature"] == "long"
    refuse(path, dict(events["recover"], at=14), "expired")
    refuse(path, dict(events["recover"], build_inactive=False), "inactive")
    assert replay(path)["active_build"] == events["long"]
    record(path, events["recover"], events["resume"])
    report = replay(path)
    assert report["displaced_builds"] == {}
    assert report["active_build"] == events["resume"]
    assert report["assigned"] == {"Eve": [events["pair"]["key"]]}


def test_late_writer_keeps_the_entire_displaced_review_and_repair_branch(tmp_path):
    path = tmp_path / "events"
    events = rehearsal(path, "degree-check")
    winner = dict(events["pair"], id="first", actor="Will", issue=900, branch="codex/sim-first")
    record(path, winner)
    report = replay(path, "--unit", "F.x11.18")
    key = winner["key"]
    assert report["work"][key]["claim"] == winner
    assert "head" not in report["work"][key]
    assert report["assigned"] == {"Will": [key]}
    chain = ["pair", "pair-head", "long", "pause", "recover", "resume", "pair-check",
             "read", "changes", "fix", "fix-head"]
    assert report["displaced"]["pair"] == [events[name] for name in chain]
    assert all(report["conflicts"][name] == "first" for name in chain)
    assert report["conflicts"]["too-early"] == "long"
    assert report["displaced_builds"] == {}
    assert report["work"][events["degree"]["key"]]["writer_briefed"] == events["degree-check"]
    record(path, dict(events["pair-head"], id="current", actor="Will", at=27,
                      claim="first", revision="sim-current"))
    assert replay(path)["next"] == [key]


def test_review_loses_independence_mid_claim_then_another_reader_can_take_it(tmp_path):
    path = tmp_path / "events"
    events = rehearsal(path, "long")
    key = events["pair"]["key"]
    record(path,
           dict(events["pair"], id="first", actor="Will", issue=900, branch="codex/sim-first"),
           dict(events["pair-head"], id="current", actor="Will", claim="first", at=7,
                revision="sim-current"),
           claim("vic", "Vic", "verifier", 8, "sim-current", key),
           dict(CHECK, id="checked", actor="Vic", claim="vic", at=9, revision="sim-current", key=key),
           claim("cal-read", "Cal", "reviewer", 9, "sim-current", key),
           dict(CHECK, id="old-check", actor="Cal", claim="long", at=11, revision="sim-draft", key=key))
    approval = dict(REVIEW, actor="Cal", claim="cal-read", at=12, revision="sim-current", key=key)
    refuse(path, approval, "independent")
    assert replay(path)["work"][key]["review_conflict"] == "cal-read"
    record(path, dict(type="withdraw", id="return", key=key, actor="Cal", claim="cal-read",
                      remaining="Find a reader without a prior briefing", at=13))
    assert replay(path, "--role", "reviewer", "--actor", "Cal")["next"] == []
    record(path, claim("fresh", "Rae", "reviewer", 14, "sim-current", key),
           dict(approval, actor="Rae", claim="fresh", at=15))
    assert replay(path)["work"][key]["independent_review"]["actor"] == "Rae"


def restore_field_child(path, through):
    events = rehearsal(path, through)
    winner = dict(events["inspect19"], id="inspect-first", actor="Will", issue=900,
                  branch="codex/sim-inspect-first")
    key = events["pair"]["key"]
    record(path, winner,
           dict(events["parts19"], id="restore", actor="Will", claim="inspect-first", at=27),
           claim("ed", "Ed", "writer", 28, "sim-draft", key),
           dict(events["pair-head"], id="restored", claim="ed", actor="Ed", at=29))
    return key


def test_restored_child_remembers_the_displaced_writer_before_it_existed(tmp_path):
    path = tmp_path / "events"
    key = restore_field_child(path, "pair-head")
    record(path, claim("vic", "Vic", "verifier", 30, "sim-draft", key),
           dict(CHECK, actor="Vic", claim="vic", at=31, revision="sim-draft", key=key))
    assert replay(path, "--role", "reviewer", "--actor", "Ada")["next"] == []
    refuse(path, claim("ada", "Ada", "reviewer", 32, "sim-draft", key), "independent")
    record(path, claim("fresh", "Rae", "reviewer", 33, "sim-draft", key))
    assert replay(path)["assigned"] == {"Rae": [key]}


def test_fresh_live_writer_has_priority_over_an_old_displaced_repair_slot(tmp_path):
    path = tmp_path / "events"
    key = restore_field_child(path, "degree-check")
    report = replay(path, "--role", "verifier")
    assert report["next"] == [key]
    assert report["work"][key]["head"]["id"] == "restored"
    assert report["displaced"]["inspect19"][-1]["id"] == "fix-head"
    assert report["displaced_builds"] == {}
    record(path, claim("vic", "Vic", "verifier", 30, "sim-draft", key))
    assert replay(path)["active_build"]["id"] == "vic"
    record(path, dict(CHECK, actor="Vic", claim="vic", at=31, revision="sim-draft", key=key))
    for actor in ("Ada", "Cal", "Eve", "Fay", "Ed", "Vic"):
        assert replay(path, "--role", "reviewer", "--actor", actor)["next"] == []
    assert replay(path, "--role", "reviewer", "--actor", "Rae")["next"] == [key]


def test_review_follows_shared_ids_across_a_split_and_a_displaced_submission(tmp_path):
    path = tmp_path / "events"
    events = rehearsal(path, "pair-check")
    key = events["pair"]["key"]
    other = events["degree"]["key"]
    writer = claim("copy", "Jo", "writer", 8, "sim-draft", other)
    duplicate = dict(events["pair-head"], id="copy-head", key=other, actor="Jo",
                     claim="copy", at=9)
    record(path, writer, duplicate)
    assert replay(path)["displaced"]["copy"] == [writer, duplicate]
    for actor in (" Jo ", "Pat"):
        assert replay(path, "--role", "reviewer", "--actor", actor)["next"] == []
        refuse(path, dict(events["read"], actor=actor), "independent")
    # Bo wrote a different proof on the other key.
    record(path, dict(events["read"], actor="Bo"))
    assert replay(path)["assigned"] == {"Bo": [key]}


def test_briefing_on_another_key_invalidates_an_assigned_review(tmp_path):
    path = tmp_path / "events"
    copy = claim("copy", "Jan", "writer", 2, key=OTHER)
    submit = dict(SUBMIT, id="copy-head", key=OTHER, claim="copy", actor="Jan", at=3)
    record(path, AUTHOR, SUBMIT, copy, submit, BUILD, CHECK, READ,
           claim("second-build", "Cy", "verifier", 6, key=OTHER))
    assert replay(path)["work"][FIELD]["review_conflict"] == "read"
    refuse(path, dict(REVIEW, at=7), "independent")
