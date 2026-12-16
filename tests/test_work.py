"""Public work allocation commands on the commissioned catalogue."""
import json

from conftest import run_tool


def work(*args):
    result = run_tool("work.py", *args)
    assert result.returncode == 0, result.stderr
    return json.loads(result.stdout)


def test_reconstruct_commission_from_six_editions_and_pinned_catalogue():
    report = work("inventory", "--all")
    units = report["units"]
    assert len(units) == 4133
    assert report["counts"] == {"passage": 611, "exercise": 1846, "return": 1471,
                                "investigation": 205}
    assert {k: (v["pages"], v["starts"]) for k, v in report["editions"].items()} == {
        "S": (528, 0), "L": (496, 320), "R": (226, 168),
        "F": (236, 151), "A": (738, 1125), "B": (153, 82),
    }
    assert units["S.p037-039"]["assignment"] == "M013"
    assert units["L.p439-442"]["assignment"] == "M029"
    assert units["A.xVIII.1.24"]["assignment"] == "M055"
    assert units["A.xVIII.1.25"]["assignment"] == "M056"
    assert units["A.xIX.6.13"]["assignment"] == "M058"
    assert "R.x1.7" not in units
    assert units["M075.q03"]["task"] == "Recover the full profinite integers"
    assert "grp.actions.orbit-stabiliser-bijection" in units["G.actions.030"]["ids"]
    ids = [atom for u in units.values() if u["kind"] == "return" for atom in u["ids"]]
    assert len(ids) == len(set(ids)) == 17557


def test_changed_edition_keeps_original_starts_and_exposes_independent_deltas(tmp_path):
    snapshot = tmp_path / "edition.json"
    snapshot.write_text(json.dumps({
        "code": "R", "sha256": "a" * 64, "pages": 229,
        "starts": [{"unit": "R.x1.6", "page": 40, "y": 191.3},
                   {"unit": "R.x1.7", "page": 40, "y": 210}],
    }))
    report = work("inventory", "--compare", str(snapshot))
    delta = report["delta"]
    assert report["editions"]["R"]["starts"] == 168
    assert delta["changed_edition"] and delta["page_change"] == 3
    assert delta["added"] == [{"unit": "R.x1.7", "page": 40, "y": 210}]
    assert delta["moved"] == [{"unit": "R.x1.6", "before": [37, 191.3], "after": [40, 191.3]}]
    assert len(delta["missing"]) == 167
    assert delta["missing"][0]["unit"] == "R.x1.1"


CROSS = "M055/A.xVIII.1.24/survey/source"
PROOF = "M061/B.p047-050/survey/source"
ANSWER = "M037/R.x1.6/survey/source"
GROUP = "M083/G.actions.030/survey/return"


def test_offer_anchored_work_without_splitting_at_a_change_of_assignment():
    report = work("replay", "--sources", "ABR", "--limit", "4", "--unit", "A.p523-526",
                  "--unit", "A.xVIII.1.24", "--unit", "B.p047-050", "--unit", "R.x1.6",
                  "--unit", "G.actions.030")
    assert report["next"] == [CROSS, PROOF, ANSWER, GROUP]
    tasks = report["work"]
    assert tasks[CROSS]["page"] == 522 and tasks[CROSS]["through"] == 523
    assert tasks["M056/A.p523-526/survey/source"]["backlinks"] == [CROSS]
    assert "2.13" in tasks[PROOF]["task"]
    assert "7" in tasks[ANSWER]["task"]
    assert "grp.actions.orbit-stabiliser-bijection" in tasks[GROUP]["ids"]
    missing = work("replay", "--sources", "B", "--unit", "A.xVIII.1.24",
                   "--unit", "B.p047-050", "--unit", "M066.q01")
    assert missing["next"] == [PROOF, "M066/M066.q01/survey/investigation"]
    assert missing["work"][CROSS]["state"] == "missing-source"
    assert missing["counts"] == {"open": 2, "missing-source": 1}


def claim(event_id, actor, key, at, issue, *ids):
    return dict(type="claim", id=event_id, actor=actor, key=key, at=at, issue=issue,
                role="writer", branch=f"codex/{actor}", revision="ca3c72a9",
                ids=list(ids), overlap="Inspected the issue and active branches")


def record(path, event, sources="ABR"):
    return work("record", str(path), json.dumps(event), "--sources", sources)


def test_claims_reconcile_by_time_then_issue_and_replay_after_interruption(tmp_path):
    journal = tmp_path / "work.jsonl"
    first = claim("a", "Ada", CROSS, 10, 300, "exact.functor")
    second = claim("b", "Ben", CROSS, 10, 299, "exact.functor")
    later = claim("c", "Cai", CROSS, 11, 298, "exact.functor")
    record(journal, first)
    record(journal, second)
    lost = record(journal, later)
    assert lost["conflicts"] == {"a": "b", "c": "b"}
    assert lost["next"][0] == PROOF
    resume = claim("d", "Ada", PROOF, 12, 300, "hausdorff.quotient")
    record(journal, resume)
    assert record(journal, resume) == work("replay", str(journal), "--sources", "ABR")
    report = work("replay", str(journal), "--unit", "A.xVIII.1.24", "--unit", "B.p047-050")
    assert report["work"][CROSS]["claim"] == second
    assert report["work"][PROOF]["claim"] == resume
    assert report["next"] == []


def test_split_retains_whole_and_exact_remaining_work_after_finish(tmp_path):
    path = tmp_path / "events"
    record(path, claim("a", "Ada", ANSWER, 1, 200, "ring.exercise"))
    proof = dict(demand="left-identity", route="direct", task="Derive the right identity")
    pairing = dict(demand="answer-7", route="source", task="Reconcile the blue answer with 6")
    split = dict(id="s", type="split", at=2, actor="Ada", key=ANSWER, claim="a",
                 parts=[proof, pairing])
    record(path, split)
    direct = "M037/R.x1.6/left-identity/direct"
    pair = "M037/R.x1.6/answer-7/source"
    record(path, claim("b", "Ben", direct, 3, 205, "ring.unique-left"))
    record(path, dict(id="f", type="finish", at=4, actor="Ben", key=direct, claim="b",
                      evidence="Simulation only, checked disposition on issue 205"))
    report = work("replay", str(path), "--sources", "R", "--unit", "R.x1.6")
    assert report["next"] == [pair]
    tasks = report["work"]
    assert tasks[ANSWER]["parts"] == [direct, pair]
    assert tasks[direct]["state"] == "finished"
    assert tasks[pair]["task"] == pairing["task"] and tasks[pair]["parent"] == ANSWER
    assert "7" in tasks[ANSWER]["task"]
    duplicate = claim("c", "Ada", direct, 5, 200, "ring.unique-left")
    assert record(path, duplicate)["conflicts"]["c"] == "b"


def test_expired_checkpoint_needs_both_inactivity_checks_and_survives_recovery(tmp_path):
    path = tmp_path / "events"
    old = claim("a", "Ada", CROSS, 1, 200, "exact.functor")
    record(path, old)
    handoff = dict(type="checkpoint", at=2, id="cp", actor="Ada", key=CROSS, claim="a",
                   expires=4, remaining="Compare the nonzero morphism test on p. 523",
                   revision="abcde345")
    record(path, handoff)
    assert record(path, claim("b", "Ben", CROSS, 50, 201, "exact.functor"))["conflicts"]["b"] == "a"
    recovery = dict(type="recover", at=51, id="rec", actor="Steward", key=CROSS, claim="a",
                    checkpoint="cp", checks="Rechecked the tracker and codex/Ada",
                    claims_inactive=True, branch_inactive=True)
    for field in ("claims_inactive", "branch_inactive"):
        result = run_tool("work.py", "record", str(path), json.dumps(dict(recovery, **{field: False})))
        assert result.returncode and "inactive" in result.stderr
    record(path, recovery)
    record(path, claim("c", "Ben", CROSS, 55, 201, "exact.functor"))
    task = work("replay", str(path), "--unit", "A.xVIII.1.24")["work"][CROSS]
    assert task["claim"]["id"] == "c"
    assert task["checkpoints"] == [handoff]
    assert task["recoveries"][0]["former_claim"] == old


def test_existing_group_ownership_excludes_batch_and_overlapping_inquiry(tmp_path):
    path = tmp_path / "events"
    old = "grp.actions.orbit-stabiliser-bijection"
    hold = dict(type="hold", actor="Steward", id="old", at=1, ids=[old], issue=120,
                reason="Simulation of an existing group assignment")
    record(path, hold)
    report = work("replay", str(path), "--unit", "G.actions.030", "--unit", "G.actions.031")
    assert report["next"] == ["M083/G.actions.031/survey/return"]
    assert report["work"][GROUP]["blocked_by"] == ["old"]
    assert len(report["work"][GROUP]["ids"]) == 12
    inquiry = "M066/M066.q01/survey/investigation"
    result = record(path, claim("a", "Ada", inquiry, 2, 222, old))
    assert result["conflicts"]["a"] == "old"
    assert inquiry not in work("replay", str(path))["next"]
    focused = work("replay", str(path), "--unit", "M066.q01")
    assert focused["work"][inquiry]["blocked_by"] == ["old"]
    assert focused["work"][inquiry]["state"] == "blocked"
    assert focused["next"] == []
    retry = claim("d", "Dan", inquiry, 3, 224, "other")
    assert record(path, retry)["conflicts"]["d"] == "old"
    assert record(path, claim("b", "Ben", GROUP, 3, 223, "another"))["conflicts"]["b"] == "old"
    record(path, dict(type="release", id="rel", actor="Steward", at=4, hold="old",
                      evidence="Simulation of a checked successor"))
    assert work("replay", str(path), "--unit", "G.actions.030")["next"] == [GROUP]
    assert work("replay", str(path), "--unit", "M066.q01")["next"] == [inquiry]


def test_new_catalogue_does_not_renumber_the_original_batches(tmp_path):
    cluster = tmp_path / "actions"
    cluster.mkdir()
    (cluster / "grp.actions.a-new-atom.yaml").touch()
    (cluster / "grp.actions.orbit.yaml").touch()
    (tmp_path / "categories").mkdir()
    (tmp_path / "categories" / "cat.foo.yaml").touch()
    report = work("inventory", "--all", "--catalogue", str(tmp_path))
    assert "categories" not in report["group_delta"]
    assert report["units"]["G.actions.030"]["ids"][0] == "grp.actions.orbit"
    delta = report["group_delta"]["actions"]
    assert delta["added"] == ["grp.actions.a-new-atom"]
    assert "grp.actions.orbit-stabiliser-bijection" in delta["missing"]
    assert "grp.actions.orbit" not in delta["missing"]


def test_missing_or_damaged_history_and_lost_access_fail_closed(tmp_path):
    path = tmp_path / "events"
    assert run_tool("work.py", "replay", str(path)).returncode != 0
    event = claim("a", "Ada", CROSS, 1, 200, "exact.functor")
    denied = run_tool("work.py", "record", str(path), json.dumps(event), "--sources", "B")
    assert denied.returncode and "missing source A" in denied.stderr
    before = record(path, event)
    collision = run_tool("work.py", "record", str(path), json.dumps(dict(event, actor="Ben")))
    assert collision.returncode and "reused event ID" in collision.stderr
    assert work("replay", str(path), "--sources", "ABR") == before
    path.write_text('{"id":"interrupted"')
    assert run_tool("work.py", "record", str(path), json.dumps(event)).returncode != 0


def test_group_split_cannot_lose_an_id_or_block_a_disjoint_residual(tmp_path):
    path = tmp_path / "events"
    old = "grp.actions.orbit-stabiliser-bijection"
    others = [i for i in work("replay", "--unit", "G.actions.030")["work"][GROUP]["ids"] if i != old]
    record(path, claim("a", "Ada", GROUP, 1, 200, "group.return"))
    one = dict(demand="cosets", route="return", task="Trace the bijection", ids=[old])
    rest = dict(demand="others", route="return", task="Assess other occurrences", ids=others)
    split = dict(id="s", type="split", at=2, actor="Ada", key=GROUP, claim="a", parts=[one])
    rejected = run_tool("work.py", "record", str(path), json.dumps(split))
    assert rejected.returncode and "partition" in rejected.stderr
    record(path, dict(split, parts=[one, rest]))
    record(path, claim("b", "Ben", "M083/G.actions.030/cosets/return", 3, 205, old))
    report = work("replay", str(path), "--unit", "G.actions.030")
    assert report["next"] == ["M083/G.actions.030/others/return"]
    assert report["work"][report["next"][0]]["ids"] == others


def test_inventory_exposes_confirmed_extents_and_continuation_backlinks():
    units = work("inventory", "--all")["units"]
    assert units["B.x3.14"]["through"] == 74
    assert units["B.x3.14"]["passage"] == "B.p071-074"
    assert units["A.p523-526"]["continuations"] == ["A.xVIII.1.24"]
    assert units["A.xVIII.1.24"]["passage"] == "A.p522-522"


def test_concurrent_processes_can_find_their_own_assignments_after_restart(tmp_path):
    from concurrent.futures import ThreadPoolExecutor

    path = tmp_path / "events"
    events = [claim("a", "Ada", CROSS, 1, 200, "exact.functor"),
              claim("b", "Ben", PROOF, 1, 201, "hausdorff.quotient")]
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(lambda event: record(path, event), events))
    assert work("replay", str(path))["assigned"] == {"Ada": [CROSS], "Ben": [PROOF]}


def test_late_overlap_stops_a_claimed_disposition_without_erasing_the_owner(tmp_path):
    path = tmp_path / "events"
    old = "grp.actions.orbit-stabiliser-bijection"
    record(path, claim("a", "Ada", GROUP, 1, 200, "group.return"))
    record(path, dict(type="hold", actor="Steward", id="old", at=2, ids=[old], issue=120,
                      reason="Discovered earlier ownership"))
    finish = dict(type="finish", actor="Ada", id="f", at=3, claim="a", key=GROUP,
                  evidence="Test disposition")
    result = run_tool("work.py", "record", str(path), json.dumps(finish))
    assert result.returncode and "old" in result.stderr
    report = work("replay", str(path), "--unit", "G.actions.030")
    assert report["assigned"] == {"Ada": [GROUP]}
    assert report["work"][GROUP]["blocked_by"] == ["old"]


def test_late_winner_preserves_the_displaced_checkpoint_without_adopting_it(tmp_path):
    path = tmp_path / "events"
    first = claim("ada-1", "Ada", CROSS, 2, 902, "sim.faithful")
    winner = claim("ben-1", "Ben", CROSS, 2, 901, "sim.faithful")
    stop = dict(type="checkpoint", id="stop", actor="Ada", at=4, claim="ada-1", key=CROSS,
                remaining="Check both directions on page 523", revision="ca3c72a9", expires=8)
    record(path, first)
    record(path, stop)
    report = record(path, winner)
    assert report["assigned"] == {"Ben": [CROSS]}
    assert report["conflicts"] == {"ada-1": "ben-1", "stop": "ben-1"}
    assert report["displaced"] == {"ada-1": [first, stop]}
    focused = work("replay", str(path), "--unit", "A.xVIII.1.24")
    assert focused["work"][CROSS]["claim"] == winner
    assert "checkpoints" not in focused["work"][CROSS]
    for wrong in (dict(actor="Mallory"), dict(claim="imaginary"), dict(key=PROOF)):
        fake = dict(stop, id="fake", **wrong)
        result = run_tool("work.py", "record", str(path), json.dumps(fake))
        assert result.returncode
    assert work("replay", str(path), "--sources", "ABR") == report


def test_displaced_split_keeps_child_work_out_of_the_winners_active_tasks(tmp_path):
    path = tmp_path / "events"
    first = claim("a", "Ada", ANSWER, 1, 202, "ring.exercise")
    winner = claim("b", "Ben", ANSWER, 1, 201, "ring.exercise")
    parts = [dict(demand="identity", route="direct", task="Derive the right identity"),
             dict(demand="pairing", route="source", task="Check the pairing")]
    split = dict(type="split", id="s", actor="Ada", at=2, claim="a", key=ANSWER, parts=parts)
    child = claim("c", "Cy", "M037/R.x1.6/identity/direct", 3, 203, "ring.identity")
    finish = dict(type="finish", id="done", actor="Cy", at=4, claim="c", key=child["key"],
                  evidence="Simulation only")
    for event in (first, split, child, finish, winner):
        record(path, event)
    focused = work("replay", str(path), "--unit", "R.x1.6")
    assert focused["displaced"] == {"a": [first, split, child, finish]}
    assert focused["conflicts"] == {"a": "b", "s": "b", "c": "b", "done": "b"}
    assert list(focused["work"]) == [ANSWER]
    assert focused["work"][ANSWER]["claim"] == winner


def test_overlapping_inquiry_stays_blocked_while_another_author_owns_the_atom(tmp_path):
    path = tmp_path / "events"
    inquiry = "M066/M066.q01/survey/investigation"
    atom = "grp.actions.orbit-stabiliser-bijection"
    record(path, claim("ben-1", "Ben", CROSS, 1, 901, atom))
    report = record(path, claim("ada-1", "Ada", inquiry, 2, 902, atom))
    assert report["conflicts"]["ada-1"] == "ben-1"
    focused = work("replay", str(path), "--unit", "M066.q01")
    assert focused["next"] == []
    assert focused["work"][inquiry]["blocked_by"] == ["ben-1"]
    retry = claim("d", "Dan", inquiry, 3, 905, "other")
    assert record(path, retry)["conflicts"]["d"] == "ben-1"
    record(path, dict(type="checkpoint", at=4, id="cp", actor="Ben", key=CROSS, claim="ben-1",
                      expires=6, remaining="Compare the nonzero morphism test", revision="abcde345"))
    record(path, dict(type="recover", at=7, id="rec", actor="Steward", key=CROSS, claim="ben-1",
                      checkpoint="cp", checks="Rechecked the tracker and codex/Ben",
                      claims_inactive=True, branch_inactive=True))
    assert work("replay", str(path), "--unit", "M066.q01")["next"] == [inquiry]


def test_late_parent_winner_preserves_both_competing_child_claims(tmp_path):
    path = tmp_path / "events"
    first = claim("ben-2", "Ben", ANSWER, 12, 904, "sim.identity")
    prior = claim("prior-author", "Dee", ANSWER, 12, 888, "sim.identity")
    parts = [dict(demand="identity", route="direct", task="Derive the right identity"),
             dict(demand="pairing", route="source", task="Check the pairing")]
    split = dict(type="split", id="parts", actor="Ben", at=13, claim="ben-2", key=ANSWER,
                 parts=parts)
    child = claim("ben-3", "Ben", "M037/R.x1.6/identity/direct", 14, 904, "sim.identity.direct")
    competitor = claim("other-child", "Dan", child["key"], 14, 905, "sim.identity.direct")
    finish = dict(type="finish", id="done", actor="Ben", at=15, claim="ben-3",
                  key=child["key"], evidence="Simulation only")
    for event in (first, split, child, competitor, finish):
        record(path, event)
    assert work("replay", str(path))["conflicts"]["other-child"] == "ben-3"
    report = record(path, prior)
    assert report["assigned"] == {"Dee": [ANSWER]}
    assert report["displaced"] == {"ben-2": [first, split, child, competitor, finish]}
    wrong = dict(finish, id="mismatch", claim="other-child")
    assert run_tool("work.py", "record", str(path), json.dumps(wrong)).returncode
    dan = dict(finish, id="dan-finish", actor="Dan", claim="other-child", at=16)
    record(path, dan)
    focused = work("replay", str(path), "--unit", "R.x1.6")
    assert focused["displaced"]["ben-2"][-1] == dan
    assert list(focused["work"]) == [ANSWER]
    assert focused["work"][ANSWER]["claim"] == prior


def test_ambiguous_journal_fields_fail_without_rewriting_history(tmp_path):
    path = tmp_path / "events"
    event = claim("a", "Ada", CROSS, 1, 200, "exact.functor")
    record(path, event)
    other = claim("b", "Ben", PROOF, 2, 201, "hausdorff.quotient")
    ambiguous = '{"actor":"Cal",' + json.dumps(other)[1:]
    saved = path.read_bytes()
    rejected = run_tool("work.py", "record", str(path), ambiguous, "--sources", "B")
    assert rejected.returncode and "duplicate" in rejected.stderr
    assert path.read_bytes() == saved
    path.write_text(ambiguous + "\n")
    damaged = path.read_bytes()
    assert run_tool("work.py", "replay", str(path)).returncode
    assert run_tool("work.py", "record", str(path), json.dumps(event), "--sources", "A").returncode
    assert path.read_bytes() == damaged


def test_journal_retries_allow_key_reordering_but_preserve_value_types(tmp_path):
    path = tmp_path / "events"
    event = claim("a", "Ada", CROSS, 1, 200, "exact.functor")
    before = record(path, event)
    assert record(path, dict(reversed(event.items()))) == before
    saved = path.read_bytes()
    for changed in (True, 1.0):
        retry = run_tool("work.py", "record", str(path), json.dumps(dict(event, at=changed)))
        assert retry.returncode and "reused event ID" in retry.stderr
        assert path.read_bytes() == saved
