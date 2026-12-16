"""Public M073 draft targets, direct entry and assumptions."""

import yaml

from conftest import REPO


def atom(slug):
    return yaml.safe_load((REPO / "library/atoms/top-weights" / (slug + ".yaml")).read_text())


def needs(item):
    return {entry["atom"]: entry["capability"] for entry in item["requires"] if entry["reason"]}


def test_only_the_partition_needs_a_positive_score_at_every_point():
    for slug in ("sum", "normalise"):
        key = "top.weights." + slug
        claim, proof = atom(key), atom(key + ".proof")
        assert proof["proves"] == key
        for record in (claim, proof):
            deps = needs(record)
            assert {"top.weights.finite", "top.family.line", "top.limits.continuity"} <= deps.keys()
            assert ("top.weights.partition" in deps) == (slug == "normalise")
            assert "top.sep.regions" not in deps
            assert "top.weights.point" not in deps
        if slug == "normalise":
            assert needs(proof)["top.weights.sum.proof"] == "apply"
            assert needs(proof)["top.weights.positive.proof"] == "apply"


def test_each_question_can_be_attempted_without_assuming_the_answer():
    for name, local in (('lamps', 'lamps'), ('sum', 'finite'), ('line', 'track'), ('cores', 'refinement')):
        slug = 'x.top.weights.' + name
        question, answer = atom(slug), atom(slug + '.solution')
        assert answer['solves'] == slug
        for item in (question, *question['task']['hints'], answer):
            links = needs(item)
            assert 'top.weights.' + local in links
            assert 'top.limits.continuity' in links
            assert 'grp.actions.orbit-counting' not in links
            if item is not answer:
                assert not any(key.endswith(('.proof', '.solution', '.witness')) for key in links)
            if name != 'cores':
                assert 'top.sep.regions' not in links


def test_the_two_proposed_criteria_never_become_gates():
    for failure, task in (('point', 'lamps'), ('edge', 'line')):
        key = 'top.weights.' + failure
        witness = atom(key + '.witness')
        assert witness['refutes'] == key
        answer = atom('x.top.weights.' + task + '.solution')
        assert needs(answer)[witness['id']] == 'apply'
        for record in (witness, answer):
            assert key not in needs(record)


def test_build_weights_on_a_refinement_without_assuming_paracompactness():
    for key in ('cores', 'cores.proof'):
        deps = needs(atom('top.weights.' + key))
        assert {'top.sep.regions', 'top.weights.partition', 'top.weights.refinement'} <= deps.keys()
    build = needs(atom('top.weights.cores.proof'))
    assert build['top.tube.choice'] == 'apply'
    assert build['top.weights.normalise.proof'] == 'apply'
    edge = needs(atom('top.weights.buffer.proof'))
    assert edge['top.sep.normal.proof'] == edge['top.dyadic.separator.proof'] == 'apply'


def test_the_blend_uses_the_two_scores_divided_by_their_common_total():
    statement = needs(atom("top.weights.blend"))
    assert statement["top.weights.track"] == "read"
    assert statement["top.weights.share"] == "read"
    for key in ("top.weights.blend.proof", "x.top.weights.line.solution"):
        assert needs(atom(key))["top.weights.share"] == "apply"


def test_the_boundary_of_the_score_is_a_separate_failure():
    witness = atom("top.weights.edge.witness")
    assert witness["object"] == "top.weights.track"
    assert needs(witness)["top.weights.real-order"] == "apply"
    assert needs(atom("x.top.weights.line.solution"))["top.weights.blend.proof"] == "apply"
