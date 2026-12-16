"""M090 public catalogue routes from inherited claims to new practice."""
import yaml

from conftest import REPO, run_tool


def read(key):
    return yaml.safe_load((REPO / 'library/atoms/labels' / f'{key}.yaml').read_text())


def needs(record, capability=None):
    return {entry['atom'] for entry in record['requires']
            if not capability or capability == entry['capability']}


def test_the_two_marks_refute_different_claims_without_a_minimality_gate():
    report = run_tool("validate_atoms.py", "--report")
    assert report.returncode == 0, report.stderr + report.stdout
    assert '| labels |' in report.stdout
    rivals = read('grp.labels.rivals')
    move = read('grp.labels.move')
    assert rivals['refutes'] == 'grp.zoo.false-abelian-one-subgroup-per-divisor'
    assert move['refutes'] == 'grp.zoo.false-subgroups-of-abelian-groups-are-characteristic'
    solution = read('x.grp.labels.ink.solution')
    assert {rivals['id'], move['id'], 'grp.labels.dial'} <= needs(solution, 'apply')
    assert 'tech.search-the-small-groups-first' in {s.get('technique') for s in solution['steps']}
    for item in (rivals, move, solution):
        assert needs(item).isdisjoint({'grp.cosets.lagrange', 'grp.labels.bound'})


def test_small_orders_have_a_separate_route_and_direct_entry():
    bound = read('grp.labels.bound.proof')
    assert bound['proves'] == 'grp.labels.bound'
    assert 'grp.cosets.lagrange' in needs(bound, 'apply')
    assert 'x.grp.labels.ink.solution' not in needs(bound)
    for key in ('grp.labels.bound', 'grp.labels.bound.proof',
                'x.grp.labels.minimum', 'x.grp.labels.minimum.solution'):
        required = needs(read(key))
        assert {'grp.foundations.subgroup', 'grp.foundations.order-of-group',
                'grp.homs.characteristic-subgroup', 'grp.homs.kinds-of-homomorphism'} <= required
    solution = read('x.grp.labels.minimum.solution')
    assert {'grp.labels.bound', 'grp.labels.rivals', 'grp.labels.move'} <= needs(solution, 'apply')
    assert 'grp.cosets.lagrange' in needs(read('x.grp.labels.minimum')['task']['hints'][1])


def test_larger_panel_keeps_the_two_directions_of_the_square():
    for key in ('x.grp.labels.extension', 'x.grp.labels.extension.solution'):
        assert {'grp.products.direct-product', 'grp.zoo.cn', 'grp.homs.homomorphism',
                'grp.homs.kinds-of-homomorphism'} <= needs(read(key))
        assert 'x.grp.labels.ink.solution' not in needs(read(key))
    for name in ('ink', 'minimum', 'extension'):
        key = 'x.grp.labels.' + name
        assert read(key + '.solution')['solves'] == key
        a, b = read(key)['task']['hints']
        assert needs(a) and needs(b)
