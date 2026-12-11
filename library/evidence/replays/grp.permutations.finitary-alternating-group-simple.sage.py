"""Finite-carrier checks for the exhaustion argument, including a noninitial carrier."""
from sage.all import AlternatingGroup, SymmetricGroup

ambient = SymmetricGroup(8)
for carrier in [(2, 4, 6, 8), (1, 2, 4, 6, 8), (1, 2, 3, 4, 6, 8)]:
    degree = len(carrier)
    finite_stage = AlternatingGroup(degree)
    ambient_elements = []
    for element in finite_stage:
        images = list(range(1, 9))
        for index, point in enumerate(carrier, start=1):
            images[point - 1] = carrier[element(index) - 1]
        extension = ambient(images)
        assert extension.sign() == element.sign()
        assert all(extension(point) == point for point in set(range(1, 9)) - set(carrier))
        ambient_elements.append(extension)

    assert len(set(ambient_elements)) == finite_stage.order()
    stage_image = ambient.subgroup(ambient_elements)
    witness = ambient([(2, 4), (6, 8)])
    conjugates = {g * witness * g.inverse() for g in ambient_elements}
    closure = ambient.subgroup(list(conjugates))
    expected = 4 if degree == 4 else stage_image.order()
    assert closure.order() == expected
    print(f"degree {degree}: {len(ambient_elements)} even extensions, normal closure order {expected}")

cycles = [ambient([(1, 2, third)]) for third in range(3, 9)]
assert len(set(cycles)) == 6 and all(cycle.sign() == 1 for cycle in cycles)
print("six choices for the third point give six distinct even permutations")
