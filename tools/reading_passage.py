"""Read the same marked passage for lesson assembly and revision checks."""


def passage(page, name, lesson=None):
    start, stop = f"<!-- reading:{name} -->", f"<!-- /reading:{name} -->"
    prefix = f"{lesson}: " if lesson else ""
    if page.count(start) != 1 or page.count(stop) != 1 or page.index(stop) < page.index(start):
        raise ValueError(f"{prefix}Missing or ambiguous passage {name}")
    fragment = page[page.index(start) + len(start):page.index(stop)]
    if not fragment.strip():
        raise ValueError(f"{prefix}Empty passage {name}")
    return fragment
