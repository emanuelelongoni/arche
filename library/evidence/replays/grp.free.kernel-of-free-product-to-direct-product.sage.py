"""Finite checks for grp.free.kernel-of-free-product-to-direct-product."""
from sage.all import libgap as gap
from sage.version import version

print("Sage", version)
print("GAP", gap.eval("GAPInfo.Version"))
C = gap.CyclicGroup
groups = {"C2": C(2), "C3": C(3), "C4": C(4),
          "V4": gap.DirectProduct(C(2), C(2)), "S3": gap.SymmetricGroup(3)}


def check(left, right):
    g, h = groups[left], groups[right]
    direct = gap.DirectProduct(g, h)
    maps = [gap.IsomorphismFpGroup(t) for t in (g, h)]
    free = gap.FreeProduct(*(f.Image() for f in maps))
    gens, images, letters = [], [], []
    for i, (t, f) in enumerate(zip((g, h), maps), 1):
        into_free = free.Embedding(i)
        into_direct = direct.Embedding(i)
        xs = [x for x in t.Elements() if x != t.One()]
        part = [into_free.Image(f.Image(x)) for x in xs]
        letters.append(part)
        gens.extend(part)
        images.extend(into_direct.Image(x) for x in xs)
    pi = gap.GroupHomomorphismByImages(free, direct, gens, images)
    assert pi.IsSurjective()
    cs = [x*y*x**-1*y**-1 for x in letters[0] for y in letters[1]]
    assert all(pi.Image(c) == direct.One() for c in cs)
    n = free.Subgroup(cs)
    index = len(gap.CosetTable(free, n)[0])
    assert index == int(g.Size()) * int(h.Size())
    rank = (int(g.Size()) - 1) * (int(h.Size()) - 1)
    assert list(n.AbelianInvariants()) == [0] * rank
    p = gap.PresentationSubgroup(free, n)
    gap.eval("function(p) TzOptions(p).printLevel := 0; end")(p)
    gap.TzGo(p)
    fp = gap.FpGroupPresentation(p)
    assert len(fp.GeneratorsOfGroup()) == rank and len(fp.RelatorsOfFpGroup()) == 0
    print(f"{left} * {right}: onto, {len(cs)} commutators killed, index {index}, "
          f"{rank} zero invariants, {rank} generators and no relators")


for pair in [("C2", "C2"), ("C2", "C3"), ("C3", "C3"), ("C2", "C4"),
             ("C2", "V4"), ("C2", "S3"), ("C3", "S3"), ("C4", "C3")]:
    check(*pair)
