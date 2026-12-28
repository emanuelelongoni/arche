"""Two checks that a program can make for chemistry, tried on small cases.

1. A structure problem has one answer: list every molecule with the formula, keep those that fit the clues.
2. A mechanism keeps its accounts: arrows move pairs of electrons, and every atom stays within its valence.

Run: python3 docs/proposals/chemistry/trials/keys_and_arrows.py   (needs rdkit)
"""
import itertools

from rdkit import Chem, RDLogger

RDLogger.DisableLog("rdApp.*")
VALENCE = {"C": 4, "N": 3, "O": 2}


def isomers(heavy, hydrogens):
    """All connected molecules with these heavy atoms, usual valences, no charges, as canonical SMILES."""
    n, found = len(heavy), set()
    pairs = list(itertools.combinations(range(n), 2))
    need = sum(VALENCE[a] for a in heavy) - hydrogens
    assert need % 2 == 0, "odd number of electrons"

    def fill(k, left, free, bonds):
        if left == 0:
            mol = Chem.RWMol()
            for a in heavy:
                mol.AddAtom(Chem.Atom(a))
            for i, j, order in bonds:
                mol.AddBond(i, j, Chem.BondType.values[order])
            mol = mol.GetMol()
            if len(Chem.GetMolFrags(mol)) == 1:
                Chem.SanitizeMol(mol)
                found.add(Chem.MolToSmiles(mol))
            return
        if k == len(pairs):
            return
        i, j = pairs[k]
        for order in range(min(3, left, free[i], free[j]) + 1):
            f = list(free)
            f[i] -= order
            f[j] -= order
            fill(k + 1, left - order, f, bonds + ([(i, j, order)] if order else []))

    fill(0, need // 2, [VALENCE[a] for a in heavy], [])
    return sorted(found)


def carbon_signals(smiles):
    mol = Chem.MolFromSmiles(smiles)
    rank = list(Chem.CanonicalRankAtoms(mol, breakTies=False))
    return len({rank[a.GetIdx()] for a in mol.GetAtoms() if a.GetSymbol() == "C"})


def has(smiles, pattern):
    return Chem.MolFromSmiles(smiles).HasSubstructMatch(Chem.MolFromSmarts(pattern))


ELECTRONS = {"H": 1, "C": 4, "N": 5, "O": 6, "Br": 7, "Cl": 7}


def push(atoms, bonds, lone, arrows):
    """An arrow is (from, to): each end is ('lone', a) or ('bond', a, b). One arrow moves one pair."""
    bonds, lone = {tuple(sorted(k)): v for k, v in bonds.items()}, dict(lone)

    def shift(end, by):
        if end[0] == "lone":
            lone[end[1]] = lone.get(end[1], 0) + by
            assert lone[end[1]] >= 0, f"no lone pair on {atoms[end[1]]}"
        else:
            key = tuple(sorted(end[1:]))
            bonds[key] = bonds.get(key, 0) + by
            assert bonds[key] >= 0, "no bond to take the pair from"

    for a, b in arrows:
        shift(a, -1)
        shift(b, +1)
    charge = {}
    for a, s in atoms.items():
        order = sum(v for k, v in bonds.items() if a in k)
        pairs = order + lone.get(a, 0)
        room = 1 if s == "H" else 4
        assert pairs <= room, f"{s}{a} has {2 * pairs} electrons round it, room for {2 * room}"
        charge[a] = ELECTRONS[s] - 2 * lone.get(a, 0) - order
    return {k: v for k, v in bonds.items() if v}, {a: c for a, c in charge.items() if c}


if __name__ == "__main__":
    for name, heavy, h in [("C4H10", "CCCC", 10), ("C5H12", "CCCCC", 12), ("C3H6O", "CCCO", 6), ("C4H8O", "CCCCO", 8)]:
        print(name, len(isomers(heavy, h)), "constitutions")
    kept = isomers("CCCCO", 8)
    print("C4H8O with C=O:", [s for s in kept if has(s, "[#6]=O")])
    print("  and three kinds of carbon:", [s for s in kept if has(s, "[#6]=O") and carbon_signals(s) == 3])
    print("  and no hydrogen on that carbon: ", [s for s in kept if has(s, "[#6H0]=O") and carbon_signals(s) < 5])
    # hydroxide and bromomethane
    atoms = {1: "O", 2: "H", 3: "C", 4: "H", 5: "H", 6: "H", 7: "Br"}
    bonds = {(1, 2): 1, (3, 4): 1, (3, 5): 1, (3, 6): 1, (3, 7): 1}
    lone = {1: 3, 7: 3}
    attack, leave = (("lone", 1), ("bond", 1, 3)), (("bond", 3, 7), ("lone", 7))
    print("substitution:", push(atoms, bonds, lone, [attack, leave]))
    try:
        push(atoms, bonds, lone, [attack])
    except AssertionError as fault:
        print("one arrow forgotten, refused:", fault)
