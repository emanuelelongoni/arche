# Factorisation and chains of principal ideals

Original drafts for #456. Run each command from the Lean project.

    lake env lean Arche/Lessons/Rings/FactorChains.lean
    lake env lean Arche/Lessons/Rings/CommonGCD.lean
    lake env lean Arche/Lessons/Rings/SquareTower.lean

FactorChains uses the directed union and its principal generator. The descent argument chooses a failing factor and iterates that choice, then uses the gcd criterion for uniqueness. The reverse chain argument minimises factor count among nonzero generators. CommonGCD counts multiplicities in absolute values and constructs a sequence avoiding every previously used prime in the sparse case. SquareTower uses zero-based indices. A relation in the ideal vanishes at all sufficiently late substitutions. Evaluation recovers each original polynomial class at those stages.
