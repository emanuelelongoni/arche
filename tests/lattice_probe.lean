import Arche

open Arche.OneProbe

variable {P G H : Type*} [Group P] [Group G] [Group H]
  (p : P →* G) (q : P →* H)

-- Keep all pairs of homomorphisms. Both lifts and rivals must descend.
example (h : Test (Multiplicative ℤ × Multiplicative ℤ) p q)
    (a : Multiplicative ℤ →* G) (b : Multiplicative ℤ →* H) :
    ∃! u : Multiplicative ℤ →* P, p.comp u = a ∧ q.comp u = b :=
  firstAxis p q h a b

example : (∀ (S : Type) [Group S], Test S p q) ↔
    Test (Multiplicative ℤ × Multiplicative ℤ) p q := latticeIff p q

example (S : Type*) [Group S] (h : Test (Multiplicative ℤ × Multiplicative ℤ) p q) :
    Test S p q := allSources p q (firstAxis p q h) S

/-- info: 'Arche.OneProbe.firstAxis' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Arche.OneProbe.firstAxis
/-- info: 'Arche.OneProbe.latticeIff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.OneProbe.latticeIff
