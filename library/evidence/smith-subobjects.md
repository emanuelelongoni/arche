# Factorisations, subobjects and images, written for Smith's Introducing Category Theory

The index of Peter Smith's *Introducing Category Theory* lists places whose
mathematics the library held only for sets or groups, or not at all. The atoms
below close some of them. They are Archē's own work for the tickets named here,
in our own words. Each new atom gives this page as its source. Pages are
physical PDF pages of the edition coded `S`. The printed number is 18 lower.

## An epic arrow followed by a monic one

Ticket #482.

| Unit | PDF | Atoms |
| --- | --- | --- |
| `S.d37` | 96 | [Definition](../atoms/cat-factor/cat.factor.epi-mono.yaml) |
| `S.t26` | 96–97 | [Every function factors through its image](../atoms/cat-factor/cat.factor.through-image.yaml), part 1 |
| `S.t27` | 97 | [In one way, up to a bijection](../atoms/cat-factor/cat.factor.sets-unique.yaml), [problem](../atoms/cat-factor/x.cat.factor.sets.yaml), part (a) |
| `S.n9.4.no-factorisation` | 97 | [An arrow without a factorisation](../atoms/cat-factor/cat.factor.always-exists.witness.yaml), against [the claim that there always is one](../atoms/cat-factor/cat.factor.always-exists.yaml) |
| `S.n9.4.nat-int` | 97 | [The natural numbers in the integers](../atoms/cat-factor/cat.factor.same-middle.witness.yaml), against [the claim that the middle object is determined](../atoms/cat-factor/cat.factor.same-middle.yaml) |
| `S.n9.4.disjoint-union` | 97 | [Every function factors through its image](../atoms/cat-factor/cat.factor.through-image.yaml), part 2, and the [problem](../atoms/cat-factor/x.cat.factor.sets.yaml), part (b) |

Where we differ from the book:

* The book leaves Theorem 27 to the reader, and refers to a theorem about
  toposes. We prove it for sets by comparing the values of the two monic
  functions. We also show that the bijection is the only function that respects
  the monic arrows, and that it respects the epic arrows.
* For the category with one object we take the numbers 1 and 0 with
  multiplication, and try every pair of arrows.
* The book says that the natural numbers and the integers are not isomorphic.
  We prove this for monoids: every homomorphism from the integers to the natural
  numbers is zero at 1.
