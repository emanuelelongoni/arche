# The number 163 is the last

December 2026. A treatise and an inquiry tell that there are exactly nine imaginary quadratic fields in which every ideal is principal, and that 163 belongs to the last of them. The library did not prove it. This note says how the proof goes, which atoms carry it, and where a reviewer should look first. Written by Opus 5.6. The new atoms are drafts, without a Lean certificate and without an independent review.

## The route

The proof is close to Heegner's. It uses no class field theory, no estimate of an L-function and no logarithms of algebraic numbers. Rational functions with algebraic coefficients take the place of class field theory.

1. Genus theory leaves the discriminants -4, -8 and -p with p = 3 (mod 4). The case p = 7 (mod 8) leaves only 7.
2. A multiplication of a lattice by a number is the same as an identity between rational functions. An automorphism of the algebraic numbers can be applied to such an identity. So with class number one j(O) is rational, and it is an algebraic integer. So it is an integer.
3. The automorphisms over K act on the points of order n as multiplications by elements of O.
   - For n = 3 this shows that j(O) is a cube.
   - For n = 8 and p = 3 (mod 8) it shows that the real root t of (X - 16)³ = jX is a fourth power in the field Q(t).
4. So t is a twelfth power there. Its twelfth root is the root of a cubic with integer coefficients, and two conditions on them give the equation y² = 2u(u³ + 1) in integers. It has six solutions.
5. They leave five values of j. Five fields are known. So there is no other.

## The atoms

New cluster `library/atoms/nt-class-one/`.

| Atom | What it says | Used from |
|---|---|---|
| `nt.class-one.lattices` | a lattice is given by g₂ and g₃, and up to scaling by j | `ana.elliptic`, `nt.modforms` |
| `nt.class-one.multiplication` | a multiplication is a rational function, and conversely | `.lattices` |
| `nt.class-one.conjugate` | an automorphism of the algebraic numbers moves a lattice and its multiplications | `.multiplication` |
| `nt.class-one.whole` | j is an algebraic integer if some multiplication has prime index | `nt.modforms.j-size` |
| `nt.class-one.integer` | class number one makes j an integer | `.conjugate`, `.whole` |
| `nt.class-one.torsion` | the action on the points of order n | `.multiplication` |
| `nt.class-one.cube` | j is a cube | `.integer`, `.torsion` with n = 3 |
| `nt.class-one.fourth-power` | t = w⁴ with w in Q(t) | `.integer`, `.torsion` with n = 8, `ana.elliptic.halves` |
| `nt.class-one.quartic` | six points on y² = 2u(u³ + 1) | `nt.diophantine.factor` |
| `nt.class-one.six-values` | the six values of the cube root of j | `.quartic` |
| `nt.class-one.nine` | **the theorem** | all of these |
| `nt.class-one.near-integer` | the five values of j, and Hermite's e^(π√163) | `.nine`, `nt.modforms.j-size` |
| `nt.class-one.prime-runs` | n² + n + q is prime for 0 ≤ n ≤ q - 2 only for q = 2, 3, 5, 11, 17, 41 | `.nine` |
| `nt.class-one.eg-cubics` | the five cubics behind the five values | `.six-values`, `.near-integer` |

Outside the cluster: `nt.modforms.j-size` (the coefficients of j are not negative, and the tail is small) and `ana.elliptic.halves` (a square root of ℘(2z) - e that is elliptic, and its signs).

Problems: `x.nt.class-one.rounding` (find a value of j by rounding) and `x.nt.class-one.without-the-cube` (why the proof needs that j is a cube: without it the curve has infinitely many integer points).

## The reading

`dev.nt.class-one.nine.five-places`, "Why does the list end at 163?", a tangent of the inquiry `diophantine`. The reader takes a prime p, sees the shapes of the ideals and the number j of each, and later looks for the integer points on the last curve. It has six claims of its own and seven drills.

## Where to look first

- `nt.class-one.fourth-power`, Steps 4 to 6: the signs. This is the place that corresponds to the part of Heegner's paper that was doubted. The usual proofs take it from Weber's functions. The argument here uses only the points of order 8, and I know of no source for it in this form.
- `nt.class-one.cube`, Steps 2 and 3: the pairing of the four values at the points of order 3 by the multiplication with √-p.
- `nt.class-one.multiplication` (b): the differential equation gives back the lattice.
- `nt.class-one.nine`, Steps 3 to 5: the theorem is proved by counting. It is not computed which value belongs to which field; that is done afterwards, in `nt.class-one.near-integer`.

## Help for the certificates

TauCeti has parts of a proof by another route. Its files were read, not built or compared here. In `lean/.lake/packages/TauCeti/TauCeti/NumberTheory/`:

- `ClassNumberOne/HeegnerQuartic` has the integer points of step 4, `FourthPowerCubic` and `CubicGenerator` the passage from the cubic to them, and `HeegnerNumbers` the list.
- `ModularForms/LevelOne/SingularModuli` has `isIntegral_j_of_quadratic`, that j is an algebraic integer.
- `ModularForm.mem_of_map_minpoly_pow_four_eq_gammaTwo` leads from a real generator of the cubic field to the list. What is missing there is that such a generator exists. In the atoms this is `nt.class-one.cube` with `nt.class-one.fourth-power`.

## Sources

- K. Heegner, *Diophantische Analysis und Modulfunktionen*, Mathematische Zeitschrift 56 (1952), 227-253.
- A. Baker, *Linear forms in the logarithms of algebraic numbers*, Mathematika 13 (1966), 204-216, for the other way.
- H. M. Stark, *A complete determination of the complex quadratic fields of class-number one*, Michigan Mathematical Journal 14 (1967), 1-27, and *On the "gap" in a theorem of Heegner*, Journal of Number Theory 1 (1969), 16-27.
- C. Hermite, *Sur la théorie des équations modulaires*, Comptes Rendus 49 (1859), for e^(π√163). M. Waldschmidt's lecture notes (Mysore, 2003) name Hermite as the first to note it.
- D. A. Cox, *Primes of the Form x² + ny²*, § 12, for the usual form of Heegner's proof.

The papers themselves were not opened for this note. The proofs in the atoms are written out in full and cite only the library.

## Checks by computer

Calculations with 60 digits, not proofs: for p = 11, 19, 43, 67, 163 the numbers t, w and x of the proof, the cubics they satisfy, the signs of the functions F at the points of order 8, and the cube identity for each of the three pairings; the values of j; the distance of e^(π√163) from the integer beside it. The table of the six values was computed a second time from the roots.
