# products: findings

Cluster: `lessons/groups/products/`, lessons 01 to 09. GAP 4.12 with the SmallGroups library. The code is `products.g` in this directory. Run it with `timeout 900 gap -q products.g < /dev/null`. The last full foreground run of that command ended normally with 337 check lines, in 10 min 6 s of wall time while other agents were running GAP on the same machine (user CPU time 5 min 31 s; an earlier run with 21 fewer checks took 7 min 42 s). GAP prints twelve "Unbound global variable" syntax warnings while reading the file. Each comes from an inline function that uses a top-level variable which the surrounding loop assigns before the function is called, but which is not yet bound when GAP parses the statement. They do not affect the values. Each check prints `unit id | what was computed | GAP value`. The values were compared with the lesson text after GAP printed them.

**Summary.** No discrepancy found in 337 claims across 282 units of the nine lessons. All nine lesson scripts in `checks/*.py` run and pass, and the targeted comparison below found no place where a script and its lesson disagree.

| Lesson | Claims checked | Units with a check | Units not CAS-checkable | Finite, checkable, not checked | Discrepancies |
|---|---|---|---|---|---|
| 01-direct-product.md | 44 | 27 | 24 | 0 | 0 |
| 02-internal-direct-product.md | 47 | 36 | 22 | 1 | 0 |
| 03-crt.md | 40 | 39 | 19 | 0 | 0 |
| 04-homs-and-automorphisms-of-products.md | 40 | 33 | 17 | 3 | 0 |
| 05-goursat.md | 35 | 31 | 15 | 2 | 0 |
| 06-infinite-products-and-direct-sums.md | 11 | 11 | 39 | 0 | 0 |
| 07-semidirect-product.md | 49 | 39 | 14 | 4 | 0 |
| 08-internal-semidirect-product.md | 37 | 32 | 16 | 5 | 0 |
| 09-complements-and-splitting.md | 34 | 34 | 17 | 0 | 0 |
| total | 337 | 282 | 183 | 15 | 0 |

A "claim" is one printed line. Some lines are one number; others are a finite sweep (for example a theorem over all groups of order at most 24); the label says which, and gives the range. "Units with a check" counts units whose id appears in a label. "Not CAS-checkable" counts the units without a check that a CAS cannot settle: general proofs, definitions, statements about infinite groups, and `prove`, `explore`, `fill-step`, `order-lines` and `find-flaw` exercises whose point is an argument. "Finite, checkable, not checked" counts the general theorems about finite groups that could be swept but were not swept under their own id, to keep the run under 10 minutes; several of them are exercised indirectly by sweeps and examples under neighbouring ids. Each lesson's section names both kinds.

Rows where GAP prints `false`, `fail`, `0` or an empty list were each compared with the lesson: they are false-statement witnesses, exercise parts whose answer is "no", or sweeps that found no counterexample.

## Conventions

- **Composition.** Where a lesson multiplies permutations, it composes right to left. The code writes the lesson's $st$ as `LC(s, t) = t*s`.
- **Conjugation.** For permutations the lesson's $g x g^{-1}$ is GAP's `x^g`; for pc and matrix groups it is `g*x*g^-1`. The code followed this rule from the start, so the correction to the README made during the audit changed no check here.
- **Dihedral groups.** $D_n$ has order $2n$: `DihedralGroup(2*n)`.
- **Semidirect products.** Lessons 07 to 09 write $N \rtimes_\varphi H$ with $(n, h)(m, k) = (n\,\varphi_h(m), hk)$. Lesson 07's $C_n \rtimes_t C_m$ is built by hand on pairs with exactly that rule (functions `SDMul`, `SDGroup` and so on in the lesson 07 block), not with GAP's `SemidirectProduct`, so no translation of GAP's conventions is needed.
- **Abstract groups.** In the sweeps over `AllSmallGroups`, GAP's own product is used. Each statement swept is unchanged under passing to the opposite group, which is isomorphic.

## GAP pitfalls met during the run (not lesson discrepancies)

1. **Embeddings of a pc-group direct product after `AutomorphismGroup`.** For `W := DirectProduct(SmallGroup(6,1), SmallGroup(2,1))`, calling `AutomorphismGroup(W)` before `Embedding(W, 1)` gave an embedding that sent an element of order 3 to an element of order 2 in this GAP installation. The checks now convert to permutation groups (`Image(IsomorphismPermGroup(...))`) and take the embeddings first. Minimal snippet (behaviour seen here; it may depend on the GAP version):
   ```
   G := SmallGroup(6,1); H := SmallGroup(2,1);
   W := DirectProduct(G, H); A := AutomorphismGroup(W); e := Embedding(W, 1);
   List(GeneratorsOfGroup(G), g -> [Order(g), Order(Image(e, g))]);
   # [ [ 2, 2 ], [ 3, 2 ] ]   an element of order 3 sent to one of order 2
   W2 := DirectProduct(G, H); e2 := Embedding(W2, 1);
   List(GeneratorsOfGroup(G), g -> [Order(g), Order(Image(e2, g))]);
   # [ [ 2, 2 ], [ 3, 3 ] ]   correct without the AutomorphismGroup call
   ```
2. **One new pc group per call.** Each call of `SmallGroup(n, i)`, or of `CyclicGroup(n)`, `QuaternionGroup(8)` or `ElementaryAbelianGroup(q)` without `IsPermGroup`, builds a new group in a new family, so elements of two calls cannot be multiplied or compared. The checks keep one group in a local variable.
3. **`Collected` returns pairs.** The number of conjugacy classes of complements is the sum of the counts, not the length of the collected list (helper `NrComplClasses`).

## Checks corrected during the run

These were bugs in the GAP code, found when its output disagreed with the lesson. Each was fixed against the lesson's definitions, and the lesson was right.

- The endomorphisms of $C_4 \times C_2$ (lesson 04): the first draft did not reduce the images mod 4 and mod 2 and printed 64 endomorphisms and 16 automorphisms. Reduced correctly it prints 32, 8 and 5 involutions, as the lesson says.
- The number of classes of complements (lesson 09): counted with `Length(Collected(...))` at first; see pitfall 3.
- Several checks mixed elements of two pc groups built by separate calls; see pitfall 2.

## Computations reduced or dropped

No computation was dropped. These sweeps were cut to keep the run near 10 minutes: lesson 02 subgroup-pair sweeps to $|G| \le 12$ and normal-pair sweeps to $|G| \le 15$ (at $\le 24$ they took nearly 3 minutes); lesson 04 automorphism sweeps to $|G|, |H| \le 6$ and the hom-count sweep to $n \le 12$; lesson 05 diagonal sweep to $|G| \le 12$; lesson 08 retraction sweep to $|G| \le 12$; lesson 09 counts of sections and retractions to $|G| \le 12$ (the rest of that sweep goes to 24). The ranges are in the row labels.

## Scripts (`checks/*.py`)

Read only after the claims had been taken and checked. All nine scripts were run and exit 0. Every assertion against a literal value was found with grep and compared with the GAP output above; none disagrees. Not done: a full reading of each script's logic against each sentence of its lesson.

## Note, not mathematical

`grp.products.false-centre-has-complement` (lesson 09) contains the doubled word "and and".

## 01-direct-product.md

Checked: 44 claims in 27 units. Not CAS-checkable: 24. Finite, checkable, not checked: 0. No discrepancy found in 44 claims.

The general theorems of the lesson are swept over all groups of order at most 8 (associativity over orders at most 4, and the hom count of the universal property over orders at most 4). Not CAS-checkable: the general proofs and definitions; `grp.products.eg-real-and-complex-units` (real and complex numbers); the prove, explore, fill-step and order-lines exercises 02, 05, 10, 11, 12, 15, 18, whose point is an argument; and `x.grp.products.direct-product.16` (example-hunt), whose answer is about infinite groups.

Not CAS-checkable: `grp.products.direct-product` (definition), `grp.products.product-of-structures` (definition), `grp.products.direct-product.proof-check-axioms` (proof), `grp.products.order-in-product.proof-kill-both-coordinates` (proof), `grp.products.order-in-product.proof-intersect-the-kernels` (proof), `grp.products.product-universal-property.proof-compose-with-projections` (proof), `grp.products.product-universal-property.proof-uniqueness-by-two-maps` (proof), `grp.products.factors-in-product.proof-kernel-of-projection` (proof), `grp.products.factors-in-product.proof-cosets-are-rows` (proof), `grp.products.centre-of-product.proof-test-against-each-factor` (proof), `grp.products.centre-of-product.proof-intersect-centralisers` (proof), `grp.products.product-commutative-associative.proof-swap-coordinates` (proof), `grp.products.product-commutative-associative.proof-by-universal-property` (proof), `grp.products.product-abelian-iff.proof-coordinatewise` (proof), `grp.products.product-abelian-iff.proof-through-the-centre` (proof), `grp.products.eg-real-and-complex-units` (example), `x.grp.products.direct-product.02` (exercise/fill-step), `x.grp.products.direct-product.05` (exercise/order-lines), `x.grp.products.direct-product.10` (exercise/prove), `x.grp.products.direct-product.11` (exercise/prove), `x.grp.products.direct-product.12` (exercise/prove), `x.grp.products.direct-product.15` (exercise/prove), `x.grp.products.direct-product.16` (exercise/example-hunt), `x.grp.products.direct-product.18` (exercise/explore).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.products.pair-klein-and-six | C2xC2 element orders | [ [ 1, 1 ], [ 2, 3 ] ] | agrees |
| grp.products.pair-klein-and-six | C2xC3 element orders; IsCyclic | [ [ [ 1, 1 ], [ 2, 1 ], [ 3, 2 ], [ 6, 2 ] ], true ] | agrees |
| grp.products.pair-klein-and-six | k(1,1) in Z2xZ3, k=1..6 | [ [ 1, 1 ], [ 0, 2 ], [ 1, 0 ], [ 0, 1 ], [ 1, 2 ], [ 0, 0 ] ] | agrees |
| grp.products.eg-mixed-operations | 3*7 mod 10; powers of 3 mod 10; order of (0,-1,3) | [ 1, [ 3, 9, 7, 1 ], 4 ] | agrees |
| grp.products.eg-abelian-groups-of-order-8 | C8 / C4xC2 / C2^3 order stats | [ [ [ 1, 1 ], [ 2, 1 ], [ 4, 2 ], [ 8, 4 ] ], [ [ 1, 1 ], [ 2, 3 ], [ 4, 4 ] ], [ [ 1, 1 ], [ 2, 7 ] ] ] | agrees |
| grp.products.eg-s3-times-c2-is-d6 | \|D6\|, IdGroup(D6), IdGroup(S3xC2) | [ 12, [ 12, 4 ], [ 12, 4 ] ] | agrees |
| grp.products.eg-s3-times-c2-is-d6 | kernel of phi (should be identity only) | [ () ] | agrees |
| grp.products.eg-s3-times-c2-is-d6 | phi is hom (checked on all pairs) | true | agrees |
| grp.products.eg-s3-times-c2-is-d6 | i->-i sends d1={1,4} to; i->3-i sends d1 to | [ [ 2, 5 ], [ 2, 5 ] ] | agrees |
| grp.products.eg-s3-times-c2-is-d6 | class sizes of D6; \|Z\|; half-turn central | [ [ 1, 1, 2, 2, 3, 3 ], 2, true ] | agrees |
| grp.products.eg-s3-indecomposable | lesson (12)(13), (13)(12) | [ (1,3,2), (1,2,3) ] | agrees |
| grp.products.eg-s3-indecomposable | DirectFactorsOfGroup(S3) | [ "S3" ] | agrees |
| grp.products.eg-classes-of-s3-squared | class sizes, nr classes, \|Z\| | [ [ 1, 2, 2, 3, 3, 4, 6, 6, 9 ], 9, 1 ] | agrees |
| grp.products.false-order-is-product-of-orders | order of (a,b) in C2xC2 | 2 | agrees |
| grp.products.false-product-of-cyclic-is-cyclic | C2xC2 cyclic; smallest non-cyclic direct product order | [ false, 4 ] | agrees |
| grp.products.false-subgroups-are-products | \|diag\|, projections sizes | [ 2, 2, 2 ] | agrees |
| grp.products.false-factor-unique-as-subgroup | C2xC2: #central complements of Gx1, #Hom(H,Z(G)) | [ 2, 2 ] | agrees |
| grp.products.false-factor-unique-as-subgroup | sweep \|G\|<=10, \|H\|<=6: #central complements = #Hom(H,Z(G)); failures | [  ] | agrees |
| grp.products.false-product-of-fields-is-a-field | (1,0)(x,y) over F2 ever (1,1)? | false | agrees |
| x.grp.products.direct-product.01 | (a) orders of (8,3),(3,4),(6,9) in Z12xZ18 | [ 6, 36, 2 ] | agrees |
| x.grp.products.direct-product.01 | (b) orders ((123),1),((12),2) in S3xZ4 | [ 12, 2 ] | agrees |
| x.grp.products.direct-product.01 | (c) orders | [ 12, 2 ] | agrees |
| x.grp.products.direct-product.01 | (d) max orders | [ 36, 12, 12 ] | agrees |
| x.grp.products.direct-product.03 | order stats C4xC4, C4xC2xC2, C6xC6 | [ [ [ 1, 1 ], [ 2, 3 ], [ 4, 12 ] ], [ [ 1, 1 ], [ 2, 7 ], [ 4, 8 ] ], [ [ 1, 1 ], [ 2, 3 ], [ 3, 8 ], [ 6, 24 ] ] ] | agrees |
| x.grp.products.direct-product.04 | (b) order of (1,1) in Z2xZ3 | 6 | agrees |
| x.grp.products.direct-product.04 | (d) pairs (a,b) of element orders with lcm 4, neither 4 | [  ] | agrees |
| x.grp.products.direct-product.04 | (b) generalised: pairs with lcm 6, neither 6 | [ [ 2, 3 ], [ 3, 2 ] ] | agrees |
| x.grp.products.direct-product.06 | D4xC2: \|Z\|, Z structure, nr classes, class sizes | [ 4, "C2 x C2", 10, [ 1, 1, 1, 1, 2, 2, 2, 2, 2, 2 ] ] | agrees |
| x.grp.products.direct-product.07 | (a) #Hom(Z6,Z2xZ3), #injective, #surjective | [ 6, 2, 2 ] | agrees |
| x.grp.products.direct-product.08 | direct factors of D4,Q8,S3,A4,D6,C12 | [ [ "D8" ], [ "Q8" ], [ "S3" ], [ "A4" ], [ "S3", "C2" ], [ "C3", "C4" ] ] | agrees |
| x.grp.products.direct-product.08 | A4: \|Z\|; lesson (123)(12)(34), (12)(34)(123); (12)(34) relabelled by (123) [GAP x^g] | [ 1, (1,3,4), (2,4,3), (1,4)(2,3) ] | agrees |
| x.grp.products.direct-product.08 | (a b c)=(1,2,3) conj by (1,2)(3,4) | (1,4,2) | agrees |
| x.grp.products.direct-product.09 | sweep \|G\|<=40: diagonal normal <=> abelian; failures | [  ] | agrees |
| x.grp.products.direct-product.13 | diagonal of C2xC2 normal; size | [ true, 2 ] | agrees |
| x.grp.products.direct-product.14 | i(S3xS3), i(D4xC2), #ord4 in C4xC4, s4-s2 for C4xC4 | [ 15, 11, 12, 12 ] | agrees |
| x.grp.products.direct-product.14 | i(D4), i(S3) | [ 5, 3 ] | agrees |
| x.grp.products.direct-product.14 | sweep \|G\|<=16,\|H\|<=12, d in {2,3,4,6}: s_d multiplicative; failures | [  ] | agrees |
| x.grp.products.direct-product.17 | exp(S3), max element order of S3 | [ 6, 3 ] | agrees |
| grp.products.centre-of-product / x...17 / x...15 | sweep \|G\|<=16,\|H\|<=12: exp, \|Z\|, \|G'\|, #classes multiplicative; failures | [  ] | agrees |
| grp.products.order-in-product | sweep \|G\|,\|H\|<=8: \|(g,h)\| = lcm(\|g\|,\|h\|) failures | [  ] | agrees |
| grp.products.factors-in-product | sweep \|G\|,\|H\|<=8: Gx1, 1xH normal, commute, meet in e, product all, quotients H and G; failures | [  ] | agrees |
| grp.products.product-abelian-iff | sweep \|G\|,\|H\|<=8: abelian iff both abelian; cyclic => both cyclic; failures | [ [  ], [  ] ] | agrees |
| grp.products.product-commutative-associative | sweep: G x H ~ H x G for \|G\|,\|H\|<=8; (AxB)xC ~ Ax(BxC) for orders <=4; failures | [ [  ], 0 ] | agrees |
| grp.products.product-universal-property | sweep orders <=4: #Hom(K, GxH) = #Hom(K,G) * #Hom(K,H); failures | [  ] | agrees |

### Discrepancies

None.

## 02-internal-direct-product.md

Checked: 47 claims in 36 units. Not CAS-checkable: 22. Finite, checkable, not checked: 1. No discrepancy found in 47 claims.

Sweeps of the general theorems: subgroup pairs over all groups of order at most 12; normal pairs over all groups of order at most 15; part 1 (ii) <=> (iii) of `internal-product-of-many` over all triples of normal subgroups of groups of order at most 16 (its part 2 and the equivalence with (i) are not swept). Exercise 08 (true-false): part (d) is swept over all groups of order at most 16, all $H_1, H_2$ and all $N_1, N_2$ normal in both with $|H_1||H_2| < 4|N_1||N_2|$, and the witness of part (e) in $C_4$ is computed; (a) to (c) are formal and not separately computed. Exercise 05 (find-flaw): the two products the solution gives, and the failure of step (5), are computed. Not CAS-checkable: the general proofs and definitions; `grp.products.eg-gl-and-scalars` ($GL_n(\mathbb{R})$) and `grp.products.eg-integers-indecomposable` ($\mathbb{Z}$, $\mathbb{Q}$); the prove, fill-step and order-lines exercises 04, 06, 09, 10, 18.

Finite, checkable, not checked: `grp.products.independent-products-nontrivial`.

Not CAS-checkable: `grp.products.unique-representation` (definition), `grp.products.direct-factor` (definition), `grp.products.independent-family` (definition), `grp.products.commuting-subgroups-product.proof-check-closure` (proof), `grp.products.unique-representation-iff-trivial-intersection.proof-move-to-one-side` (proof), `grp.products.normal-trivial-intersection-commute.proof-commutator-in-both` (proof), `grp.products.internal-direct-product.proof-multiplication-map` (proof), `grp.products.internal-direct-product.proof-two-quotients` (proof), `grp.products.internal-direct-product-equivalents.proof-cycle-of-implications` (proof), `grp.products.independent-products-nontrivial.proof-isolate-one-factor` (proof), `grp.products.internal-product-of-many.proof-induction-on-factors` (proof), `grp.products.internal-product-of-many.proof-kernel-by-independence` (proof), `grp.products.direct-factor-quotient.proof-projection-kernel` (proof), `grp.products.quotient-of-internal-product.proof-componentwise-surjection` (proof), `grp.products.coprime-normal-subgroups.proof-lagrange-on-intersection` (proof), `grp.products.eg-gl-and-scalars` (example), `grp.products.eg-integers-indecomposable` (example), `x.grp.products.internal-direct-product.04` (exercise/fill-step), `x.grp.products.internal-direct-product.06` (exercise/order-lines), `x.grp.products.internal-direct-product.09` (exercise/prove), `x.grp.products.internal-direct-product.10` (exercise/prove), `x.grp.products.internal-direct-product.18` (exercise/prove).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.products.pair-c6-and-s3 | lesson (123)(12), (132)(12), (12)(123); (123)(12)(123)^-1 | [ (1,3), (2,3), (2,3), (2,3) ] | agrees |
| grp.products.pair-c6-and-s3 | S3: A3 normal, <(12)> normal, A3<(12)>=S3 | [ true, false, true ] | agrees |
| grp.products.eg-cyclic-coprime-factors | Z/12: residues 4a+3b (a<3,b<4) distinct and all | true | agrees |
| grp.products.eg-d6-centre-times-s3 | Z(D6)=<r^3>; \|K\|; K~S3; r^3 in K; IsIDP(D6,<r^3>,K) | [ true, 6, true, false, true ] | agrees |
| grp.products.eg-d6-centre-times-s3 | D4: #subgroups of order 4, all contain r^2, Z(D4)=<r^2>, #IDP pairs with both proper | [ 3, true, true, 0 ] | agrees |
| grp.products.eg-units-mod-8-and-15 | U(8): squares, AbelianInvariants; U(15): invariants | [ [ 1, 1, 1, 1 ], [ 2, 2 ], [ 2, 4 ] ] | agrees |
| grp.products.eg-units-mod-8-and-15 | mod 15: 11^2, 7^k k=1..4, products {1,7,4,13}*{1,11} | [ 1, [ 7, 4, 13, 1 ], [ 1, 2, 4, 7, 8, 11, 13, 14 ] ] | agrees |
| grp.products.eg-q8-no-pair | Q8: all subgroups normal; every nontrivial subgroup contains the central involution | [ true, true ] | agrees |
| grp.products.false-one-normal-suffices | S3 ~ C3xC2?; min order of G with H normal, HK=G, H cap K=1, K not normal | [ false, 6 ] | agrees |
| grp.products.false-normal-and-product-suffice | Q8 <i>,<j>: normal, \|HK\|, \|H cap K\|, Comm | [ true, true, 8, 2, 2 ] | agrees |
| grp.products.false-normal-and-product-suffice | least order with proper normal H,K, HK=G, H cap K <> 1 | 8 | agrees |
| grp.products.false-pairwise-trivial-suffices | V4 <a>,<b>,<ab>: pairwise intersections, a*b*ab | [ [ 1, 1, 1 ], () ] | agrees |
| grp.products.false-quotient-recovers-product | C4/<c^2> order, C4 ~ C2xC2? | [ 2, false ] | agrees |
| grp.products.false-mutual-quotients | C8: G/<c^2> id, G/<c^4> id, C8 ~ C4xC2? | [ [ 2, 1 ], [ 4, 1 ], false ] | agrees |
| grp.products.false-swapping-denominators | C4/1 x <c^2>/<c^2>  vs  C4/<c^2> x <c^2>/1 : IdGroups | [ [ 4, 1 ], [ 4, 2 ] ] | agrees |
| grp.products.false-orders-multiply-without-coprime | C8: <c^4> in <c^2>; \|HK\| | [ true, 4 ] | agrees |
| x.grp.products.internal-direct-product.01 | (a)-(g) IsIDP | [ true, false, true, false, false, true, false ] | agrees |
| x.grp.products.internal-direct-product.01 | (g) ((12),a) conj by ((13),e) first coordinate | (2,3) | agrees |
| x.grp.products.internal-direct-product.01 | (d) lesson r s r^-1 = r^2 s ?, in <s>? | [ true, false ] | agrees |
| x.grp.products.internal-direct-product.02 | #ordered IDP pairs in Z/12 | 4 | agrees |
| x.grp.products.internal-direct-product.03 | #ordered IDP pairs in C2^2, C3^2, C5^2 (lesson formula p(p+1)+2) | [ [ 8, 8 ], [ 14, 14 ], [ 32, 32 ] ] | agrees |
| x.grp.products.internal-direct-product.07 | least order with H cap K = 1 and [H,K] <> 1 | 6 | agrees |
| x.grp.products.internal-direct-product.07 | lesson (12)(13), (13)(12) | [ (1,3,2), (1,2,3) ] | agrees |
| x.grp.products.internal-direct-product.11 | groups of order 4: ids; groups of order p^2 abelian (p<=7) | [ [ [ 4, 1 ], [ 4, 2 ] ], true ] | agrees |
| x.grp.products.internal-direct-product.12 | NrSmallGroups 15,35,77; cyclic | [ [ 1, true ], [ 1, true ], [ 1, true ] ] | agrees |
| x.grp.products.internal-direct-product.13 | sweep \|G\|<=24, all normal IDP pairs: Z(G)=Z(H)Z(K); failures | [  ] | agrees |
| x.grp.products.internal-direct-product.16 | sweep \|G\|<=24, normal H,K with HK=G: G/(H cap K) ~ G/H x G/K; failures | [  ] | agrees |
| x.grp.products.internal-direct-product.16 | (a) Z/12: <2>+<3>, \|<2> cap <3>\|, G/<6> cyclic | [ 12, 2, true ] | agrees |
| x.grp.products.internal-direct-product.14 | Z/12: A[3] = <4>, A[4] = <3> | [ [ 0, 4, 8 ], [ 0, 3, 6, 9 ] ] | agrees |
| x.grp.products.internal-direct-product.15 | (b) T normal in V, V normal in D4, T normal in D4 | [ true, true, false ] | agrees |
| x.grp.products.internal-direct-product.17 | D_{2m} ~ C2 x D_m for m=3,5,7,9; IDP <r^m>,<r^2,s> | [ [ 3, true, true ], [ 5, true, true ], [ 7, true, true ], [ 9, true, true ] ] | agrees |
| x.grp.products.internal-direct-product.17 / dihedral-direct-decomposition | n in [2..30] with D_n (order 2n) directly decomposable | [ 2, 6, 10, 14, 18, 22, 26, 30 ] | agrees |
| x.grp.products.internal-direct-product.19 | [n,q,\|Z cap S\|, ZS=GL, index of ZS, gcd(n,q-1)] | [ [ 2, 4, 1, true, 1, 1 ], [ 3, 5, 1, true, 1, 1 ], [ 2, 3, 2, false, 2, 2 ], [ 2, 5, 2, false, 2, 2 ], [ 3, 4, 3, false, 3, 3 ], [ 2, 7, 2, false, 2, 2 ] ] | agrees |
| x.grp.products.internal-direct-product.20 | n<=300 where splitting <> lesson's answer | [  ] | agrees |
| x.grp.products.internal-direct-product.20 | small cases: invariants of U(n) n in 1..15 | [ [ 1, [  ] ], [ 2, [  ] ], [ 3, [ 2 ] ], [ 4, [ 2 ] ], [ 5, [ 4 ] ], [ 6, [ 2 ] ], [ 7, [ 2, 3 ] ], [ 8, [ 2, 2 ] ], [ 9, [ 2, 3 ] ], [ 10, [ 4 ] ], [ 11, [ 2, 5 ] ], [ 12, [ 2, 2 ] ], [ 13, [ 3, 4 ] ... | agrees |
| x.grp.products.internal-direct-product.08 | (d) sweep \|G\|<=16, all H1,H2 and N1,N2 normal in both with \|H1\|\|H2\| < 4\|N1\|\|N2\|: failures | [  ] | agrees |
| x.grp.products.internal-direct-product.08 | (e) C4 witness: N1<=N2, ids of H1/N1 x H2/N2 and H1/N2 x H2/N1 | [ true, [ 4, 1 ], [ 4, 2 ] ] | agrees |
| x.grp.products.internal-direct-product.05 | (1 2)(1 2 3) = (1 2 3)(1 2)?, S3 iso C3xC2? | [ false, false ] | agrees |
| x.grp.products.internal-direct-product.05 | lesson (1 2)(1 2 3) (claim (2 3)), (1 2 3)(1 2) (claim (1 3)) | [ (2,3), (1,3) ] | agrees |
| grp.products.unique-representation-iff-trivial-intersection | sweep \|G\|<=12, all 1260 ordered subgroup pairs: HK unique rep <=> H cap K = 1; failures | [  ] | agrees |
| grp.products.commuting-subgroups-product | sweep \|G\|<=12: H,K commute elementwise => HK = <H,K>; failures | [  ] | agrees |
| grp.products.normal-trivial-intersection-commute | sweep \|G\|<=15: H,K normal, H cap K = 1 => commute; failures | [  ] | agrees |
| grp.products.internal-direct-product / internal-direct-product-equivalents | sweep \|G\|<=15, 165 pairs H,K normal, HK=G, H cap K=1: G ~ H x K; failures | [  ] | agrees |
| grp.products.direct-factor-quotient | same pairs: G/H ~ K and G/K ~ H; failures | [  ] | agrees |
| grp.products.quotient-of-internal-product | same pairs, all N1 normal in H, N2 normal in K: N1N2 normal, G/N1N2 ~ H/N1 x K/N2; failures | [  ] | agrees |
| grp.products.coprime-normal-subgroups | sweep \|G\|<=15: H,K normal, coprime, \|H\|\|K\|=\|G\| => H cap K = 1, HK = G; failures | [  ] | agrees |
| grp.products.internal-product-of-many | sweep \|G\|<=16, all 355924 triples of normal subgroups (13840 with (ii)): (ii) mult map iso <=> (iii); failures | [  ] | agrees |

### Discrepancies

None.

## 03-crt.md

Checked: 40 claims in 39 units. Not CAS-checkable: 19. Finite, checkable, not checked: 0. No discrepancy found in 40 claims.

The general theorems are swept: CRT for three pairwise coprime moduli up to 12, 12 and 6; lcm against product for pairs up to 15 and triples up to 10; cyclicity of $G_1 \times G_2$ for all groups of order at most 12 and of $C_a \times C_b \times C_c$ for $a, b, c \le 8$; coprime splitting for $d \le 60$; prime-power CRT for $n \le 200$. The coprime subgroup-count sweep covers $|G|, |H| \le 8$. Not CAS-checkable: the general proofs; `x.grp.products.crt.06` (true-false about infinite cyclic groups); the prove exercises 07, 08, 09.

Not CAS-checkable: `grp.products.crt.proof-order-of-one-one` (proof), `grp.products.crt.proof-kernel-and-counting` (proof), `grp.products.crt.proof-bezout-idempotents` (proof), `grp.products.crt.proof-count-elements-of-order-p` (proof), `grp.products.crt-congruences.proof-induction-on-moduli` (proof), `grp.products.crt-congruences.proof-euler-idempotents` (proof), `grp.products.lcm-equals-product.proof-remove-a-shared-prime` (proof), `grp.products.product-of-cyclics-cyclic-iff.proof-orders-of-elements` (proof), `grp.products.product-of-cyclics-cyclic-iff.proof-induction-from-two-factors` (proof), `grp.products.cyclic-coprime-splitting.proof-bezout-map` (proof), `grp.products.crt-prime-powers.proof-from-r-moduli` (proof), `grp.products.crt-prime-powers.proof-split-inside` (proof), `grp.products.crt-general-gcd.proof-count-then-regroup` (proof), `grp.products.crt-units.proof-ring-isomorphism` (proof), `grp.products.aut-of-coprime-product.proof-torsion-parts-are-characteristic` (proof), `x.grp.products.crt.06` (exercise/true-false), `x.grp.products.crt.07` (exercise/prove), `x.grp.products.crt.08` (exercise/prove), `x.grp.products.crt.09` (exercise/prove).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.products.pair-z6-and-z8 | x -> (x mod 2, x mod 3), x=0..5 | [ [ 0, 0 ], [ 1, 1 ], [ 0, 2 ], [ 1, 0 ], [ 0, 1 ], [ 1, 2 ] ] | agrees |
| grp.products.pair-z6-and-z8 | x -> (x mod 2, x mod 4), x=0..7; pairs missed | [ [ [ 0, 0 ], [ 1, 1 ], [ 0, 2 ], [ 1, 3 ], [ 0, 0 ], [ 1, 1 ], [ 0, 2 ], [ 1, 3 ] ], [ [ 0, 1 ], [ 0, 3 ], [ 1, 0 ], [ 1, 2 ] ] ] | agrees |
| grp.products.crt / crt-general-gcd | sweep m,n<=30: theta iso <=> gcd 1 <=> cyclic; image = {a=b mod g} of size l; Zm x Zn ~ Zg x Zl; failures | [  ] | agrees |
| grp.products.eg-solve-by-idempotents | 35^k mod 3 ... idempotents; x; ChineseRem | [ 1, 0, 1, 1, 233, 23, 23 ] | agrees |
| grp.products.eg-euler-idempotents | 35^2, 21^4, 15^6 mod 105; 21^2, 15^2 mod 105 | [ 70, 21, 15, 21, 15 ] | agrees |
| grp.products.eg-four-factors | \|G\|, IsCyclic, \|G'\|, IsCyclic, exponent of G' | [ 8190, true, 8820, false, 630 ] | agrees |
| grp.products.eg-z4-times-z6 | orders of u=(0,3), v=(1,2); u in <v>; Z4xZ6 ~ Z2xZ12 | [ 2, 12, false, true ] | agrees |
| grp.products.eg-units-15-and-21 | U(15), U(21) invariants; powers of 2 mod 5, 3 mod 7; max unit order mod 15, 21 | [ [ 2, 4 ], [ 2, 2, 3 ], [ 2, 4, 3, 1 ], [ 3, 2, 6, 4, 5, 1 ], 4, 6 ] | agrees |
| grp.products.eg-subgroups-of-c2-c3-and-c2-c2 | #subgroups C2xC3 (orders), C2xC2 | [ [ 1, 2, 3, 6 ], 5 ] | agrees |
| grp.products.eg-non-coprime-system | solutions mod 24 of x=1(4),x=2(6); of x=1(4),x=3(6) | [ [  ], [ 9, 21 ] ] | agrees |
| grp.products.false-crt-without-coprime | Z2xZ2 ~ Z4? | false | agrees |
| grp.products.false-pairwise-versus-jointly-coprime | C2xC2xC3 cyclic? exponent | [ false, 6 ] | agrees |
| grp.products.false-aut-of-product | \|Aut(C2xC2)\|, Aut ~ S3 | [ 6, [ 6, 1 ] ] | agrees |
| grp.products.false-units-cyclic | \|U(n)\| n=1..7; smallest n with U(n) not cyclic; first non-cyclic n<=30 | [ [ 1, 1, 2, 2, 4, 2, 6 ], 8, [ 8, 12, 15, 16, 20, 21, 24, 28, 30 ] ] | agrees |
| grp.products.false-units-cyclic | lesson generators 1,1,2,3,2,5,3 of U(1..7): orders | [ [ 2, 1, 1 ], [ 3, 2, 2 ], [ 4, 2, 2 ], [ 5, 4, 4 ], [ 6, 2, 2 ], [ 7, 6, 6 ] ] | agrees |
| grp.products.false-splitting-without-coprime | Z4: <2>+<2> | [ 0, 2 ] | agrees |
| grp.products.false-units-product-without-coprime | phi(4), phi(2)^2 | [ 2, 1 ] | agrees |
| grp.products.crt-units | sweep coprime m,n<=40: U(mn) ~ U(m)xU(n); failures | [  ] | agrees |
| grp.products.aut-of-coprime-product | sweep \|G\|,\|H\|<=8 coprime: #subgroups and \|Aut\| multiply; failures | [  ] | agrees |
| x.grp.products.crt.19 | sweep \|G\|,\|H\|<=8 not coprime: #Sub(GxH) = #Sub(G)#Sub(H) (would refute 'true'); cases | [  ] | agrees |
| x.grp.products.crt.01 | (a) idempotents mod 180; solution; (b); (c) | [ 45, 100, 36, [ 173 ], [ 23 ], [  ] ] | agrees |
| x.grp.products.crt.02 | [cyclic, exponent] for Z2xZ9, Z3xZ9, Z4xZ15, Z6xZ10, Z2xZ3xZ5 | [ [ true, 18 ], [ false, 9 ], [ true, 60 ], [ false, 30 ], [ true, 30 ] ] | agrees |
| x.grp.products.crt.03 | AbelianInvariants of C6xC4, C12xC2, C24, C3xC8, C2xC2xC6; #order 2 | [ [ [ 2, 3, 4 ], 3 ], [ [ 2, 3, 4 ], 3 ], [ [ 3, 8 ], 1 ], [ [ 3, 8 ], 1 ], [ [ 2, 2, 2, 3 ], 7 ] ] | agrees |
| x.grp.products.crt.04 | (b) x=0(2),x=1(4) sols mod 8; x=1(2),x=1(4) sols mod 8 | [ [  ], [ 1, 5 ] ] | agrees |
| x.grp.products.crt.05 | sweep d_i in [1..12], n=2,3: pairwise coprime <=> gcd(d/d_i)=1; failures | [  ] | agrees |
| x.grp.products.crt.10 | theta: Z8 -> Z2xZ4 kernel | [ 0, 4 ] | agrees |
| x.grp.products.crt.11 | sweep m,n<=20,a,b: solvable <=> a=b mod g, then one class mod l; failures | [  ] | agrees |
| x.grp.products.crt.12 | idempotents mod 360 for 8,9,5; sum mod 360; phi(360); phi(8)phi(9)phi(5) | [ 225, 280, 216, 1, 96, 96 ] | agrees |
| x.grp.products.crt.13 | prime-power invariants U(21),U(35),U(45),U(50),U(60); cyclic | [ [ 21, [ 2, 2, 3 ], false ], [ 35, [ 2, 3, 4 ], false ], [ 45, [ 2, 3, 4 ], false ], [ 50, [ 4, 5 ], true ], [ 60, [ 2, 2, 4 ], false ] ] | agrees |
| x.grp.products.crt.13 | 2^4, 2^10 mod 25; order of 2 mod 25; 2 mod 9 powers | [ 16, 24, 20, [ 2, 4, 8, 7, 5, 1 ] ] | agrees |
| x.grp.products.crt.14 | sweep m,n<=15: \|Hom(Zm,Zn)\| = gcd and Hom group cyclic (count of y with my=0); failures | [  ] | agrees |
| x.grp.products.crt.15 | n<=200 where #{x: x^2=1 mod n} <> c*2^r; also U(n) noncyclic predicted by (b) but cyclic | [ [  ], [  ] ] | agrees |
| x.grp.products.crt.16 | #subgroups C4xC9, S3xC5; S3 #subgroups | [ 9, 12, 6 ] | agrees |
| x.grp.products.crt.17 | Aut(C15), Aut(C2xC3xC5), Aut(C4), Aut(C2xC2): [order, structure] | [ [ 8, "C4 x C2" ], [ 8, "C4 x C2" ], [ 2, "C2" ], [ 6, "S3" ] ] | agrees |
| x.grp.products.crt.18 | f(a,b)=3a+2b: well defined/hom & f(1,17) mod 36; any surjection Z12xZ18 -> Z36? Z24? | [ 1, true, false ] | agrees |
| x.grp.products.crt.20 | [m,n,#image, preimage size] for (2,4),(4,6),(6,9),(4,4) | [ [ [ 2, 4 ], 4, [ 2 ] ], [ [ 4, 6 ], 12, [ 2 ] ], [ [ 6, 9 ], 18, [ 3 ] ], [ [ 4, 4 ], 4, [ 4 ] ] ] | agrees |
| grp.products.crt-congruences | sweep pairwise coprime m1,m2<=12, m3<=6 (266 triples): Theta injective (so bijective); failures | 0 | agrees |
| grp.products.lcm-equals-product | sweep pairs <= 15 and triples <= 10: lcm = product <=> pairwise coprime; failures | 0 | agrees |
| grp.products.product-of-cyclics-cyclic-iff | sweep G1 x G2, \|Gi\|<=12: cyclic <=> both cyclic, coprime orders; C_a x C_b x C_c, a,b,c<=8; failures | [ [  ], 0 ] | agrees |
| grp.products.cyclic-coprime-splitting / crt-prime-powers | sweep d<=60, every pairwise coprime factorisation: \|a_i\| = d_i and products fill <a>; n<=200: x -> (x mod p^a) injective; failures | [ 0, 0 ] | agrees |

### Discrepancies

None.

## 04-homs-and-automorphisms-of-products.md

Checked: 40 claims in 33 units. Not CAS-checkable: 17. Finite, checkable, not checked: 3. No discrepancy found in 40 claims.

Not CAS-checkable: the general proofs and the definition of cancellable; `grp.products.false-cancellation-for-infinite-groups` (witness is $\bigoplus\mathbb{Z}$); the fill-step and prove exercises 10, 11, 19, 20. The witnesses of `grp.products.false-automorphisms-preserve-factors` are computed. Sweeps reduced for time: the automorphism-keeps-factor and central-type sweeps cover $|G|, |H| \le 6$; the cancellation sweep $\le 8$; the hom-counts-determine-the-group sweep $n \le 12$.

Finite, checkable, not checked: `grp.products.homs-out-of-product`, `grp.products.endomorphisms-as-matrices`, `grp.products.cancellation-forms-equivalent`.

Not CAS-checkable: `grp.products.cancellable` (definition), `grp.products.homs-out-of-product.proof-restrict-to-factors` (proof), `grp.products.endomorphisms-as-matrices.proof-both-universal-properties` (proof), `grp.products.aut-of-elementary-abelian.proof-additive-maps-are-linear` (proof), `grp.products.aut-of-elementary-abelian.proof-count-ordered-bases` (proof), `grp.products.aut-of-product-factorwise.proof-restrict-and-assemble` (proof), `grp.products.central-automorphisms-of-product.proof-check-directly` (proof), `grp.products.aut-of-power.proof-permute-minimal-normal-factors` (proof), `grp.products.cancellation-forms-equivalent.proof-cycle-of-implications` (proof), `grp.products.hom-counts-determine-group.proof-count-injective-homomorphisms` (proof), `grp.products.cancellation.proof-divide-the-hom-counts` (proof), `grp.products.cancellation.proof-unique-indecomposable-factors` (proof), `grp.products.false-cancellation-for-infinite-groups` (false-statement), `x.grp.products.homs-and-automorphisms-of-products.10` (exercise/fill-step), `x.grp.products.homs-and-automorphisms-of-products.11` (exercise/prove), `x.grp.products.homs-and-automorphisms-of-products.19` (exercise/prove), `x.grp.products.homs-and-automorphisms-of-products.20` (exercise/prove).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.products.pair-klein-and-c2-c3 | #invertible 2x2 over F2; \|Aut(C2xC2)\|; \|Aut(C2xC3)\|; #keeping both factors in C2xC2 | [ 6, 6, 2, 1 ] | agrees |
| grp.products.aut-of-elementary-abelian | [p,n,\|Aut(C_p^n)\|, formula] small cases | [ [ [ 2, 1 ], 1, 1 ], [ [ 2, 2 ], 6, 6 ], [ [ 2, 3 ], 168, 168 ], [ [ 2, 4 ], 20160, 20160 ], [ [ 3, 2 ], 48, 48 ], [ [ 3, 3 ], 11232, 11232 ], [ [ 5, 2 ], 480, 480 ], [ [ 7, 2 ], 2016, 2016 ] ] | agrees |
| grp.products.aut-of-product-factorwise | sweep \|G\|,\|H\|<=6 (pairs with \|Aut(GxH)\|>30000 skipped): #auts keeping both factors = \|Aut G\|\|Aut H\|; [failures, #skipped] | [ [  ], 0 ] | agrees |
| grp.products.central-automorphisms-of-product | sweep \|G\|,\|H\|<=6 (\|Aut(GxH)\|>30000 skipped): #auts fixing Gx1 pointwise and inducing id on H = \|Hom(H,Z(G))\|; failures | [  ] | agrees |
| grp.products.aut-of-power | \|Aut(C2^2)\|, \|Aut(S3^2)\|, \|Aut(S3^3)\| vs 6^3*3!, \|Aut(A5^2)\| vs 120^2*2 | [ 6, 72, 1296, 1296, 28800, 28800 ] | agrees |
| grp.products.aut-of-power | \|Aut(S3^4)\|, 6^4*4!, 72^2*2 | [ 31104, 31104, 10368 ] | agrees |
| grp.products.hom-counts-determine-group | orders n<=12 where two groups of order n share hom(L,-) for all \|L\|<=n; failures | [  ] | agrees |
| grp.products.cancellation | sweep \|A\|=\|B\|<=8, \|G\|<=8: AxG ~ BxG with A !~ B; failures | [  ] | agrees |
| grp.products.cancellation | sweep \|A\|=\|B\|<=15: AxA ~ BxB with A !~ B; failures | [  ] | agrees |
| grp.products.eg-aut-of-klein | Aut(C2xC2) ~ S3 | true | agrees |
| grp.products.eg-aut-of-c4-times-c2 | #endos, #auts [u,beta,gamma,delta], involutions as (u,beta(1),gamma(1)) | [ 32, 8, [ [ 1, 0, 1 ], [ 1, 2, 0 ], [ 3, 0, 0 ], [ 3, 0, 1 ], [ 3, 2, 0 ] ] ] | agrees |
| grp.products.eg-aut-of-c4-times-c2 | Aut(C4xC2) structure | D8 | agrees |
| grp.products.eg-aut-of-s3-times-c2 | \|Aut(S3xC2)\|, Aut ~ S3xC2, #subgroups ~ S3 | [ 12, true, 2 ] | agrees |
| grp.products.eg-gl-small | \|Aut(C3^2)\|, \|Aut(C2^3)\| | [ 48, 168 ] | agrees |
| grp.products.eg-hom-counts-of-cyclic-products | \|Hom(C4xC6,C8)\|, \|Hom(C2xC2,S3)\|, \|Hom(C3xC3,S3)\| | [ 8, 10, 9 ] | agrees |
| grp.products.eg-hom-counts-of-cyclic-products | sweep m,n<=6,k<=8: \|Hom(Cm x Cn, Ck)\| = gcd(m,k)gcd(n,k); failures | [  ] | agrees |
| grp.products.eg-permutations-not-automorphisms | tau(1,0)+tau(0,1), tau(1,1); 8! | [ [ 2, 1 ], [ 1, 1 ], 40320 ] | agrees |
| grp.products.false-homs-out-are-pairs | lesson (12)(13), order | [ (1,3,2), 3 ] | agrees |
| grp.products.false-centreless-product-aut | \|Aut(S3)\|^2, \|Aut(S3xS3)\| | [ 36, 72 ] | agrees |
| x.grp.products.homs-and-automorphisms-of-products.01 | \|GL2(2)\|,\|GL2(3)\|,\|GL3(2)\|,\|GL2(5)\|; GL2(2)~S3 | [ 6, 48, 168, 480, true ] | agrees |
| x.grp.products.homs-and-automorphisms-of-products.02 | \|Hom(C4xC2,C4)\|, \|Hom(S3xC2,C2)\|, \|Hom(C2xC2,S3)\| | [ 8, 4, 10 ] | agrees |
| x.grp.products.homs-and-automorphisms-of-products.03 | auts of C4xC2 fixing C4x1 pointwise (as [u,beta,gamma,delta]) | [ [ 1, 0, 0, 1 ], [ 1, 2, 0, 1 ] ] | agrees |
| x.grp.products.homs-and-automorphisms-of-products.04 | \|Aut(C4xC2)\|, IdGroup = D4 ([8,3]) | [ 8, [ 8, 3 ] ] | agrees |
| x.grp.products.homs-and-automorphisms-of-products.04 | psi mu (a), mu psi (a) [lesson: (3,1),(1,1)] | [ [ 3, 1 ], [ 1, 1 ] ] | agrees |
| x.grp.products.homs-and-automorphisms-of-products.05 | #candidates (x order 4, y order 2), #bijective | [ 12, 8 ] | agrees |
| x.grp.products.homs-and-automorphisms-of-products.06 | Aut of C2xC3xC5, C6xC2, C12xC5: [order, structure] | [ [ 8, "C4 x C2" ], [ 12, "D12" ], [ 16, "C4 x C2 x C2" ] ] | agrees |
| x.grp.products.homs-and-automorphisms-of-products.07 | Aut(C2xC2) abelian? | false | agrees |
| x.grp.products.homs-and-automorphisms-of-products.08 | #normal subgroups of S3xS3 iso to S3; \|Aut\| | [ 2, 72 ] | agrees |
| x.grp.products.homs-and-automorphisms-of-products.09 | #subgroups of order p in C_p^n (p,n small) vs (p^n-1)/(p-1) | [ [ [ 2, 2 ], 3, 3 ], [ [ 2, 3 ], 7, 7 ], [ [ 3, 2 ], 4, 4 ], [ [ 3, 3 ], 13, 13 ], [ [ 5, 2 ], 6, 6 ] ] | agrees |
| x.grp.products.homs-and-automorphisms-of-products.12 | \|Aut(C2xC4)\|, \|Aut(C3xC9)\|, \|Aut(C5xC25)\|, p^3(p-1)^2, \|Aut(C4xC4)\| | [ 8, 108, 2000, [ 8, 108, 2000 ], 96 ] | agrees |
| x.grp.products.homs-and-automorphisms-of-products.13 | (x,y)->x+y on C2xC2 -> C2 surjective, nontrivial on both factors | true | agrees |
| x.grp.products.homs-and-automorphisms-of-products.14 | A5x1 characteristic in A5xC2 | true | agrees |
| x.grp.products.homs-and-automorphisms-of-products.15 | sweep abelian \|A\|<=64: Aut(A) abelian <=> A cyclic; failures | [  ] | agrees |
| x.grp.products.homs-and-automorphisms-of-products.15 | Aut(C2xC6) structure | D12 | agrees |
| x.grp.products.homs-and-automorphisms-of-products.16 | #lines, \|kernel\|, image size | [ 4, 2, 24 ] | agrees |
| x.grp.products.homs-and-automorphisms-of-products.17 | C2, C4, V4 rows: [D4 all, inj, Q8 all, inj] | [ [ 6, 5, 2, 1 ], [ 8, 2, 8, 6 ], [ 28, 12, 4, 0 ] ] | agrees |
| x.grp.products.homs-and-automorphisms-of-products.18 | line Y witness: hom(C2,D4), divides 8? | [ 6, false ] | agrees |
| x.grp.products.homs-and-automorphisms-of-products.21 | C6xC6 ~ (C2xC2)x(C3xC3) | true | agrees |
| grp.products.false-automorphisms-preserve-factors | C2xC2 swap: bijective hom, image of C2x0 = C2x0? | [ true, false ] | agrees |
| grp.products.false-automorphisms-preserve-factors | S3xC2, psi(g,c)=(g,c+sgn g): hom?, bijective?, psi(S3x1)=S3x1?, psi(S3x1) = graph of sign?, iso type | [ true, true, false, true, "S3" ] | agrees |

### Discrepancies

None.

## 05-goursat.md

Checked: 35 claims in 31 units. Not CAS-checkable: 15. Finite, checkable, not checked: 2. No discrepancy found in 35 claims.

Not CAS-checkable: the general proofs and the definition; `grp.products.eg-congruent-pairs-of-integers` (integers); the prove and order-lines exercises 05, 10, 14, 19. Exercise 09 (find-flaw) and the counterexample of exercise 11 (fill-step) are computed, and so are the two quintuples of `grp.products.eg-graph-of-a-homomorphism`, with a sweep of its graph criterion over $|G|, |H| \le 6$. The diagonal-subgroup sweep covers $|G| \le 12$ (at $\le 16$ it took over 200 s).

Finite, checkable, not checked: `grp.products.fibre-product`, `grp.products.subdirect-is-fibre-product`.

Not CAS-checkable: `grp.products.subdirect-product` (definition), `grp.products.goursat.proof-graph-of-an-isomorphism` (proof), `grp.products.goursat.proof-two-projections-one-quotient` (proof), `grp.products.fibre-product.proof-read-off-the-data` (proof), `grp.products.subdirect-is-fibre-product.proof-compose-with-the-isomorphism` (proof), `grp.products.normal-subgroup-meeting-factors-trivially.proof-commutator-falls-on-an-axis` (proof), `grp.products.diagonal-subgroup.proof-shear-to-a-product` (proof), `grp.products.diagonal-subgroup.proof-goursat-data-of-an-overgroup` (proof), `grp.products.subgroups-of-cp-squared.proof-count-generators` (proof), `grp.products.subgroups-of-cp-squared.proof-graphs-and-one-vertical-line` (proof), `grp.products.eg-congruent-pairs-of-integers` (example), `x.grp.products.goursat.05` (exercise/prove), `x.grp.products.goursat.10` (exercise/order-lines), `x.grp.products.goursat.14` (exercise/prove), `x.grp.products.goursat.19` (exercise/prove).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.products.pair-subgroups-of-two-small-grids | C2xC2: #subgroups, #products | [ 5, 4 ] | agrees |
| grp.products.pair-subgroups-of-two-small-grids / eg-subgroups-of-c2-times-c4 | C2xC4: #subgroups, #products, sorted [\|L\|,\|A\|,\|A0\|,\|B\|,\|B0\|] | [ 8, 6, [ [ 1, 1, 1, 1, 1 ], [ 2, 1, 1, 2, 2 ], [ 2, 2, 1, 2, 1 ], [ 2, 2, 2, 1, 1 ], [ 4, 1, 1, 4, 4 ], [ 4, 2, 1, 4, 2 ], [ 4, 2, 2, 2, 2 ], [ 8, 2, 2, 4, 4 ] ] ] | agrees |
| grp.products.goursat | sweep \|G\|,\|H\|<=8: \|L\| = \|A\|\|B0\| = \|A0\|\|B\| for every subgroup; failures | [  ] | agrees |
| grp.products.goursat (bijection, counted) | sweep \|G\|,\|H\|<=6: #Sub(GxH) = sum over matching sections of \|Aut(quotient)\|; failures | [  ] | agrees |
| grp.products.eg-count-subgroups-of-s3-squared | #Sub(S3xS3), #products, sections of S3 by quotient id | [ 60, 36, [ [ [ 1, 1 ], 6 ], [ [ 2, 1 ], 4 ], [ [ 3, 1 ], 1 ], [ [ 6, 1 ], 1 ] ] ] | agrees |
| grp.products.eg-equal-sign-pairs | \|Esg\|, normal, subdirect, [A,A0,B,B0] | [ 18, true, true, [ 6, 3, 6, 3 ] ] | agrees |
| grp.products.eg-a5-times-a4-no-subdirect | #subdirect products of A5xA4 (should be 1); quotient orders of A4 | [ 1, [ 1, 3, 12 ] ] | agrees |
| grp.products.false-subdirect-is-everything | subdirect products of C2xC2 (orders) | [ 2, 4 ] | agrees |
| grp.products.false-subgroup-count-multiplies | #Sub C2, C2xC2, S3, S3xC2 | [ 2, 5, 6, 16 ] | agrees |
| grp.products.false-normal-subgroups-are-products / x.grp.products.goursat.12 | S3xS3: #normal, #normal non-products; A5xA5 #normal | [ 10, 1, 4 ] | agrees |
| grp.products.false-normal-subgroups-are-products | sweep \|G\|,\|H\|<=8: Goursat quotient of a normal subgroup is abelian; failures | [  ] | agrees |
| grp.products.false-subdirect-of-simple-is-everything | A5xA5 subdirect products: orders; diag order | [ [ 60, 120 ], [ 3600, 1 ] ] | agrees |
| grp.products.false-goursat-quotient-is-a-common-quotient | \|L\|, [A,A0,B,B0], quotient orders of S3 | [ 3, [ 3, 1, 3, 1 ], [ 1, 2, 6 ] ] | agrees |
| grp.products.diagonal-subgroup | sweep \|G\|<=12: #subgroups containing diagonal = #normal subgroups; diag maximal <=> simple; failures | [  ] | agrees |
| grp.products.subgroups-of-cp-squared | [p, #order p, #all] p=2,3,5,7 | [ [ 2, 3, 5 ], [ 3, 4, 6 ], [ 5, 6, 8 ], [ 7, 8, 10 ] ] | agrees |
| grp.products.normal-subgroup-meeting-factors-trivially | sweep \|G\|,\|H\|<=8: such N central; failures | [  ] | agrees |
| x.grp.products.goursat.01 | C3xC3: #subgroups, sorted [\|A\|,\|A0\|,\|B\|,\|B0\|] | [ 6, [ [ 1, 1, 1, 1 ], [ 1, 1, 3, 3 ], [ 3, 1, 3, 1 ], [ 3, 1, 3, 1 ], [ 3, 3, 1, 1 ], [ 3, 3, 3, 3 ] ] ] | agrees |
| x.grp.products.goursat.02 | \|M\|, cyclic, product? | [ 6, true, true ] | agrees |
| x.grp.products.goursat.03 | \|K\|, \|HK\|, \|H cap K\|, \|Z(H)\|, \|Z(K)\|, \|Z(G)\|, #subgroups order 6 with trivial centre, #order 6 | [ 6, 12, 3, 1, 1, 2, 2, 3 ] | agrees |
| x.grp.products.goursat.04 | least \|G\| = \|H\|\|K\| (H,K nontrivial direct factors) with S<>1, S cap H = S cap K = 1 | 4 | agrees |
| x.grp.products.goursat.06 | (c) sweep coprime \|G\|,\|H\|<=12: every subgroup a product; failures | [  ] | agrees |
| x.grp.products.goursat.07 | [W:D]; (e,(123))D equals D(e,(123))? equals some right coset? (GAP products) ; same with the lesson's right-to-left product | [ 6, false, false, false ] | agrees |
| x.grp.products.goursat.08 | S3xC2: #sub, #nonproducts; S3xC3: #sub, #nonproducts | [ [ 16, 4 ], [ 14, 2 ] ] | agrees |
| x.grp.products.goursat.13 | C4xC4 subdirect orders; Q8xQ8 subdirect of order 16 exists | [ [ [ 4, 2 ], [ 8, 1 ], [ 16, 1 ] ], 16 ] | agrees |
| x.grp.products.goursat.15 | D4xQ8: subdirect products by order | [ [ 16, 6 ], [ 32, 9 ], [ 64, 1 ] ] | agrees |
| x.grp.products.goursat.16 | C_p x C_p^2: #subgroups by order, p=2,3,5 | [ [ 2, [ [ 1, 1 ], [ 2, 3 ], [ 4, 3 ], [ 8, 1 ] ], 8 ], [ 3, [ [ 1, 1 ], [ 3, 4 ], [ 9, 4 ], [ 27, 1 ] ], 10 ], [ 5, [ [ 1, 1 ], [ 5, 6 ], [ 25, 6 ], [ 125, 1 ] ], 14 ] ] | agrees |
| x.grp.products.goursat.17 | sweep m,n<=12: #Sub(Cm x Cn) = sum gcd(a,b); failures | [  ] | agrees |
| x.grp.products.goursat.17 | #Sub(C2xC4), #Sub(C4xC4) | [ 8, 15 ] | agrees |
| x.grp.products.goursat.18 | S3xS3: #classes of subgroups; subdirect classes (sizes of classes); graphs of auts conjugate to diag | [ 22, [ [ 6, 6 ], [ 18, 1 ], [ 36, 1 ] ], 6 ] | agrees |
| x.grp.products.goursat.18 | (b) {(c,c)} and {(c,c^-1)} conjugate; non-product classes with quotient order 2: [order, class size] | [ true, [ 9, 3, 3, 1 ] ] | agrees |
| x.grp.products.goursat.20 | (a) witness 1xC2 in C2xC2 is a graph over G? (A = G?) | [ 1, 1, 2, 2 ] | agrees |
| x.grp.products.goursat.09 | #subgroups of Z3xZ3, \|Aut(Z3)\| | [ 6, 2 ] | agrees |
| x.grp.products.goursat.11 | \|L_N\|, product of (e,(12)) and ((13),(13)), its 2nd entry = (1 3 2)?, (13)^-1(132) = (23)?, product in L_N? | [ 12, [ (1,3), (1,3,2) ], true, true, false ] | agrees |
| grp.products.eg-graph-of-a-homomorphism | \|A\|,\|A0\|,\|B\|,\|B0\| for graph of sign S3->C2 (claim 6,3,2,1) and of Z4->Z2 (claim 4,2,2,1) | [ [ 6, 3, 2, 1 ], [ 4, 2, 2, 1 ] ] | agrees |
| grp.products.eg-graph-of-a-homomorphism | sweep \|G\|,\|H\|<=6: #subgroups with A=G and B0=1 equals #Hom(G,H); failures | [  ] | agrees |

### Discrepancies

None.

## 06-infinite-products-and-direct-sums.md

Checked: 11 claims in 11 units. Not CAS-checkable: 39. Finite, checkable, not checked: 0. No discrepancy found in 11 claims.

Almost all of this lesson concerns infinite families and infinite groups. Not CAS-checkable: the definitions, the theorems, the examples on polynomials and power series and on the internal sum, both false statements, and exercises 01 to 03, 06 to 17 and 19 (including the compute exercises 09 and 16 and the example-hunt 07, whose answers are infinite groups). The rows below check the finite instances and finite truncations that the lesson states.

Not CAS-checkable: `grp.products.infinite-direct-product` (definition), `grp.products.support` (definition), `grp.products.direct-sum` (definition), `grp.products.product-universal-property-family` (theorem), `grp.products.homs-from-sum-commuting-images` (theorem), `grp.products.coproduct-of-abelian-groups` (theorem), `grp.products.independence-is-finitary` (theorem), `grp.products.internal-direct-sum` (theorem), `grp.products.cardinality-of-products` (theorem), `grp.products.infinite-direct-product.proof-componentwise-axioms` (proof), `grp.products.direct-sum.proof-count-the-support` (proof), `grp.products.product-universal-property-family.proof-compose-with-projections` (proof), `grp.products.homs-from-sum-commuting-images.proof-multiply-over-the-support` (proof), `grp.products.coproduct-of-abelian-groups.proof-finite-sums-of-images` (proof), `grp.products.independence-is-finitary.proof-words-are-finite` (proof), `grp.products.internal-direct-sum.proof-reduce-to-finitely-many` (proof), `grp.products.internal-direct-sum.proof-collect-by-index` (proof), `grp.products.cardinality-of-products.proof-diagonal-argument` (proof), `grp.products.cardinality-of-products.proof-countable-union` (proof), `grp.products.eg-polynomials-and-power-series` (example), `grp.products.eg-dropping-hypotheses-of-internal-sum` (example), `grp.products.false-sum-equals-product` (false-statement), `grp.products.false-map-out-of-product-determined-by-factors` (false-statement), `x.grp.products.infinite-products-and-direct-sums.01` (exercise/prove), `x.grp.products.infinite-products-and-direct-sums.02` (exercise/prove), `x.grp.products.infinite-products-and-direct-sums.03` (exercise/prove), `x.grp.products.infinite-products-and-direct-sums.06` (exercise/order-lines), `x.grp.products.infinite-products-and-direct-sums.07` (exercise/example-hunt), `x.grp.products.infinite-products-and-direct-sums.08` (exercise/prove), `x.grp.products.infinite-products-and-direct-sums.09` (exercise/compute), `x.grp.products.infinite-products-and-direct-sums.10` (exercise/find-flaw), `x.grp.products.infinite-products-and-direct-sums.11` (exercise/fill-step), `x.grp.products.infinite-products-and-direct-sums.12` (exercise/prove), `x.grp.products.infinite-products-and-direct-sums.13` (exercise/prove), `x.grp.products.infinite-products-and-direct-sums.14` (exercise/explore), `x.grp.products.infinite-products-and-direct-sums.15` (exercise/prove), `x.grp.products.infinite-products-and-direct-sums.16` (exercise/compute), `x.grp.products.infinite-products-and-direct-sums.17` (exercise/prove), `x.grp.products.infinite-products-and-direct-sums.19` (exercise/prove).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.products.pair-binary-sequences | codes of {1,3}, {4}; \|C2^n\| n=1..5 | [ 5, 8, [ 2, 4, 8, 16, 32 ] ] | agrees |
| grp.products.eg-functions-into-a-group | \|S3 x S3\| | 36 | agrees |
| grp.products.eg-supports | a (first 8), b^-1, ab (first 8), supp ab | [ [ 1, 2, 1, 4, 1, 6, 1, 8 ], [ 1, 1, 1/2, 1, 1/3, 1, 1, 1 ], [ 1, 2, 2, 4, 3, 6, 1, 8 ], [ 2, 3, 4, 5, 6, 8 ] ] | agrees |
| grp.products.eg-roots-of-unity | 3/4 + 1/3 - 1 = 1/12; orders of e(3/4), e(1/3) | [ 1/12, 4, 3 ] | agrees |
| grp.products.eg-finitary-permutations | (1,2) conj by (2,n+1), n=5 [relabel: GAP x^g] | (1,6) | agrees |
| grp.products.false-sum-is-coproduct-of-groups | lesson (123)(12), (12)(123); S3 has element of order 6? | [ (1,3), (2,3), false ] | agrees |
| grp.products.false-product-of-torsion-is-torsion | first m<=2000 with m*z = 0 on places 1..m+1 (fail = none) | fail | agrees |
| x.grp.products.infinite-products-and-direct-sums.04 | order of x = lcm(2,3,4); y order (places 2..40); z: first m<=2000 killing places 2..m+1 | [ 12, 2, fail ] | agrees |
| x.grp.products.infinite-products-and-direct-sums.05 | (d) A5xA5 simple? | false | agrees |
| x.grp.products.infinite-products-and-direct-sums.18 | rank over F2 of b_1..b_n, n=1..12; b_1+...+b_6 (n=6) | [ [ 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12 ], [ 0, 0, 0, 0, 0, 1 ] ] | agrees |
| x.grp.products.infinite-products-and-direct-sums.20 | \|Hom(S_n, C2)\| n=2..7 | [ 2, 2, 2, 2, 2, 2 ] | agrees |

### Discrepancies

None.

## 07-semidirect-product.md

Checked: 49 claims in 39 units. Not CAS-checkable: 14. Finite, checkable, not checked: 4. No discrepancy found in 49 claims.

Not CAS-checkable: the general proofs and the definition of the commutation rule. Every exercise of the lesson has at least one row. $C_n \rtimes_t C_m$ is built by hand on pairs, with the lesson's multiplication rule, and its permutation image is used for `IdGroup`.

Finite, checkable, not checked: `grp.products.semidirect-structure`, `grp.products.commutation-rule-product`, `grp.products.semidirect-direct-iff-trivial-action`, `grp.products.semidirect-universal-property`.

Not CAS-checkable: `grp.products.commutation-rule` (definition), `grp.products.semidirect-product-is-a-group.proof-check-the-axioms` (proof), `grp.products.semidirect-product-is-a-group.proof-realise-as-permutations` (proof), `grp.products.semidirect-structure.proof-projection-and-inclusions` (proof), `grp.products.semidirect-inverse-and-powers.proof-induct-on-the-exponent` (proof), `grp.products.commutation-rule-powers.proof-conjugate-repeatedly` (proof), `grp.products.commutation-rule-powers.proof-compose-power-maps` (proof), `grp.products.commutation-rule-product.proof-move-b-to-the-right` (proof), `grp.products.semidirect-direct-iff-trivial-action.proof-normal-complement-commutes` (proof), `grp.products.semidirect-direct-iff-trivial-action.proof-conjugate-the-complement` (proof), `grp.products.semidirect-abelian-iff.proof-reduce-to-direct-product` (proof), `grp.products.semidirect-abelian-iff.proof-from-the-centre` (proof), `grp.products.semidirect-centre.proof-test-on-two-kinds-of-generator` (proof), `grp.products.semidirect-universal-property.proof-define-on-the-two-factors` (proof).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.products.pair-triangle-and-affine-maps | s r s^-1 (lesson right-to-left, = GAP r^s) = r^-1; r^i s^j distinct | [ true, 6 ] | agrees |
| grp.products.pair-triangle-and-affine-maps | (1,1)(2,1); rs*r^2s = r^2 in S3; (1,0)(0,1); (0,1)(1,0) | [ [ 2, 0 ], true, [ 1, 1 ], [ 2, 1 ] ] | agrees |
| grp.products.pair-triangle-and-affine-maps | affine (1,2)(4,3); (4,3)(1,2); composition check f_{b,a} o f_{d,c} on Z/5 | [ [ 4, 1 ], [ 2, 1 ], true ] | agrees |
| grp.products.semidirect-product | Case 2 = C5 x\|_2 C4 via (b,j)->(b,2^j): homomorphism | true | agrees |
| grp.products.semidirect-product-is-a-group | associativity for C_n x\|_t C_m, [n,t,m] in family | [ [ [ 3, 2, 2 ], true ], [ [ 4, 3, 2 ], true ], [ [ 5, 2, 4 ], true ], [ [ 7, 2, 3 ], true ], [ [ 9, 4, 3 ], true ], [ [ 4, 3, 4 ], true ], [ [ 8, 3, 2 ], true ], [ [ 8, 5, 2 ], true ], [ [ 13, 3, 3 ] ... | agrees |
| grp.products.semidirect-product-is-a-group | inverse formula (phi_{h^-1}(-n), -h) correct, family | true | agrees |
| grp.products.semidirect-inverse-and-powers | power formula, family, k<=12 | true | agrees |
| grp.products.commutation-rule-powers | rationals example: b a b^-1 = x+2; b^-1 a b = x+1/2 | [ [ 2, 3, 11/3 ], [ 1/2, 3/2, 13/6 ] ] | agrees |
| grp.products.semidirect-abelian-iff / semidirect-centre | centre of C_n x\|_t C_m via theorem conditions = brute force, family | true | agrees |
| grp.products.eg-dihedral | C_n x\|_{-1} C_2 ~ D_n (DihedralGroup(2n)) for n=3..12; n=1,2 abelian | [ [ true, true, true, true, true, true, true, true, true, true ], [ true, true ] ] | agrees |
| grp.products.eg-dihedral | infinite dihedral composition rule on samples k,m in [-5..5], x in [-5..5] | true | agrees |
| grp.products.eg-order-21 | 2^3 mod 7; (1,1)(1,0); (1,0)(1,1); (4,2)(3,2); (1,1)^3; ord(1,0); IdGroup; nonabelian | [ 1, [ 3, 1 ], [ 2, 1 ], [ 2, 1 ], [ 0, 0 ], 7, [ 21, 1 ], 1 ] | agrees |
| grp.products.eg-order-20-affine | 2^j mod 5; C5 x\|_2 C4 ~ F20 ([20,3]); Aut(C5) order | [ [ 1, 2, 4, 3 ], [ 20, 3 ], 4 ] | agrees |
| grp.products.eg-a4 | c u c^-1 = w, c w c^-1 = v, c v c^-1 = u (lesson right-to-left = GAP x^c); V normalised; A4 = V x\| <c> | [ true, true, true, true, 12, true ] | agrees |
| grp.products.eg-only-the-trivial-action | \|Aut C5\|,\|Aut C3\|,\|Aut C7\|; #Hom(C3,Aut C5),#Hom(C5,Aut C3),#Hom(C5,Aut C7); #nontrivial Hom(A5, Aut C7) | [ 4, 2, 6, 1, 1, 1, 0 ] | agrees |
| grp.products.eg-c4-by-c4 | (0,1)(1,0); (1,0)(0,1); involutions; order stats; IdGroup | [ [ 3, 1 ], [ 1, 1 ], [ [ 0, 2 ], [ 2, 0 ], [ 2, 2 ] ], [ [ 1, 1 ], [ 2, 3 ], [ 4, 12 ] ], [ 16, 4 ] ] | agrees |
| grp.products.false-semidirect-of-abelian-is-abelian | (1,0)(0,1), (0,1)(1,0) in C3 x\|_{-1} C2; ~ S3 | [ [ 1, 1 ], [ 2, 1 ], [ 6, 1 ] ] | agrees |
| grp.products.false-semidirect-powers-coordinatewise | (1,1)^2 and order of (1,1) in C3 x\|_{-1} C2 | [ [ 0, 0 ], 2 ] | agrees |
| grp.products.false-semidirect-symmetric | \|Aut(C2)\|; C2xC3 cyclic, (1,1) order | [ 1, true, 6 ] | agrees |
| grp.products.false-semidirect-centre-is-product | Z(C3x\|C2) size; Z(S3x\|C2) with phi_c = conj by (1,2); Z(S3) | [ 1, [ [ (), 0 ], [ (1,2), 1 ] ], 1 ] | agrees |
| grp.products.false-semidirect-needs-only-a-map | xy; (xy)z; yz; x(yz) | [ [ 0, 0 ], [ 1, 0 ], [ 1, 2 ], [ 2, 0 ] ] | agrees |
| grp.products.false-semidirect-twist-by-bijections | (0,1)(0,0); two-sided identities among pairs | [ [ 1, 1 ], [  ] ] | agrees |
| x.grp.products.semidirect-product.01 | (a) (3,1)(5,2); (5,2)(3,1); (3,1)^-1; ord(3,1); ord(3,0) | [ [ 6, 0 ], [ 3, 0 ], [ 2, 2 ], 3, 7 ] | agrees |
| x.grp.products.semidirect-product.01 | (b) (1,1)(1,0); (1,0)(1,1); (1,0)^-1; (1,1)^-1; ~D4 | [ [ 0, 1 ], [ 2, 1 ], [ 3, 0 ], [ 1, 1 ], true ] | agrees |
| x.grp.products.semidirect-product.02 | a b a^-1 = b^2; (b^3a^2)(b^5a^2) = b^2 a; (b^3a^2)^-1 = b a; slip value b^4 differs | [ true, true, true, false ] | agrees |
| x.grp.products.semidirect-product.02 | (a) formula b^{i+u k^v} a^{v+j} in C7x\|_2C3, all i,u in Z7, v,j in 0..2 | true | agrees |
| x.grp.products.semidirect-product.03 | (b) (1,0)(0,1)(1,0)^-1 in C3x\|C2; (d) (e,h)(n,e) distinct for all (h,n), family | [ [ 2, 1 ], true ] | agrees |
| x.grp.products.semidirect-product.04 | S3 order stats; (1,1)^2 | [ [ [ 1, 1 ], [ 2, 3 ], [ 3, 2 ] ], [ 0, 0 ] ] | agrees |
| x.grp.products.semidirect-product.05 | (c) real: (2,0)(1,1), (1,1)(2,0); (e) (1,1)(a,0)(1,-1) for a=2,3,-1/2; (1,1)(1,-1); Z/7 stand-in assoc | [ [ 2, 2 ], [ 2, 1 ], [ [ 2, -1 ], [ 3, -2 ], [ -1/2, 3/2 ] ], [ 1, 0 ], true ] | agrees |
| x.grp.products.semidirect-product.06 | #Hom: C2->Aut C8, C3->Aut C7, C4->Aut C5, C3->Aut V4, C2->Aut(C3xC3) | [ 4, 3, 4, 3, 14 ] | agrees |
| x.grp.products.semidirect-product.07 | order stats C5x\|_2C4; C9x\|_4C3; IdGroup of second, exponent | [ [ [ 1, 1 ], [ 2, 5 ], [ 4, 10 ], [ 5, 4 ] ], [ [ 1, 1 ], [ 3, 8 ], [ 9, 18 ] ], [ 27, 4 ], 9 ] | agrees |
| x.grp.products.semidirect-product.08 | (a) centres of C_n x\|_{-1} C_2, n=1..30, vs answer | true | agrees |
| x.grp.products.semidirect-product.08 | (b) Z(C7x\|_2C3); (c) Z(C4x\|_{-1}C4) | [ [ [ 0, 0 ] ], [ [ 0, 0 ], [ 0, 2 ], [ 2, 0 ], [ 2, 2 ] ] ] | agrees |
| x.grp.products.semidirect-product.09 | line (e) false: phi_k(phi_{k^-1}(m^-1)) vs phi_k(m^-1)phi_{k^-1}(m^-1) in C7x\|_2C3, k=1, m=1 | [ 6, 1 ] | agrees |
| x.grp.products.semidirect-product.10 | S3x\|C2 (conj by (1,2)) ~ S3xC2; action nontrivial | [ true, true ] | agrees |
| x.grp.products.semidirect-product.11 | elements of order q mod p: (11,5),(13,3),(19,3); groups nonabelian; #nonabelian of order 15 | [ [ [ 3, 4, 5, 9 ], [ 3, 9 ], [ 7, 11 ] ], [ true, true, true ], 0 ] | agrees |
| x.grp.products.semidirect-product.12 | #Hom(G21, C3) surj; #Hom(G21, C7) | [ 2, 1 ] | agrees |
| x.grp.products.semidirect-product.13 | classes of C7x\|_2C3 (sorted sizes, small ones); classes of C5x\|_2C4 sizes | [ [ 1, 7, 7, 3, 3 ], [ [ [ 1, 0 ], [ 2, 0 ], [ 4, 0 ] ], [ [ 3, 0 ], [ 5, 0 ], [ 6, 0 ] ] ], [ 1, 4, 5, 5, 5 ], [ [ 1 ], [ 2 ], [ 3 ] ] ] | agrees |
| x.grp.products.semidirect-product.14 | C(N-hat)=N-hat in C7x\|C3, C5x\|C4, C9x\|_4 C3(phi injective); S3 trivial H; C3xC2 | [ [ [ 7, 2, 3 ], true ], [ [ 5, 2, 4 ], true ], [ [ 9, 4, 3 ], true ], [ [ 3, 1, 2 ], false ] ] | agrees |
| x.grp.products.semidirect-product.15 | \|G'\| of C_n x\|_{-1} C_2 vs n/gcd(n,2), n=1..20; \|G'\| of C5x\|_2C4; commutator (x,0),(0,1) in C5x\|C4 | [ true, 5, [ [ 0, 0 ], [ 4, 0 ], [ 3, 0 ], [ 2, 0 ], [ 1, 0 ] ] ] | agrees |
| x.grp.products.semidirect-product.16 | sweep primes p<=60, q\|p-1, all t of order q: order counts 1, p-1, p(q-1); failures | [  ] | agrees |
| x.grp.products.semidirect-product.17 | (a) rho,sigma on Z/n generate group ~ D_n, n=3..10; (b) affine maps of Z/p ~ C_p x\|_g C_{p-1}, p=5,7,11 | [ [ true, true, true, true, true, true, true, true ], [ true, true, true ] ] | agrees |
| x.grp.products.semidirect-product.18 | (b) n=8: t list; involutions for t=3,5,7; pairwise non-iso | [ [ 1, 3, 5, 7 ], [ 5, 3, 9 ], 3 ] | agrees |
| x.grp.products.semidirect-product.18 | (b) n=12: t; t=5 ~ S3xC4; t=7 ~ C3xD4; centres for t=1,5,7,11 | [ [ 1, 5, 7, 11 ], true, true, [ 24, 4, 6, 2 ] ] | agrees |
| x.grp.products.semidirect-product.18 | (b) n=15: t; t=4 ~ C3xD5; t=11 ~ S3xC5; centres t=1,4,11,14 | [ [ 1, 4, 11, 14 ], true, true, [ 30, 3, 5, 1 ] ] | agrees |
| x.grp.products.semidirect-product.18 | (c) n in 3..30 with t^2=1, t<>+-1; criterion mismatches n<=300; #solutions = 2^(r+c) mismatches n<=300 | [ [ 8, 12, 15, 16, 20, 21, 24, 28, 30 ], [  ], [  ] ] | agrees |
| x.grp.products.semidirect-product.19 | b^m a b^-m = a^{t^m} and t^m = 1 mod n in C7x\|_2C3, C5x\|_2C4, C9x\|_4C3 | [ [ true ], [ true ], [ true ] ] | agrees |
| x.grp.products.semidirect-product.20 | D_inf: (0,1)^2, (1,1)^2, (1,1)(0,1), (1,0)(a,1)(-1,0) for a=0..3, (a+2,1)(a,1) | [ [ 0, 0 ], [ 0, 0 ], [ 1, 0 ], [ [ 2, 1 ], [ 3, 1 ], [ 4, 1 ], [ 5, 1 ] ], [ [ 2, 0 ], [ 2, 0 ], [ 2, 0 ], [ 2, 0 ] ] ] | agrees |
| grp.products.semidirect-product (connections, Q8) | elements inducing conj by i; their orders; involutions Q8x\|C2, Q8xC2 | [ [ (1,2,3,4)(5,6,7,8), (1,4,3,2)(5,8,7,6) ], [ 4, 4 ], 7, 3 ] | agrees |

### Discrepancies

None.

## 08-internal-semidirect-product.md

Checked: 37 claims in 32 units. Not CAS-checkable: 16. Finite, checkable, not checked: 5. No discrepancy found in 37 claims.

Not CAS-checkable: the general proofs and the definition; `grp.products.eg-orthogonal-by-a-reflection` (real orthogonal group); the fill-step and prove exercises 02, 03, 04, 11. Sweep ranges: retractions $|G| \le 12$, finite criterion $\le 24$, exercise 7(d) $\le 48$, exercise 15 $\le 24$, exercise 21 $\le 60$.

Finite, checkable, not checked: `grp.products.internal-semidirect-product`, `grp.products.semidirect-relabel-factors`, `grp.products.semidirect-unique-factorisation`, `grp.products.semidirect-intermediate-subgroups`, `grp.products.semidirect-iterated`.

Not CAS-checkable: `grp.products.semidirect-decomposition` (definition), `grp.products.internal-semidirect-product.proof-move-h-past-n` (proof), `grp.products.internal-semidirect-product.proof-by-universal-property` (proof), `grp.products.semidirect-relabel-factors.proof-carry-the-twisted-rule` (proof), `grp.products.semidirect-unique-factorisation.proof-second-isomorphism` (proof), `grp.products.semidirect-unique-factorisation.proof-project-onto-h` (proof), `grp.products.semidirect-finite-criterion.proof-count-the-product-set` (proof), `grp.products.semidirect-finite-criterion.proof-injective-multiplication-map` (proof), `grp.products.semidirect-by-retraction.proof-kernel-and-image` (proof), `grp.products.semidirect-intermediate-subgroups.proof-dedekind-law` (proof), `grp.products.semidirect-iterated.proof-check-the-three-conditions` (proof), `grp.products.eg-orthogonal-by-a-reflection` (example), `x.grp.products.internal-semidirect-product.02` (exercise/fill-step), `x.grp.products.internal-semidirect-product.03` (exercise/prove), `x.grp.products.internal-semidirect-product.04` (exercise/prove), `x.grp.products.internal-semidirect-product.11` (exercise/prove).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.products.pair-s3-and-c6-conjugation | c^i t^j (lesson products) = e,c,c^2,t,(1 3),(2 3); t c t^-1; (ct)(c^2t); (1 3)(2 3) | [ [ (), (1,2,3), (1,3,2), (1,2), (1,3), (2,3) ], (1,3,2), (1,3,2), (1,3,2) ] | agrees |
| grp.products.pair-s3-and-c6-conjugation | rule (c^i t^j)(c^k t^l) = c^{i+(-1)^j k} t^{j+l} for all exponents | true | agrees |
| grp.products.semidirect-finite-criterion | sweep \|G\|<=24: every (N normal, H, trivial meet, \|N\|\|H\|=\|G\|) has NH=G; failures | [  ] | agrees |
| grp.products.semidirect-by-retraction | sweep \|G\|<=12: #idempotent endos = #pairs (N,H) incl. trivial ones; failures | [  ] | agrees |
| grp.products.eg-sn-by-a-transposition | n=3..6: A_n cap <(1 2)> trivial, \|A_n\|\|T\|=n!; (1 3)(1 2)(1 3) (lesson); conj (1 2 3) by (1 2) | [ [ true, true, true, true ], (2,3), (1,3,2) ] | agrees |
| grp.products.eg-s4-over-klein | V normal in S4; V cap P; sigma y_j sigma^-1 = y_{sigma(j)} for all sigma in P; phi: P -> Aut(V) bijective; c cycles y1->y2->y3 | [ true, 1, true, 6, 6, [ 2, 3, 1 ] ] | agrees |
| grp.products.eg-d4-two-ways | s r s^-1 = r^-1; rs, r^2, r^2s, r^3s (lesson products); V normal; s acts on V | [ true, (1,2)(3,4), (1,3)(2,4), (1,3), (1,4)(2,3), true, [ (1,3)(2,4), (1,4)(2,3), (1,2)(3,4) ] ] | agrees |
| grp.products.eg-gl-by-diagonal | GL(2,3), GL(3,2), GL(2,5), GL(3,3): D = {diag(a,1..)} meets SL trivially, \|SL\|\|D\| = \|GL\|, D normal? | [ [ [ 2, 3 ], 1, true, false ], [ [ 3, 2 ], 1, true, true ], [ [ 2, 5 ], 1, true, false ], [ [ 3, 3 ], 1, true, false ] ] | agrees |
| grp.products.eg-triangular-by-diagonal | diag(a,d) u_b diag(a,d)^-1 = u_{a b d^-1} over F5, all a,d,b | true | agrees |
| grp.products.eg-affine-maps | Z/7 stand-in: f_{a,0} o f_{1,b} o f_{a,0}^-1 = x+ab | true | agrees |
| grp.products.eg-no-decomposition | [#complements of G in G, #subgroups, #nontrivial decomps] for C4, C9, Q8; Q8 nontrivial subgroups all contain -1 | [ [ [ 1, 3, 0 ], [ 1, 3, 0 ], [ 1, 6, 0 ] ], true ] | agrees |
| grp.products.false-quotient-lifts-to-subgroup | C4: complements of <2>; smallest group with a normal subgroup lacking a complement | [ 0, [ 4, 1 ] ] | agrees |
| grp.products.false-trivial-intersection-not-needed | Q8: \|<i><j>\|, \|<i> cap <j>\|, <i> normal | [ 8, 2, true ] | agrees |
| grp.products.false-nonsimple-groups-split | smallest nonabelian group with no nontrivial decomposition; nonabelian groups of order<8 | [ [ 8, 4 ], 1 ] | agrees |
| grp.products.false-subgroups-of-semidirect-split | K=<(1 3)>: K cap A3, K cap <(1 2)>; (1 2 3)(1 2) lesson product | [ 1, 1, (1,3) ] | agrees |
| grp.products.false-exact-factorisation-is-semidirect | C cap P; \|CP\|; C normal?; P normal?; (1 2)(1 2 3 4)(1 2) lesson; orders of normal subgroups of S4; S4 ~ C4x\|S3 or S3x\|C4 possible? | [ 1, 24, false, false, (1,3,4,2), [ 24, 12, 4, 1 ], false ] | agrees |
| x.grp.products.internal-semidirect-product.01 | (a) (1 2 4) = y1 c^2; (1 3 4) = y1 c; (b) (1 2 4)(1 3 4) = y2; c^2 y1 c^-2 = y3 | [ true, true, true, true ] | agrees |
| x.grp.products.internal-semidirect-product.05 | [normal N (order), #complements] and totals for S3, D4, Q8, A4, S4 | [ [ [ 6, 1 ], [ [ 3, [ 3, 1 ], 3 ] ], 3 ], [ [ 8, 3 ], [ [ 4, [ 4, 2 ], 2 ], [ 4, [ 4, 2 ], 2 ], [ 4, [ 4, 1 ], 4 ] ], 8 ], [ [ 8, 4 ], [  ], 0 ], [ [ 12, 3 ], [ [ 4, [ 4, 2 ], 4 ] ], 4 ], [ [ 24, 12  ... | agrees |
| x.grp.products.internal-semidirect-product.05/06 | D4: complements of <r> as generators; of the two Klein subgroups | [ [ [ (2,4) ], [ (1,3) ], [ (1,2)(3,4) ], [ (1,4)(2,3) ] ], [ [ [ (1,2)(3,4), (1,3)(2,4), (1,4)(2,3) ], [ [ (2,4) ], [ (1,3) ] ] ], [ [ (2,4), (1,3), (1,3)(2,4) ], [ [ (1,2)(3,4) ], [ (1,4)(2,3) ] ] ] ... | agrees |
| x.grp.products.internal-semidirect-product.06 | conj classes of complements: A3 in S3; <r> in D4; <a> in V4 (sizes of classes) | [ [ 3 ], [ [ [ (2,4) ], [ (1,3) ] ], [ [ (1,2)(3,4) ], [ (1,4)(2,3) ] ] ], [ 1, 1 ] ] | agrees |
| x.grp.products.internal-semidirect-product.07 | (a) C4 <2> complements; (b) Q8 <i> complements; (d) sweep \|G\|<=48, coprime normal N: a subgroup of order [G:N] exists; failures | [ 0, 0, [  ] ] | agrees |
| x.grp.products.internal-semidirect-product.08 | D_2n, n=2..12: [n,\|E\|,E normal,E~D_n,ord(rho sigma),rho sigma notin E, normal complement exists, n odd] | [ [ 2, 4, true, true, 2, true, false, false ], [ 3, 6, true, true, 2, true, true, true ], [ 4, 8, true, true, 2, true, false, false ], [ 5, 10, true, true, 2, true, true, true ], [ 6, 12, true, true,  ... | agrees |
| x.grp.products.internal-semidirect-product.08 | centres: \|Z(D_2n)\| vs \|Z(D_n x C2)\| for n=2,4,6; D2xC2 abelian | [ [ 2, 2, 8, true ], [ 4, 2, 4, false ], [ 6, 2, 4, false ] ] | agrees |
| x.grp.products.internal-semidirect-product.09 | (a) D normal in GL? (b,c) [n,q, SL has normal complement, = scalars, gcd(n,q-1)=1] | [ [ [ 2, 2 ], true, true ], [ [ 2, 3 ], false, false ], [ [ 2, 4 ], true, true ], [ [ 2, 5 ], false, false ], [ [ 3, 2 ], true, true ], [ [ 3, 3 ], true, true ], [ [ 3, 4 ], false, false ], [ [ 2, 7 ] ... | agrees |
| x.grp.products.internal-semidirect-product.10 | \|B\|; U normal; T ~ C4xC4; kernel of T on U (size, scalar); #complements of U; any normal | [ 80, true, [ 4, 4 ], [ [ [ Z(5)^0, 0*Z(5) ], [ 0*Z(5), Z(5)^0 ] ], [ [ Z(5)^3, 0*Z(5) ], [ 0*Z(5), Z(5)^3 ] ], [ [ Z(5)^2, 0*Z(5) ], [ 0*Z(5), Z(5)^2 ] ], [ [ Z(5), 0*Z(5) ], [ 0*Z(5), Z(5) ] ] ], 5, ... | agrees |
| x.grp.products.internal-semidirect-product.12 | (a,b) [\|K\|, \|K cap P\| , K cap P gens, normal] for V<=K<=S4; (c) A3<=K<=S3 | [ [ [ 4, 1, true ], [ 8, 2, false ], [ 8, 2, false ], [ 8, 2, false ], [ 12, 3, true ], [ 24, 6, true ] ], 2 ] | agrees |
| x.grp.products.internal-semidirect-product.13 | (a) C4xC2: #complements of <(0,1)>, of <(2,0)>; (b) C4xC2xC2: C4 and V4 factors complementary | [ 2, 0, [ 1, 16 ] ] | agrees |
| x.grp.products.internal-semidirect-product.14 | Q8: order of j; <i> cap <j>; #elements of order 2 | [ 4, 2, 1 ] | agrees |
| x.grp.products.internal-semidirect-product.15 | sweep \|G\|<=24 all decompositions: (a),(c),(d); failures | [  ] | agrees |
| x.grp.products.internal-semidirect-product.15 | (b) D4: <r^2> complements | 0 | agrees |
| x.grp.products.internal-semidirect-product.16 | line G false: trivial endo of C2 idempotent, not injective | [ 2, 1 ] | agrees |
| x.grp.products.internal-semidirect-product.17 | #idempotent endos: C4, V4, S3, Q8 | [ 2, 8, 5, 2 ] | agrees |
| x.grp.products.internal-semidirect-product.18 | (a) chain normal & complements; (b) factorisations; (c) W normal in S4 | [ [ true, 1, true, 1, true ], true, true, (1,3,4), (1,4)(2,3), false, (1,4)(2,3) ] | agrees |
| x.grp.products.internal-semidirect-product.19 | [id, C3 normal(unique), Q normal(unique), Sylow2 cyclic, abelian] for all 5 groups of order 12; ids of C12,C6xC2,D6,Dic3,A4 | [ [ [ [ 12, 1 ], true, false, true, false ], [ [ 12, 2 ], true, true, true, true ], [ [ 12, 3 ], false, true, false, false ], [ [ 12, 4 ], true, false, false, false ], [ [ 12, 5 ], true, true, false,  ... | agrees |
| x.grp.products.internal-semidirect-product.20 | (a) i^2=j^2=k^2=-I; jk=i, ki=j, ji=-k; \|Q\|, Q~Q8, normal; det x, ord x; x i x^-1 = j, x j x^-1 = k, x k x^-1 = i | [ true, true, true, true, true, true, [ [ Z(3)^0, Z(3) ], [ Z(3), Z(3) ] ], 8, true, true, Z(3)^0, 3, true, true, true ] | agrees |
| x.grp.products.internal-semidirect-product.20 | (b) #involutions in SL(2,3); complements of centre; (c) SL(2,3) ~ C2xA4?; SL/Z ~ A4 | [ 1, 0, false, true ] | agrees |
| x.grp.products.internal-semidirect-product.21 | sweep \|G\|<=60: N abelian normal, coprime index: complements form one class, and N-conjugate; failures | [  ] | agrees |

### Discrepancies

None.

## 09-complements-and-splitting.md

Checked: 34 claims in 34 units. Not CAS-checkable: 17. Finite, checkable, not checked: 0. No discrepancy found in 34 claims.

Not CAS-checkable: the general proofs and the definitions; `grp.products.infinite-cyclic-quotient-splits` and `grp.products.eg-integers-do-not-split` (infinite groups); the prove and fill-step exercises 10, 12, 17. Exercise 18 (find-flaw): the $S_3$ witness of its solution is computed. The theorem sweep covers all normal subgroups of all groups of order at most 24; sections and retractions are counted only for $|G| \le 12$. Exercise sweeps: 14 over abelian groups of order at most 64, 15 up to 60, 19 up to 24.

Not CAS-checkable: `grp.products.complement` (definition), `grp.products.crossed-homomorphism` (definition), `grp.products.infinite-cyclic-quotient-splits` (theorem), `grp.products.split-iff-section.proof-invert-the-restricted-projection` (proof), `grp.products.split-iff-section.proof-through-idempotent-endomorphisms` (proof), `grp.products.complements-are-isomorphic.proof-conjugate-by-the-n-part` (proof), `grp.products.complements-and-crossed-homomorphisms.proof-one-point-in-each-coset` (proof), `grp.products.complements-and-crossed-homomorphisms.proof-measure-the-section` (proof), `grp.products.retraction-gives-direct-factor.proof-kernel-of-the-retraction` (proof), `grp.products.retraction-gives-direct-factor.proof-map-into-the-product` (proof), `grp.products.infinite-cyclic-quotient-splits.proof-define-the-section-on-a-generator` (proof), `grp.products.infinite-cyclic-quotient-splits.proof-exponents-in-the-quotient` (proof), `grp.products.complements-in-intermediate-and-quotient.proof-dedekind-on-the-factorisation` (proof), `grp.products.eg-integers-do-not-split` (example), `x.grp.products.complements-and-splitting.10` (exercise/prove), `x.grp.products.complements-and-splitting.12` (exercise/prove), `x.grp.products.complements-and-splitting.17` (exercise/fill-step).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| grp.products.pair-c4-and-s3-over-c2 | C4 over <a^2>: #complements; S3 over A3: complements (generators), classes | [ 0, [ [ (2,3) ], [ (1,2) ], [ (1,3) ] ], [ [ 3, 1 ] ] ] | agrees |
| grp.products.split-iff-section / complements-are-isomorphic / complements-and-crossed-homomorphisms / retraction-gives-direct-factor / complements-in-intermediate-and-quotient | sweep all proper nontrivial normal N, \|G\|<=24 (sections and retractions counted only for \|G\|<=12): failures [sections, iso, class size & count, retractions, int ... | rec( | agrees |
| grp.products.eg-complements-of-an-in-sn | n=2..8: #complements of A_n = #odd involutions; formula sum over odd k of n!/(2^k k!(n-2k)!); #classes | [ [ 2, 1, 1, 1 ], [ 3, 3, 3, 1 ], [ 4, 6, 6, 1 ], [ 5, 10, 10, 1 ], [ 6, 30, 30, 2 ] ] | agrees |
| x.grp.products.complements-and-splitting.07 | n=6,7,8: #odd involutions (= #complements by the example) and #classes | [ [ 6, 30, 2 ], [ 7, 126, 2 ], [ 8, 448, 2 ] ] | agrees |
| grp.products.eg-complements-of-klein-in-s4 | complements of V4 in S4 = point stabilisers; classes; C_V(Stab 4) | [ true, [ [ 4, 1 ] ], 1 ] | agrees |
| grp.products.eg-complements-in-d4 | complements of <r>: generators; classes; C_N(H); rs, r^3s (lesson right-to-left) | [ [ (2,4), (1,3), (1,2)(3,4), (1,4)(2,3) ], [ [ 2, 2 ] ], 2, (1,2)(3,4), (1,4)(2,3) ] | agrees |
| grp.products.eg-quaternion-in-sl2-and-gl2-f3 | k; \|GL\|,\|SL\|; SL order stats; Q normal in GL; Q = elements of order | 4 in SL \| [ [ [ Z(3)^0, Z(3) ], [ Z(3), Z(3) ] ], 48, 24, [ [ 1, 1 ], [ 2, 1 ], [ 3, 8 ], [ 4, 6 ], [ 6, 8 ] ], true, true ] | agrees |
| grp.products.eg-quaternion-in-sl2-and-gl2-f3 | SL: #complements of Q, classes; C_Q(u); GL: vuv^-1=u^-1; H~S3; H,H' complements; conjugate?; #complements, classes; \|N_GL(<u>)\| | [ 4, [ [ 4, 1 ] ], 2, true, [ 6, 1 ], true, true, false, 8, [ [ 4, 2 ] ], 12 ] | agrees |
| grp.products.eg-infinite-dihedral-complements | finite stand-in D_inf -> D_{2m} (m=5,6): conj of reflections t_m rho_k t_m^-1 = rho_{k+2m}, rho_m rho_k rho_m^-1 = rho_{2m-k} on Z (maps), k,m in -4..4 | true | agrees |
| grp.products.false-complements-conjugate | V4 over <a>: complements, classes; smallest group with non-conjugate complements | [ 2, [ [ 1, 2 ] ], [ 4, 2 ] ] | agrees |
| grp.products.false-complement-passes-to-smaller-normal | D4: centre complements; C4xC2 witness; groups of order <=7 with N proper complemented and M<=N normal uncomplemented | [ 0, [ 2, 0 ], [  ] ] | agrees |
| grp.products.false-cyclic-quotient-splits | C4: complements of <a^2>; orders of a, a^3 | [ 0, 4, 4 ] | agrees |
| grp.products.false-complemented-is-direct-factor | S3: complements of A3 normal?; retractions onto A3 | [ [ false, false, false ], 0 ] | agrees |
| grp.products.false-centre-has-complement | Q8, SL(2,3): complements of the centre; #involutions; D6 centre complements | [ 0, 0, 1, 1, 2 ] | agrees |
| grp.products.false-retraction-without-normality | S3: retraction onto <(1 2)> exists; normal?; (1 3)(1 2)(1 3)^-1 | [ 1, false, (2,3) ] | agrees |
| x.grp.products.complements-and-splitting.01 | A4, Q8: [\|N\|, #complements, classes] for proper nontrivial normal N | [ [ [ 4, 4, [ [ 4, 1 ] ] ] ], [ [ 2, 0, [  ] ], [ 4, 0, [  ] ], [ 4, 0, [  ] ], [ 4, 0, [  ] ] ] ] | agrees |
| x.grp.products.complements-and-splitting.02 | (a) D6: [\|N\|, N ~ , #compl, class sizes, #normal complements] | [ [ 2, [ 2, 1 ], true, 2, [ [ 1, 2 ] ], 2 ], [ 3, [ 3, 1 ], true, 3, [ [ 3, 1 ] ], 0 ], [ 6, [ 6, 1 ], false, 4, [ [ 1, 1 ], [ 3, 1 ] ], 1 ], [ 6, [ 6, 1 ], false, 4, [ [ 1, 1 ], [ 3, 1 ] ], 1 ], [ 6, ... | agrees |
| x.grp.products.complements-and-splitting.02 | (b) Dic3 (=[12,1]): [\|N\|, #compl, classes]; involutions | [ [ [ 2, 0, [  ] ], [ 3, 3, [ [ 3, 1 ] ] ], [ 6, 0, [  ] ] ], 1 ] | agrees |
| x.grp.products.complements-and-splitting.03 | (a)-(g): [split, some complement normal] | [ [ false, false ], [ true, false ], [ true, true ], [ true, false ], [ false, false ], [ true, false ], [ false, false ] ] | agrees |
| x.grp.products.complements-and-splitting.04 | kernel = V4; #sections; image of (1 3) swaps P1,P3; preimages of swap(P1,P3) in the 4 complements | [ true, 4, (1,3), [ [ (2,4) ], [ (1,3) ], [ (1,3) ], [ (2,4) ] ] ] | agrees |
| x.grp.products.complements-and-splitting.05 | [\|K\|, #complements of V4 in K, class sizes in K, K cap Stab(4) gens] for V4<=K<=S4; listed complements are complements | [ [ [ 4, 1, [ [ 1, 1 ] ], [  ] ], [ 8, 2, [ [ 2, 1 ] ], [ (1,2) ] ], [ 8, 2, [ [ 2, 1 ] ], [ (1,3) ] ], [ 8, 2, [ [ 2, 1 ] ], [ (2,3) ] ], [ 12, 4, [ [ 4, 1 ] ], [ (1,2,3), (1,3,2) ] ], [ 24, 4, [ [ 4 ... | agrees |
| x.grp.products.complements-and-splitting.06 | D_n, n=3..12: [n, #complements of rotations, class sizes] | [ [ 3, 3, [ [ 3, 1 ] ] ], [ 4, 4, [ [ 2, 2 ] ] ], [ 5, 5, [ [ 5, 1 ] ] ], [ 6, 6, [ [ 3, 2 ] ] ], [ 7, 7, [ [ 7, 1 ] ] ], [ 8, 8, [ [ 4, 2 ] ] ], [ 9, 9, [ [ 9, 1 ] ] ], [ 10, 10, [ [ 5, 2 ] ] ], [ 11 ... | agrees |
| x.grp.products.complements-and-splitting.08 | (a) D4: N=<r^2,s> complements; M=<r^2> in N; M in D4; (b) C4xC2: K={0,(2,0),(0,1),(2,1)}; (c) Z/3 x\| Z on samples | [ true, true, 0, [ (), (2,4), (1,2)(3,4), (1,4,3,2) ], 0, [ [ 1, 1 ], [ 2, 1 ] ] ] | agrees |
| x.grp.products.complements-and-splitting.08 | (b) groups of order <=7: N<=K normal, N<>1, K<>G, N complemented, K not | [  ] | agrees |
| x.grp.products.complements-and-splitting.09 | (a) least \|G\| with N whose complement classes have different sizes; D6 instance; (b) least \|G\| with complement H ~ N, H not normal | [ 12, [ [ 1, 1 ], [ 3, 1 ] ], 16, [ [ 16, 4 ], false ] ] | agrees |
| x.grp.products.complements-and-splitting.11 | Heisenberg mod p stand-in (p=3,5): centre of UT(3,p) has NO complement? | [ [ 3, true ], [ 5, true ] ] | agrees |
| x.grp.products.complements-and-splitting.13 | (a) C_p x C_p, p=2,3,5,7: each order-p subgroup has p complements; (b) sweep elementary abelian <=2^5,3^3: all subgroups complemented | [ [ [ 2 ], [ 3 ], [ 5 ], [ 7 ] ], true ] | agrees |
| x.grp.products.complements-and-splitting.14 | sweep abelian \|G\|<=64: all subgroups complemented <=> exponent squarefree; failures | [  ] | agrees |
| x.grp.products.complements-and-splitting.15 | sweep \|G\|<=60: G/N cyclic of order coprime to \|N\| => complement; failures | [  ] | agrees |
| x.grp.products.complements-and-splitting.16 | dyadic affine maps on samples: f_{k,b} o f_{l,c} = f_{k+l, 2^k c + b}; f_{0,c} f_{1,0} f_{0,-c} = f_{1,-c}; conj of translation by f_{1,0} = +2b | true | agrees |
| x.grp.products.complements-and-splitting.19 | central N: complement normal and direct; sweep \|G\|<=24 failures | [  ] | agrees |
| x.grp.products.complements-and-splitting.20 | [n, t, IdGroup, #complements, #classes, \|ker(1+a)\|, \|im(1-a)\|] for C4 (t=1,3), C8 (t=1,3,5,7) | [ [ 4, 1, [ 8, 2 ], 2, 2, 2, 1 ], [ 4, 3, [ 8, 3 ], 4, 2, 4, 2 ], [ 8, 1, [ 16, 5 ], 2, 2, 2, 1 ], [ 8, 3, [ 16, 8 ], 4, 1, 4, 4 ], [ 8, 5, [ 16, 6 ], 2, 1, 2, 2 ], [ 8, 7, [ 16, 7 ], 8, 2, 8, 4 ] ] | agrees |
| x.grp.products.complements-and-splitting.20 | V4: identity -> C2^3: #complements, classes; swap (1,2)<->(3,4) action: G = V4 x\| <(1,3)(2,4)> in S4, #complements, classes, id | [ [ 4, 4 ], [ [ 8, 3 ], 2, 1 ] ] | agrees |
| x.grp.products.complements-and-splitting.18 | r(2 3), (r(2 3))^2, r^2, H=<(2 3)> normal in S3? | [ (1,2), (), (1,3,2), false ] | agrees |

### Discrepancies

None.
