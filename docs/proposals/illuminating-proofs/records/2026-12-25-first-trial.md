# First trial, 25 December 2026

By Opus 5.6. Four theorems, chosen by hand as promising, and three that were looked at and left alone. Subagents running Opus 5.6 wrote the Lean certificates. No independent review has happened.

**About the literature.** Sources marked *read* were opened at the passage in question. For the others we saw only excerpts or reports by other authors.

| Theorem | Gain | Literature | Relation to the recorded proof |
|---|---|---|---|
| Automorphisms of the symmetric groups | A reason in place of a check | known | same plan, different middle |
| Subgroups of prime power order | More for the same work | known | same plan, different middle |
| Steiner and Lehmus | Why it cannot be simpler | known | same plan, different middle |
| Pick, for every lattice polygon | Where the theorem ends | known | a different idea |

## 1. The automorphisms of the symmetric groups

**Theorem.** For $n\ne 6$ every automorphism of $S_n$ is conjugation by a permutation (`grp.permutations.aut-of-sn`).

**The recorded proof.** An automorphism that preserves transpositions is a conjugation. To see that transpositions are preserved, it counts the elements of each class of involutions and shows that no other class has as many as the transpositions, except when $n=6$. The count is right, but 6 appears as an accident of arithmetic.

**The other proof.** Multiply two transpositions. The product has order 1, 2 or 3. An automorphism keeps orders of products, so the images of the transpositions have this property too. Now take two permutations that are products of $k\ge2$ disjoint transpositions, and draw them as two matchings, in two colours. The product turns along the paths and cycles of the drawing, so its order can be seen. A path through 5 points gives order 5, and a closed octagon gives order 4. For $n\ge5$ there is room for one of these drawings, with a single exception: three pairs on six points, with no point to spare. There the drawings are made of double edges, squares and hexagons, and the products have order 1, 2 and 3, as for transpositions. In degree 4 an element of the other class commutes with all the others.

**What is gained.** 6 is the exception because two perfect matchings of six points cannot make a drawing longer than a hexagon.

**Relation.** The two proofs have the same first and last step, and differ in how they recognise transpositions. The count needs only the size of a class. The drawing needs only products of two elements.

**Literature: known.** Lemma 2 of Jon McCammond's note ["The exceptional symmetry"](https://web.math.ucsb.edu/~jon.mccammond/papers/out-sym-6.pdf) (*read*) is this proof, with the same drawings. We found it after ours was written. The choice of drawings there is neater: two cycles through all $2k$ points give order $k$, and a path through $2k+1$ points gives order $2k+1$, so one sees at once that $k\le3$ and $n=2k$.

**In the library:** `grp.permutations.products-of-two-conjugate-involutions` with its proof, `grp.permutations.aut-of-sn.proof-transpositions-by-orders-of-products` and its comparison. All with certificates. A computation for $n\le9$ agrees.

## 2. The subgroups of prime power order

**The recorded proof.** Wielandt's proof of Sylow's first theorem lets the group act by translation on its subsets with $q=p^k$ elements. It then needs that a binomial coefficient is not divisible by a certain power of $p$, which has nothing visible to do with subgroups.

**The other proof.** Do not compute the binomial coefficient. The orbits of the smallest possible size, $|G|/q$, are the ones that belong to subgroups of order $q$, one orbit for each subgroup, and the size of every other orbit is a multiple of $p\,|G|/q$. So the number of subsets determines the number of subgroups modulo $p$. The number of subsets depends only on $|G|$, so every group of this order has the same number of subgroups of order $q$, modulo $p$. The cyclic group has exactly one.

**What is gained.** A stronger theorem: in every finite group whose order $p^k$ divides, the number of subgroups of order $p^k$ is $1$ modulo $p$. It contains the existence of Sylow subgroups, the congruence for their number, and Cauchy's theorem.

**What this showed about the library.** The stronger theorem was already here, as exercise 19 of the lesson on existence. Its solution mentions the cyclic group and still computes the binomial coefficient. The library had cut Wielandt's proof into a lemma and a theorem, and after the cut the lemma no longer said what the proof gives. Cutting proofs into small pieces can hide what they prove. This may have happened elsewhere.

**Relation.** The same action on the same set. Only the arithmetic in the middle is replaced, by a comparison.

**Literature: known.** The theorem is due to Frobenius. "Excursions in Group Theory" ([arXiv 1210.7958](https://arxiv.org/abs/1210.7958), Theorem 10.2, *read*) has the whole argument, the comparison with the cyclic group included, and so does [an answer on Mathematics Stack Exchange](https://imathworks.com/math/math-wielandts-proof-of-sylows-theorem/) (excerpt). G. R. Robinson's note "Cauchy's theorem and Sylow's theorem from the cyclic case", *American Mathematical Monthly* 118 (2011), 448–449, announces the same idea in its title; we could not read it. Sambale's "Pseudo Sylow numbers" ([arXiv 1812.08988](https://arxiv.org/abs/1812.08988)) says that the theorem is usually proved by Wielandt's argument.

**In the library:** `grp.sylow.subgroups-of-prime-power-order-modulo-p` with its proof and certificate.

## 3. Two equal bisectors

**Theorem of Steiner and Lehmus.** A triangle with two equal bisectors is isosceles (`geo.triangles.steiner-lehmus`).

**The recorded proof** computes the length of a bisector from the sides, and shows by an inequality that the longer side has the shorter bisector. The equality of the sides then follows only by excluding the other two cases. People have long asked whether there is a more direct proof.

**The other proof.** Let $w_A$ and $w_B$ be the bisectors from $A$ and $B$. Then
$$w_A^2-w_B^2=(b-a)\cdot\frac{c\,(a+b+c)\,Q}{(a+c)^2(b+c)^2},\qquad Q=ab(a+b)+3abc+(a+b)c^2+c^3 .$$
Everything except $b-a$ is positive. So the bisectors are equal exactly when the sides are, and the longer side has the shorter bisector.

**What is gained.** The formula also says why the theorem resists. Put $-c$ for $c$ and it becomes the formula for the *exterior* bisectors. Then $Q$ can vanish, and the theorem is false: the triangle with sides $19+\sqrt{41}$, $50$ and $40$ has two equal exterior bisectors and three different sides. An argument by identities alone would survive the change from $c$ to $-c$, so it would prove a false statement. Every proof must use somewhere that lengths are positive. In this sense the inequality cannot be removed. What can be removed is the exclusion of cases: here one factor is zero because the other one is not.

**Relation.** Both start from the length of a bisector. The recorded proof then compares two terms, and this one factors the difference. The factored form costs a longer calculation and gives the case of the exterior bisectors as well.

**Literature: known.** The factorisation is Conway's, as quoted in [a discussion on MathOverflow](https://mathoverflow.net/questions/30702/) (*read*): with other letters it is our $(b-a)Q$. So is the conclusion. [Wikipedia](https://en.wikipedia.org/wiki/Steiner%E2%80%93Lehmus_theorem) (*read*) reports his argument that no proof can only chase equalities, because the theorem fails over other fields, and also when negative numbers are allowed as sides. The full account is Conway and Ryba, "The Steiner–Lehmus angle-bisector theorem", *The Mathematical Gazette* 98 (2014), which we could not read. We have not seen the triangle with sides $19+\sqrt{41}$, $50$, $40$ elsewhere, but that exterior bisectors can be equal in a scalene triangle is classical. Kellison ([arXiv 2112.11182](https://arxiv.org/abs/2112.11182)) has a direct proof checked by machine.

**In the library:** `geo.triangles.steiner-lehmus.proof-by-factoring-the-difference`, its comparison, and the refuted claim `geo.triangles.false-exterior-bisectors` with its witness. All with certificates.

## 4. Pick's theorem for every lattice polygon

**Theorem.** A simple polygon whose corners are lattice points, with $I$ lattice points inside and $B$ on the boundary, has area $I+B/2-1$. The library has it for triangles (`geo.plane.pick`), and the usual road to polygons cuts them into triangles.

**The other proof.** Put one unit of heat at each lattice point and let it spread evenly. We count the heat inside the polygon at both ends.

1. Let $\rho$ be a smooth function with integral 1 that depends only on the distance from the origin and vanishes outside a small disc. Let $g(x)=\sum_q\rho(x-q)-1$, summed over the lattice points $q$. It is periodic with mean 0. So there is a periodic $\varphi$ with $\Delta\varphi=g$, and exactly one with mean 0.
2. Let $m$ be the midpoint of a segment between two lattice points. The half turn $x\mapsto 2m-x$ carries the lattice to itself, so it preserves $g$, and by uniqueness $\varphi$. Therefore $V=\nabla\varphi$ satisfies $V(2m-x)=-V(x)$.
3. So the flow of $V$ across the segment is zero: what crosses one half in one direction crosses the other half in the other direction.
4. No heat crosses the boundary of the polygon $\Pi$. By the divergence theorem $\int_\Pi g=0$, that is, the area of $\Pi$ is $\sum_q\int_\Pi\rho(x-q)\,dx$.
5. If the disc is small enough, the term for $q$ is the fraction of a small circle around $q$ that lies in $\Pi$. It is 1 inside, 0 outside and ½ on an edge, and at a corner it is the angle divided by $2\pi$. With $v$ corners, whose angles have the sum $(v-2)\pi$, the total is $I+\tfrac{B-v}2+\tfrac{v-2}2=I+\tfrac B2-1$.

**What is gained.** The theorem holds because a segment has a centre of symmetry and the lattice shares it. In space the walls are polygons. A triangle has no centre of symmetry, and there the theorem fails: the octahedron with corners $\pm e_i$ has volume $4/3$, and the sum of its solid angles is about $1.649$. If every face has a centre of symmetry the argument works again: for the rhombic dodecahedron with corners $(\pm1,\pm1,\pm1)$ and $(\pm2,0,0)$, $(0,\pm2,0)$, $(0,0,\pm2)$, both numbers are 16. We computed both examples. We also compared area, angle sum and Pick's formula for 300 random polygons, and they agreed.

**Relation.** A different idea. The recorded proof uses a half turn too: it doubles the triangle into a parallelogram. That is the same symmetry, used on the whole figure instead of on each edge.

**Literature: known.** Christian Blatter, "Another proof of Pick's area theorem", *Mathematics Magazine* 70 (1997), p. 200, uses the flow of heat (excerpt). Appendix W of [arXiv 2603.23095](https://arxiv.org/abs/2603.23095) (*read*) gives the same proof with water, half turns about the middle of an edge included, and remarks that heat makes it exact. That faces with a centre of symmetry are enough in higher dimension is credited to Barvinok in lectures of Robins (excerpt); Gravin, Robins and Shiryaev (2012) go further.

**Not in the library.** The certificate would need the divergence theorem for polygons, which we did not have in Lean. By the rule of the programme the proof stays here.

## Looked at and left alone

- **A subgroup whose index is the smallest prime divisor is normal** (`grp.actions.smallest-prime-index`). Two short proofs, and a comparison that already says how they differ.
- **No equilateral triangle on squared paper** (`geo.plane.lattice-triangle`). Two formulas for one area, one rational and one irrational. Short, and the reason is visible.
- **A matrix is nilpotent when the traces of its powers vanish** (`lin.charpoly.nilpotent-traces`). Nothing found that shows more.
