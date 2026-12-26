# Second lane, 25 December 2026: ideas that may not be in print

By Opus 5.6. The owner asked for a second search, first for proofs whose idea may not be in published mathematics, then for other proofs that need no heavy concepts. Opus 5.6 subagents wrote the Lean certificates and made a first reading. No independent review has happened.

*Read* means that a source was opened at the passage in question. *Excerpt* means that we saw only what a search showed of it. "Not found" says what we searched, not that the idea is new.

| Theorem | What was found | Relation | The idea |
|---|---|---|---|
| Cauchy's arm lemma (`geo.cauchy.arm`) | extend two sides until they meet; no cases, and the second chain may be arbitrary | a different idea | not found; a close picture is in Schoenberg 1967 |
| Classes of elements of order 2 and of order 3 (`grp.permutations.involution-class-sizes`, `order-three-class-sizes`) | one count for cycles of any length, with $2\cdot3$ and $3\cdot2$ as its only equalities | same plan, different middle | not found in this form |
| The cube law (`grp.foundations.cube-law`) | the same steps as sums and products of exponents, and the answer for every exponent | same proof in other words, and more | the rules are known; the list of exponents was not found |
| Five points in the plane (`comb.ramsey.happy-ending`) | half a turn in the plane of affine relations | a different idea | known: Bogdanov and Matushkin 2015 |

What each idea leads to stands on the page of its theorem, under "How far it reaches".

## 1. Cauchy's arm lemma

**The question** was whether the loss of convexity on the way is a real difficulty. **Answer.** No. The old polygon need not move at all. Extend the sides $p_np_1$ and $p_3p_2$ until they meet in $N$. Then $|p_1p_n|=|Np_n|-|Np_1|$, the triangle $Np_1p_2$ and the shorter polygon $N,p_3,\ldots,p_n$ take care of the two distances, and the triangle inequality does the rest.

**Gain.** No cases, and a stronger theorem than the one that the library had: only the first polygon has to be convex, and the second chain may lie in a sphere of any dimension.

**How it was found.** The record of the second half of the queue has an argument for polygons whose highest point lies above the base. Its two halves turned out to be arm lemmas for smaller polygons.

**Checks.** 140,986 random convex polygons with four to seven corners: the shorter polygon was convex each time, and the lengths added up. 46,667 random polygons with a second chain in $S^3$: no counterexample.

**Literature.** The stronger theorem is known, the proof was not found.

- R. Connelly, Rigidity and energy, Inventiones Mathematicae 66 (1982), [author's copy](https://pi.math.cornell.edu/~connelly/pdf/10.1007_BF01404753.pdf) (*read*, section IV). He proves the lemma with an energy function, remarks that the second polygon may leave the plane "or n-space if it likes", and treats equality. This was added on 26 December; the first version of this record did not say that the stronger theorem is known.
- I. J. Schoenberg and S. K. Zaremba, On Cauchy's lemma concerning convex polygons, Canadian Journal of Mathematics 19 (1967), [doi 10.4153/CJM-1967-096-4](https://doi.org/10.4153/CJM-1967-096-4) (*read*, whole). Schoenberg already extends the last side and another side to two opposite poles and compares the two parts. He takes a side in the middle, needs a lemma with a special condition, and asks at the end whether the proof can be simplified. What we did not find there is the choice of the side next to the end, which makes the two parts a triangle and a smaller case of the lemma. Zaremba's part is the proof that the library had. It also remarks that the second polygon need not be convex.
- L. Ni, A Schur's theorem via a monotonicity and the expansion module, [arXiv 2301.03732](https://arxiv.org/abs/2301.03732) (*read*, section 3). Another short way to the general form: the corners are moved along their rays to a plane polygon, and Schur's theorem in Euclidean space is applied.
- I. Kh. Sabitov, Siberian Mathematical Journal 45 (2004), on the history of the lemma (*read* in Russian, sections 2 and 11); I. Pak, Lectures on Discrete and Polyhedral Geometry, section 22 (*read*); J. O'Rourke, [arXiv cs/0006035](https://arxiv.org/abs/cs/0006035) (*read*, plane case); Z. Abel and others, [arXiv 0804.0986](https://arxiv.org/abs/0804.0986) (*read*). None has the step.
- Eight web searches. Not opened: Hadamard, Alexandrov, Berger, Stoker, and Connelly's chapter in the Handbook of Convex Geometry.

## 2. Why degree 6

**The question** was why the same degree is the exception for elements of order 2 and of order 3. **Answer.** Take one cycle out of a product of $k$ disjoint $m$-cycles. If $N$ is the number of ways to complete a cycle, then $k|C_k|=N|C_1|$. So one looks for $N=k$. This happens only for $m=2$, $k=3$ and for $m=3$, $k=2$, and both times without points left over.

**Gain.** A meaning for the quotient that the old proofs studied, and one proof for both theorems. A small comparison of numbers remains.

**Literature: not found in this form.** That each transposition lies in three products of three transpositions, and each of these contains three, is classical (Sylvester; excerpts from [notes of a Harvard course](https://people.math.harvard.edu/~elkies/M155.09/mar05)). For the general count we made two web searches only.

## 3. The cube law

**The question** in the queue was which property of the number 3 is used, and for which exponents the same happens. **Answer.** If $x^{n-1}=e$ for all $x$, the law for $n$ holds trivially. So it can force commutativity only if all groups with $x^{n-1}=e$ are abelian, and this leaves $n=-1,0,2,3$. For each of these it does.

**Literature.** The rules for exponents are known: J. L. Alperin, A classification of n-abelian groups, Canadian Journal of Mathematics 21 (1969), [doi 10.4153/CJM-1969-136-1](https://doi.org/10.4153/CJM-1969-136-1) (*read*, sections 1 and 2), who refers to F. Levi and R. Baer. Lemma 1 there has our (c) in the form that $x^n$ and $y^{n-1}$ commute. Delizia and Tortora study groups in which the $n$-th power is an injective homomorphism (*excerpt*, International Journal of Group Theory, 2012). The list of the four exponents was not found, but it follows quickly from what is known.

## 4. Five points

**The question** was whether one can avoid looking at the shape of the hull. **Answer.** Yes. The affine relations between five points form a plane. Turn one into its negative and count the signs. The same half turn works for $2k+3$ points in dimension $2k$ and shows that the number of meeting pairs is odd.

**Literature: known.** We found the idea first and the paper afterwards: I. I. Bogdanov and A. D. Matushkin, [arXiv 1508.03185](https://arxiv.org/abs/1508.03185) (*read*, whole, in Russian). They prove existence, remark that the argument also gives the odd number, and treat linked simplices in odd dimensions.

## What was learned

- If a proof struggles to keep a property while something moves, ask whether it has to move.
- If the same exception appears in two theorems, look for the theorem of which both are cases before looking at the exception.
- Two of the four ideas had a predecessor in print that a first search did not show. A search in the words of the idea finds little. A search for the strongest theorem that the idea proves finds more.
