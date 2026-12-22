# The map of iteration 1: the same number over every point

**Status: written by Opus 5.6 on 22 December 2026. Not yet read by GPT-6.3 Astra. Not accepted by the owner.** It is steps 1 and 2 of [the course of our work](../../proposals/course-of-work.md) for its first iteration. No reading, atom or ticket was written for it.

Section 1 is for the owner. Sections 2 to 6 say what each reading states, what the library holds, and what is missing, so that every statement can be checked before anything is written.

## 1. The seven titles

| | Title | Field | Work |
|---|---|---|---|
| 1 | Why do all the cosets of a subgroup have the same size? | groups | done in the new form |
| 2 | How many ways can an element of $HK$ be written? | groups | done in the new form |
| 3 | How many elements of a group carry one point to another? | groups | convert; now "Why are the fibres of an orbit map cosets?" |
| 4 | How do you count orbits of different sizes? | groups | convert; now "How do you count orbits when the stabilisers differ?" |
| 5 | How many solutions does a system of linear equations have? | linear algebra | new |
| 6 | Which pairs of remainders occur? | rings | convert, from #733 |
| 7 | What inside a ring shows that it is a product? | rings | convert, from #735 |

**The thread.** There is a map, and one asks how many elements go to each value. In 1, 2, 3, 5, 6 and 7 the answer is the same for every value that is taken, and each time a group explains it: what goes to one value is moved about by a subgroup, freely and transitively. Reading 4 is where the number changes from orbit to orbit, and it finds another map for which it does not change.

**A second question runs beside it.** Which values are taken at all? For cosets, for $HK$ and for an orbit this is settled by the definition. In 5 and 6 it is half of the work, and the two answers have one form: a value is taken unless a visible obstruction forbids it.

**Two titles are changed.** The old title of 3 gives the answer away and uses two words that the reader meets only in the reading. The old title of 4 needs the word "stabiliser".

**The reading that fits least is 7.** Its question is about structure and not about a count. It belongs because of how it can begin. Multiply everything in $\mathbb{Z}/6$ by $3$: only $0$ and $3$ come out, three times each. Multiply by $4$: only $0$, $2$ and $4$ come out, twice each. Here is the same number over every point once more, and the two maps together lose nothing. If the owner finds this forced, the replacement I would propose is "Why does the formula for dimensions look like the formula for $|HK|$?", which stands beside 2 and 5.

**The order.** 1 comes first. Then 2, 3 and 5 can be read in any order. 4 follows 3, 6 is best read after 5, and 7 follows 6.

## 2. The readings in groups

### 1 and 2

They are written. The independent review of both by GPT-6.3 Astra is owed, and is not replaced by the check of this map.

### 3. How many elements of a group carry one point to another?

**It begins** with $S_3$ acting on $\lbrace 1, 2, 3 \rbrace$. Sort the six permutations by where they send $1$: three piles of two. Only one of the piles is a subgroup.

**The turn.** If $h$ carries $x$ to $y$, then so does $hk$ for every $k$ that leaves $x$ where it is, and there are no others. One solution gives them all.

**What it states.** Throughout, $G$ acts on $X$ on the left, and $G_x$ is the stabiliser of $x$.

- **A1.** If $h \cdot x = y$, then $\lbrace g \in G : g \cdot x = y \rbrace = hG_x$. If no element carries $x$ to $y$, the set is empty.
- **A2.** For $y = h \cdot x$ we have $G_y = hG_xh^{-1}$, and the set in A1 is also $G_yh$.
- **A3.** $gG_x \mapsto g \cdot x$ is a bijection from $G/G_x$ to the orbit $G \cdot x$. Nothing need be finite.
- **A4.** If $G$ is finite, $|G| = |G \cdot x| \cdot |G_x|$.
- **A5.** A homomorphism $f : G \to H$ is the orbit map at $e$ of the action $g \cdot y = f(g)\,y$ of $G$ on the set $H$. The stabiliser of $e$ is $\ker f$. So that the fibres of a homomorphism are cosets of its kernel is a case of A1.
- **A6.** For a monoid acting on a set, the sizes of the nonempty fibres of an orbit map can differ. Let $M$ consist of the identity of $\lbrace p, q, r \rbrace$ and the constant maps to $q$ and to $r$. The orbit map at $q$ sends two elements to $q$ and one to $r$.

**What goes.** The long comparison of which theorem proves which becomes a margin note and a map of proofs. The two uses of an inverse stay, as the answer to "what did we use?". From about 3,300 words to about 1,700.

### 4. How do you count orbits of different sizes?

**It begins** with the sixteen ways of colouring the corners of a square black or white, and a square that may be turned. Dividing $16$ by $4$ gives the wrong answer. There are $6$.

**The turn.** Mark every pair of an element and a point that it fixes. Counted by points, each orbit has exactly $|G|$ marks, whatever its size. Counted by elements, the marks can be found without knowing the orbits.

**What it states.** Here $G$ is finite and acts on a finite set $X$. Let $\mathrm{Fix}(g)$ be the set of points fixed by $g$, let $F = \lbrace (g, x) : g \cdot x = x \rbrace$, and let $N$ be the number of orbits.

- **B1.** $|F| = \sum_{g} |\mathrm{Fix}(g)| = \sum_{x} |G_x|$.
- **B2.** The map $F \to \lbrace\text{orbits}\rbrace$, $(g, x) \mapsto G \cdot x$, takes every value exactly $|G|$ times.
- **B3.** $N = \frac{1}{|G|} \sum_{g} |\mathrm{Fix}(g)|$.
- **B4.** If every element except $e$ moves every point, then $N = |X| / |G|$. More generally, if all stabilisers have the same order $s$, then $N = |X|\,s / |G|$.
- **B5.** Let $H, K \le G$, with $G$ finite. The number of double cosets $HgK$ is $\frac{1}{|H|}\sum_{h \in H} |\lbrace gK : hgK = gK \rbrace|$.
- **B6.** For $G$ acting on itself by conjugation, $|F|$ is the number of commuting pairs, so that number is $|G|$ times the number of conjugacy classes.
- **B7.** For the square, the four rotations fix $16$, $2$, $4$ and $2$ colourings, and $24/4 = 6$.

**What goes.** The passage that identifies each fibre with $G$ by a chosen bijection, and the second derivation of B5. From about 2,900 words to about 1,600.

## 3. The reading in linear algebra

### 5. How many solutions does a system of linear equations have?

**It begins** with three equations,

$$x + y + z = a, \qquad x + 2y = b, \qquad 2x + 3y + z = c .$$

The left side of the third is the sum of the other two. So there is no solution unless $c = a + b$. And if there is one solution, $(-2t, t, t)$ can be added to it for any $t$. In space these are three planes. When $c = a + b$ they share a line; when $c \neq a + b$ any two of them meet, in three parallel lines, and no point is on all three.

**A question on the way.** Can a system have exactly two solutions? Over the rational numbers, no: the line through two solutions consists of solutions. Over the field with two elements this very system has exactly two whenever it has any, and a line there has two points.

**The turn.** Subtract two solutions, and the right side disappears. The right side decides whether there are solutions. How many there are, if any, it does not decide.

**What it states.** $K$ is a field, $A$ is an $m \times n$ matrix over $K$ with $m, n \ge 1$, and $b \in K^m$. Let $S(b) = \lbrace v \in K^n : Av = b \rbrace$ and $N = S(0)$. The *rank* $r$ of $A$ is the dimension of the image $\lbrace Av : v \in K^n \rbrace$.

- **C1.** If $v_0 \in S(b)$, then $S(b) = v_0 + N$. So $S(b)$ is empty or in bijection with $N$.
- **C2.** If $u \neq v$ are in $S(b)$, then $u + t(v - u) \in S(b)$ for every $t \in K$, and different $t$ give different solutions. So a system with two solutions has at least $|K|$. If $K$ is infinite, a system has no solution, one, or infinitely many.
- **C3.** If $P$ is an invertible $m \times m$ matrix, then $Av = b$ and $PAv = Pb$ have the same solutions. There is an invertible $P$ for which $R = PA$ is in reduced row echelon form.
- **C4.** Let $R$ be in reduced row echelon form, with $s$ nonzero rows, and $c \in K^m$. Then $Rv = c$ has a solution exactly when $c_i = 0$ for all $i > s$. In that case the $n - s$ entries of $v$ in the columns without a pivot can be chosen freely, and each choice gives exactly one solution.
- **C5.** If $R = PA$ as in C3, then the number $s$ of nonzero rows of $R$ is $r$. So $\dim N = n - r$, and $r \le m$ and $r \le n$.
- **C6.** If $K$ has $q$ elements, then $q^r$ of the $q^m$ right sides are reached, and each of these has $q^{n-r}$ solutions. This is $q^n = q^r \cdot q^{n-r}$.
- **C7.** $S(b)$ is nonempty exactly when $yb = 0$ for every row $y \in K^m$ with $yA = 0$.
- **C8.** If $n > m$, then $Av = 0$ has a solution $v \neq 0$.
- **C9.** False: "as many equations as unknowns, so exactly one solution". The system $x + y = 1$, $x + y = 2$ has none over any field. The system $x + y = 1$, $2x + 2y = 2$ has infinitely many over $\mathbb{Q}$. For $m = n$, there is exactly one solution for every $b$ if and only if $N = \lbrace 0 \rbrace$.
- **C10.** In the example at the start, over every field, $r = 2$, $N = \lbrace (-2t, t, t) : t \in K \rbrace$, and a right side $(a, b, c)$ is reached exactly when $c = a + b$.

**What did we use?** C1 needs only that $v \mapsto Av$ respects addition. It holds for $4x = 4$ in $\mathbb{Z}/12$, where the solutions $1, 4, 7, 10$ are a coset of $\lbrace 0, 3, 6, 9 \rbrace$. Division enters with C3 and C4. In $\mathbb{Z}/12$, four solutions are not a power of twelve. In $\mathbb{Z}$, the equation $2x = 1$ has one unknown, its homogeneous form has only the solution $0$, and still it has no solution.

**Where it leads.** To 1 and 3, because C1 is the statement about fibres again, and C6 is Lagrange's theorem for $N$ in $K^n$. To 6, by D7 below. About 1,900 words.

## 4. The readings in rings

A ring has an identity and need not be commutative. An ideal is two-sided.

### 6. Which pairs of remainders occur?

**It begins** as now. Remainder $3$ modulo $8$ and $7$ modulo $12$: yes, $19$. Remainders $3$ and $6$: no, one is odd and one is even. Remainders $3$ and $5$: both odd, and still no.

**The turn.** What two remainders have in common is a remainder modulo $I + J$. Nothing else can go wrong.

**What it states.** $I$ and $J$ are ideals of a ring $R$, and $r, s \in R$.

- **D1.** The map $\varphi : R \to R/I \times R/J$ that takes both remainders is a ring homomorphism with kernel $I \cap J$. So every pair that occurs is given by one class modulo $I \cap J$.
- **D2.** Some $x$ has remainder $r$ modulo $I$ and $s$ modulo $J$ exactly when $r - s \in I + J$. If $r - s = i + j$ with $i \in I$, $j \in J$, then $x = r - i$ is one.
- **D3.** Every pair occurs exactly when $I + J = R$. If $1 = a + b$ with $a \in I$, $b \in J$, then $x = rb + sa$ has the remainders $r$ and $s$, and $R/(I \cap J) \cong R/I \times R/J$ as rings.
- **D4.** If $R/I$ and $R/J$ are finite, then $R/(I \cap J)$ and $R/(I + J)$ are finite and $|R/(I \cap J)| \cdot |R/(I + J)| = |R/I| \cdot |R/J|$.
- **D5.** For the moduli $8$ and $12$, the pair $(r, s)$ occurs exactly when $4$ divides $r - s$, and $24$ of the $96$ pairs occur.
- **D6.** $f \mapsto (f(1), f(-1))$ sends $\mathbb{Z}[x]$ onto the pairs of integers whose difference is even, with kernel $(x^2 - 1)$.
- **D7.** Let $m, n \ge 1$ and $r, s$ be integers. An integer $x$ with $x \equiv r \pmod m$ and $x \equiv s \pmod n$ is the same as a solution $(u, v)$ in integers of $mu - nv = s - r$, through $x = r + mu = s + nv$. There is one exactly when $\gcd(m, n)$ divides $r - s$.

**What goes.** The product $IJ$, its failure without commutativity, and the discussion of one-sided ideals. They are true and answer another question, so they move to the page about the theorem. The reading must restate what a remainder modulo an ideal is, because "making elements zero", where the old text sends the reader, is not in the new form. From about 4,600 words to about 2,200.

### 7. What inside a ring shows that it is a product?

**It begins** with the two tables of $\mathbb{Z}/6$, read as counts: $r \mapsto 3r$ takes two values three times each, and $r \mapsto 4r$ takes three values twice each.

**The turn.** In a product, $(1, 0)$ is its own square and commutes with everything. The splitting can be rebuilt from that element alone.

**What it states.** $R$ is a ring, $e \in R$ with $e^2 = e$, and $f = 1 - e$.

- **E1.** Every $r$ is $re + rf$, and $R = Re \oplus Rf$ as additive groups. The map $r \mapsto re$ is additive with kernel $Rf$, so it takes each of its values equally often: if $R$ is finite, $|R| = |Re| \cdot |Rf|$.
- **E2.** If $e$ is central, then $Re$ and $Rf$ are ideals, they are rings with identities $e$ and $f$, and $r \mapsto (re, rf)$ is an isomorphism of rings $R \to Re \times Rf$.
- **E3.** If $R = I \oplus J$ with ideals $I$ and $J$, and $1 = e + f$ with $e \in I$, $f \in J$, then $e$ is a central idempotent, $I = Re$ and $J = Rf$.
- **E4.** So the ordered pairs $(I, J)$ of ideals with $R = I \oplus J$ correspond one to one to the central idempotents of $R$. A ring is isomorphic to a product of two nonzero rings exactly when it has a central idempotent other than $0$ and $1$.
- **E5.** If $R = I \oplus J$ with ideals, then $J = \lbrace r : ri = 0 \text{ for all } i \in I \rbrace$. So $I$ has no other complement among the ideals. In the group $V_4$ a subgroup of order $2$ has two direct complements.
- **E6.** If $1 = a + b$ with $a$ and $b$ in ideals $I$ and $J$, then the classes of $a$ and $b$ in $R/(I \cap J)$ are central idempotents with sum $1$. Under $R/(I \cap J) \cong R/I \times R/J$ they go to $(0, 1)$ and $(1, 0)$.
- **E7.** In $M_2(\mathbb{Z})$ the diagonal matrix with entries $1, 0$ is idempotent and not central. The only central idempotents of $M_2(\mathbb{Z})$ are $0$ and $1$.
- **E8.** The only idempotents of $\mathbb{Z}[x]/(x^2 - 1)$ are $0$ and $1$, while $\mathbb{Q}[x]/(x^2 - 1) \cong \mathbb{Q} \times \mathbb{Q}$.

**What goes.** The two kinds of projection, and part of the comparison with $V_4$. From about 4,300 words to about 2,200.

## 5. The bridges

Each is something the student crosses at a marked place on the page. A resemblance that is not in this table should be called a resemblance.

| From | To | What carries it |
|---|---|---|
| 1 | 3 | $G$ acts on $G/H$ by left multiplication, and $g \mapsto gH$ is the orbit map at the point $H$. |
| 2 | 3 | $H \times K$ acts on $G$ by $(h, k) \cdot g = hgk^{-1}$. The orbit of $e$ is $HK$, and its stabiliser is $\lbrace (x, x) : x \in H \cap K \rbrace$. |
| 3 | 4 | B2 uses A4 once in each orbit. |
| 3 | 5 | $K^n$ acts on the set $K^m$ by $v \cdot w = Av + w$. The orbit map at $0$ is $v \mapsto Av$, and the stabiliser of $0$ is $N$. |
| 5 | 4 | An invertible $n \times n$ matrix $g$ over a field with $q$ elements fixes $q^{\,n - r}$ vectors, where $r$ is the rank of $g - 1$. For $n \ge 1$ the group of all such $g$ has two orbits on vectors, so these numbers have average $2$. |
| 5 | 6 | D7: two congruences are one linear equation in integers. Over a field, C7 is the only obstruction. Over $\mathbb{Z}$ divisibility is a further one. |
| 2 | 6 | D4 is the formula for $\lvert HK\rvert$ in the additive group $R/(I \cap J)$, for the subgroups $I/(I \cap J)$ and $J/(I \cap J)$, which meet only in $0$. |
| 6 | 7 | E6. |
| 5 | 7 | A linear map $T : V \to V$ with $T^2 = T$ gives $V = \ker T \oplus \operatorname{im} T$. The map $r \mapsto re$ is the same thing for the additive group of a ring. |

## 6. What is there, and what is to be written

**Held.** Every statement A1 to A6, B1 to B7, D1 to D3, D5, D6, E2, E3, E5, E7 (first half) and E8 is in an atom or follows in one line from one.

| Statements | Atoms |
|---|---|
| A1 to A6 | `grp.actions.transporter-is-coset`, `grp.actions.transporter-is-right-coset`, `grp.actions.stabilisers-conjugate`, `grp.actions.orbit-stabiliser-bijection`, `grp.actions.orbit-stabiliser-finite-count`, `grp.homs.fibres-of-homomorphism`, `grp.actions.false-monoid-orbit-stabiliser` |
| B1 to B7 | `grp.actions.fixing-pairs-count`, `grp.order.uniform-fibres`, `grp.actions.orbit-counting`, `grp.actions.false-orbits-number-size-over-order`, `grp.actions.double-cosets-by-orbit-counting`, `grp.actions.commuting-pairs` |
| C3 | `ring.sets.row-equivalence`, `ring.sets.elimination`, `ring.sets.elementary`, `lin.pivot.reduced` |
| C1, C5, C6, in part | `grp.actions.eg-linear-equation-as-a-torsor`, `grp.linear.rank-nullity`, `grp.series.finite-bases-have-the-same-cardinality`, `grp.homs.fibres-of-homomorphism` |
| D1 to D6 | `ring.crt.kernel`, `ring.crt.image`, `ring.crt.preimage`, `grp.products.crt-general-gcd`, `ring.crt.values-at-one-and-minus-one` |
| E1 to E8 | `ring.split.coordinates`, `ring.split.product`, `ring.split.outward`, `ring.split.criterion`, `ring.split.complement-unique`, `ring.split.two-sided`, `ring.crt.values-at-one-and-minus-one` |

**To be written.** Twenty-nine atoms, nearly all for reading 5. Each statement has its proof, and each proof its Lean certificate on the same route.

| New atoms | Content |
|---|---|
| `lin.systems.system` (definition) | A system, its solutions, the homogeneous system |
| `lin.systems.rank` (definition) | Dimension of a space with a finite basis, and rank of a matrix |
| `lin.systems.solutions` and its proof | C1 |
| `lin.systems.line` and its proof | C2 |
| `lin.systems.same-solutions` and its proof | C3, first sentence |
| `lin.systems.read-off` and its proof | C4 |
| `lin.systems.pivots-count-rank` and its proof | C5 and C8. The homogeneous case of C4 gives a basis of $N$ with $n - s$ elements, and `grp.linear.rank-nullity` gives $n - r$. |
| `lin.systems.count` and its proof | C6, by uniform fibres |
| `lin.systems.obstruction` and its proof | C7. With $PA = R$, the last $m - r$ rows of $P$ are rows $y$ with $yA = 0$. |
| `lin.systems.false-square-means-one` and its witness | C9 |
| `lin.systems.eg-three-planes` (example) | C10 |
| `ring.crt.as-one-equation` and its proof | D7 |
| `ring.crt.finite-count` and its proof | D4, asked for in #731 |
| `ring.split.correspondence` and its proof | E4, asked for in #734 |
| `ring.split.from-comaximal` and its proof | E6, asked for in #734 |
| `x.lin.systems.zero-margins` and its solution | How many $3 \times 3$ arrays over a field have every row and every column of sum $0$? They form a space of dimension $4$, over any field. |

**To be finished.** Twenty atoms that readings 3, 4, 6 and 7 now show have no title and summary. Each needs them before its page can be opened from a reading.

- For 3: `grp.actions.orbit`, `grp.actions.stabiliser`, `grp.actions.eg-grid-under-quarter-turns`.
- For 4: `grp.actions.false-orbits-number-size-over-order`, `tech.count-orbits-by-averaging`, and the six problems `x.grp.actions.orbit-counting.01`, `.02`, `.05`, `.06`, `.09`, `.14`.
- For 6: `ring.crt.preimage.proof`, `grp.products.crt`, `grp.products.crt.proof-kernel-and-counting`, and the three problems `x.grp.products.crt.10`, `.11`, `.20`.
- For 7: `ring.split.outward.proof`, `ring.split.coordinates`.
- For 5: `grp.linear.rank-nullity`.

**What was computed.** With SageMath, the example of reading 5 over the fields with $2$, $3$, $4$ and $5$ elements: $q^2$ right sides reached, $q$ solutions each. Also the counts in D5, the two maps on $\mathbb{Z}/6$, the average $2$ for $GL_2(\mathbb{F}_2)$, $GL_2(\mathbb{F}_3)$ and $GL_3(\mathbb{F}_2)$, and the dimension $4$ over $\mathbb{Q}$. These are checks of examples and prove nothing general.

## 7. What the owner is asked

1. **The seven titles**, with the two changes.
2. **Whether 7 stays**, or gives way to the formula for dimensions.
