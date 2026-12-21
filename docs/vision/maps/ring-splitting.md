# A map of the inquiry "splitting"

**Status: proposed by Opus 5.6 on 22 December 2026, not reviewed, not accepted by the owner.** It is one of the four maps gathered in [ring-theory.md](ring-theory.md), which gives the order of work and the decisions asked of the owner. The form is that of [the map of the first inquiry](../level-2-map.md), and the capability words are those of [the gluing trial](../gluing-trial.md#the-capabilities-defined).

No atom, development or ticket was written for this map. Handles in bold are for these maps only. An atom numbered S01 to S24 does not exist yet and is specified in section 5. A unit such as `R.t3.19` is an entry of [the index of the source](../../../library/index/R/README.md), followed by the ticket that will supply it.

## 1. What the inquiry is about

**The question.** A number modulo $15$ is known from its remainders modulo $3$ and modulo $5$, and those remainders can be chosen freely. So a computation in $\mathbb{Z}/15$ is two independent computations, one in $\mathbb{Z}/3$ and one in $\mathbb{Z}/5$. The ring $\mathbb{Z}/9$ does not come apart in this way. When is a ring a product of smaller rings, and how can one tell from inside the ring?

**The answer the inquiry teaches.** One element decides it. If $R$ is $A \times B$, then the element $(1, 0)$ is equal to its own square and commutes with everything. Conversely, let $e$ be an element of a ring with identity such that $e^2 = e$ and $e$ commutes with every element. Then $R$ is the product of $Re$ and $R(1 - e)$, which are rings with identities $e$ and $1 - e$. So the ways of writing $R$ as a product of two rings are given by its central idempotents.

Such elements come from pairs of ideals. If $I + J = R$, write $1 = a + b$ with $a \in I$ and $b \in J$; then $b$ has remainder $1$ modulo $I$ and $0$ modulo $J$, and becomes an idempotent in $R/(I \cap J)$. Without the condition $I + J = R$, the pairs of remainders that occur are those which agree modulo $I + J$. The Chinese remainder theorem and Lagrange's interpolation formula are the same computation in $\mathbb{Z}$ and in $F[x]$.

A finite commutative ring can be split until no piece has an idempotent other than $0$ and $1$. Each piece is then a local ring, and the pieces are determined by the ring.

**The test for membership.** A development belongs if it is about recovering a ring from two or more of its quotients, or about an element or a pair of ideals that produces such a recovery or shows it impossible.

By that test the following are outside:

- subdirect products, in which a ring sits inside a product without filling it, except for the description of the image of $R \to R/I \times R/J$, which says how far a pair of ideals is from a splitting;
- direct sums of left ideals. In the ring of $2 \times 2$ matrices the left ideals of matrices supported in one column give such a sum, and the ring is still not a product. They enter as the failure in **idempotent** and not as a subject;
- the structure of one local ring;
- semisimple rings and Wedderburn's theorem, which describe the pieces of certain noncommutative rings and need modules;
- congruences as a method for solving Diophantine equations.

**Is this the inquiry "complements" again?** That inquiry asks when $G/N$ can be found inside $G$. A direct factor of a ring is a complement of an ideal by an ideal, so the question looks the same, and the answer is different in kind. In a group a normal subgroup may have no complement, one, or many: each of the three subgroups of order $2$ in $V_4$ has two complements. In a ring with identity a two-sided ideal has at most one two-sided complement, because the complement is the set of elements that the ideal annihilates, and one equation $e^2 = e$ decides whether there is one. The proofs do not transfer either way, since each uses the identity element of the ring. So this is a new inquiry with one connection back. It is also not an extension of **quotients**: that inquiry divides by one ideal, and here the content is in how two of them sit together.

## 2. The developments

Seven: four on the spine, three tangents.

### Spine

**pair. Which pairs of remainders occur?** Proposed id `dev.ring.crt.pair.which-remainders-occur`.

- *The idea it turns on.* To reach every pair it is enough to reach $(1, 0)$ and $(0, 1)$, because a ring element can multiply them.
- *Purpose.* Is there an integer with remainder $3$ modulo $8$ and $5$ modulo $12$? Both remainders are $1$ modulo $4$, so nothing forbids it, and $29$ is one. Remainders $3$ and $6$ are forbidden, since one is odd and the other even. The reader proves that this is the only obstruction: for two-sided ideals $I$ and $J$, a pair $(r, s)$ of remainders occurs exactly when $r - s \in I + J$. When $I + J = R$ there is no obstruction, one equation $a + b = 1$ solves every system, and $R/(I \cap J)$ is $R/I \times R/J$.
- *Carried by.* The moduli $8$ and $12$, where $24$ of the $96$ pairs occur. Beside it stands $\mathbb{Z}[x] \to \mathbb{Z} \times \mathbb{Z}$, $f \mapsto (f(1), f(-1))$, whose image is the pairs of integers of the same parity (S06).
- *Proofs compared.* For coprime integers the theorem can be proved by counting: the map from $\mathbb{Z}/mn$ is injective between sets of equal size, hence onto. The construction from $a + b = 1$ needs no finiteness and gives the solution. Group theory holds the counting proof; the ring proof replaces it.
- *Checks would test.* The number of pairs of remainders modulo $6$ and $10$ that occur (a number, $30$). The integer between $0$ and $34$ with remainders $2$ modulo $5$ and $3$ modulo $7$ (a number, $17$). In the solution $x = rb + sa$, which of $a$ and $b$ carries which remainder (blanks). The step of the proof that fails when $I$ and $J$ are only left ideals and one asks for a ring map (locate).
- *Assumes.* `apply` on `ring.quotient.ring` and `ring.forced.image` (from **kill**); `read` on `grp.products.crt-general-gcd`.
- *Leaves the reader able to.* `state` S01 and `ring.crt.preimage`; `reconstruct` both proofs; solve two simultaneous congruences in any ring in which an equation $a + b = 1$ is known; `explain` why the condition is about $I + J$ and the kernel about $I \cap J$.
- *Why it belongs.* It is the least that can be said about recovering a ring from two quotients.

**interpolate. How does one prescribe many values at once?** Proposed id `dev.ring.crt.interpolate.one-at-one-place`.

- *The idea it turns on.* Find, for each place, an element that is $1$ there and $0$ at the other places. Every prescription is then a combination of these.
- *Purpose.* Sun Zi's problem asks for a number with remainders $2$, $3$ and $2$ modulo $3$, $5$ and $7$. Lagrange's problem asks for a polynomial with given values at given points. A polynomial has the value $b$ at $c$ exactly when it is congruent to $b$ modulo $x - c$, so the second problem is a system of congruences too, and the numbers $70, 21, 15$ of the first play the part of the basis polynomials of the second. The reader solves both, then proves the theorem for finitely many ideals that are pairwise comaximal.
- *Carried by.* The two problems side by side. Against them stands a system of three congruences in $F[x, y]$ of which any two can be solved together and all three cannot (S04).
- *Proofs compared.* The element that is $1$ modulo $I_k$ and $0$ modulo the others is obtained as a product of $n - 1$ elements, one from each equation $1 = a_j + b_j$; or the theorem is obtained by induction from **pair**. The first gives a formula, and the second shows which statement about ideals makes the step possible (`ring.crt.pairwise`).
- *Checks would test.* The value at $x = 2$ of the polynomial over $\mathbb{Q}$ of degree at most $2$ that takes the values $1, 0, 0$ at $0, 1, 3$ (a number, $-\tfrac13$). Matching the parts of Sun Zi's solution with the parts of Lagrange's (match). Which of four families of ideals satisfies the hypothesis (choice).
- *Assumes.* `reconstruct` on `ring.crt.preimage`; `apply` on `ring.crt.combine`; `read` on `geo.vanish.factor` and on F05 of the inquiry **forcing**, which is used for the uniqueness of the interpolating polynomial.
- *Leaves the reader able to.* `state` the theorem for $n$ ideals; `apply` the formula in $\mathbb{Z}$ and in $F[x]$; `recognise` a problem of prescribed values as one of congruences.
- *Why it belongs.* It carries the answer from two ideals to many, and shows that one method solves problems usually taught in different courses.

**idempotent. What inside a ring shows that it is a product?** Proposed id `dev.ring.splitting.idempotent.one-element`.

- *The idea it turns on.* In a product, $(1, 0)$ is its own square. The splitting can be rebuilt from that element alone.
- *Purpose.* The equation $x^2 = x$ has four solutions in $\mathbb{Z}/6$, namely $0, 1, 3, 4$. The reader asks what the solutions $3$ and $4$ are doing there and finds that multiplying by $3$ and by $4$ separates $\mathbb{Z}/6$ into a copy of $\mathbb{Z}/2$ and a copy of $\mathbb{Z}/3$. In general a decomposition $R = I \oplus J$ into two-sided ideals writes $1 = e + f$, and $e$ is a central idempotent with $I = Re$; and each central idempotent gives a decomposition. The complement of $I$ is then forced.
- *Carried by.* $\mathbb{Z}/6$. Against it stand two rings that ought to split and do not. In $2 \times 2$ matrices over a field the diagonal matrix with entries $1, 0$ is idempotent and not central. In $\mathbb{Z}[x]/(x^2 - 1)$ the elements that would do it, $\tfrac12(1 + x)$ and $\tfrac12(1 - x)$, have coefficients outside $\mathbb{Z}$; over $\mathbb{Q}$ the ring splits.
- *Proofs compared.* The two directions of the equivalence, which use different things: from ideals to idempotent the only tool is the decomposition of $1$; from idempotent to ideals the hypothesis that $e$ is central is what makes $Re$ two-sided. Then the uniqueness of the complement beside its failure for $V_4$ (S09).
- *Checks would test.* The idempotents of $\mathbb{Z}/12$ (typed set, $0, 1, 4, 9$). Which of four idempotents gives a product of rings (choice). The step of the proof that uses centrality (locate). The identity of the factor $4 \cdot \mathbb{Z}/12$ (a number, $4$).
- *Assumes.* `state` on `ring.crt.preimage`, `ring.crt.kernel` and S06; `read` on `grp.products.direct-factor`; `read` on `ring.split.notation`.
- *Leaves the reader able to.* `state` and `reconstruct` `ring.split.product` and `ring.split.outward`; find all splittings of a given finite commutative ring into two factors; `explain` why an idempotent that is not central gives less.
- *Why it belongs.* It is the answer to the question.

**finite. Into what pieces does a finite ring fall?** Proposed id `dev.ring.splitting.finite.local-pieces`.

- *The idea it turns on.* In a finite ring the powers of an element repeat, and a repeating sequence of powers contains an idempotent. If the only idempotents are $0$ and $1$, every element has a power equal to $0$ or to $1$.
- *Purpose.* The four rings with identity of order $4$ are $\mathbb{Z}/4$, $\mathbb{Z}/2[x]/(x^2)$, the field with four elements and $\mathbb{Z}/2 \times \mathbb{Z}/2$. Only the last splits, and in each of the other three an element that is not a unit is nilpotent. The reader proves that this is general: a nonzero finite commutative ring in which only $0$ and $1$ are idempotent is local. Splitting repeatedly must end, because the pieces get smaller, so every finite commutative ring is a product of finite local rings. The pieces are found inside the ring as the ideals generated by the idempotents that cannot be divided further, which makes them unique.
- *Carried by.* The four rings of order $4$ (S21), and $\mathbb{Z}/360 \cong \mathbb{Z}/8 \times \mathbb{Z}/9 \times \mathbb{Z}/5$. Against them stand $\mathbb{Z}$, which has no idempotent except $0$ and $1$ and is not local, and the ring of all sequences of elements of $\mathbb{Z}/2$, for which splitting never ends (S24).
- *Proofs compared.* This proof, by powers and idempotents, beside the proof for Artinian rings that ticket #450 will supply, by the Chinese remainder theorem applied to powers of the maximal ideals. The first is elementary and needs finiteness. The second needs only the chain condition and shows which quotient each piece is (S20).
- *Checks would test.* The least $n \ge 1$ with $2^n$ idempotent in $\mathbb{Z}/12$ (a number, $2$). How many idempotents a product of three finite local rings has (a number, $8$). Matching the rings of order $4$ with "field", "local, not a field", "not local" (match). The step that fails for $\mathbb{Z}$ (locate).
- *Assumes.* `state` on `ring.split.product` and S07; `state` on `ring.local.criteria` and `ring.divisors.geometric-inverse`; `read` on `grp.foundations.idempotent-in-finite-semigroup`.
- *Leaves the reader able to.* `state` S14, S16 and S18; `reconstruct` S15 and S17; decompose a given finite commutative ring; `explain` what finiteness is used for, and where.
- *Why it belongs.* It says where splitting ends, which the question leaves open.

### Tangents (not planned in detail)

- **lift. Can an idempotent be recovered from a quotient?** *From **finite**.* If $I$ consists of nilpotent elements then every idempotent of $R/I$ comes from one of $R$, by repeating $e \mapsto 3e^2 - 2e^3$. Nothing in the library or the tickets states it.
- **count. How many solutions has $x^2 = 1$ modulo $n$?** *From **interpolate**.* The solutions modulo $105$ are the eight choices of sign modulo $3$, $5$ and $7$.
- **three. What goes wrong with three ideals?** *From **interpolate**.* The failure of $I \cap (J + K) = (I \cap J) + (I \cap K)$, held in `ring.ideals.false-distributivity`, and its relation to systems of congruences.

## 3. The partial order

| From | To | Reason |
|---|---|---|
| kill (of "forcing") | pair | Remainders are elements of quotient rings, and the isomorphism is the first isomorphism theorem. |
| pair | interpolate | The element that is $1$ at one place and $0$ at another is made there for two places. |
| pair | idempotent | The first idempotents the reader meets are the classes of $a$ and $b$ in $R/(I \cap J)$. |
| idempotent | finite | Each step of the decomposition is a central idempotent. |

**interpolate** is on the spine because the answer speaks of the Chinese remainder theorem and Lagrange's formula, and nothing on the spine depends on it. The edges of all four maps together were checked by a script and contain no cycle.

```mermaid
flowchart TD
    classDef spine fill:#1f3a5f,stroke:#1f3a5f,color:#ffffff;
    classDef tangent fill:#ffffff,stroke:#6b7280,color:#111827,stroke-dasharray: 4 3;
    classDef ext fill:#e5e7eb,stroke:#6b7280,color:#111827;
    K["kill (forcing)"]:::ext
    P["pair<br/>Which remainders occur?"]:::spine
    I["interpolate<br/>Many values at once"]:::spine
    E["idempotent<br/>What shows a product?"]:::spine
    F["finite<br/>Into what pieces?"]:::spine
    L("lift"):::tangent
    C("count"):::tangent
    T("three"):::tangent
    K ==> P
    P ==> I
    P ==> E
    E ==> F
    F -.-> L
    I -.-> C
    I -.-> T
```

## 4. What is to be told at level 2

1. **One element for one splitting.** $70$ and $21$ and $15$, the Lagrange polynomials, the matrix units that fail, and the class of $b$ in $R/(I \cap J)$ are elements that are $1$ at one place and $0$ at the others. Told at the end of **idempotent**, from S05.
2. **Three obstructions.** $I + J$ measures how far a pair of quotients is from being independent. A denominator can be missing, as in $\mathbb{Z}[x]/(x^2 - 1)$. Centrality can be missing, as in matrices. Told in **idempotent**.
3. **Why rings are more rigid than groups here.** Told in **idempotent**, from S09, for a reader who knows **direct** of the inquiry "complements".
4. **What finiteness does.** It gives an idempotent among the powers, and it ends the process. Each use has its own counterexample. Told in **finite**.

## 5. The level-0 commission

"In form" means that the atom has the title and gist of [the contract](../../../library/CONTRACT.md). A number after an atom on a pull request is the number of that pull request. A number after an atom that is not in form is the ticket of #408 that names it and will therefore bring it into form. Group theory atoms carry no number, because those tickets do not edit them.

### Held

| Development | In form on the base branch | In form on a pull request | Not in form |
|---|---|---|---|
| pair | none | `ring.crt.preimage` (653), `ring.crt.product` (650), `ring.crt.comaximal` (653), `ring.crt.bezout` (653), `ring.quotient.ring` (648) | `ring.crt.kernel` (#415), `ring.crt.false-product-any-ring` (#436), `ring.forced.image` (#431), `grp.products.crt-general-gcd` |
| interpolate | none | `ring.crt.combine` (653), `ring.crt.pairwise` (653), `ring.crt.intersection` (653), `ring.ideals.three-lines` (650), `ring.ideals.false-distributivity` (650) | `geo.vanish.factor` (#425), `grp.products.eg-solve-by-idempotents`, `tech.bezout-idempotents` (#436) |
| idempotent | `ring.split.notation`, `ring.divisors.idempotents-six` | `ring.split.outward` (656), `ring.split.nonzero` (656), `x.ring.split.roman` (656), `x.ring.ideals.product-ring` (656) | `ring.split.central`, `ring.split.criterion`, `ring.split.product`, `ring.split.two-sided`, `ring.spec.factors` |
| finite | `ring.divisors.geometric-inverse`, `ring.spec.nil` | `ring.local` (651), `ring.local.criteria` (651), `ring.local.prime-power` (651), `ring.ideals.simple-matrices` (656), `ring.residues.dichotomy` (641) | `grp.foundations.idempotent-in-finite-semigroup` |

No ticket names these atoms that are not in form: `ring.spec.factors`, `ring.split.central`, `ring.split.criterion`, `ring.split.product`, `ring.split.two-sided`.

### Promised by tickets of issue 408

| Development | Units and tickets |
|---|---|
| pair | `R.t3.9.map`, `R.t3.9.isomorphism` and `R.n3.congruence-modulo-ideal` (#436) |
| interpolate | `R.n3.sun-zi`, `R.n3.surjective-iff`, `R.t3.12.existence` and `R.t3.12.formula` (#436); `R.n3.value-as-congruence`, `R.t3.19`, `R.n3.lagrange-formula` and `R.e3.22` (#442) |
| finite | `R.t7.21` (#450), for the comparison S20 only |

### Missing from both

Twenty-four atoms. Rings have an identity.

- **S01** `ring.crt.image` (statement). Let $I$ and $J$ be two-sided ideals of a ring $R$ and $r, s \in R$. There is an $x \in R$ with $x - r \in I$ and $x - s \in J$ if and only if $r - s \in I + J$; such an $x$ is unique modulo $I \cap J$. *For* **pair**. The library has the case of $\mathbb{Z}$ in `grp.products.crt-general-gcd` and the case $I + J = R$.
- **S02** `ring.crt.image.proof` (proof). If $r - s = i + j$ then $x = r - i = s + j$; conversely $r - s = (x - s) - (x - r)$.
- **S03** `ring.crt.false-pairwise-solvable` (false claim). "In a commutative ring, if every two of the congruences $x \equiv r_k \pmod{I_k}$, $k = 1, 2, 3$, have a common solution, then all three have." *For* **interpolate**. True in $\mathbb{Z}$.
- **S04** `ring.crt.false-pairwise-solvable.witness` (witness). In $F[x, y]$ over a field $F$, ask for $z \in (x)$, $z \in (y)$ and $z \equiv x \pmod{x + y}$. The pairs are solved by $0$, $x$ and $-y$. A common solution would be $z = xyh$, and putting $y = -x$ would give $-x^2 h(x, -x) = x$, which is impossible.
- **S05** `ring.crt.one-at-one-place` (comparison). Sun Zi's three numbers, Lagrange's basis polynomials and the coordinate elements of `ring.crt.preimage` as one device. *For* **interpolate**. It cites the atoms of #436 and #442, so it waits for them.
- **S06** `ring.crt.eg-values-at-one-and-minus-one` (example). The map $\mathbb{Z}[x] \to \mathbb{Z} \times \mathbb{Z}$, $f \mapsto (f(1), f(-1))$, has kernel $(x^2 - 1)$ and image the pairs of integers of equal parity; so the only idempotents of $\mathbb{Z}[x]/(x^2 - 1)$ are $0$ and $1$, while $\mathbb{Q}[x]/(x^2 - 1) \cong \mathbb{Q} \times \mathbb{Q}$. *For* **pair**, **idempotent**.
- **S07** `ring.split.complement-unique` (statement). If $R = I \oplus J$ with $I$ and $J$ two-sided ideals, then $J = \lbrace r \in R : ri = 0 \text{ for all } i \in I \rbrace$. In particular $I$ has no other two-sided complement. *For* **idempotent**, **finite**.
- **S08** `ring.split.complement-unique.proof` (proof). $JI \subseteq I \cap J = 0$. If $r$ annihilates $I = Re$ then $re = 0$ and $r = r(1 - e) \in J$.
- **S09** `ring.split.complement-unique.comparison` (comparison). Beside the group $V_4$, where a subgroup of order $2$ has two complements, both normal: which step of S08 needs the identity element. *For* **idempotent**.
- **S10** `ring.split.orthogonal-family` (statement). For $n \ge 1$, sending $(e_1, \dots, e_n)$ to $(Re_1, \dots, Re_n)$ is a bijection from the families of central idempotents with $e_i e_j = 0$ for $i \ne j$ and $e_1 + \dots + e_n = 1$ to the families of two-sided ideals with $R = I_1 \oplus \dots \oplus I_n$, and then $R \cong Re_1 \times \dots \times Re_n$. *For* **finite**. The library has $n = 2$.
- **S11** `ring.split.orthogonal-family.proof` (proof). Decompose $1$, as for $n = 2$.
- **S12** `ring.split.finite-power-idempotent` (statement). For each element $a$ of a finite ring there is an $n \ge 1$ such that $a^n$ is idempotent. *For* **finite**.
- **S13** `ring.split.finite-power-idempotent.proof` (proof). The positive powers of $a$ form a nonempty finite semigroup; apply `grp.foundations.idempotent-in-finite-semigroup`.
- **S14** `ring.split.finite-local` (statement). A nonzero finite commutative ring is local if and only if its only idempotents are $0$ and $1$. *For* **finite**.
- **S15** `ring.split.finite-local.proof` (proof). By S12 each $a$ has $a^n = 0$ or $a^n = 1$ with $n \ge 1$, so it is nilpotent or a unit; if $a$ is nilpotent then $1 - a$ is a unit, and `ring.local.criteria` applies. Conversely, in a local ring one of $e$ and $1 - e$ is a unit, and $e(1 - e) = 0$.
- **S16** `ring.split.finite-product` (statement). Every finite commutative ring is a product of finitely many finite local rings, the zero ring being the empty product. *For* **finite**.
- **S17** `ring.split.finite-product.proof` (proof). Induction on the number of elements: if the ring is nonzero and not local, S14 gives an idempotent other than $0$ and $1$, and both factors are smaller.
- **S18** `ring.split.finite-unique` (statement). If a finite commutative ring is $I_1 \oplus \dots \oplus I_m$ and $J_1 \oplus \dots \oplus J_n$, where every $I_i$ and every $J_j$ is an ideal that is a local ring under the operations of $R$, then $m = n$ and the two lists contain the same ideals. *For* **finite**.
- **S19** `ring.split.finite-unique.proof` (proof). Let $e_i$ and $f_j$ be the identities. Then $e_i = \sum_j e_i f_j$ is a sum of orthogonal idempotents of the local ring $I_i$, so exactly one $e_i f_j$ is $e_i$ and the others are $0$. By symmetry that $f_j$ equals $e_i$.
- **S20** `ring.split.finite-product.proof.comparison` (comparison). S17 beside the proof for Artinian rings (`R.t7.21`, #450): what each assumes and what each shows about the pieces.
- **S21** `ring.split.eg-order-four` (example). The rings with identity of order $4$ are, up to isomorphism, $\mathbb{Z}/4$, $\mathbb{Z}/2[x]/(x^2)$, $\mathbb{Z}/2[x]/(x^2 + x + 1)$ and $\mathbb{Z}/2 \times \mathbb{Z}/2$; the first three are local. *For* **finite**.
- **S22** `ring.split.false-no-idempotents-local` (false claim). "A nonzero commutative ring whose only idempotents are $0$ and $1$ is local." *For* **finite**.
- **S23** `ring.split.false-no-idempotents-local.witness` (witness). $\mathbb{Z}$ is a domain, so $e(1 - e) = 0$ gives only $0$ and $1$; and $2$ and $3$ generate different maximal ideals.
- **S24** `ring.split.eg-sequences-never-finish` (example). The ring of all sequences of elements of $\mathbb{Z}/2$ is not a product of finitely many local rings: it has infinitely many idempotents, and a product of $n$ local rings has $2^n$. *For* **finite**.

`tech.bezout-idempotents` is held, and its details speak of moduli and orders. **interpolate** needs it stated for ideals or related to S05. That is an edit of a held technique and is not counted above.

## 6. Where the inquiry meets the others

- **complements** (issue 584): **direct** there and **idempotent** here ask when a structure is a direct product. A reader of S09 needs `grp.products.direct-factor` and the list of complements in $V_4$.
- **uniform fibres** (issue 535): the counting proof of the remainder theorem for integers rests on fibres of equal size. **pair** names it.
- **forcing**: **pair** assumes **kill**. $F[x]/(f)$ splits when $f$ is a product of two coprime factors, which joins **field** there to **interpolate** here.
- **factorisation**: **ideals** uses the product and the sum of ideals and the theorem that comaximal ideals satisfy $I \cap J = IJ$.
- **points**: a finite commutative ring is a product of its localisations at its maximal ideals. This is not on either spine.

## 7. What I am unsure of

1. Whether **finite** should wait for the Artinian theorem and be taught from it. I recommend the elementary route, since it needs nothing that is unwritten elsewhere and the reader sees the idempotent appear. The overview asks the owner.
2. S21 needs a proof that a ring with identity of order $4$ is commutative and is one of the four. It is short (the ring is generated by one element over the subring generated by $1$), but if the example grows it should become a problem with a solution.
3. Whether S12 deserves an atom, since it is one line from the semigroup statement. I list it because the check on it would otherwise have no atom to rest on.
4. Whether **interpolate** repeats what the Chinese remainder lessons of the group theory library already teach. The part that is new is the polynomial half and the failure for three ideals.
