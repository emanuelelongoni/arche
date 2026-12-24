# A map of the inquiry "splitting"

> **Replaced on 24 December 2026.** The plan of the readings is now [docs/proposals/levels](../../proposals/levels/README.md). This map is kept for its reasoning and is no longer updated; the site does not read it.

**Status: proposed by Opus 5.6 on 22 December 2026; read twice by GPT-6.3 Astra and revised after each reading; the last, short revision has not been read again; not accepted by the owner.** It is one of the four maps gathered in [ring-theory.md](ring-theory.md), which gives the order of work and the decisions asked of the owner. The form is that of [the map of the first inquiry](../level-2-map.md), and the capability words are those of [the gluing trial](../gluing-trial.md#the-capabilities-defined).

No atom, development or ticket was written for this map. Handles in bold are for these maps only. An atom numbered S01 to S25 does not exist yet and is specified in section 5; the numbers S12 and S13 were withdrawn. A unit such as `R.t3.19` is an entry of [the index of the source](../../../library/index/R/README.md), followed by the ticket that will supply it.

## 1. What the inquiry is about

**The question.** A number modulo $15$ is known from its remainders modulo $3$ and modulo $5$, and those remainders can be chosen freely. So a computation in $\mathbb{Z}/15$ is two independent computations, one in $\mathbb{Z}/3$ and one in $\mathbb{Z}/5$. The ring $\mathbb{Z}/9$ does not come apart in this way. When does a ring come apart in this way, as a product of two nonzero rings, and how can one tell from inside the ring?

**The answer the inquiry teaches.** One element decides it. If $R$ is $A \times B$, then the element $(1, 0)$ is equal to its own square and commutes with everything. Conversely, let $e$ be an element of a ring with identity such that $e^2 = e$ and $e$ commutes with every element. Then $R$ is the product of $Re$ and $R(1 - e)$, which are rings with identities $e$ and $1 - e$. So the ways of writing $R$ as a product of two rings are given by its central idempotents. The idempotents $0$ and $1$ give the trivial ones, in which one factor is the zero ring. A product of two nonzero rings corresponds to a central idempotent other than $0$ and $1$. The factors need not be smaller than $R$ when $R$ is infinite: the ring of all sequences of elements of $\mathbb{Z}/2$ is isomorphic to the product of two copies of itself, by separating the even places from the odd ones.

Such elements come from pairs of ideals. If $I + J = R$, write $1 = a + b$ with $a \in I$ and $b \in J$; then $b$ has remainder $1$ modulo $I$ and $0$ modulo $J$, and becomes an idempotent in $R/(I \cap J)$. Without the condition $I + J = R$, the pairs of remainders that occur are those which agree modulo $I + J$. The idempotent may be $0$ or $1$, and it lives in the quotient, not in $R$: the ideals $(2)$ and $(3)$ of $\mathbb{Z}$ give idempotents of $\mathbb{Z}/6$ and none in $\mathbb{Z}$ except $0$ and $1$.

A nonzero finite commutative ring can be split into nonzero rings until no piece has an idempotent other than $0$ and $1$. Each piece is then a local ring, and the pieces are determined by the ring.

**The test for membership.** A development belongs if it is about writing a ring as a product of nonzero rings, so that the coordinates can be chosen independently, or about an element or a pair of ideals that gives such coordinates or shows that there are none. Knowing that a ring embeds in a product is not enough.

By that test the following are outside:

- proper subdirect products, in which a ring embeds in a product, maps onto each factor, and does not fill the product. The image of $R \to R/I \times R/J$ is described only to say exactly when the coordinates are independent;
- direct sums of left ideals. In the ring of $2 \times 2$ matrices the left ideals of matrices supported in one column give such a sum, and the ring is still not a product. They enter as the failure in **idempotent** and not as a subject;
- the structure of one local ring;
- semisimple rings and Wedderburn's theorem, which describe the pieces of certain noncommutative rings and need modules;
- congruences as a method for solving Diophantine equations.

**Is this the inquiry "complements" again?** That inquiry asks when $G/N$ can be found inside $G$. A direct factor of a ring is a complement of an ideal by an ideal, so the question looks the same, and the answer is different in kind. In a group a normal subgroup may have no complement, one, or many: each of the three subgroups of order $2$ in $V_4$ has two complements. In a ring with identity a two-sided ideal has at most one two-sided complement, because the complement is the set of elements that the ideal annihilates; and it has one exactly when $I = Re$ for a central idempotent $e$. The ring proof uses two things that groups lack. Products of elements from the two ideals are zero, while elements of two complementary normal subgroups only commute. And the identity element of the ring can be decomposed. So this is a new inquiry with one connection back. It is also not an extension of **quotients**: that inquiry divides by one ideal, and here the content is in how two of them sit together.

## 2. The developments

Seven: three on the spine, one connection, three tangents.

### Spine

**pair. Which pairs of remainders occur?** Proposed id `dev.ring.crt.pair.which-remainders-occur`.

- *The idea it turns on.* To reach every pair it is enough to reach $(1, 0)$ and $(0, 1)$, because a ring element can multiply them.
- *Purpose.* Is there an integer with remainder $3$ modulo $8$ and $7$ modulo $12$? Both remainders are $3$ modulo $4$, so nothing forbids it, and $19$ is one. Remainders $3$ and $6$ are forbidden, since one is odd and the other even. The reader proves that this is the only obstruction: for two-sided ideals $I$ and $J$, a pair $(r, s)$ of remainders occurs exactly when $r - s \in I + J$. When $I + J = R$ there is no obstruction, one equation $a + b = 1$ solves every system, and $R/(I \cap J)$ is $R/I \times R/J$.
- *Carried by.* The moduli $8$ and $12$, where $24$ of the $96$ pairs occur. Beside it stands $\mathbb{Z}[x] \to \mathbb{Z} \times \mathbb{Z}$, $f \mapsto (f(1), f(-1))$, whose image is the pairs of integers of the same parity (S06).
- *Proofs compared.* For coprime integers the theorem can be proved by counting: the map from $\mathbb{Z}/mn$ is injective between sets of equal size, hence onto. The construction from $a + b = 1$ needs no finiteness and gives the solution. Group theory holds the counting proof; the ring proof replaces it.
- *Checks would test.* The number of pairs of remainders modulo $6$ and $10$ that occur (a number, $30$). The integer from $0$ to $34$ with remainders $2$ modulo $5$ and $3$ modulo $7$ (a number, $17$). In the solution $x = rb + sa$, which of $a$ and $b$ carries which remainder (blanks). The step of the proof that fails when $I$ and $J$ are only left ideals and one asks for a ring map (locate).
- *Assumes.* `apply` on `ring.quotient.ring` and `ring.forced.image` (from **kill**); `read` on `grp.products.crt-general-gcd`.
- *Leaves the reader able to.* `state` S01 and `ring.crt.preimage`; `reconstruct` both proofs; solve two simultaneous congruences in any ring in which an equation $a + b = 1$ is known; `explain` why the condition is about $I + J$ and the kernel about $I \cap J$.
- *Why it belongs.* It says exactly when two quotients give independent coordinates.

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

- *The idea it turns on.* In a finite ring the powers of an element repeat, and a repeating sequence of powers contains an idempotent. If the only idempotents are $0$ and $1$, every element has a power with positive exponent equal to $0$ or to $1$.
- *Purpose.* The four rings with identity of order $4$ are $\mathbb{Z}/4$, $\mathbb{Z}/2[x]/(x^2)$, the field with four elements and $\mathbb{Z}/2 \times \mathbb{Z}/2$. Only the last splits, and in each of the other three an element that is not a unit is nilpotent. The reader proves that this is general: a nonzero finite commutative ring in which only $0$ and $1$ are idempotent is local. Splitting into nonzero rings must end, because in a finite ring each piece has fewer elements, so every finite commutative ring is a product of finite local rings. The pieces are found inside the ring as the ideals generated by the primitive idempotents, that is, the nonzero idempotents that are not a sum of two nonzero orthogonal idempotents. This makes them unique. The zero ring is the empty product, since a local ring is nonzero.
- *Carried by.* The four rings of order $4$ (S21), and $\mathbb{Z}/360 \cong \mathbb{Z}/8 \times \mathbb{Z}/9 \times \mathbb{Z}/5$. Against them stand $\mathbb{Z}$, which has no idempotent except $0$ and $1$ and is not local, and the ring of all sequences of elements of $\mathbb{Z}/2$, for which splitting into nonzero rings can go on for ever, and which is not a product of finitely many local rings (S24).
- *Proofs compared.* This proof, by powers and idempotents, beside the proof for Artinian rings that ticket #450 will supply, by the Chinese remainder theorem applied to powers of the maximal ideals. The first is elementary and needs finiteness. The second needs only the chain condition and shows which quotient each piece is (S20).
- *Checks would test.* The least $n \ge 1$ with $2^n$ idempotent in $\mathbb{Z}/12$ (a number, $2$). How many idempotents a product of three finite local rings has (a number, $8$). Matching the rings of order $4$ with "field", "local, not a field", "not local" (match). The step that fails for $\mathbb{Z}$ (locate).
- *Assumes.* `state` on `ring.split.product` and S07; `state` on `ring.local.criteria` and `ring.divisors.geometric-inverse`; `apply` on `grp.foundations.idempotent-in-finite-semigroup`, to the powers of one element.
- *Leaves the reader able to.* `state` S14, S16 and S18; `reconstruct` S15 and S17; decompose a given finite commutative ring; `explain` what finiteness is used for, and where.
- *Why it belongs.* It says where splitting ends, which the question leaves open.

### Connection

**interpolate. How does one prescribe many values at once?** Proposed id `dev.ring.crt.interpolate.one-at-one-place`.

- *The idea it turns on.* Find, for each place, an element that is $1$ there and $0$ at the other places. Every prescription is then a combination of these.
- *Purpose.* Sun Zi's problem asks for a number with remainders $2$, $3$ and $2$ modulo $3$, $5$ and $7$. Lagrange's problem asks for a polynomial over a field with given values at $n$ distinct points. A polynomial has the value $b$ at $c$ exactly when it is congruent to $b$ modulo $x - c$, so the second problem is a system of congruences too, and the numbers $70, 21, 15$ of the first play the part of the basis polynomials of the second. The reader solves both, then proves the theorem for $n \ge 1$ ideals of a commutative ring that are pairwise comaximal. (It holds for two-sided ideals of any ring, with the products taken in a fixed order; `ring.crt.family` states it so.)
- *Carried by.* The two problems side by side. Against them stands a system of three congruences in $F[x, y]$ of which any two can be solved together and all three cannot (S04).
- *Proofs compared.* For ideals, the element that is $1$ modulo $I_k$ and $0$ modulo the others is obtained as a product of $n - 1$ elements, one from each equation $1 = a_j + b_j$; or the theorem is obtained by induction from **pair**. The first gives a formula, and the second shows which statement about ideals makes the step possible (`ring.crt.pairwise`).
- *Checks would test.* The value at $x = 2$ of the polynomial over $\mathbb{Q}$ of degree at most $2$ that takes the values $1, 0, 0$ at $0, 1, 3$ (a number, $-\tfrac13$). Matching the parts of Sun Zi's solution with the parts of Lagrange's (match). Which of four families of ideals satisfy the hypothesis (choice, marking every correct one).
- *The proof for polynomials.* Existence is Lagrange's formula, steps 1 to 3 of `ring.interpolation.lagrange.proof` (659) up to the degree bound. Uniqueness is by degrees: the difference of two solutions is a multiple of $\prod (x - a_i)$, which has degree $n$, by step 3 of `ring.interpolation.crt.proof` (659), so it is $0$ or of degree at least $n$. No held proof of the theorem goes this way. `ring.interpolation.unique.proof` (659) gets a short solution by dividing with remainder, and the held proof of Lagrange's formula cites it for uniqueness. S25 is therefore commissioned as a second proof.
- *Assumes.* `reconstruct` on `ring.crt.preimage`; `apply` on `ring.crt.combine`, `ring.interpolation.value` and `ring.interpolation.crt`; `state` on `ring.interpolation.unique`. Nothing from **reduce**, and no division with remainder.
- *Leaves the reader able to.* `state` the theorem for $n$ ideals; `apply` the formula in $\mathbb{Z}$ and in $F[x]$, where the solution of degree less than $n$ (or $0$) is unique; `recognise` a problem of prescribed values as one of congruences.
- *Why it is a connection.* The question of the inquiry is answered without it. It joins **pair** to number theory and to polynomials, and shows how coordinates are made in a quotient. The comparison S05 is told at its end.

### Tangents (not planned in detail)

- **lift. Can an idempotent be recovered from a quotient?** *From **finite**.* If $I$ consists of nilpotent elements then every idempotent of $R/I$ comes from one of $R$, by repeating $e \mapsto 3e^2 - 2e^3$. Nothing in the library or the tickets states it.
- **count. How many solutions has $x^2 = 1$ modulo $n$?** *From **interpolate**.* The solutions modulo $105$ are the eight choices of sign modulo $3$, $5$ and $7$.
- **three. What goes wrong with three ideals?** *From **interpolate**.* The failure of $I \cap (J + K) = (I \cap J) + (I \cap K)$, held in `ring.ideals.false-distributivity`, and its relation to systems of congruences.

## 3. The partial order

| From | To | Reason |
|---|---|---|
| kill (of "forcing") | pair | Remainders are elements of quotient rings, and the isomorphism is the first isomorphism theorem. |
| pair | idempotent | The first idempotents the reader meets are the classes of $a$ and $b$ in $R/(I \cap J)$. |
| idempotent | finite | Each step of the decomposition is a central idempotent. |

The connection **interpolate** depends on **pair** and nothing else in the four maps, and no development depends on it. The edges of all four maps together were checked by a script and contain no cycle.

```mermaid
flowchart TD
    classDef spine fill:#1f3a5f,stroke:#1f3a5f,color:#ffffff;
    classDef tangent fill:#ffffff,stroke:#6b7280,color:#111827,stroke-dasharray: 4 3;
    classDef conn fill:#f3f4f6,stroke:#6b7280,color:#111827;
    classDef ext fill:#e5e7eb,stroke:#6b7280,color:#111827;
    K["kill (forcing)"]:::ext
    P["pair<br/>Which remainders occur?"]:::spine
    I(["interpolate<br/>Many values at once"]):::conn
    E["idempotent<br/>What shows a product?"]:::spine
    F["finite<br/>Into what pieces?"]:::spine
    L("lift"):::tangent
    C("count"):::tangent
    T("three"):::tangent
    K ==> P
    P -.-> I
    P ==> E
    E ==> F
    F -.-> L
    I -.-> C
    I -.-> T
```

## 4. What is to be told at level 2

1. **One element for one coordinate.** The numbers $70$, $21$ and $15$, the Lagrange polynomials, and the class of $b$ in $R/(I \cap J)$ are each $1$ at one place and $0$ at the others. Told at the end of **interpolate**, from S05, so that **idempotent** does not depend on it.
2. **Two kinds of projection.** Multiplying by a central idempotent is a ring map onto a factor. Multiplying on the right by a diagonal matrix unit only projects the additive group onto a column: the only quotients of the ring $M_2(F)$ are itself and the zero ring, so there is no nonzero quotient in which the matrix unit becomes $1$. Told in **idempotent**.
3. **Three obstructions.** $I + J$ measures how far a pair of quotients is from being independent. A denominator can be missing, as in $\mathbb{Z}[x]/(x^2 - 1)$. Centrality can be missing, as in matrices. Told in **idempotent**.
4. **Why rings are more rigid than groups here.** Told in **idempotent**, from S09, for a reader who knows **direct** of the inquiry "complements".
5. **What finiteness does.** It gives an idempotent among the powers, and it ends the process. Each use has its own counterexample. Told in **finite**.

## 5. The level-0 commission

"In form" means that the atom has the title and gist of [the contract](../../../library/CONTRACT.md). A number after an atom on a pull request is the number of that pull request. A number after an atom that is not in form is the ticket of #408 that names it and will therefore bring it into form. Group theory atoms carry no number, because those tickets do not edit them.

### Held

| Development | In form on the base branch | In form on a pull request | Not in form |
|---|---|---|---|
| pair | none | `ring.crt.integer-congruence` (662), `ring.crt.kernel` (662), `ring.crt.preimage` (653), `ring.crt.product` (650), `ring.crt.comaximal` (653), `ring.crt.bezout` (653), `ring.crt.false-product-any-ring` (662), `ring.quotient.ring` (648), `ring.forced.image` (665) | `grp.products.crt-general-gcd` |
| interpolate | none | `ring.crt.family` (662), `ring.crt.family-product` (662), `ring.crt.onto` (662), `ring.crt.bezout-formula` (662), `ring.interpolation.value` (659), `ring.interpolation.crt` (659), `ring.interpolation.lagrange` (659), `ring.interpolation.unique` (659), `ring.interpolation.three-values` (659), `ring.crt.combine` (653), `ring.crt.pairwise` (653), `ring.crt.intersection` (653), `ring.ideals.three-lines` (650), `ring.ideals.false-distributivity` (650) | `grp.products.eg-solve-by-idempotents`, `tech.bezout-idempotents` (#436) |
| idempotent | `ring.split.notation`, `ring.divisors.idempotents-six` | `ring.split.outward` (656), `ring.split.nonzero` (656), `x.ring.split.roman` (656), `x.ring.ideals.product-ring` (656) | `ring.split.central`, `ring.split.criterion`, `ring.split.product`, `ring.split.two-sided`, `ring.spec.factors` |
| finite | `ring.divisors.geometric-inverse`, `ring.spec.nil`, `ring.residues.dichotomy` | `ring.local` (651), `ring.local.criteria` (651), `ring.local.prime-power` (651), `ring.ideals.simple-matrices` (656) | `grp.foundations.idempotent-in-finite-semigroup` |

No ticket names these atoms that are not in form: `ring.spec.factors`, `ring.split.central`, `ring.split.criterion`, `ring.split.product`, `ring.split.two-sided`.

### Promised by tickets of issue 408

| Development | Units and tickets |
|---|---|
| finite | `R.t7.21` (#450), for the comparison S20 only |

### Missing from both

Twenty-three atoms. Rings have an identity.

- **S01** `ring.crt.image` (statement). Let $I$ and $J$ be two-sided ideals of a ring $R$ and $r, s \in R$. There is an $x \in R$ with $x - r \in I$ and $x - s \in J$ if and only if $r - s \in I + J$; such an $x$ is unique modulo $I \cap J$. *For* **pair**. The library has the case of $\mathbb{Z}$ in `grp.products.crt-general-gcd` and the case $I + J = R$.
- **S02** `ring.crt.image.proof` (proof). If $r - s = i + j$ then $x = r - i = s + j$; conversely $r - s = (x - s) - (x - r)$.
- **S03** `ring.crt.false-pairwise-solvable` (false claim). "In a commutative ring, if every two of the congruences $x \equiv r_k \pmod{I_k}$, $k = 1, 2, 3$, have a common solution, then all three have." *For* **interpolate**. True in $\mathbb{Z}$.
- **S04** `ring.crt.false-pairwise-solvable.witness` (witness). In $F[x, y]$ over a field $F$, ask for $z \in (x)$, $z \in (y)$ and $z \equiv x \pmod{x + y}$. The pairs are solved by $0$, $x$ and $-y$. A common solution would be $z = xyh$, and putting $y = -x$ would give $-x^2 h(x, -x) = x$, which is impossible.
- **S05** `ring.crt.one-at-one-place` (comparison). Sun Zi's three numbers, Lagrange's basis polynomials and the coordinate elements of `ring.crt.preimage` as one device. *For* **interpolate**. It cites atoms on pull requests 659 and 662.
- **S06** `ring.crt.eg-values-at-one-and-minus-one` (example). The map $\mathbb{Z}[x] \to \mathbb{Z} \times \mathbb{Z}$, $f \mapsto (f(1), f(-1))$, has kernel $(x^2 - 1)$ and image the pairs of integers of equal parity; so the only idempotents of $\mathbb{Z}[x]/(x^2 - 1)$ are $0$ and $1$, while $\mathbb{Q}[x]/(x^2 - 1) \cong \mathbb{Q} \times \mathbb{Q}$. *For* **pair**, **idempotent**.
- **S07** `ring.split.complement-unique` (statement). If $R = I \oplus J$ with $I$ and $J$ two-sided ideals, then $J = \lbrace r \in R : ri = 0 \text{ for all } i \in I \rbrace$. In particular $I$ has no other two-sided complement. *For* **idempotent**, **finite**.
- **S08** `ring.split.complement-unique.proof` (proof). $JI \subseteq I \cap J = 0$. If $r$ annihilates $I = Re$ then $re = 0$ and $r = r(1 - e) \in J$.
- **S09** `ring.split.complement-unique.comparison` (comparison). Beside the group $V_4$, where a subgroup of order $2$ has two complements, both normal: where S08 uses the identity element, and where it uses that $JI = 0$, for which commuting elements would not be enough. *For* **idempotent**.
- **S10** `ring.split.orthogonal-family` (statement). For $n \ge 1$, sending $(e_1, \dots, e_n)$ to $(Re_1, \dots, Re_n)$ is a bijection from the families of central idempotents with $e_i e_j = 0$ for $i \ne j$ and $e_1 + \dots + e_n = 1$ to the families of two-sided ideals with $R = I_1 \oplus \dots \oplus I_n$, and then $R \cong Re_1 \times \dots \times Re_n$. *For* **finite**. The library has $n = 2$.
- **S11** `ring.split.orthogonal-family.proof` (proof). Decompose $1$, as for $n = 2$.
- **S14** `ring.split.finite-local` (statement). A nonzero finite commutative ring is local if and only if its only idempotents are $0$ and $1$. *For* **finite**.
- **S15** `ring.split.finite-local.proof` (proof). The positive powers of $a$ form a nonempty finite semigroup, so by `grp.foundations.idempotent-in-finite-semigroup` some $a^n$ with $n \ge 1$ is idempotent. Then $a^n = 0$ or $a^n = 1$, so it is nilpotent or a unit; if $a$ is nilpotent then $1 - a$ is a unit, and `ring.local.criteria` applies. Conversely, in a local ring one of $e$ and $1 - e$ is a unit, and $e(1 - e) = 0$.
- **S16** `ring.split.finite-product` (statement). Every finite commutative ring is a product of finitely many finite local rings, the zero ring being the empty product. *For* **finite**.
- **S17** `ring.split.finite-product.proof` (proof). Induction on the number of elements: if the ring is nonzero and not local, S14 gives an idempotent other than $0$ and $1$, and both factors are smaller.
- **S18** `ring.split.finite-unique` (statement). Let $m, n \ge 0$. If a finite commutative ring is $I_1 \oplus \dots \oplus I_m$ and $J_1 \oplus \dots \oplus J_n$, where every $I_i$ and every $J_j$ is an ideal that is a local ring under the operations of $R$, then $m = n$ and the two lists contain the same ideals. *For* **finite**.
- **S19** `ring.split.finite-unique.proof` (proof). Let $e_i$ and $f_j$ be the identities, which are nonzero because local rings are. Then $e_i = \sum_j e_i f_j$ is a sum of orthogonal idempotents of the local ring $I_i$, so exactly one $e_i f_j$ is $e_i$ and the others are $0$. By symmetry that $f_j$ equals $e_i$.
- **S20** `ring.split.finite-product.proof.comparison` (comparison). S17 beside the proof for Artinian rings (`R.t7.21`, #450): what each assumes and what each shows about the pieces.
- **S21** `ring.split.eg-order-four` (example). The rings with identity of order $4$ are, up to isomorphism, $\mathbb{Z}/4$, $\mathbb{Z}/2[x]/(x^2)$, $\mathbb{Z}/2[x]/(x^2 + x + 1)$ and $\mathbb{Z}/2 \times \mathbb{Z}/2$; the first three are local. *For* **finite**.
- **S22** `ring.split.false-no-idempotents-local` (false claim). "A nonzero commutative ring whose only idempotents are $0$ and $1$ is local." *For* **finite**.
- **S23** `ring.split.false-no-idempotents-local.witness` (witness). $\mathbb{Z}$ is a domain, so $e(1 - e) = 0$ gives only $0$ and $1$; and $2$ and $3$ generate different maximal ideals.
- **S24** `ring.split.eg-sequences-never-finish` (example). The ring of all sequences of elements of $\mathbb{Z}/2$ is not a product of finitely many local rings: it has infinitely many idempotents, and a product of $n$ local rings has $2^n$. *For* **finite**.

- **S25** `ring.interpolation.unique.proof-lagrange-and-degree` (proof). A second proof of `ring.interpolation.unique`, for $n \ge 1$ distinct points $a_1, \dots, a_n$ of a field. The polynomials $\prod_{j \ne i} (x - a_j)/(a_i - a_j)$ are $1$ at $a_i$ and $0$ at the other points, and have degree $n - 1$, so a combination of them has the prescribed values and is $0$ or of degree less than $n$. If two such polynomials have the same values, their difference is a multiple of $\prod (x - a_i)$ and is $0$ or of degree less than $n$, hence $0$. *For* **interpolate**. It writes the formula out and does not cite `ring.interpolation.lagrange`, whose proof uses the statement being proved.

S12 and S13 said that each element of a finite ring has an idempotent power. They were withdrawn: `grp.foundations.idempotent-in-finite-semigroup`, applied to the powers of the element, says it, and its proof starts from a chosen element. When that atom is brought into form, its text could state this.

`tech.bezout-idempotents` is held, and its details speak of moduli and orders. **interpolate** needs it stated for ideals or related to S05. That is an edit of a held technique and is not counted above.

## 6. Where the inquiry meets the others

- **complements** (issue 584): **direct** there and **idempotent** here ask when a structure is a direct product. A reader of S09 needs `grp.products.direct-factor` and the list of complements in $V_4$.
- **uniform fibres** (issue 535): the counting proof of the remainder theorem for integers rests on fibres of equal size. **pair** names it.
- **forcing**: **pair** assumes **kill**. $F[x]/(f)$ splits when $f$ is a product of two coprime factors, which joins **field** there to **pair** here.
- **factorisation**: **ideals** uses the product and the sum of ideals and the theorem that comaximal ideals satisfy $I \cap J = IJ$.
- **points**: a finite commutative ring is a product of its localisations at its maximal ideals. This is not on either spine.

## 7. What I am unsure of

1. Whether **finite** should wait for the Artinian theorem and be taught from it. I recommend the elementary route, since it needs nothing that is unwritten elsewhere and the reader sees the idempotent appear. The overview asks the owner.
2. S21 needs a proof that a ring with identity of order $4$ is commutative and is one of the four. It is short (the ring is generated by one element over the subring generated by $1$), but if the example grows it should become a problem with a solution.
3. Whether the spine is too short with three developments. It answers the question, and **interpolate** remains planned in full beside it.
4. Whether **interpolate** repeats what the Chinese remainder lessons of the group theory library already teach. The part that is new is the polynomial half and the failure for three ideals.
