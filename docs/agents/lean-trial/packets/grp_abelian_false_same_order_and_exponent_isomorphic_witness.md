ENTRY grp.abelian.false-same-order-and-exponent-isomorphic.witness
Kind: witness

It refutes the false claim grp.abelian.false-same-order-and-exponent-isomorphic:

**False: "two finite abelian groups with the same order and the same exponent are isomorphic."**

*Why it is tempting.* It holds for every order below $16$, and for cyclic groups the exponent is the order.

TEXT OF THE ENTRY 
Case 1 of the opening pair: $C_4 \times C_4$ and $C_4 \times C_2 \times C_2$ have order $16$ and exponent $4$, and $4$ against $8$ solutions of $x^2 = e$.

*No smaller witness.* The exponent of a finite abelian group is the least common multiple of its elementary divisors: an element $z_1 \cdots z_s$ of a primary cyclic decomposition has $(z_1 \cdots z_s)^n = e$ exactly when every $z_i^n = e$, and a generator of each factor has order that factor's order. So the largest power of $p$ dividing the exponent is the largest $p$-power elementary divisor. If two finite abelian groups with the same order and exponent are not isomorphic, then by [[grp.abelian.isomorphism-criterion]] some prime $p$ has different $p$-power elementary divisors in the two groups. Their types are then two different partitions of the same $n$, where $p^n$ is the largest power of $p$ dividing the order, with the same largest part. The partitions of $1$, $2$, $3$ are $(1)$; $(2), (1, 1)$; $(3), (2, 1), (1, 1, 1)$, and no two partitions of the same number in this list share a largest part. So $n \ge 4$ and the order is at least $2^4 = 16$.

*Where the argument fails.* The exponent records only the largest elementary divisor for each prime. The counts $|G[p^k]|$ for all $k$ record all of them.


BACKGROUND, entries that the text cites (not to be formalised, shortened)

[grp.abelian.isomorphism-criterion] : **Theorem (when two finite abelian groups are isomorphic).** Let $G$ and $H$ be finite abelian groups. The following are equivalent.

- (a) $G \cong H$.
- (b) $G$ and $H$ have the same elementary divisors, counted with multiplicity.
- (c) $|G[n]| = |H[n]|$ for every positive integer $n$.
- (d) $|G| = |H|$, and $|G[p^k]| = |H[p^k]|$ for every prime power $p^k$ with $k \ge 1$ that divides $|G|$.
- (e) For every positive integer $d$, $G$ and $H$ have the same number of elements of order $d$.

So a finite abelian group is determined up to isomorphism by its elementary divisors, and finitely many counts decide whether two finite abelian groups are isomorphic. Both groups must be abelian ([[grp.abelian.false-order-statistics-determine-nonabelian]]) and finite ([[grp.abelian.false-killed-subgroups-determine-infinite]]).
