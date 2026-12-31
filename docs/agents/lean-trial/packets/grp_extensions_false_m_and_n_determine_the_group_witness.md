ENTRY grp.extensions.false-m-and-n-determine-the-group.witness
Kind: witness

It refutes the false claim grp.extensions.false-m-and-n-determine-the-group:

**False: "a Z-group is determined by the orders $m$ of $G'$ and $n$ of $G/G'$."**

*Why it is tempting.* For most small orders it is so (see the example above), and $G \cong G' \rtimes (G/G')$ with both factors cyclic.

TEXT OF THE ENTRY 
$m = 5$, $n = 4$. With $r = 4$, $G(5, 4, 4)$ is the dicyclic group of order $20$: $b$ inverts $a$, so $b^2$ is central and the centre has order $2$. With $r = 2$, $G(5, 4, 2) \cong F_{20}$, and its centre is trivial. Both satisfy $\gcd(5, 4(r - 1)) = 1$, and both have $G' \cong C_5$ and $G/G' \cong C_4$. They are not isomorphic, since their centres have different orders.

*Least order.* By [[grp.extensions.z-group-isomorphism]], two non-isomorphic Z-groups with the same $m$ and $n$ need two different cyclic subgroups of $(\mathbb{Z}/m)^\times$ of order dividing $n$, each non-trivial modulo every prime of $m$. A check of all splittings $N = mn$ with $N < 20$ (done by the script) finds at most one subgroup each time; at $N = 20$ the subgroups $\lbrace 1, 4 \rbrace$ and $\lbrace 1, 2, 3, 4 \rbrace$ of $(\mathbb{Z}/5)^\times$ both qualify.

*Where the argument fails.* The splitting gives $G \cong G' \rtimes C_n$, but a semidirect product depends on the action of $C_n$ on $G'$, not only on the two groups. The action is recorded by the subgroup $\langle r \rangle$.


BACKGROUND, entries that the text cites (not to be formalised, shortened)

[grp.extensions.z-group-isomorphism] : **Theorem (when two of these groups are isomorphic).** Let $(m, n, r)$ and $(m', n', r')$ both satisfy the conditions of [[grp.extensions.z-group-converse]]. Then $G(m, n, r) \cong G(m', n', r')$ if and only if $m = m'$, $n = n'$, and $r$ and $r'$ generate the same subgroup of the group of units $(\mathbb{Z}/m)^\times$.

Consequently, with [[grp.extensions.all-sylow-cyclic]], the Z-groups of order $N$ up to isomorphism correspond one to one to the triples $(m, n, H)$ with $mn = N$, $\gcd(m, n) = 1$, and $H$ a cyclic subgroup of $(\mathbb{Z}/m)^\times$ whose order divides $n$ and one (equivalently, every) generator $r$ of which has $\gcd(m, r - 1) = 1$; that is, $H$ maps onto a non-trivial subgroup of $(\mathbb{Z}/p)^\times$ for every prime $p$ dividing $m$.
