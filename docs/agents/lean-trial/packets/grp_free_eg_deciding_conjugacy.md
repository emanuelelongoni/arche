ENTRY grp.free.eg-deciding-conjugacy
Kind: example

TEXT OF THE ENTRY 
**Example (deciding conjugacy).** By [[grp.free.conjugacy-in-free-groups]].

- $a b a^{-1} b$ and $b^2$. Both are cyclically reduced ($a b a^{-1} b$ begins with $a$ and ends with $b$), of lengths $4$ and $2$. Rotations have equal lengths, so they are not conjugate. Note that the exponent sums agree: $a$ occurs with total exponent $0$ in both and $b$ with total exponent $2$ in both. So the homomorphisms to $\mathbb{Z}$ given by exponent sums do not separate them.
- $a^2 b$ and $a b a$. Both are cyclically reduced, and the rotations of $aab$ are $aab$, $aba$ and $baa$. So they are conjugate. The conjugator from statement 1, with $d = aba = pq$ and $c = aab = qp$, has $p = ab$, $q = a$: $(ab)(aab)(ab)^{-1} = a b a a b b^{-1} a^{-1} = a b a$.
- $ab$ and $a b^{-1}$. The rotations of $ab$ are $ab$ and $ba$, so they are not conjugate.


BACKGROUND, entries that the text cites (not to be formalised, shortened)

[grp.free.conjugacy-in-free-groups] : **Theorem (conjugacy in a free group).**

1. Let $c$ and $d$ be non-empty cyclically reduced words and $g \in F$. Then $g c g^{-1} = d$ if and only if there are words $p, q$ and an integer $k$ with
   $$d = pq \ \text{ and } \ c = qp \ \text{ as words}, \qquad g = d^k p \ \text{ in } F.$$
   In particular $c$ and $d$ are conjugate in $F$ exactly when $c$ is a rotation of $d$, and then $\ell(c) = \ell(d)$. The empty word is conjugate only to itself.
2. Two elements of $F$ are conjugate if and only if the cyclic reduction of one is a rotation of the cyclic reduction of the other.
3. In each conjugacy class of $F$ the elements of least length are exactly the cyclically reduced ones, and they are the rotations of any one of them.
4. Conjugacy in $F$ can be decided: given two words, compute their reduced forms, then their cyclic reductions, and compare one with each rotation of the other. A n
