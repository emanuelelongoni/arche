ENTRY grp.products.false-trivial-intersection-not-needed.witness
Kind: witness

It refutes the false claim grp.products.false-trivial-intersection-not-needed:
A full product alone does not give the semidirect product
*The false claim*

If $N \trianglelefteq G$, $H \le G$ and $NH = G$, then $G \cong N \rtimes_\varphi H$ for the conjugation action $\varphi$ of $H$ on $N$. This is the recognition theorem [[grp.products.internal-semidirect-product]] with the hypothesis $N \cap H = \lbrace e \rbrace$ dropped.

*Why it is tempting*

The proof [[grp.products.internal-semidirect-product.proof-move-h-past-n]] of the recognition theorem [[grp.products.internal-semidirect-product]] shows that $\mu(n, h) = nh$ is a surjective homomorphism without using $N \cap H = \lbrace e \rbrace$, and normality is what makes the action exist.

TEXT OF THE ENTRY Two cyclic subgroups of order four in the quaternion group
*The pair*

In $Q_8$ ([[grp.zoo.q8]]) let $N = \langle i \rangle$, which has index $2$ and so is normal ([[grp.cosets.index-two-normal]]), and $H = \langle j \rangle$. Both have order $4$, and $N \cap H = \lbrace 1, -1 \rbrace$, since $i^2 = j^2 = -1$. By the product formula ([[grp.cosets.product-formula]]) $|NH| = 4 \cdot 4 / |N \cap H| = 16/2 = 8$, so $NH = Q_8$. But $N \rtimes_\varphi H$ has $16$ elements, so it is not isomorphic to $Q_8$.

*Where the argument fails*

At injectivity of $\mu$: $\mu(i^2, 1) = -1 = \mu(1, j^2)$. What survives is that $\mu$ is a surjective homomorphism whose kernel is the set of pairs $(x^{-1}, x)$ with $x \in N \cap H$; so $G$ is a quotient of $N \rtimes_\varphi H$ by a copy of $N \cap H$, here of order $2$.


BACKGROUND, entries that the text cites (not to be formalised, shortened)

[grp.zoo.q8] : **Definition (the quaternion group).** Let $A$, $B$, $C$ be the complex matrices

$$A = \begin{pmatrix} i & 0 \\ 0 & -i \end{pmatrix}, \qquad B = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}, \qquad C = \begin{pmatrix} 0 & i \\ i & 0 \end{pmatrix}.$$

The *quaternion group* is the set

$$Q_8 = \lbrace I, -I, A, -A, B, -B, C, -C \rbrace$$

of eight distinct matrices, with matrix multiplication. That it is a group is the next theorem. Any group isomorphic to it is also called a quaternion group and written $Q_8$; in the abstract group the elements are often written $1, -1, i, -i, j, -j, k, -k$, with $i, j, k$ in the places of $A, B, C$. Each of the eight matrices has determinant $1$.

[grp.cosets.index-two-normal] : **Theorem (a subgroup of index 2 is normal).** Let $[G:H] = 2$. No finiteness is assumed.

1. For every $a \in G \setminus H$, $aH = Ha = G \setminus H$. So $G$ is the disjoint union of $H$ and $aH$, and the left cosets and the right cosets of $H$ are the same two sets, $H$ and $G \setminus H$.
2. $H$ is normal in $G$: $g H g^{-1} = H$ for every $g \in G$.

[grp.cosets.product-formula] The size of a subgroup product: *1. The decomposition*

Let $H$ and $K$ be subgroups of a group $G$. The set $HK$ is the union of the left cosets $hK$ with $h \in H$, and the rule $h(H \cap K) \mapsto hK$ is a bijection from the left cosets of $H \cap K$ in $H$ to the left cosets of $K$ contained in $HK$. So $HK$ is a disjoint union of exactly $[H : H \cap K]$ left cosets of $K$. This holds in every group, with no finiteness assumed. The rule is the injection of [[grp.cosets.index-of-intersection]], with its image named.

*2. The count*

Let $H$ and $K$ be finite subgroups of a group $G$, which itself need not be finite. Then
$$|HK| = \frac{|H| \cdot |K|}{|H \cap K|} ,$$
whether or not $HK$ is a subgroup. In particular, if $H \cap K = \lbrace e \rbrace$ then $|HK| = |H| \cdot |K|$.
