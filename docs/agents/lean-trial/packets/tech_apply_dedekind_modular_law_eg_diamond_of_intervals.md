ENTRY tech.apply-dedekind-modular-law.eg-diamond-of-intervals
Kind: example

TEXT OF THE ENTRY 
**The diamond of intervals.** *Serves* [[grp.order.diamond-isomorphism]].

Let $H$ be a subgroup and $N$ a normal subgroup of $G$. *The maps $X \mapsto XN$ and $Y \mapsto Y \cap H$ are mutually inverse, inclusion-preserving bijections between the subgroups $X$ with $H \cap N \le X \le H$ and the subgroups $Y$ with $N \le Y \le HN$.*

Both maps preserve inclusion and land where they should: $XN$ is a subgroup because $N$ is normal ([[grp.cosets.subgroup-times-normal]]), and $N \le XN \le HN$; and $H \cap N \le Y \cap H \le H$. The move is made twice, in two different groups.

- *$XN \cap H = X$.* The group $XN$ factorises as $X \cdot N$, and its subgroup $XN \cap H$ contains the factor $X$. So $XN \cap H = X\big(N \cap XN \cap H\big) = X(N \cap H) = X$, the last step because $N \cap H \subseteq X$.
- *$(Y \cap H)N = Y$.* The group $HN$ factorises as $H \cdot N$, and $Y$ is a subgroup of it containing the factor $N$. So $Y = (H \cap Y)N$, by the move with the second factor.

So the two intervals of the subgroup lattice are isomorphic as ordered sets: the lattice-theoretic form of the second isomorphism theorem, which this proof does not use. In $S_4$, with $N = V_4$ and $H$ the stabiliser of $4$: $H \cap N = \lbrace e \rbrace$ and $HN = S_4$, and the six subgroups of $H \cong S_3$ match the six subgroups of $S_4$ that contain $V_4$ (namely $V_4$, the three subgroups of order $8$, $A_4$ and $S_4$). With $N = A_4$ and $H = \langle (1\,2\,3\,4), (1\,3) \rangle$: $H \cap N = V_4$ and $HN = S_4$, and $\lbrace V_4, H \rbrace$ matches $\lbrace A_4, S_4 \rbrace$.

The disguise: a statement about the shape of the subgroup lattice, in which neither factorisation used need be a factorisation of $G$.


BACKGROUND, entries that the text cites (not to be formalised, shortened)

[grp.order.diamond-isomorphism] : **Theorem (the diamond isomorphism).**

1. Let $L$ be modular and $a, b \in L$. The maps

$$\varphi \colon [a \wedge b, a] \to [b, a \vee b],\ x \mapsto x \vee b, \qquad \psi \colon [b, a \vee b] \to [a \wedge b, a],\ y \mapsto y \wedge a$$

are mutually inverse lattice isomorphisms. In particular $a$ covers $a \wedge b$ if and only if $a \vee b$ covers $b$.

2. Let $G$ be a group, $H \le G$ and $N \trianglelefteq G$. Then $K \mapsto KN$ and $M \mapsto M \cap H$ are mutually inverse lattice isomorphisms between the intervals $[H \cap N, H]$ and $[N, HN]$ of $\operatorname{Sub}(G)$. For $H \cap N \le K \le K' \le H$ the index is kept: $[K' : K] = [K'N : KN]$.

Statement 2 holds although $\operatorname{Sub}(G)$ need not be modular. Without modularity statement 1 fails: in $N_5$ the intervals $[c \wedge b, c] = \lbrace 0, a, c \rbrace$ and $[b, c \vee b] = \lbrace b, 1 \rbrace$ do not even 

[grp.cosets.subgroup-times-normal] A subgroup times a normal subgroup: Let $H \le G$ and $N \trianglelefteq G$.

1. $hN = Nh$ for every $h \in H$, and $HN = NH$; so $HN$ is a subgroup of $G$, the join of $H$ and $N$.
2. $N \trianglelefteq HN$.
3. $H \cap N \trianglelefteq H$.
4. If $H$ is normal as well, then $HN \trianglelefteq G$ (part 2 of [[grp.cosets.normal-intersection-and-product]]).

Only one of the two factors needs to be normal for $HN$ to be a subgroup; if both are normal, $HN$ is normal; and $HN$ can be normal with neither factor normal ([[grp.cosets.false-normal-product-has-normal-factor]]). $H$ need not be normal in $HN$ ([[grp.cosets.eg-hn-in-s4]]), and $H \cap N$ need not be normal in $G$ ([[grp.cosets.false-intersection-with-normal-is-normal]]). No finiteness is assumed. When $H$ and $N$ are finite, $|HN| = |H||N| / |H \cap N|$ by [[grp.cosets.product-formula]].
