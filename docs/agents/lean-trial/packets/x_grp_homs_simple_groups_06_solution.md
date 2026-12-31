ENTRY x.grp.homs.simple-groups.06.solution
Kind: solution

It solves the exercise x.grp.homs.simple-groups.06:

Each class below is closed under isomorphism and under quotients. Is it closed under extensions: if $K \trianglelefteq A$ with $K$ and $A/K$ in the class, must $A$ be in the class? Give a proof or a witness.

(a) Finite cyclic groups.
(b) Finitely generated groups.
(c) Groups in which every element $x$ satisfies $x^2 = e$.
(d) Finite groups whose order is a power of $2$ or a power of $3$.
(e) Finite groups of odd order.

TEXT OF THE ENTRY 
**Answer.** (a) No. (b) Yes. (c) No. (d) No. (e) Yes.

(a) $V_4 = \lbrace e, a, b, ab \rbrace$ with $K = \langle a \rangle$: $K$ and $V_4/K$ have order $2$, so both are cyclic, but $V_4$ is not cyclic, as no element has order $4$.

(b) Let $K = \langle x_1, \dots, x_k \rangle$ and $A/K = \langle y_1 K, \dots, y_l K \rangle$. Let $B = \langle x_1, \dots, x_k, y_1, \dots, y_l \rangle \le A$. For $g \in A$, the coset $gK$ is a product of the $y_j K$ and their inverses, so $gK = wK$ for the same product $w$ of the $y_j$ and their inverses, which lies in $B$. Then $w^{-1} g \in K \le B$, so $g = w (w^{-1} g) \in B$. Hence $A = B$ is finitely generated.

(c) $C_4 = \langle c \rangle$ with $K = \langle c^2 \rangle$: $K$ and $C_4/K$ have order $2$, so every element squares to the identity in each; but $c^2 \ne e$.

(d) $C_6$ with $K$ its subgroup of order $3$: $|K| = 3$ and $|C_6/K| = 2$, but $6$ is neither a power of $2$ nor a power of $3$.

(e) $|A| = |K|\,|A/K|$ by Lagrange's theorem, and a product of two odd numbers is odd.
