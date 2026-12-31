ENTRY x.grp.actions.n-factorial.07.solution
Kind: solution

It solves the exercise x.grp.actions.n-factorial.07:

A group $G$ of order $108$ has a subgroup $H$ of order $27$. List the values that the order of the core of $H$ can take, and for each value give a group $G$ and a subgroup $H$ for which it occurs.

TEXT OF THE ENTRY 
**Answer.** $9$ and $27$. The value $27$ occurs for $G = C_{108}$; the value $9$ occurs for $G = C_9 \times A_4$ with $H = C_9 \times \langle (1\,2\,3) \rangle$.

*The possible values.* The index of $H$ is $108/27 = 4$. Let $N$ be the core. By part 3 of [[grp.actions.n-factorial]], $[H : N]$ divides $3! = 6$, and by Lagrange's theorem it divides $|H| = 27$. So $[H : N]$ divides $\gcd(6, 27) = 3$: it is $1$ or $3$, and $|N|$ is $27$ or $9$.

*The value $27$.* In the cyclic group $C_{108}$ every subgroup is normal, so the subgroup of order $27$ is its own core.

*The value $9$.* Let $G = C_9 \times A_4$, of order $9 \cdot 12 = 108$, and $H = C_9 \times P$ with $P = \langle (1\,2\,3) \rangle$, of order $27$. Conjugating by $(x, \sigma)$ in a direct product conjugates each coordinate separately, so $(x, \sigma) H (x, \sigma)^{-1} = C_9 \times \sigma P \sigma^{-1}$, and the core of $H$ is $C_9 \times M$ where $M$ is the core of $P$ in $A_4$. Taking $\sigma = (1\,2)(3\,4)$ gives $\sigma (1\,2\,3) \sigma^{-1} = (2\,1\,4)$, which is not in $P$; so $\sigma P \sigma^{-1} \ne P$, and two different subgroups of order $3$ meet only in $e$. Hence $M = \lbrace e \rbrace$ and the core of $H$ is $C_9 \times \lbrace e \rbrace$, of order $9$.

So every group of order $108$ that has a subgroup of order $27$ has a normal subgroup of order $9$ or $27$.


BACKGROUND, entries that the text cites (not to be formalised, shortened)

[grp.actions.n-factorial] The $n!$ theorem: *1. The kernel of the action*

Let $H$ be a subgroup of a group $G$, and let $N = \operatorname{core}_G(H)$ be the intersection of all the conjugates of $H$ in $G$. Then $N$ is the kernel of the action of $G$ on the set $G/H$ of left cosets of $H$. It is a normal subgroup of $G$ contained in $H$, and the quotient group $G/N$ is isomorphic to a subgroup of $\mathrm{Sym}(G/H)$, namely to the group of permutations of the cosets that the elements of $G$ produce. That group of permutations is transitive on $G/H$.

*2. The index of the core*

Let $H$ be a subgroup of a group $G$, let $N = \operatorname{core}_G(H)$, and suppose now that the index $[G : H] = n$ is finite. Numbering the $n$ left cosets of $H$ by $1, \dots, n$ turns the action of $G$ on them into a homomorphism $\psi \colon G \to S_n$ whose kernel is $N$ and whose image $\psi(G)$ is a transitive subgroup of $S_n$. Then $G/N$ is is
