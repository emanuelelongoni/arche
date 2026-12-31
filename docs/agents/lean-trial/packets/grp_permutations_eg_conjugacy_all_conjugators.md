ENTRY grp.permutations.eg-conjugacy-all-conjugators
Kind: example

TEXT OF THE ENTRY 
**Example (every conjugator, by aligning in every way).** Find all $\sigma \in S_5$ with $\sigma(1\,2\,3)(4\,5)\sigma^{-1} = (1\,4\,2)(3\,5)$.

Write the target under the source, $3$-cycle under $3$-cycle and $2$-cycle under $2$-cycle. The $3$-cycle $(1\,4\,2)$ can be written starting at any of its three entries, and $(3\,5)$ starting at either entry:

| entries of $(1\,2\,3)(4\,5)$ | $1\ 2\ 3\ 4\ 5$ | $\sigma$ |
|---|---|---|
| under them: $(1\,4\,2)(3\,5)$ | $1\ 4\ 2\ 3\ 5$ | $(2\,4\,3)$ |
| $(1\,4\,2)(5\,3)$ | $1\ 4\ 2\ 5\ 3$ | $(2\,4\,5\,3)$ |
| $(4\,2\,1)(3\,5)$ | $4\ 2\ 1\ 3\ 5$ | $(1\,4\,3)$ |
| $(4\,2\,1)(5\,3)$ | $4\ 2\ 1\ 5\ 3$ | $(1\,4\,5\,3)$ |
| $(2\,1\,4)(3\,5)$ | $2\ 1\ 4\ 3\ 5$ | $(1\,2)(3\,4)$ |
| $(2\,1\,4)(5\,3)$ | $2\ 1\ 4\ 5\ 3$ | $(1\,2)(3\,4\,5)$ |

(In the first row, $\sigma$ sends $1 \mapsto 1$, $2 \mapsto 4$, $3 \mapsto 2$, $4 \mapsto 3$, $5 \mapsto 5$, which is $(2\,4\,3)$.) These are six different permutations, and there are no others: by part 3 of [[grp.permutations.conjugacy-is-cycle-type]] the conjugators form one coset of the centraliser of $(1\,2\,3)(4\,5)$, which has order $3 \cdot 2 = 6$ by [[grp.permutations.centraliser-distinct-cycle-lengths]].


BACKGROUND, entries that the text cites (not to be formalised, shortened)

[grp.permutations.conjugacy-is-cycle-type] : **Theorem (conjugacy in $S_n$ is cycle type).** Let $\tau, \rho \in S_n$.

1. $\tau$ and $\rho$ are conjugate in $S_n$ if and only if they have the same cycle type.
2. If they have the same cycle type, write $\rho$ under $\tau$, each written as a product of disjoint cycles with every fixed point written as a cycle of length $1$, so that each cycle of $\rho$ stands under a cycle of $\tau$ of the same length. The permutation $\sigma$ sending each entry of $\tau$ to the entry directly beneath it satisfies $\sigma\tau\sigma^{-1} = \rho$.
3. If $\sigma\tau\sigma^{-1} = \rho$, the set of all $\sigma' \in S_n$ with $\sigma'\tau\sigma'^{-1} = \rho$ is the left coset $\sigma\, C_{S_n}(\tau)$.

[grp.permutations.centraliser-distinct-cycle-lengths] : **Corollary (cycles of pairwise distinct lengths).** Let $\alpha \in S_n$ have disjoint cycle decomposition $\alpha = \gamma_1 \gamma_2 \cdots \gamma_m$, where every point lies in exactly one $\gamma_j$ (fixed points are cycles of length $1$) and the lengths $k_1, \dots, k_m$ are pairwise distinct. Then:

1. $C_{S_n}(\alpha) = \lbrace \gamma_1^{e_1} \gamma_2^{e_2} \cdots \gamma_m^{e_m} : e_j \in \mathbb{Z} \rbrace$, an abelian group of order $k_1 k_2 \cdots k_m$.
2. $\alpha$ has exactly $n! / (k_1 k_2 \cdots k_m)$ conjugates in $S_n$.
3. If moreover every $k_j$ is odd, every element of $C_{S_n}(\alpha)$ is an even permutation, so $C_{S_n}(\alpha) \le A_n$, where $A_n$ is the set of even permutations in $S_n$.

Part 3 uses the sign of a permutation and the words even and odd, which come later in this cluster ([[lesson.grp.permutations.sign]]), and is listed among the lesson's assumptions 
