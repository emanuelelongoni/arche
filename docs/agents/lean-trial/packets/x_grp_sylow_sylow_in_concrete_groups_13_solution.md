ENTRY x.grp.sylow.sylow-in-concrete-groups.13.solution
Kind: solution

It solves the exercise x.grp.sylow.sylow-in-concrete-groups.13:

Find a Sylow $2$-subgroup of $A_6$, list its elements, identify it up to isomorphism, and find $n_2(A_6)$.

TEXT OF THE ENTRY 
**Answer.** One Sylow $2$-subgroup is $Q = \lbrace e,\ (1\,2)(3\,4),\ (1\,3)(2\,4),\ (1\,4)(2\,3),\ (1\,2)(5\,6),\ (3\,4)(5\,6),\ (1\,3\,2\,4)(5\,6),\ (1\,4\,2\,3)(5\,6) \rbrace$, isomorphic to $D_4$; $n_2(A_6) = 45$.

$|A_6| = 360 = 8 \cdot 45$. By part 4 of [[grp.sylow.sylow-of-sn]] ($6 = 4 + 2$), a Sylow $2$-subgroup of $S_6$ is $P = W \times \langle (5\,6) \rangle$, where $W$ is the stabiliser of the splitting $12 \mid 34$ of the points $1, 2, 3, 4$:

$$W = \lbrace e,\ (1\,2),\ (3\,4),\ (1\,2)(3\,4),\ (1\,3)(2\,4),\ (1\,4)(2\,3),\ (1\,3\,2\,4),\ (1\,4\,2\,3) \rbrace .$$

$A_6$ is normal in $S_6$, so $P \cap A_6$ is a Sylow $2$-subgroup of $A_6$ ([[grp.sylow.sylow-of-normal-subgroup]]). The even elements of $P$ are the even elements of $W$, and the odd elements of $W$ times $(5\,6)$: that is the list $Q$ above, $8$ elements. Restricting to the points $1, 2, 3, 4$ maps $Q$ isomorphically onto $W$, the symmetry group of a square, so $Q \cong D_4$.

For $n_2$: an element $g$ normalising $Q$ permutes the orbits of $Q$ on the six points, since $g$ carries the orbit of a point $x$ to $(gQg^{-1}) \cdot g(x) = Q \cdot g(x)$; the orbits are the set of $1, 2, 3, 4$ and the set of $5, 6$, and having different sizes each is carried to itself. So $N_{A_6}(Q)$ lies in the group $Y$ of even permutations keeping the set of $5, 6$; $|Y| = 24$, and restriction to $1, 2, 3, 4$ maps $Y$ isomorphically onto $S_4$ (the action on $5, 6$ is determined by the sign), carrying $Q$ to $W$. In $S_4$, $W$ has three conjugates, so it is not normal, and $Q$ is not normal in $Y$. So $N_{A_6}(Q)$ is a subgroup of $Y$ containing $Q$, of order $8$ or $24$, and not $24$; it is $Q$. Hence $n_2(A_6) = 360 / 8 = 45$.


BACKGROUND, entries that the text cites (not to be formalised, shortened)

[grp.sylow.sylow-of-sn] : **Theorem (Sylow subgroups of the symmetric groups).** Let $n \ge 1$ have base-$p$ digits $a_0, a_1, \dots, a_r$, so that $n = \sum_j a_j p^j$ with $0 \le a_j \le p - 1$.

1. *(The power of $p$ in $n!$.)* The largest power of $p$ dividing $n!$ is $p^e$, where

$$e = \sum_{i \ge 1} \left\lfloor \frac{n}{p^i} \right\rfloor = \sum_{j} a_j \left( 1 + p + \dots + p^{j-1} \right) = \frac{n - s_p(n)}{p - 1} .$$

2. *(The group $W_k$.)* Let $k \ge 1$. Number the $p^k$ points $0, 1, \dots, p^k - 1$ and write each point $x$ by its $k$ base-$p$ digits, leading digit first: $x = (x_1, \dots, x_k)$ with $x = x_1 p^{k-1} + \dots + x_k$. Given $f_1 \in \mathbb{Z}/p$ and, for $2 \le j \le k$, any function $f_j$ from $(\mathbb{Z}/p)^{j-1}$ to $\mathbb{Z}/p$, let

$$g(x_1, \dots, x_k) = \bigl( x_1 + f_1,\ x_2 + f_2(x_1),\ x_3 + f_3(x_1, x_2),\ \dots,\ x_k + f_k(x_1, \dots, x_{k-1}) \bigr),$$

with digits 

[grp.sylow.sylow-of-normal-subgroup] : **Theorem (Sylow subgroups of a normal subgroup).** Let $N$ be a normal subgroup of the finite group $G$ and $P \in \operatorname{Syl}_p(G)$.

(a) $P \cap N$ is a Sylow $p$-subgroup of $N$.

(b) Every Sylow $p$-subgroup $Q$ of $N$ has this form: there is a Sylow $p$-subgroup $P'$ of $G$ containing $Q$, and $Q = P' \cap N$ for every such $P'$.

(c) $n_p(N)$ divides $n_p(G)$. More exactly, $n_p(G) = n_p(N) \cdot [N_G(P \cap N) : N_G(P)]$.

Normality of $N$ is needed for (a) ([[grp.sylow.false-intersection-with-subgroup-is-sylow]]) and for the divisibility in (c) ([[grp.sylow.false-sylow-count-divides]]). Part (b) holds for every subgroup in place of $N$: it is part (a) of [[grp.sylow.sylow-of-subgroup]], and the conjugacy proof below proves it without using that $N$ is normal.
