ENTRY x.grp.sylow.normalisers-and-inheritance.07.solution
Kind: solution

It solves the exercise x.grp.sylow.normalisers-and-inheritance.07:

True or false: if $P$ is a Sylow $p$-subgroup of the finite group $G$ and $N_G(P)$ is normal in $G$, then $P$ is normal in $G$.

TEXT OF THE ENTRY 
**Answer.** True.

Let $M = N_G(P)$. If $M$ is normal in $G$ then $N_G(M) = G$. By [[grp.sylow.normaliser-self-normalising]] (a), $N_G(M) = M$. So $M = G$, that is, every element of $G$ normalises $P$, and $P$ is normal in $G$.


BACKGROUND, entries that the text cites (not to be formalised, shortened)

[grp.sylow.normaliser-self-normalising] Subgroups above a Sylow normaliser: Let $P$ be a Sylow $p$-subgroup of the finite group $G$ and $M = N_G(P)$.

(a) $N_G(M) = M$.

(b) If $H$ is a subgroup with $M \le H \le G$, then $N_G(H) = H$.

In particular a subgroup containing $N_G(P)$ is normal in $G$ only if it is $G$; for instance $N_G(P)$ is normal only when $P$ is ([[x.grp.sylow.normalisers-and-inheritance.07]]). Part (a) is the case $H = M$ of part (b).
