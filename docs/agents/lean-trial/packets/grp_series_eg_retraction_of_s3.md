ENTRY grp.series.eg-retraction-of-s3
Kind: example

TEXT OF THE ENTRY 
**Non-example (an endomorphism of $S_3$ that is not normal).** Let $t = (1\,2)$ and define $\rho : S_3 \to S_3$ by $\rho(\sigma) = e$ for $\sigma \in A_3$ and $\rho(\sigma) = t$ for $\sigma \notin A_3$. It is the sign homomorphism followed by an isomorphism of $\lbrace \pm 1 \rbrace$ with $\langle t \rangle$, so it is an endomorphism, with $\ker \rho = A_3$ and $\operatorname{im} \rho = \langle t \rangle$. Since $\rho(t) = t$, we have $\rho \circ \rho = \rho$.

$\rho$ is not normal: with $c = (1\,2\,3)$, the element $c t c^{-1}$ is a transposition other than $t$, and $\rho(c t c^{-1}) = t \ne c\, t\, c^{-1} = c\, \rho(t)\, c^{-1}$. Its image $\langle t \rangle$ is not a normal subgroup. Both chains of $\rho$ are constant from the first step, $\ker \rho^k = A_3$ and $\operatorname{im} \rho^k = \langle t \rangle$ for $k \ge 1$, and $S_3 = A_3 \langle t \rangle$ with $A_3 \cap \langle t \rangle = 1$. So everything in Fitting's lemma holds except that the product is not direct.
