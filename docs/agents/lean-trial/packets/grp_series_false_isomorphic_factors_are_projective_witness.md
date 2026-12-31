ENTRY grp.series.false-isomorphic-factors-are-projective.witness
Kind: witness

It refutes the false claim grp.series.false-isomorphic-factors-are-projective:

**False: "two isomorphic quotients of subgroups of a group are projective."**

*Why it is tempting.* Projective quotients are isomorphic, and the refinement theorem matches factors that are both.

TEXT OF THE ENTRY 
$C_4 = \lbrace e, g, g^2, g^3 \rbrace$, with the quotients $C_4 / \langle g^2 \rangle$ and $\langle g^2 \rangle / 1$, both of order $2$. The subgroups of $C_4$ form a chain $1 < \langle g^2 \rangle < C_4$. In a chain the product of two subgroups is the larger of them and the intersection the smaller. Let $A/B$ with $B \ne A$ be perspective to $C/D$. In case 1 of the definition, $C \le A$ and $A = BC$ is the larger of $B$ and $C$; as $B \ne A$, this forces $C = A$, and then $D = B \cap A = B$. In case 2, $A \le C$ and $B = D \cap A$; as $B \ne A$, $B$ is the smaller of $D$ and $A$, so $D = B$, and then $C = DA = A$. Either way $C/D$ is $A/B$ itself. So a non-trivial quotient of subgroups of $C_4$ is perspective, and hence projective, only to itself.

$C_4$ is the smallest witness. The trivial group has no non-trivial quotient of subgroups; in a group of order $2$ or $3$ the only one is $G/1$. In all three, every trivial quotient $A/A$ is projective to $1/1$ (with $C = 1 \le A$, $A = A \cdot 1$, $1 = A \cap 1$). In $V_4$ every quotient of order $2$ is projective to every other, as the script checks.

*Where the argument fails.* Projectivity remembers where the quotient sits in the lattice of subgroups; isomorphism forgets it. The refinement theorem gives the finer relation, and that is what passes to operator groups and modules, where isomorphic factors in different places need not be related.
