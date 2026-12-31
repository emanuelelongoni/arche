ENTRY grp.extensions.eg-groups-over-their-centres
Kind: example

TEXT OF THE ENTRY 
**Example (non-abelian groups of order $8$ over their centres).** Let $G$ be a non-abelian group of order $8$. Its centre is non-trivial ([[grp.pgroups.centre-nontrivial]]) and not all of $G$. If $Z(G)$ had order $4$, then $G/Z(G)$ would be cyclic of order $2$ and $G$ abelian ([[grp.cosets.quotient-by-centre-cyclic]]). So $Z(G)$ has order $2$, and $G/Z(G)$ has order $4$ and is not cyclic for the same reason: it is $V_4$. So $G$ is a central extension of $C_2$ by $V_4$ with non-zero commutator pairing. In $D_4 = \langle r, s \rangle$ with $r = (1\,2\,3\,4)$ and $s = (2\,4)$, the centre is $\lbrace e, r^2 \rbrace$; in $Q_8$ it is $\lbrace \pm 1 \rbrace$. By contrast $S_3$ has trivial centre, so its only central subgroup is $\lbrace e \rbrace$ and it is a central extension only in the useless way, of $\lbrace e \rbrace$ by $S_3$.


BACKGROUND, entries that the text cites (not to be formalised, shortened)

[grp.pgroups.centre-nontrivial] The centre of a finite $p$-group is not trivial: *The statement*

Let $p$ be a prime and let $G$ be a finite $p$-group with $G \ne \lbrace e \rbrace$. Then $p$ divides $|Z(G)|$. In particular $|Z(G)| \ge p$, so $Z(G)$ contains at least $p - 1$ elements other than $e$.

*The hypotheses*

All three hypotheses are needed: $G$ finite, $G$ a $p$-group, $G$ non-trivial. Each can be dropped in turn, and each time the conclusion fails.

(a) Without finiteness: [[grp.pgroups.false-infinite-p-group-has-centre]] is the statement for a $p$-group that may be infinite, and it is false.

(b) Without a single prime: [[grp.pgroups.eg-two-primes-centreless]] gives two groups whose orders involve two primes and whose centres are trivial. It does not help to ask that every class size be a power of some prime ([[grp.pgroups.false-prime-power-class-sizes]]).

(c) Without $G \ne \lbrace e \rbrace$: the trivial group is a $p$-group for every prime $p$, its ce

[grp.cosets.quotient-by-centre-cyclic] : **Theorem (a cyclic quotient by the centre).** If $G/Z(G)$ is cyclic, then $G$ is abelian; so $Z(G) = G$ and $G/Z(G)$ is the trivial group. Equivalently: if $G$ is not abelian, then $G/Z(G)$ is not cyclic.

No finiteness is assumed. In particular $G/Z(G)$ is never infinite cyclic, and never cyclic of any order greater than $1$.
