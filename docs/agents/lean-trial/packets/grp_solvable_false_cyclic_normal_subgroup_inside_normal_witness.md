ENTRY grp.solvable.false-cyclic-normal-subgroup-inside-normal.witness
Kind: witness

It refutes the false claim grp.solvable.false-cyclic-normal-subgroup-inside-normal:

**False statement.** *Every non-trivial normal subgroup $N$ of a solvable group $G$ contains a non-trivial cyclic subgroup that is normal in $G$.*

*Why it is tempting.* An abelian group contains cyclic subgroups, and the theorem gives an abelian normal subgroup inside $N$; one expects to shrink it further.

TEXT OF THE ENTRY 
$G = A_4$ and $N = V_4$. The normal subgroups of $A_4$ are $1$, $V_4$ and $A_4$, so the only non-trivial normal subgroup of $A_4$ inside $V_4$ is $V_4$ itself, which is not cyclic. Each subgroup of order $2$ of $V_4$ is moved by conjugation by a $3$-cycle, which permutes the three double transpositions cyclically.

*Where the argument fails.* A cyclic subgroup of the abelian group $A$ need not be normal in $G$: being normal in $A$ does not make it normal in $G$. The statement holds when $G$ is supersolvable: intersecting a series of subgroups normal in $G$ with cyclic factors with $N$ gives subgroups normal in $G$ whose factors are subgroups of cyclic groups, and the last non-trivial one is a cyclic normal subgroup inside $N$. That is how solvable and supersolvable groups differ here.
