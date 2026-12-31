ENTRY grp.actions.false-equal-stabilisers-same-orbit.witness
Kind: witness

It refutes the false claim grp.actions.false-equal-stabilisers-same-orbit:

**False: "if two points have the same stabiliser, they lie in the same orbit."**

*Why it is tempting.* It is the converse of a true-sounding statement, and for a transitive action there is nothing to check.

TEXT OF THE ENTRY 
Let any group act on a set with two elements by $g \cdot x = x$ for all $g$ and $x$. Both points have stabiliser $G$ and each is an orbit on its own. [[grp.actions.eg-grid-under-quarter-turns]] gives a less degenerate witness: a corner cell and a side cell both have trivial stabiliser and lie in different orbits.

*Where the argument fails.* The stabiliser of $x$ determines the orbit of $x$ only up to a bijection that respects the action, the map $gG_x \mapsto g \cdot x$ of [[grp.actions.orbit-stabiliser-bijection]]. It does not say where in $X$ the orbit sits.


BACKGROUND, entries that the text cites (not to be formalised, shortened)

[grp.actions.eg-grid-under-quarter-turns] Turning a grid of nine cells: Let $C_4 = \langle r \rangle$ act on the nine cells of a $3 \times 3$ grid, $r$ acting as a quarter turn about the centre. There are three orbits: the centre cell alone, the four corner cells, and the four cells in the middle of the sides. The stabiliser of the centre cell is all of $C_4$ ($1 \times 4 = 4$) and the stabiliser of any other cell is trivial ($4 \times 1 = 4$). The orbit sizes $1, 4, 4$ add up to $9$, the number of cells, and each divides $4$, the order of the group.

[grp.actions.orbit-stabiliser-bijection] Orbit–stabiliser bijection: *The result*

Let a group $G$ act on a set $X$ on the left and let $x\in X$. Then $G/G_x\to G\cdot x$, $gG_x\mapsto g\cdot x$, is a bijection of sets.
