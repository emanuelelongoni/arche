ENTRY x.tech.fibres-are-cosets.07.solution
Kind: solution

It solves the exercise x.tech.fibres-are-cosets.07:

Find a group of order $24$ acting transitively on a set of $6$ points such that, for some two points $x \ne y$, exactly three elements of the group carry $x$ to $y$; or show that there is none.

TEXT OF THE ENTRY 
*How the choice could be made.* "The elements that carry $x$ to $y$" is a fibre of the orbit map $g \mapsto g \cdot x$, so it is a coset of the stabiliser of $x$, whose order the data fix.

**Answer.** There is none.

Let $G$, of order $24$, act transitively on a set $X$ of $6$ points, and let $x, y \in X$. The orbit of $x$ is all of $X$, so $|G_x| = 24/6 = 4$ by [[grp.actions.orbit-stabiliser-finite-count]]. Since the action is transitive there is an $h$ with $h \cdot x = y$, and by the move the elements carrying $x$ to $y$ form the coset $h G_x$, which has $4$ elements. So the number is $4$ for every pair of points, never $3$. An action of this kind exists: $S_4$ acting on the six two-element subsets of $\lbrace 1, 2, 3, 4 \rbrace$.


BACKGROUND, entries that the text cites (not to be formalised, shortened)

[grp.actions.orbit-stabiliser-finite-count] Finite orbit–stabiliser formula: *The result*

Let a finite group $G$ act on any set $X$ on the left and let $x\in X$. Then $$|G|=|G\cdot x|\,|G_x|.$$
