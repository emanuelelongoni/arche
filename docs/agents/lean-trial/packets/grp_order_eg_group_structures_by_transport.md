ENTRY grp.order.eg-group-structures-by-transport
Kind: example

TEXT OF THE ENTRY 
**Example (group structures carried across a bijection).** Let $G$ be a group and $\beta \colon X \to G$ a bijection. Define $x \ast y = \beta^{-1}(\beta(x)\beta(y))$ on $X$. Then $\beta(x \ast y) = \beta(x)\beta(y)$, so each group axiom for $\ast$ is the same axiom in $G$ read through $\beta$: associativity because $\beta((x \ast y) \ast z) = \beta(x)\beta(y)\beta(z) = \beta(x \ast (y \ast z))$ and $\beta$ is injective; the identity is $\beta^{-1}(e)$; the inverse of $x$ is $\beta^{-1}(\beta(x)^{-1})$. So $(X, \ast)$ is a group and $\beta$ is an isomorphism.

- A set with $n \ge 1$ elements carries a group structure, from $\mathbb{Z}/n$.
- $\mathbb{N}$ carries one, from $\mathbb{Z}$ along the listing $0, 1, -1, 2, -2, \dots$ (Exercise 2 computes in it).
- The set $\mathbb{R} \cup \lbrace \ast \rbrace$, with $\ast$ a point not in $\mathbb{R}$, carries one. The map $\beta$ with $\beta(\ast) = 0$, $\beta(k) = k + 1$ for $k \in \mathbb{N}$, and $\beta(r) = r$ for every other real $r$, is a bijection onto $\mathbb{R}$: it moves $\ast, 0, 1, 2, \dots$ one place along the list $0, 1, 2, 3, \dots$ and fixes everything else.
- The finite subsets of $\mathbb{N}$ form a countable group under symmetric difference, in which every element is its own inverse.

None of these uses the axiom of choice; [[grp.order.every-set-a-group]] needs it only for sets that cannot be listed or matched with a known group by a rule.


BACKGROUND, entries that the text cites (not to be formalised, shortened)

[grp.order.every-set-a-group] : **Theorem (every set carries a group structure).**

1. Assume the axiom of choice. Then every non-empty set $X$ carries a group structure: there is an operation on $X$ that makes $X$ a group.
2. In ZF, conversely: if every non-empty set carries a group structure, then the axiom of choice holds.

The empty set carries none, since a group has an identity element. For finite and countable sets statement 1 needs no choice ([[grp.order.eg-group-structures-by-transport]], Exercise 2).
