---
id: dev.grp.zoo.data-sheets.few-points
title: What do the data sheets of small groups have in common?
status: draft
commission: data-sheets in docs/proposals/levels/designs/small-groups.yaml
purpose: >-
  For a reader who knows conjugacy classes, normal subgroups and the Sylow counts: one way to find all important facts
  about a small group from an action on few points. It is carried out for a group with twenty elements and one with
  twenty-one, and then for all permutations of five things.
raised: 2026-12-27
mathematics-changed: no
assumes:
  - {atom: grp.cosets.normal-union-of-classes, capability: apply}
  - {atom: grp.actions.orbit-stabiliser-finite-count, capability: apply}
  - {atom: grp.sylow.counting, capability: apply}
  - {atom: grp.sylow.conjugacy, capability: apply}
---

Take the maps $x \mapsto cx + k$ of the residues modulo $5$, where $c$ is not $0$. There are four choices for $c$ and five for $k$. Different choices give different maps, since $k$ is the value at $0$ and $c + k$ the value at $1$. So there are twenty maps. If one does two of them, one after the other, or undoes one, one gets such a map again. So they form a group, which is called $F_{20}$. We call $c$ the *factor* of the map.

:::aloud
$x \mapsto cx + k$ | x goes to c x plus k
$F_{20}$ | F twenty
:::

:::pause
Which of these maps leave no point where it is? How many points do the others leave in their place?
+++
If $c = 1$ and $k \neq 0$, the map is $x \mapsto x + k$, and it moves every point.

If $c \neq 1$, then $cx + k = x$ means $(c - 1)x = -k$. As $5$ is a prime, one can divide by $c - 1$. So there is exactly one solution.

And the identity moves nothing.
:::

Write $t_k$ for the map $x \mapsto x + k$. So the four maps $t_1, t_2, t_3, t_4$ move every point, and fifteen leave exactly one point in its place. How much of the group can we read off from this? We want its *data sheet*: how many elements there are of each order, the conjugacy classes, the centre, the normal subgroups and the Sylow subgroups.

:::write guess short | A guess
Two elements $f$ and $gfg^{-1}$ of a group are called *conjugate*. Fifteen of the maps leave exactly one point in its place. Are they all conjugate to each other? If not, how would you sort them?
:::

## A group with twenty elements

*Orders.* The maps $t_k$ with $k \neq 0$ have order $5$. If a map with the factor $c \neq 1$ leaves $z$ in its place, it is $x \mapsto z + c(x - z)$. It is the multiplication by $c$, seen from the point $z$. So its order is the order of $c$ modulo $5$. The powers of $2$ are $2$, $4$, $3$, $1$. So $2$ and $3$ have order $4$, and $4$ has order $2$.

*Classes.* The elements $gfg^{-1}$ that are conjugate to $f$ form its *class*. The factors of a product of two maps are multiplied. So $gfg^{-1}$ has the same factor as $f$.

:::pause
Let $f$ have the factor $c \neq 1$ and the fixed point $z$. What is the fixed point of $gfg^{-1}$? Which maps are conjugate to $f$?
+++
[$gfg^{-1}$ sends $g(z)$][^carry] to $g(f(z)) = g(z)$. So its fixed point is $g(z)$. For $g$ we can take each of the $t_k$, so every point occurs. A map is determined by its factor and its fixed point. So all five maps with the factor $c$ are conjugate to each other.
:::

[^carry]: ![carry]
  Above, $f$ leaves $z$ in its place. Below, one goes back with $g^{-1}$, applies $f$ and returns with $g$. So $g(z)$ stays in its place.

And the $t_k$ with $k \neq 0$ form one class. For let $g$ be the multiplication by $c$. Then $gt_kg^{-1}$ divides by $c$, adds $k$ and multiplies by $c$. This is $t_{ck}$. And for $c = 1, 2, 3, 4$ the products $ck$ run through all residues other than $0$. Nothing else is in this class, since the factor stays $1$ and $e$ is conjugate only to itself.

So we have [the classes][^twenty]. Their sizes must add up to the order of the group:
$$20 = 1 + 4 + 5 + 5 + 5.$$

[^twenty]: ![twenty]
  The twenty maps $x \mapsto cx + k$, one row for each factor $c$. The frames are the classes, and the light dot is the identity.

:::recall guess
The maps $x \mapsto 2x$ and $x \mapsto 3x$ both have order $4$ and one fixed point. But they are not conjugate. The fifteen maps form three classes, one for each factor.
:::

::drills sort-by-points

*Normal subgroups.* If a normal subgroup contains an element, it contains its whole class. So it is a union of classes. The class $\lbrace e \rbrace$ of the identity $e$ is one of them, and the number of its elements divides $20$.

:::pause
Which sums of the numbers $1, 4, 5, 5, 5$ that contain the $1$ divide $20$? Which of the unions of classes are subgroups?
+++
The sums are $1$, $5 = 1 + 4$, $10 = 1 + 4 + 5$ and $20$. The union for $5$ consists of the maps with the factor $1$, and this is a subgroup.

For $10$ there are three unions, one for each factor $c = 2, 3, 4$. A subgroup that contains a map with the factor $2$ contains its square, with the factor $4$. For $3$ it is the same, since $3 \cdot 3 = 4$. So only $c = 4$ is possible. The maps with the factors $1$ and $4$ do form a subgroup, since $4 \cdot 4 = 1$.
:::

*Sylow subgroups.* The four elements of order $5$ and $e$ form the only subgroup of order $5$. The subgroups of order $4$ are conjugate to each other. One of them consists of the four maps that leave $0$ in its place. So the others belong to the other points. They are different, since a map other than $e$ leaves at most one point in its place. So there are five.

:::atom grp.zoo.f20-data-sheet | The sheet of $F_{20}$
| | |
|---|---|
| orders | $1$, $2$, $4$, $5$ occur $1$, $5$, $10$, $4$ times |
| classes | $20 = 1 + 4 + 5 + 5 + 5$ |
| centre | $\lbrace e \rbrace$ |
| normal subgroups | orders $1$, $5$, $10$, $20$, one of each |
| subgroups of order $4$ | five, one for each point |
:::

:::atom grp.zoo.f20-data-sheet.proof-fixed-points-of-affine-maps | The last entry
We have seen all entries but one. An element of the centre forms a class of its own, and only $e$ does so.
:::

::drills unions

## A second sheet

Now take the residues modulo $7$ and the maps $x \mapsto cx + k$ in which $c$ is $1$, $2$ or $4$. As $2 \cdot 2 = 4$, $2 \cdot 4 = 1$ and $4 \cdot 4 = 2$ modulo $7$, they form a group. It has $21$ elements, and its usual name is $C_7 \rtimes C_3$. Here $C_7$ and $C_3$ are cyclic groups with seven and three elements. For now, read the sign only as a name.

:::aloud
$C_7 \rtimes C_3$ | C seven, semidirect product with C three
:::

:::pause
Fill in its sheet: the orders, the classes, the centre, the normal subgroups and the subgroups of order $3$. One thing is new. Which of the maps $t_k$ are conjugate?
+++
The six maps $t_k$ with $k \neq 0$ have order $7$. The other fourteen besides $e$ have a factor $2$ or $4$, one fixed point and order $3$.

The maps with the factor $2$ form a class with seven elements, and so do those with the factor $4$. The reason is the same as before: all $t_k$ are in the group, and they carry the fixed point to any other point.

Conjugation with a map that has the factor $c$ turns $t_k$ into $t_{ck}$. A shift added to the map changes nothing here, since the shifts commute with each other. As $c$ is $1$, $2$ or $4$, the class of $t_1$ consists of $t_1$, $t_2$ and $t_4$. The [other three][^split] form another class. So
$$21 = 1 + 3 + 3 + 7 + 7.$$
Only $e$ is a class of its own, so the centre is $\lbrace e \rbrace$.

The order of a normal subgroup is $1$, $3$, $7$ or $21$. Among the sums that contain the $1$ only $1$, $7 = 1 + 3 + 3$ and $21$ are such numbers. The union for $7$ consists of all $t_k$, and it is a subgroup.

There are $14$ elements of order $3$, and two in each subgroup of order $3$. So there are seven such subgroups. Each consists of all maps in the group that leave a given point in its place.
:::

[^split]: ![split]
  The dot $k$ stands for the map $t_k$, and the hollow one for $t_0 = e$. The arrows show conjugation by $x \mapsto 2x$. The dark dots form one class, and the light ones another.

:::atom grp.zoo.c7-c3-data-sheet | The sheet of $C_7 \rtimes C_3$
| | |
|---|---|
| orders | $1$, $3$, $7$ occur $1$, $14$, $6$ times |
| classes | $21 = 1 + 3 + 3 + 7 + 7$ |
| centre | $\lbrace e \rbrace$ |
| normal subgroups | orders $1$, $7$, $21$, one of each |
| subgroups of order $3$ | seven, one for each point |
:::

The maps $t_1$ and $t_6$ are the inverses of each other. Both have order $7$ and no fixed point. But they are not conjugate in this group.

::drills which-shifts

::live grp-zoo/shifts

## Five points, all permutations

The group $S_5$ of all permutations of five things has $120$ elements. Here one sorts by cycles. In $S_5$ two permutations are conjugate exactly when they have cycles of the same lengths. For $gfg^{-1}$ has the cycles of $f$, with each number $i$ replaced by $g(i)$. Conversely, write the cycles of one permutation below those of the other, equal lengths below each other, and write each number that stays in its place as a cycle of length $1$. Then let $g$ send each number to the one below it.

:::pause
How many five-cycles are there in $S_5$? How many permutations consist of two cycles of length $2$, like $(1\,2)(3\,4)$?
+++
A five-cycle can be written with $1$ in front. Then there are $4 \cdot 3 \cdot 2 \cdot 1 = 24$ ways to go on.

For $(1\,2)(3\,4)$ choose the number that stays, in five ways. The other four can be split into two pairs in three ways. This gives $15$.
:::

:::atom grp.zoo.s5-classes | The classes of $S_5$
| | how many | order |
|---|---|---|
| $e$ | $1$ | $1$ |
| $(1\,2)$ | $10$ | $2$ |
| $(1\,2)(3\,4)$ | $15$ | $2$ |
| $(1\,2\,3)$ | $20$ | $3$ |
| $(1\,2\,3)(4\,5)$ | $20$ | $6$ |
| $(1\,2\,3\,4)$ | $30$ | $4$ |
| $(1\,2\,3\,4\,5)$ | $24$ | $5$ |
:::

The other numbers are found in the same way. For example, a four-cycle leaves one of five numbers in its place, and the four others can be arranged in six cycles. This gives $30$. The sum is $120$, as it must be.

Which unions of classes can be normal subgroups? Among the sums that contain the $1$ and divide $120$ we find $60 = 1 + 15 + 20 + 24$, and here the even permutations are one possibility. But we also find $40 = 1 + 15 + 24$. Besides $1$ and $120$ there are no other such sums.

:::pause
Let $N$ consist of $e$, the $15$ permutations like $(1\,2)(3\,4)$ and the $24$ five-cycles. Find two elements of $N$ whose product is not in $N$.
+++
For example $(1\,2)(3\,4)$ and $(1\,2)(3\,5)$. In their product the two factors $(1\,2)$ cancel, and $(3\,4)(3\,5)$ is a three-cycle. So the test by sizes is necessary, but it is not sufficient.
:::

::drills cycles

Sizes alone do not settle which subgroups of $S_5$ are normal. The even permutations form the group $A_5$ with $60$ elements. It is a normal subgroup of $S_5$.

:::atom grp.zoo.a5-normal-subgroups | $A_5$ is simple
The only normal subgroups of $A_5$ are $\lbrace e \rbrace$ and $A_5$.
:::

This too can be seen from the classes. A class of $S_5$ that lies in $A_5$ [stays one class of $A_5$ or splits into two halves][^split-class]. The $15$ cannot be halved. The $24$ must split, since the size of a class of $A_5$ divides $60$. The $20$ stays whole, since $(1\,2\,3)$ commutes with the odd permutation $(4\,5)$. So the sizes are $1$, $12$, $12$, $15$ and $20$. No sum that contains the $1$ divides $60$, except $1$ and $60$ themselves.

::live grp-zoo/unions

[^split-class]: This is so in every [alternating group](/atom/grp.permutations.class-splitting-in-an) $A_n$ with $n \ge 2$. Let $f$ be in $A_5$, and let $C$ be the group of all elements of $S_5$ that commute with $f$. The class of $f$ in $S_5$ has $120/|C|$ elements. If $C$ contains an odd permutation, half of its elements are even, and the class of $f$ in $A_5$ has $60/(\frac12|C|)$ elements, which is the same number. If all of $C$ is even, it has $60/|C|$ elements, which is half of it. The same holds for each element of the class in $S_5$, so the other half is one class too.

:::atom grp.zoo.s5-normal-subgroups-and-subgroups | Normal subgroups and subgroups of order $20$
The normal subgroups of $S_5$ are $\lbrace e \rbrace$, $A_5$ and $S_5$.

And $S_5$ has exactly six subgroups of order $20$. Each of them consists of the $g$ with $gPg^{-1} = P$ for one of the six subgroups $P$ of order $5$.
:::

:::atom grp.zoo.s5-normal-subgroups-and-subgroups.proof-intersect-with-a5 | Cut with $A_5$
Let $N$ be normal in $S_5$. Then $N \cap A_5$ is normal in $A_5$. So it is $A_5$ or $\lbrace e \rbrace$.

In the first case $N$ contains $A_5$. The order of $N$ is a multiple of $60$ and divides $120$. So $N$ is $A_5$ or $S_5$.

In the second case $N$ contains no even permutation but $e$. The product of two odd permutations is even. So if $s$ and $t$ are in $N$ and not $e$, then $st = e$ and $ss = e$, and so $s = t$. So $N$ has at most two elements. If it had two, the one other than $e$ would form a class of its own. But there is no such class. So $N = \lbrace e \rbrace$.

*The subgroups of order $20$.* Each subgroup $P$ of order $5$ contains four of the $24$ five-cycles, and two different such subgroups share only $e$. So there are [six][^pentagons], and they are conjugate. By the orbit-stabiliser theorem the $g$ with $gPg^{-1} = P$ form a subgroup with $\frac{120}{6} = 20$ elements.

Conversely, let $H$ have $20$ elements. The number of its subgroups of order $5$ divides $4$ and leaves the remainder $1$ on division by $5$. So there is one, $P$, and it is normal in $H$. So $H$ lies in the subgroup of the $g$ with $gPg^{-1} = P$. Both have $20$ elements, so they are equal. And as $H$ contains only one subgroup of order $5$, the six subgroups $P$ give six different subgroups $H$.
:::

[^pentagons]: ![pentagons]
  The six subgroups of order $5$ in $S_5$. Two of the four generators move the five points along the dark lines, in the two directions. The other two, their squares, move them along the pale ones.

We know one of these six subgroups of order $20$. Call the five things $0, 1, 2, 3, 4$ and calculate modulo $5$. Then $F_{20}$ consists of permutations of these five things. It is the subgroup that belongs to $P = \lbrace t_0, t_1, t_2, t_3, t_4 \rbrace$.

## The order of the work

The three cases follow one plan, although we did not carry it to the end for $S_5$. Let the group act on few points. Sort the elements by what one sees, by the factor or by the cycles. Find out which elements of the same sort are conjugate. Check that the sizes of the classes add up. Look for normal subgroups among the unions of classes. Then find the Sylow subgroups, by counting elements or by using that they are conjugate. That is what the sheets have in common: everything is read off from the action.

## What to take with you

- The element $g$ carries the fixed points of $f$ to the fixed points of $gfg^{-1}$. So conjugate elements have equally many fixed points. The converse is false.
- In a finite group the class sizes add up to the order of the group, and each of them divides it. Use both as a check.
- A union of classes that contains $e$ and whose size divides the order of the group is only a candidate for a normal subgroup. One must still test products.

:::write whole-proof proof | One proof from memory
Take the group of the maps $x \mapsto cx + k$ modulo $5$ with $c \ne 0$. Prove that two of these maps with factors other than $1$ are conjugate exactly when they have the same factor. Then find the sizes of all classes.
+++ hint
What does $gfg^{-1}$ do with the point $g(z)$, if $f$ leaves $z$ in its place?
+++
Factors are multiplied when one map follows another. So $gfg^{-1}$ has the factor of $f$, and conjugate maps have the same factor.

Conversely let $f$ and $f'$ have the same factor $c \ne 1$. As one can divide by $c - 1$ modulo $5$, each of them has exactly one fixed point, $z$ and $z'$. Let $g(x) = x + (z' - z)$. Then $gfg^{-1}$ has the factor $c$ and leaves $g(z) = z'$ in its place. A map $x \mapsto cx + k$ with $cz' + k = z'$ has $k = z' - cz'$. So $gfg^{-1} = f'$.

For each $c \ne 1$ there are five maps, which gives three classes with $5$ elements. The identity is a class of its own. For $k \neq 0$ let $t_k$ be the map $x \mapsto x + k$. With $g(x) = cx$ one gets $gt_kg^{-1} = t_{ck}$, and $ck$ takes all values other than $0$. These are all, since the factor stays $1$ and $e$ is a class of its own. So the four maps $t_k$ form one class. The sizes are $1, 4, 5, 5, 5$.
:::

## Problems

In the second problem $\mathbb{F}_5$ stands for the residues modulo $5$. $D_5$ is the group of the symmetries of a regular pentagon, $C_{10}$ a cyclic group with ten elements, and $V_4$ the group with four elements in which $x^2 = e$ for all $x$.

::problem x.grp.zoo.small-nonabelian-semidirect-products.06

::problem x.grp.zoo.small-nonabelian-semidirect-products.12

::problem x.grp.zoo.a5-and-s5.03

::problem x.grp.zoo.a5-and-s5.12
