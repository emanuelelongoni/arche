---
id: dev.grp.zoo.data-sheets.few-points
title: What do the data sheets of small groups have in common?
status: draft
commission: data-sheets in docs/proposals/levels/designs/small-groups.yaml
purpose: >-
  For a reader who knows conjugacy classes, normal subgroups and the Sylow counts: one way to find the main facts about a small group from an action on few points. It is carried out for a group with twenty elements and one with
  twenty-one, and then for all permutations of five things.
raised: 2026-12-27
mathematics-changed: yes
assumes:
  - {atom: grp.cosets.normal-union-of-classes, capability: apply}
  - {atom: grp.actions.orbit-stabiliser-finite-count, capability: apply}
  - {atom: grp.sylow.counting, capability: apply}
  - {atom: grp.sylow.conjugacy, capability: apply}
---

Take the maps $x \mapsto cx + k$ of the residues modulo $5$, where $c$ is not $0$. There are four choices for $c$ and five for $k$. Different choices give different maps, since $k$ is the value at $0$ and $c + k$ the value at $1$. So there are twenty maps. We write $gf$ for the map that does $f$ first and then $g$. If $f(x) = cx + k$ and $g(x) = dx + l$, then $gf$ is the map $x \mapsto dcx + (dk + l)$, and $dc$ is not $0$, since $5$ is a prime. The map $x \mapsto c^{-1}x - c^{-1}k$ undoes $f$. So products and inverses are such maps again. They form a group, which is called $F_{20}$. We call $c$ the *factor* of the map.

:::pause
Which of these maps leave no point where it is? How many points do the others leave in their place?
+++
If $c = 1$ and $k \neq 0$, the map is $x \mapsto x + k$, and it moves every point.

If $c \neq 1$, then $cx + k = x$ means $(c - 1)x = -k$. As $5$ is a prime, one can divide by $c - 1$. So there is exactly one solution.

And if $c = 1$ and $k = 0$, the map is the identity, which moves nothing.
:::

Write $t_k$ for the map $x \mapsto x + k$. So the four maps $t_1, t_2, t_3, t_4$ move every point, and fifteen leave exactly one point in its place. How much of the group can we read off from this? We want its *data sheet*: how many elements there are of each order, the conjugacy classes, the centre, the normal subgroups and the Sylow subgroups.

:::write guess short | A guess
Two elements $f$ and $f'$ of a group are called *conjugate* in this group if $f' = gfg^{-1}$ for some element $g$ of the group. Fifteen of the maps leave exactly one point in its place. Are they all conjugate to each other in $F_{20}$? If not, how would you sort them?
:::

## A group with twenty elements

*Orders.* Doing $t_k$ $n$ times gives $x \mapsto x + nk$. So for $k \neq 0$ the map $t_k$ has order $5$. If a map with the factor $c \neq 1$ leaves $z$ in its place, it is $x \mapsto z + c(x - z)$. It is the multiplication by $c$, seen from the point $z$. Doing it $n$ times gives $x \mapsto z + c^n(x - z)$, and this is the identity exactly when $c^n = 1$. So its order is the order of $c$ modulo $5$, that is, the smallest $n \ge 1$ with $c^n = 1$. Modulo $5$ the powers $2^1, 2^2, 2^3, 2^4$ are $2$, $4$, $3$, $1$. So $2$ has order $4$, and so has $3$, which is the inverse of $2$. And $4 = 2^2$ has order $2$.

*Classes.* The elements $gfg^{-1}$, where $g$ runs through the whole group, form the *class* of $f$. The factors of a product of two maps are multiplied. So if $f$ has the factor $c$ and $g$ the factor $d$, then $gfg^{-1}$ has the factor $dcd^{-1} = c$. It is the same as that of $f$.

:::pause
Let $f$ have the factor $c \neq 1$ and the fixed point $z$. What is the fixed point of $gfg^{-1}$? Which maps are conjugate to $f$?
+++
[$gfg^{-1}$ sends $g(z)$][^carry] to $g(f(z)) = g(z)$. So its fixed point is $g(z)$. For $g$ we can take each of the $t_k$, so every point occurs. A map $x \mapsto cx + k$ that leaves $w$ in its place has $k = (1 - c)w$. So for a given factor $c \neq 1$ there is exactly one map that leaves $w$ in its place. So all five maps with the factor $c$ are conjugate to each other.
:::

[^carry]: ![carry]
  Above, $f$ leaves $z$ in its place. Below, one goes back with $g^{-1}$, applies $f$ and returns with $g$. So $g(z)$ stays in its place.

And the $t_k$ with $k \neq 0$ form one class. For let $g$ be the multiplication by $c$. Then $gt_kg^{-1}$ divides by $c$, adds $k$ and multiplies by $c$. It sends $x$ to $c(c^{-1}x + k) = x + ck$, so it is $t_{ck}$. And for $c = 1, 2, 3, 4$ the products $ck$ run through all residues other than $0$. Nothing else is in this class, since the factor stays $1$ and $e$ is conjugate only to itself.

So we have [the classes][^twenty]. Their sizes must add up to the order of the group:
$$20 = 1 + 4 + 5 + 5 + 5.$$

[^twenty]: ![twenty]
  The twenty maps $x \mapsto cx + k$, one row for each factor $c$. The frames are the classes, and the light dot is the identity.

:::recall guess
The maps $x \mapsto 2x$ and $x \mapsto 3x$ both have order $4$ and one fixed point. But they are not conjugate in $F_{20}$. The fifteen maps form three classes, one for each factor.
:::

::drills sort-by-points

*Normal subgroups.* If a normal subgroup contains an element, it contains its whole class. So it is a union of classes. The class $\lbrace e \rbrace$ of the identity $e$ is one of them. The order of the normal subgroup is the sum of the sizes of these classes, and it divides $20$.

:::pause
Choose some of the five classes, with $\lbrace e \rbrace$ among them, and add their sizes $1, 4, 5, 5, 5$. Which sums divide $20$? Which of these unions of classes are subgroups?
+++
A sum is $1 + 5b$ or $1 + 4 + 5b$, where $b$ is $0$, $1$, $2$ or $3$. Those that divide $20$ are $1$, $5 = 1 + 4$, $10 = 1 + 4 + 5$ and $20$. The union for $1$ is $\lbrace e \rbrace$, and the one for $20$ is the whole group. The union for $5$ consists of the maps with the factor $1$, and this is a subgroup.

For $10$ there are three unions, one for each factor $c = 2, 3, 4$. A subgroup that contains a map with the factor $2$ contains its square, with the factor $4$. For $3$ it is the same, since $3 \cdot 3 = 4$. So only $c = 4$ is possible. The maps with the factors $1$ and $4$ do form a subgroup. For factors are multiplied, and products and inverses of $1$ and $4$ are $1$ or $4$.

A subgroup that is a union of classes is normal. So there are four normal subgroups.
:::

*Sylow subgroups.* In a subgroup of order $5$ every element other than $e$ has order $5$. There are only four such elements, the $t_k$ with $k \neq 0$. So they and $e$ form the only subgroup of order $5$.

As $20 = 4 \cdot 5$, the subgroups of order $4$ are Sylow subgroups for the prime $2$. So they are conjugate to each other. One of them consists of the four multiplications $x \mapsto cx$, which are the maps that leave $0$ in its place. If $f$ leaves $0$ in its place, then $gfg^{-1}$ leaves $g(0)$ in its place. So each conjugate of this subgroup consists of the four maps that leave some point $w$ in its place, and with $g = t_w$ every point $w$ occurs. These subgroups are different, since a map other than $e$ leaves at most one point in its place. So there are five.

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
We have seen all entries but one. The centre consists of the elements $f$ with $gfg^{-1} = f$ for all $g$. These are the elements that form a class of their own, and only $e$ does so.
:::

::drills unions

## A second sheet

Now take the residues modulo $7$ and the maps $x \mapsto cx + k$ in which $c$ is $1$, $2$ or $4$. As $2 \cdot 2 = 4$, $2 \cdot 4 = 1$ and $4 \cdot 4 = 2$ modulo $7$, they form a group. It has $21$ elements, and we call it $C_7 \rtimes C_3$. Here $C_7$ and $C_3$ are cyclic groups with seven and three elements. The sign says that $C_3$ acts on $C_7$ by conjugation. In our group the map $x \mapsto 2x$ turns $t_1$ into $t_2$ in this way. For now, read $C_7 \rtimes C_3$ only as a name for this group.

:::pause
Fill in its sheet: the orders, the classes, the centre, the normal subgroups and the subgroups of order $3$. One thing is new. Which of the maps $t_k$ are conjugate?
+++
The six maps $t_k$ with $k \neq 0$ have order $7$. The other fourteen besides $e$ have a factor $2$ or $4$ and one fixed point. They have order $3$, since $2^3 = 4^3 = 1$ modulo $7$.

The maps with the factor $2$ form a class with seven elements, and so do those with the factor $4$. The reason is the same as before: all $t_k$ are in the group, and they carry the fixed point to any other point.

Conjugation with a map that has the factor $c$ turns $t_k$ into $t_{ck}$. A shift added to the map changes nothing here, since the shifts commute with each other. As $c$ is $1$, $2$ or $4$, the class of $t_1$ consists of $t_1$, $t_2$ and $t_4$. The class of $t_3$ consists of the [other three][^split], since $3 \cdot 2 = 6$ and $3 \cdot 4 = 5$ modulo $7$. So
$$21 = 1 + 3 + 3 + 7 + 7.$$
Only $e$ is a class of its own, so the centre is $\lbrace e \rbrace$.

The order of every subgroup divides $21$, so it is $1$, $3$, $7$ or $21$. For a normal subgroup it is also a sum of class sizes that contains the $1$. The next smallest size is $3$, so $3$ is no such sum. Only $1$, $7 = 1 + 3 + 3$ and $21$ remain. The union for $7$ consists of all $t_k$, and it is a subgroup.

There are $14$ elements of order $3$. Each lies in exactly one subgroup of order $3$, the one that it generates, and each such subgroup contains two of them. So there are seven such subgroups. The maps in the group that leave a given point $z$ in its place form a subgroup too. It contains one map for each of the factors $1$, $2$ and $4$, so it has three elements. For the seven points these subgroups are different, since a map other than $e$ leaves at most one point in its place. So they are all subgroups of order $3$.
:::

[^split]: ![split]
  The dot $k$ stands for the map $t_k$, and the hollow one for $t_0 = e$. The arrows show conjugation by $x \mapsto 2x$, which turns $t_k$ into $t_{2k}$. The three dark dots form one class, and the three light ones another. The hollow dot has no arrow, since $e$ stays $e$. It is a class of its own.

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

The group $S_5$ of all permutations of five things has $120$ elements. Here one sorts by cycles. Every permutation is a product of cycles without common numbers, and each number that stays in its place counts as a cycle of length $1$. These cycles are determined, up to their order and up to the number with which one begins to write each of them. In $S_5$ two permutations are conjugate exactly when these cycles have the same lengths, each length equally often. For $gfg^{-1}$ has the cycles of $f$, with each number $i$ replaced by $g(i)$. Conversely, write the cycles of one permutation below those of the other, equal lengths below each other. Then let $g$ send each number to the one below it.

:::pause
How many five-cycles are there in $S_5$? How many permutations consist of two cycles of length $2$ without common numbers, like $(1\,2)(3\,4)$?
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

The other numbers are found in a similar way. For $(1\,2)$ choose two of the five numbers, in $10$ ways. For $(1\,2\,3)$ choose three of the five, in $10$ ways, and one of the two directions. This gives $20$. The two others can stay or be exchanged, so there are also $20$ permutations like $(1\,2\,3)(4\,5)$. A four-cycle leaves one of five numbers in its place, and the four others can be arranged in six cycles. This gives $30$. The sum is $120$, as it must be. The order of a permutation is the least common multiple of the lengths of its cycles, since every cycle must come back to its beginning.

Which unions of classes can be normal subgroups? A cycle of length $m$ is a product of $m - 1$ exchanges of two numbers. So the even permutations are those like $e$, $(1\,2)(3\,4)$, $(1\,2\,3)$ and $(1\,2\,3\,4\,5)$. Among the sums that contain the $1$ and divide $120$ we find $60 = 1 + 15 + 20 + 24$. There are two classes with $20$ elements. If we take the one of $(1\,2\,3)$, the union consists of the even permutations. If we take the one of $(1\,2\,3)(4\,5)$, the union is no subgroup, since the square of this permutation is $(1\,3\,2)$. But we also find $40 = 1 + 15 + 24$.

Besides $1$ and $120$ there are no other such sums. For $24$ is the only size other than $1$ that is not a multiple of $5$. Without the $24$ a sum leaves the remainder $1$ on division by $5$. The only divisors of $120$ that do so are $1$ and $6$, and $6$ is too small. With the $24$ the sum is a multiple of $5$ and at least $25$. So it is $30$, $40$, $60$ or $120$, and the sizes $10$, $15$, $20$, $20$, $30$ must give the missing $5$, $15$, $35$ or $95$. This is impossible for $5$. It is possible for $15$ with the $15$ only, for $35$ with $15$ and one $20$, and for $95$ with all five.

:::pause
Let $N$ consist of $e$, the $15$ permutations like $(1\,2)(3\,4)$ and the $24$ five-cycles. Find two elements of $N$ whose product is not in $N$.
+++
For example $(1\,2)(3\,4)$ and $(1\,2)(3\,5)$. The exchanges $(1\,2)$ and $(3\,4)$ have no number in common, so their order does not matter. So in the product $(1\,2)(3\,4)(1\,2)(3\,5)$ the two factors $(1\,2)$ come together and cancel. What remains is $(3\,4)(3\,5) = (3\,5\,4)$, a three-cycle. So the test by sizes is necessary, but it is not sufficient.
:::

::drills cycles

Sizes alone do not settle which subgroups of $S_5$ are normal. The even permutations form the group $A_5$ with $60$ elements. It is a subgroup and a union of classes, so it is a normal subgroup of $S_5$.

:::atom grp.zoo.a5-normal-subgroups | $A_5$ is simple
The only normal subgroups of $A_5$ are $\lbrace e \rbrace$ and $A_5$.
:::

This too can be seen from the classes. A class of $S_5$ that lies in $A_5$ [stays one class of $A_5$ or splits into two halves][^split-class]. The $15$ cannot be halved. The $24$ must split, since the size of a class of $A_5$ divides $60$. The $20$ three-cycles stay one class, since $(1\,2\,3)$ commutes with the odd permutation $(4\,5)$. So the sizes are $1$, $12$, $12$, $15$ and $20$. A normal subgroup of $A_5$ is a union of some of these five classes, with $\lbrace e \rbrace$ among them. Its order is one of the sums $1, 13, 16, 21, 25, 28, 33, 36, 40, 45, 48, 60$. Of these only $1$ and $60$ divide $60$.

::live grp-zoo/unions

[^split-class]: This is so in every [alternating group](/atom/grp.permutations.class-splitting-in-an) $A_n$ with $n \ge 2$. Let $f$ be in $A_5$, and let $C$ be the group of all elements of $S_5$ that commute with $f$. The class of $f$ in $S_5$ has $120/|C|$ elements. The class of $f$ in $A_5$ has $60$ elements divided by the number of even elements of $C$. If $C$ contains an odd permutation $t$, half of the elements of $C$ are even, since multiplication by $t$ exchanges the even ones and the odd ones. So the class of $f$ in $A_5$ has $60/(\frac12|C|)$ elements, which is the same number as in $S_5$. If all of $C$ is even, the class of $f$ in $A_5$ has $60/|C|$ elements, half as many as the class in $S_5$. The elements that commute with $sfs^{-1}$ are the $scs^{-1}$ with $c$ in $C$, and $scs^{-1}$ is even exactly when $c$ is. So each element of the class in $S_5$ gives a class in $A_5$ of the same size, and there are exactly two. For $A_n$ take $n!$ and $n!/2$ instead of $120$ and $60$.

:::atom grp.zoo.s5-normal-subgroups-and-subgroups | Normal subgroups and subgroups of order $20$
The normal subgroups of $S_5$ are $\lbrace e \rbrace$, $A_5$ and $S_5$.

And $S_5$ has exactly six subgroups of order $20$. There are six subgroups of order $5$. For each of them, call it $P$, the $g$ in $S_5$ with $gPg^{-1} = P$ form one of the six subgroups of order $20$.
:::

:::atom grp.zoo.s5-normal-subgroups-and-subgroups.proof-intersect-with-a5 | Cut with $A_5$
Let $N$ be normal in $S_5$. If $g$ is in $A_5$ and $x$ in $N \cap A_5$, then $gxg^{-1}$ is in $N$ and in $A_5$. So $N \cap A_5$ is normal in $A_5$. So it is $A_5$ or $\lbrace e \rbrace$.

In the first case $N$ contains $A_5$. The order of $N$ is a multiple of $60$ and divides $120$. So $N$ is $A_5$ or $S_5$.

In the second case $N$ contains no even permutation but $e$. The product of two odd permutations is even. So if $s$ and $t$ are in $N$ and not $e$, then $st = e$ and $ss = e$, and so $s = t$. So $N$ has at most two elements. If it had two, let $s$ be the one other than $e$. Each $gsg^{-1}$ is in $N$ and is not $e$, so it is $s$. So $s$ would form a class of its own. But there is no such class. So $N = \lbrace e \rbrace$.

*The subgroups of order $20$.* Each subgroup $P$ of order $5$ contains four of the $24$ five-cycles, and each of the four generates it. So every five-cycle lies in exactly one such subgroup, and there are $\frac{24}{4}$, that is, [six][^pentagons]. As $25$ does not divide $120$, they are Sylow subgroups, so they are conjugate. The group $S_5$ acts on these six by conjugation, and the $g$ with $gPg^{-1} = P$ are the stabiliser of $P$. By the orbit-stabiliser theorem they form a subgroup with $\frac{120}{6} = 20$ elements.

Conversely, let $H$ be a subgroup of $S_5$ with $20$ elements. The number of its subgroups of order $5$ divides $4$ and leaves the remainder $1$ on division by $5$. So there is one, $P$. For $h$ in $H$ the subgroup $hPh^{-1}$ of $H$ has order $5$ too, so it is $P$. So $H$ lies in the subgroup of the $g$ with $gPg^{-1} = P$. Both have $20$ elements, so they are equal. And as $H$ contains only one subgroup of order $5$, the six subgroups $P$ give six different subgroups $H$.
:::

[^pentagons]: ![pentagons]
  The six subgroups of order $5$ in $S_5$. In each picture the points are numbered from $1$ to $5$ clockwise, with $1$ at the top. Two of the four generators move the five points along the strong lines, in the two directions. The other two, their squares, move them along the faint ones.

We know one of these six subgroups of order $20$. Call the five things $0, 1, 2, 3, 4$ and calculate modulo $5$. Then $F_{20}$ consists of permutations of these five things. It is the subgroup that belongs to $P = \lbrace t_0, t_1, t_2, t_3, t_4 \rbrace$. For if $g$ is in $F_{20}$ and has the factor $c$, then $gt_kg^{-1} = t_{ck}$, so $gPg^{-1} = P$. And both subgroups have $20$ elements.

## The order of the work

The three cases follow one plan, although we did not carry it to the end for $S_5$. Let the group act on few points. Sort the elements by what one sees, by the factor or by the cycles. Find out which elements of the same sort are conjugate in the group. Check that the sizes of the classes add up. Look for normal subgroups among the unions of classes. Then find the Sylow subgroups, by counting elements or by using that they are conjugate. That is what the sheets have in common. One looks at what the elements do with the points, and combines it with the group law and with the theorems of Lagrange and Sylow.

## What to take with you

- The element $g$ carries the fixed points of $f$ to the fixed points of $gfg^{-1}$. So elements that are conjugate in the group have equally many fixed points. The converse is false in general: in $F_{20}$ the maps $x \mapsto 2x$ and $x \mapsto 3x$ both have one fixed point, and they are not conjugate.
- In a finite group the class sizes add up to the order of the group, and each of them divides it. Use both as a check.
- In a finite group, a union of classes that contains $e$ and whose size divides the order of the group is only a candidate for a normal subgroup. One must still show that it is a subgroup. For this it is enough that all products of two of its elements belong to it. For if $x$ has order $d$, its inverse is $x^{d-1}$. A subgroup that is a union of classes is normal.

:::write whole-proof proof | One proof from memory
Take the group of the maps $x \mapsto cx + k$ modulo $5$ with $c \ne 0$. Prove that two of these maps with factors other than $1$ are conjugate exactly when they have the same factor. Then find the sizes of all classes.
+++ hint
What does $gfg^{-1}$ do with the point $g(z)$, if $f$ leaves $z$ in its place?
+++
Factors are multiplied when one map follows another. So if $f$ has the factor $c$ and $g$ the factor $d$, then $gfg^{-1}$ has the factor $dcd^{-1} = c$, and conjugate maps have the same factor.

Conversely let $f$ and $f'$ have the same factor $c \ne 1$. As one can divide by $c - 1$ modulo $5$, each of them has exactly one fixed point, $z$ and $z'$. Let $g(x) = x + (z' - z)$. Then $gfg^{-1}$ has the factor $c$ and leaves $g(z) = z'$ in its place. A map $x \mapsto cx + k$ with $cz' + k = z'$ has $k = z' - cz'$. So $gfg^{-1} = f'$.

For each of the factors $2$, $3$ and $4$ there are five maps, which gives three classes with $5$ elements. The identity is a class of its own. For $k \neq 0$ let $t_k$ be the map $x \mapsto x + k$. With $g(x) = dx$ one gets $gt_kg^{-1} = t_{dk}$. If $d$ runs through $1, 2, 3, 4$, then $dk$ takes all values other than $0$. These are all, since the factor stays $1$ and $e$ is a class of its own. So the four maps $t_k$ form one class. The sizes are $1, 4, 5, 5, 5$.
:::

## Problems

In the second problem $\mathbb{F}_5$ stands for the residues modulo $5$. $D_5$ is the group of the symmetries of a regular pentagon, $C_{10}$ a cyclic group with ten elements, and $V_4$ the group with four elements in which $x^2 = e$ for all $x$.

::problem x.grp.zoo.small-nonabelian-semidirect-products.06

::problem x.grp.zoo.small-nonabelian-semidirect-products.12

::problem x.grp.zoo.a5-and-s5.03

::problem x.grp.zoo.a5-and-s5.12
