---
id: dev.grp.actions.orbit-counting.classes-in-a-normal-subgroup
title: What becomes of a conjugacy class that lies in a normal subgroup?
status: draft
commission: classes-in-a-normal-subgroup in docs/proposals/levels/designs/orbit-counting.yaml
purpose: >-
  For a reader who knows classes and centralisers: why a class of a group falls into equal pieces if one conjugates
  only by a normal subgroup, how the centraliser tells the number of pieces, and what this says about small normal
  subgroups and about elements that are conjugate to their inverses.
raised: 2026-12-27
mathematics-changed: no
assumes:
  - {atom: grp.cosets.class-size-is-index, capability: apply}
  - {atom: grp.cosets.normal-subgroup, capability: apply}
  - {atom: grp.cosets.product-is-subgroup, capability: state}
  - {atom: grp.cosets.index-multiplicative, capability: apply}
  - {atom: grp.homs.second-isomorphism, capability: state}
---

Let the four corners of a regular tetrahedron have the numbers $1, 2, 3, 4$. Its rotations permute the corners, and one gets exactly the even permutations, the group $A_4$. If all symmetries are allowed, also those that exchange left and right, one gets all of $S_4$.

A three-cycle such as $(1\,2\,3)$ fixes the corner $4$ and turns the opposite face by a third. Look at the tetrahedron from the corner that is fixed. The turn is [clockwise or anticlockwise][^turns].

[^turns]: ![turns]
  Two turns about the corner $4$, seen from above. On the left $(1\,2\,3)$, clockwise, and on the right its inverse $(1\,3\,2)$.

:::pause
Can a rotation of the tetrahedron conjugate a clockwise turn into an anticlockwise one? Can a reflection do it?
+++
If $g$ is a symmetry and $x$ is a turn about a corner, then $gxg^{-1}$ is a turn about the corner to which $g$ carries the first one. A rotation keeps the sense of the turn. A reflection reverses it. So a reflection can do it, and a rotation cannot.
:::

So the eight three-cycles are one conjugacy class in $S_4$. But in $A_4$ they fall into two classes, four clockwise turns and four anticlockwise ones. For a rotation can carry each corner to each other one. So the four clockwise turns are conjugate in $A_4$, and so are the four anticlockwise ones. In $S_4$ each three-cycle is conjugate to its inverse, and in $A_4$ none is.

Other classes behave differently. The three permutations $(1\,2)(3\,4)$, $(1\,3)(2\,4)$ and $(1\,4)(2\,3)$ are a class in $S_4$, and they are still one class in $A_4$. What decides whether a class stays whole?

:::write guess short | A guess
Compare $(1\,2\,3)$ and $(1\,2)(3\,4)$. The class of the first falls into two when one passes from $S_4$ to $A_4$, and the class of the second does not. What could be the reason? Think of the elements that commute with each of them.
:::

## A normal subgroup cuts evenly

Let $N$ be a normal subgroup of $G$, and let $x$ be in $N$. Then all conjugates $gxg^{-1}$ lie in $N$. So the class of $x$ in $G$ is a subset of $N$. Now conjugate only by elements of $N$. Then one may get less, and the class of $x$ in $G$ is a union of one or more classes of $N$. How large are they?

It helps to forget the conjugation for a moment. A group $G$ moves the points of a set $X$, and it can carry each point to each other one. We say that $G$ acts *transitively*. A subgroup alone may reach fewer points from a given one. So $X$ is a union of orbits of the subgroup, perhaps of only one.

:::pause
Let $G = S_3$ act on $1, 2, 3$. What are the orbits of the subgroup $\lbrace e, (1\,2) \rbrace$, and what are those of $A_3$?
+++
The first has the orbits $\lbrace 1, 2 \rbrace$ and $\lbrace 3 \rbrace$. The second has only one orbit.
:::

:::atom grp.actions.false-subgroup-orbits-equal-size | Any subgroup?
*"If a group acts transitively, all orbits of any subgroup have the same size."*

The subgroup $\lbrace e, (1\,2) \rbrace$ of $S_3$ refutes this. It has one orbit with two points and one with a single point.
:::

The subgroup $A_3$ is normal, the other one is not.

:::atom grp.actions.normal-subgroup-orbits-equal-size | The orbits of a normal subgroup
Let $G$ act transitively on $X$, and let $N$ be a normal subgroup of $G$. Each $g$ in $G$ carries orbits of $N$ to orbits of $N$, and $G$ can carry each of them to each other one. So all orbits of $N$ have the same size.
:::

:::atom grp.actions.normal-subgroup-orbits-equal-size.proof-translate-an-orbit | Move a whole orbit
Let $Nx$ be the orbit of $x$ under $N$. For $n$ in $N$ we have $g \cdot (n \cdot x) = (gng^{-1}) \cdot (g \cdot x)$. If $n$ runs through $N$, then $gng^{-1}$ runs through $gNg^{-1} = N$. So $g$ carries $Nx$ to $N(g \cdot x)$, which is again an orbit of $N$.

Let $Ny$ be another orbit. As $G$ is transitive, there is a $g$ with $g \cdot x = y$. This $g$ carries $Nx$ to $Ny$. It moves the points by a bijection, so the two orbits have the same size.
:::

:::note
![translate]
The element $g$ carries the whole orbit $Nx$ to the whole orbit $Ny$, one point to one point.
:::

For the subgroup $\lbrace e, (1\,2) \rbrace$ the element $g = (1\,3)$ carries the orbit $\lbrace 1, 2 \rbrace$ to $\lbrace 3, 2 \rbrace$. That is an orbit too, but of another subgroup, of $\lbrace e, (2\,3) \rbrace$.

::drills equal-orbits

## How many pieces?

Now let $X$ be the class of $x$ in $G$, and let $G$ act on it by conjugation. The orbits of $N$ are the classes of $N$ that lie in it. We call them the pieces. They have the same size, and $G$ permutes them transitively. So they are one orbit of $G$, and their number is the index of the stabiliser of one piece, that is, of the subgroup of those $g$ that carry this piece to itself.

:::pause
Which $g$ carry the piece of $x$ to itself?
+++
As $g$ carries pieces to pieces, one only has to see where $x$ goes. So we need those $g$ for which $gxg^{-1}$ lies in the piece, so $gxg^{-1} = nxn^{-1}$ for some $n$ in $N$. This says that $n^{-1}g$ commutes with $x$. So $g = nc$ with $n$ in $N$ and $c$ in the centraliser $C_G(x)$. Conversely, each such product carries the piece to itself, since $(nc)x(nc)^{-1} = nxn^{-1}$.
:::

:::atom grp.actions.class-splitting-in-normal-subgroup | The centraliser counts the pieces
Let $N$ be a normal subgroup of $G$, and let $x$ be in $N$. The class of $x$ in $G$ lies in $N$ and is a union of classes of $N$. They all have the same size, and there are $[G : N\,C_G(x)]$ of them. Here $N\,C_G(x)$ is the subgroup of all products $nc$ with $n$ in $N$ and $c$ in $C_G(x)$. If $[G : N]$ is finite, the number of pieces divides it.
:::

:::aloud
$[G : N\,C_G(x)]$ | the index in G of N times the centraliser of x
:::

The last sentence holds since $N\,C_G(x)$ lies between $N$ and $G$, so that $[G : N]$ is the product of $[G : N\,C_G(x)]$ and $[N\,C_G(x) : N]$.

So elements of $N$ that commute with $x$ do not matter here. Only those outside $N$ can lower the number of pieces.

:::recall guess
Which elements commute with $(1\,2)(3\,4)$ and lie outside $A_4$? And which with $(1\,2\,3)$?
:::

::drills number-of-pieces

This becomes very simple if the index of $N$ is a prime. For then there is no subgroup strictly between $N$ and $G$.

:::atom grp.actions.class-in-normal-subgroup-of-prime-index | All or nothing
Let $H$ be a normal subgroup of $G$ whose index is a prime $p$, and let $x$ be in $H$.

- If some element outside $H$ commutes with $x$, the class of $x$ in $G$ is a single class of $H$. For finite $G$, the centraliser of $x$ in $G$ has $p$ times as many elements as the one in $H$.
- If no element outside $H$ commutes with $x$, the class of $x$ in $G$ is the union of [exactly $p$ classes of $H$][^pieces], all of the same size.
:::

[^pieces]: ![pieces]
  A class in a normal subgroup of index $3$. It is one class of the subgroup, or it falls into three of equal size.

:::atom grp.actions.class-in-normal-subgroup-of-prime-index.proof-subgroup-times-centraliser-is-everything | Nothing in between
Let $K = H\,C_G(x)$. This is a subgroup with $H \le K \le G$. So $p = [G : K]\,[K : H]$, and as $p$ is a prime, one of the two factors is $1$. So $K = G$ or $K = H$.

If some $c$ outside $H$ commutes with $x$, then $c$ is in $K$, and so $K = G$. There is one piece. Two elements of $C_G(x)$ lie in the same coset of $H$ exactly when they lie in the same coset of $C_G(x) \cap H$, and every coset of $H$ in $K$ contains an element of $C_G(x)$. So $[C_G(x) : C_G(x) \cap H] = [K : H] = p$, and $C_G(x) \cap H$ is the centraliser in $H$.

If $C_G(x)$ lies in $H$, then $K = H$. There are $[G : H] = p$ pieces.
:::

:::note
![tower]
The two cases. As the index is a prime, $K$ cannot stand between $H$ and $G$. On the left some element outside $H$ commutes with $x$, on the right none.
:::

Let $n \ge 2$, and let $x$ be an even permutation of $n$ points. Its class in $S_n$ stays whole in $A_n$, or it *splits*, that is, it falls into two classes. To decide this, look for an odd permutation that commutes with $x$. For $x = (1\,2)(3\,4)$ there is one, namely $(1\,2)$. For $x = (1\,2\,3)$ in $S_4$ there is none, since its class has eight elements, and so only $24/8 = 3$ elements commute with it: $e$, $x$ and $x^{-1}$. All three are even.

:::pause
Show that the class of $x$ in $S_n$ does not split in $A_n$ if $x$ has a cycle of even length, or if $x$ leaves two points where they are.
+++
A cycle of $x$ commutes with $x$. A cycle of even length is an odd permutation. In the second case, the transposition of the two points commutes with $x$, and it is odd.
:::

::drills all-or-nothing

::live grp-actions/cut-class

:::atom grp.actions.eg-splitting-in-dihedral | The turns of a polygon
Let $n \ge 3$, let $D_n$ be the group of the symmetries of a regular polygon with $n$ corners, let $r$ be the turn by one corner, and let $R$ be the group of the turns. It has index $2$. A reflection conjugates $r^j$ into $r^{-j}$. So a reflection commutes with $r^j$ only if $r^j = r^{-j}$.

- If $r^j \neq r^{-j}$, nothing outside $R$ commutes with $r^j$. The class $\lbrace r^j, r^{-j} \rbrace$ of $D_n$ falls into two classes of $R$ with one element each.
- If $n$ is even, the half turn $r^{n/2}$ commutes with everything. Its class has only one element and stays whole. So does the class of $e$.
:::

## Conjugate to its inverse

In $A_4$ no three-cycle is conjugate to its inverse. Is there a finite group with more than one element in which no element except $e$ is conjugate to its inverse?

:::pause
Let $gxg^{-1} = x^{-1}$. What does $g^2$ do with $x$? What follows if the order of $g$ is odd?
+++
Conjugation by $g$ turns $x$ into $x^{-1}$, and $x^{-1}$ into $x$. So $g^2$ commutes with $x$. If $g$ has the odd order $m$, then $g = g^{m+1}$ is a power of $g^2$. So $g$ itself commutes with $x$, and $x^{-1} = x$.
:::

:::atom grp.actions.self-inverse-classes | Even and odd order
Let $G$ be a finite group.

1. If $|G|$ is odd, no element except $e$ is conjugate to its inverse.
2. If $|G|$ is even, some element different from $e$ is conjugate to its inverse. Each element of order $2$ is an example.
:::

For the first part use the question above. In a group of odd order the order of each $g$ is odd. So $gxg^{-1} = x^{-1}$ gives $x = x^{-1}$. This says $x^2 = e$, and in a group of odd order this holds only for $e$. For the second part put each element together with its inverse. The elements with $x = x^{-1}$ stay alone, and their number is even like $|G|$. As $e$ is one of them, there is another one.

So the order is even exactly when some class other than $\lbrace e \rbrace$ contains the inverses of its elements.

::drills odd-order

## Small normal subgroups

If $N$ is a normal subgroup of a finite group $G$, it is a union of whole classes of $G$. One of them is $\lbrace e \rbrace$. If $N$ is small, there is little room for the others.

:::pause
Let $N$ be a normal subgroup with two elements. Show that its elements commute with everything.
+++
$N = \lbrace e, z \rbrace$, and $\lbrace e \rbrace$ is a class. So the class of $z$ can only be $\lbrace z \rbrace$.
:::

:::atom grp.actions.normal-of-smallest-prime-order-is-central | No room for a class
Let $G$ be a finite group with more than one element, and let $p$ be the smallest prime that divides $|G|$. Every normal subgroup with $p$ elements lies in the centre of $G$.
:::

:::atom grp.actions.normal-of-smallest-prime-order-is-central.proof-classes-too-small-to-be-proper | Too few elements
The size of a class divides $|G|$. So it is $1$ or at least $p$, for every divisor of $|G|$ greater than $1$ is divisible by some prime that divides $|G|$. The subgroup $N$ has $p$ elements, and one of them is $e$, a class by itself. So only $p - 1$ elements are left, and a class with at least $p$ elements does not fit. So each class of $G$ in $N$ has only one element. This says that $N$ lies in the centre.
:::

:::atom grp.zoo.false-normal-subgroup-of-prime-order-is-central | Another prime
*"Every normal subgroup of prime order lies in the centre."*

Take the maps $z \mapsto az + b$ of the residues modulo $7$, with $a$ in $\lbrace 1, 2, 4 \rbrace$ and $b$ arbitrary. They form a group with $21$ elements, for $\lbrace 1, 2, 4 \rbrace$ is closed under multiplication modulo $7$. The seven maps $z \mapsto z + b$ form a subgroup. It is normal, since conjugation by $z \mapsto az + c$ turns $z \mapsto z + b$ into $z \mapsto z + ab$. But $z \mapsto 2z$ does not commute with $z \mapsto z + 1$: one order gives $2z + 1$, the other gives $2z + 2$.
:::

Here $7$ is not the smallest prime that divides $21$. The six maps $z \mapsto z + b$ with $b \neq 0$ fall into two classes with three elements each, $b = 1, 2, 4$ and $b = 3, 5, 6$, and $1 + 3 + 3 = 7$.

:::note
![seven]
The residues modulo $7$. The dot $b$ stands for the map $z \mapsto z + b$, and the arrows show the multiplication by $2$. The dark dots are one class, the green ones another. The hollow dot is the identity, a class by itself.
:::

::drills small-normal

## What to take with you

- If a group moves everything to everything, a normal subgroup cuts the set into equal pieces. For other subgroups this can fail.
- Let $N$ be normal, and let $x$ be in $N$. The elements that commute with $x$ decide into how many pieces its class falls: there are $[G : N\,C_G(x)]$.
- If the index of $N$ is a prime, there is no other subgroup between $N$ and $G$. So there are only two cases, and one element outside $N$ that commutes with $x$ keeps the class of $x$ whole.
- To show that something lies in the centre, show that its class has no room to be larger than one element.

:::write whole-proof proof | Two proofs, with nothing in front of you
(a) A group $G$ acts on a set and can carry each point to each other one. Let $N$ be a normal subgroup of $G$. Prove that all orbits of $N$ have the same size.

(b) Let $p$ be the smallest prime that divides the order of a finite group $G$. Prove that every normal subgroup with $p$ elements lies in the centre of $G$.
+++ hint
In (a) take $g$ with $g \cdot x = y$ and look at where it carries the orbit of $x$. In (b) ask which sizes a class of $G$ can have.
+++
(a) Let $Nx$ and $Ny$ be two orbits of $N$. As $G$ can carry each point to each other one, there is a $g$ with $g \cdot x = y$. For $n$ in $N$ we have $g \cdot (n \cdot x) = (gng^{-1}) \cdot y$. As $n$ runs through $N$, so does $gng^{-1}$, because $gNg^{-1} = N$. So $g$ carries the orbit $Nx$ onto the orbit $Ny$. It moves the points by a bijection, so the two orbits have the same size.

(b) Let $N$ be such a subgroup. It is normal, so with each element it contains the whole class of this element in $G$. The size of a class divides $|G|$, so it is $1$ or at least $p$. The class of $e$ is $\lbrace e \rbrace$. So a class of another element of $N$ has at most $p - 1$ elements, and therefore only one. This says that the element commutes with all of $G$.
:::

## Problems

Here $k(G)$ is the number of conjugacy classes of $G$, and the *centre* of $G$ consists of the elements that commute with all others. In the third problem $\operatorname{Cl}_H(h)$ is the class of $h$ in $H$, and $H$ need not be normal.

::problem x.grp.actions.classes-and-subgroups.04

::problem x.grp.actions.classes-and-subgroups.11

::problem x.grp.cosets.conjugation.06

::problem x.grp.actions.classes-and-subgroups.10
