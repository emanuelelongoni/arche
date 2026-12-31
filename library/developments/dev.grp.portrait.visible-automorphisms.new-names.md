---
id: dev.grp.portrait.visible-automorphisms.new-names
title: Which symmetries of a group are only new names for the points?
status: draft
commission: the reading "which-automorphisms-are-relabellings" of the inquiry "small-specimens" in docs/proposals/levels
mathematics: dev.grp.portrait.visible-automorphisms.new-names/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Four people sit at the corners of a square table. They are called $0, 1, 2, 3$, as they follow one another. The table can be turned and reflected in eight ways, and each way permutes the four places. Some of the people, or all, may stay where they are. Somebody writes down the eight permutations:

$$\begin{aligned} &e,\quad (0\,1\,2\,3),\quad (0\,2)(1\,3),\quad (0\,3\,2\,1), \\ &(1\,3),\quad (0\,2),\quad (0\,1)(2\,3),\quad (0\,3)(1\,2) . \end{aligned}$$

Now the four people exchange their name tags. This can be done in $24$ ways. Then the eight permutations are written down again with the new names. For which of the $24$ ways does one get *the same list*, perhaps in another order?

:::write guess line
Guess how many of the $24$ ways give the same list. Is there one among them that exchanges the reflections $(1\,3)$, $(0\,2)$ with the reflections $(0\,1)(2\,3)$, $(0\,3)(1\,2)$?
:::

## New names

Let $\pi$ be the renaming: who was called $x$ is now called $\pi(x)$. A motion $g$ that carried $x$ to $g(x)$ now carries $\pi(x)$ to $\pi(g(x))$. So under the new names it is [the permutation $\pi g \pi^{-1}$](/read/dev.grp.permutations.conjugacy-is-cycle-type.other-names).

Let $G$ be the list. We ask when $\pi G \pi^{-1} = G$.

:::pause
Exchange the names of two neighbours, $0$ and $1$. What becomes of $(0\,2)$?
+++
It becomes $(1\,2)$. This is not on the list. So this way does not give the same list.
:::

If $\pi$ is itself one of the eight, then $\pi g \pi^{-1}$ is a product of three elements of the group, so it is on the list. That gives eight ways that work. Are there more? The quarter turn $(0\,1\,2\,3)$ must become a motion of order four, that is, $(0\,1\,2\,3)$ or $(0\,3\,2\,1)$. So $\pi(0), \pi(1), \pi(2), \pi(3)$ follow one another round the table, in one direction or the other. There are only eight ways to do this. So the answer is eight, and these are the motions themselves.

:::atom grp.portrait.relabelling | Relabellings
Let $G$ be a group of permutations of a set $X$. A *relabelling* is a permutation $\pi$ of $X$ with $\pi G \pi^{-1} = G$. It gives the automorphism $g \mapsto \pi g \pi^{-1}$ of $G$. An automorphism of $G$ is called *visible* on $X$ if it comes from a relabelling in this way.
:::

[This group has eight automorphisms](/read/dev.grp.zoo.d4-automorphisms.corners-and-sides). The eight relabellings give only four of them, since the half turn gives the same as $e$. The other four exchange the two kinds of reflections. They are symmetries of the group, but one does not see them at the table. No exchange of name tags has this effect.

::live grp-portrait/four-names

::drills rename-it

## Why one does not see it

Is there a reason that can be found without going through all $24$ ways? Look at what the permutations do. The reflection $(1\,3)$ leaves two people in their places. The reflection $(0\,1)(2\,3)$ leaves nobody. If one is only the other under new names, then both must leave equally many people alone.

:::pause
But an isomorphism preserves everything. Then how can it carry a motion that leaves a point alone to one that does not?
+++
It preserves everything that can be said *with products*. "$g$ leaves a point alone" is no statement about products. It speaks of the points, and the group as a table does not know them.
:::

:::atom grp.portrait.false-every-automorphism-visible | Is every symmetry of a group a renaming?
"If a group $G$ of permutations can carry every point to every other, then every automorphism of $G$ is visible on the points."

No. The group of the square on the four corners has eight automorphisms, and only four of them are visible.
:::

So we have found an obstacle. For a point $x$ let $G_x$ be the group of all $g$ that leave $x$ alone, [its stabiliser](/read/dev.grp.actions.orbit-map.fibres-are-cosets). If $\pi$ is a relabelling, then $\pi g \pi^{-1}$ leaves $\pi(x)$ alone exactly if $g$ leaves $x$ alone. So the automorphism carries $G_x$ to $G_{\pi(x)}$. *A visible automorphism carries stabilisers of points to stabilisers of points.*

In the square, $G_0 = \lbrace e, (1\,3) \rbrace$. One of the four invisible automorphisms leaves the quarter turn $(0\,1\,2\,3)$ alone and carries $(1\,3)$ to $(0\,1)(2\,3)$. So it carries $G_0$ to $\lbrace e, (0\,1)(2\,3) \rbrace$, and this is the stabiliser of nobody.

## There is no other obstacle

It is remarkable that nothing else can go wrong. Let $G$ be [transitive](/read/dev.grp.actions.coset-action.every-transitive-action), that is, let there be at least one point, and let $G$ carry every point to every other. Let $\alpha$ be an automorphism, and suppose that for a single point $x$ the group $\alpha(G_x)$ is again the stabiliser of a point, say of $y$. We want to find the new names.

First $x$ gets the name $y$. Then everything is forced. Every other point is $g(x)$ for some $g$. The motion $g$ is called $\alpha(g)$ in the new language. So the point to which $g$ carries $x$ must get the name of the point to which $\alpha(g)$ carries $y$:

$$\pi(g(x)) = \alpha(g)(y) .$$

[There is no choice left][^forced]. But there is a danger. The same point can be reached from $x$ by different motions $g$ and $h$. Do both give it the same name?

[^forced]: ![forced]
  Above the old names, below the new ones. As soon as $x$ is called $y$, the name of every other point is known, because the arrow $g$ above is the arrow $\alpha(g)$ below.

$$\begin{aligned} g(x) = h(x) &\iff h^{-1}g \in G_x \\ &\iff \alpha(h)^{-1}\alpha(g) \in G_y \\ &\iff \alpha(g)(y) = \alpha(h)(y) . \end{aligned}$$

Read this from left to right: the same point gets only one name. Read it from right to left: different points get different names. In the middle stands our assumption, and it is used exactly once, for both.

:::atom grp.portrait.visible-automorphisms | Look at one stabiliser
Let $G$ be a transitive group of permutations of $X$, and let $\alpha$ be an automorphism of $G$. Take any point $x$. Then $\alpha$ is visible on $X$ exactly if $\alpha(G_x)$ is the stabiliser of some point $y$.

The relabellings that give $\alpha$ correspond to these points $y$. For each $y$ with $G_y = \alpha(G_x)$ there is exactly one that carries $x$ to $y$.
:::

So one need not try $24$ or $24!$ renamings. One looks at a single subgroup.

::drills one-stabiliser

## How many names for one symmetry?

At the table there are eight relabellings and four visible automorphisms. So each comes from two. The theorem says why: the corners $0$ and $2$ have the same stabiliser, since the mirror through one goes through the other. So $x = 0$ may become $y$ or the opposite of $y$.

:::pause
In the group of the regular pentagon, how many relabellings give the same automorphism?
+++
Only one. Every mirror goes through a single corner. So different corners have different stabilisers, and there is only one possible $y$.
:::

If $G$ is transitive and the stabiliser of a point consists of $e$ alone, every automorphism is visible. For it carries $\lbrace e \rbrace$ to $\lbrace e \rbrace$, and this is the stabiliser of every point. An example is a group that [acts on itself by multiplication](/read/dev.grp.actions.regular.two-translations). So there is always a picture on which nothing is hidden. It has as many points as the group has elements.

But fewer points can be enough. The five corners of the regular pentagon show [all twenty automorphisms](/atom/grp.portrait.polygon-relabellings) of its group, which has ten elements. And the points need not form one orbit. The four corners of the square together with the middles of the four sides show all eight automorphisms of its group. This is part of the problem at the end.

:::recall guess
Eight ways. And none of them exchanges the two kinds of reflections, because one kind leaves two people alone and the other leaves nobody.
:::

## The same question elsewhere

**All permutations of $n$ things.** Let $n \ge 1$, and let $G$ be the group of all permutations of $n$ points. Every permutation of the points is a relabelling, and gives a conjugation. So here "visible" means the same as "conjugation". By the theorem an automorphism of this group is a conjugation exactly if it carries the stabiliser of a point to the stabiliser of a point. [For every $n$ except $6$ all automorphisms do this](/atom/grp.permutations.aut-of-sn), and for $n = 6$ there are some that do not.

**Roots of equations.** Let $f$ be an irreducible polynomial over a field $K$, and let $a$ be a root of it in a larger field. The elements of $K(a)$ are the values $p(a)$ of polynomials $p$ over $K$. We look for a map from $K(a)$ to a field $L$ that contains $K$. It is to respect sums and products and to leave every element of $K$ alone. As soon as $a$ has its image $b$, everything is forced, for $p(a)$ must go to $p(b)$. And $b$ must again be a root of $f$. There too one must ask whether an element can get two images. If $p(a) = q(a)$, then $f$ divides $p - q$, so $p(b) = q(b)$. [So every root of $f$ in $L$ gives exactly one such map](/atom/fld.embeddings.one-root).

:::write whole-proof proof | The criterion from memory
Let $G$ be a transitive group of permutations of $X$, let $\alpha$ be an automorphism of $G$, and let $x$ and $y$ be points with $\alpha(G_x) = G_y$. Show that there is a permutation $\pi$ of $X$ with $\pi(x) = y$ and $\pi g \pi^{-1} = \alpha(g)$ for all $g$ in $G$.
+++ hint
What must $\pi(g(x))$ be?
+++ hint
Check four things: one value for each point, different values, every point is a value, and the formula.
+++
We want $\pi(g(x)) = \alpha(g)(y)$. As $G$ is transitive, every point is $g(x)$ for some $g$. For $g, h$ in $G$ we have $g(x) = h(x)$ exactly if $h^{-1}g$ lies in $G_x$. This is so exactly if $\alpha(h^{-1}g) = \alpha(h)^{-1}\alpha(g)$ lies in $\alpha(G_x) = G_y$, that is, if $\alpha(g)(y) = \alpha(h)(y)$. So $\pi$ is well defined, and it is injective.

Every point is $k(y)$ for some $k$ in $G$, because $G$ is transitive, and $k = \alpha(g)$ for some $g$, because $\alpha$ is onto. So every point is a value of $\pi$. With $g = e$ we get $\pi(x) = y$.

Let $h$ be in $G$ and let $z = g(x)$ be any point. Then $\pi(h(z)) = \pi(hg(x)) = \alpha(hg)(y) = \alpha(h)(\alpha(g)(y)) = \alpha(h)(\pi(z))$. So $\pi h = \alpha(h)\pi$, and $\pi h\pi^{-1} = \alpha(h)$.
:::

::drills elsewhere

## What to take with you

- A symmetry of a group keeps what can be said with products. What the group does with points is another matter.
- To make an automorphism $\alpha$ of a transitive group visible, give one point $x$ a new name $y$ and let the group do the rest: $g(x)$ gets the name $\alpha(g)(y)$. No point gets two names exactly if $\alpha(G_x)$ is contained in $G_y$. For a relabelling the two must be equal, so that no two points get the same name either.
- "Well defined" and "injective" are often the same calculation, read in two directions.
- If something cannot be seen on some points, take others. A group can always be seen completely on itself.

## Problems

:::write graph proof | A network of roads
Ten towns are the ten pairs that can be formed from the numbers $1$ to $5$. A road joins two towns if their pairs have no number in common. The group $S_5$ permutes the five numbers, and so the ten towns, and it carries roads to roads. Show that a permutation $\pi$ of the towns that carries roads to roads, and leaves the town $\lbrace 1, 2 \rbrace$ and its three neighbours alone, either leaves every town alone or is the exchange of $1$ and $2$. Conclude that every permutation of the towns that carries roads to roads comes from $S_5$.
+++ hint
The neighbours of $\lbrace 1, 2 \rbrace$ are $\lbrace 3,4 \rbrace$, $\lbrace 3,5 \rbrace$, $\lbrace 4,5 \rbrace$. Each of them has two other neighbours.
+++ hint
For the last part count how many ways there are to place a town and its neighbours, and how many of them $S_5$ realises.
+++
The town $\lbrace 3,4 \rbrace$ has the neighbours $\lbrace 1,2 \rbrace$, $\lbrace 1,5 \rbrace$, $\lbrace 2,5 \rbrace$. So $\pi$ leaves $\lbrace 1,5 \rbrace$ and $\lbrace 2,5 \rbrace$ alone or exchanges them. In the same way it treats the pairs $\lbrace 1,4 \rbrace, \lbrace 2,4 \rbrace$ and $\lbrace 1,3 \rbrace, \lbrace 2,3 \rbrace$. These are all remaining towns.

There is a road from $\lbrace 1,5 \rbrace$ to $\lbrace 2,4 \rbrace$ and none to $\lbrace 1,4 \rbrace$. So if $\pi$ exchanges $\lbrace 1,5 \rbrace$ and $\lbrace 2,5 \rbrace$, the image of $\lbrace 2,4 \rbrace$ must be a neighbour of $\lbrace 2,5 \rbrace$, so it is $\lbrace 1,4 \rbrace$. In the same way with $3$ in place of $4$. So either all three pairs of towns are exchanged or none. If none is, $\pi$ is the identity. If all are, $\pi$ is the exchange of $1$ and $2$.

Now let $\pi$ carry roads to roads. It carries $\lbrace 1,2 \rbrace$ to some town $\lbrace a,b \rbrace$, and some $\sigma$ in $S_5$ does the same. Then $\sigma^{-1}\pi$ leaves $\lbrace 1,2 \rbrace$ alone and permutes its three neighbours. The permutations of $3,4,5$ permute the three pairs of these numbers in all six ways. So for some $\tau$ in $S_5$ the permutation $\tau^{-1}\sigma^{-1}\pi$ leaves the town and its three neighbours alone. By the first part it comes from $S_5$, and so does $\pi$. It comes from only one permutation of the numbers. For if $i, j, k$ are different, the image of $i$ is the only number that the towns $\pi(\lbrace i,j \rbrace)$ and $\pi(\lbrace i,k \rbrace)$ have in common.
:::

::problem x.grp.portrait.left-and-right

::problem x.grp.portrait.enough-points
