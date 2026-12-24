---
id: dev.grp.actions.coset-action.every-transitive-action
title: Is every transitive action an action on cosets?
status: draft
commission: every-transitive-action in docs/proposals/levels/designs/coset-actions.yaml
checks: dev.grp.actions.coset-action.every-transitive-action/checks/
purpose: >-
  For a reader who knows that the points of an orbit correspond to the cosets of a stabiliser: how a group moves the
  cosets of any subgroup, what it means that two actions are the same, and why every action with a single orbit is,
  in this sense, an action on cosets.
assumes:
  - {atom: grp.cosets.coset-equality, capability: apply}
  - {atom: grp.actions.transporter-is-coset, capability: apply}
  - {atom: grp.actions.orbit-stabiliser-bijection, capability: apply}
  - {atom: grp.actions.action, capability: apply}
  - {atom: grp.actions.stabiliser, capability: apply}
  - {atom: grp.actions.orbit, capability: apply}
  - {atom: grp.cosets.normal-subgroup, capability: state}
---

A cube can be turned in $24$ ways, if it is to fill the same place again. Each rotation moves the six faces, the eight corners, and also the four [long diagonals][^cube], which join opposite corners. It is one group, and it has three pictures.

[^cube]: ![cube]
  A corner, the centre of a face, and a long diagonal.

Suppose now that somebody gives you the group alone: $24$ elements and the rule by which they are multiplied. There is no cube. Can you find the three pictures again?

:::pause
Begin with what the cube tells you. How many of the $24$ rotations leave a given face in its place? How many a given corner, and how many a given diagonal?
+++
Any face can be carried to any other, so the faces form one orbit. The rotations are shared out equally among the six places to which a face can go. So $24 / 6 = 4$ of them leave it where it is. Any corner can be carried to any other as well, and any diagonal to any other. For a corner there are $24 / 8 = 3$.

For a diagonal there are $24 / 4 = 6$: three leave both ends in place, and three exchange them.
:::

So choose one point in each picture. It picks out a subgroup, its stabiliser. And the points of the picture correspond to the cosets of this subgroup. The cosets are there without a cube. What is missing is the movement.

## Cosets that move

Take a smaller case. The group $S_3$ moves the numbers $1, 2, 3$. Sort its elements [by where they send $3$][^piles]. This gives three piles. The elements that leave $3$ in its place form the subgroup $H = \lbrace e, (1\,2) \rbrace$, and the piles are its left cosets.

[^piles]: ![piles]
  Under each pile stands the number to which its elements send $3$.

Now multiply every element on the left by $(1\,2\,3)$. What becomes of the piles?

::check check-01

No pile is broken up. And the piles move as the numbers under them: $3$ goes to $1$, $1$ goes to $2$, and $2$ goes to $3$. There is a reason. If $x$ sends $3$ to $i$, then $gx$ sends $3$ to $g(i)$.

In any group $G$ with a subgroup $H$ we can do the same. Let $g$ carry the coset $xH$ to the coset $gxH$. But here one has to be careful. The coset has other names, and we have used one of them.

:::pause
Suppose that $xH = yH$. Is $gxH = gyH$?
+++
The first equation says that $y^{-1}x$ lies in $H$. The second says that $(gy)^{-1}(gx)$ does. But

$$(gy)^{-1}(gx) = y^{-1}g^{-1}gx = y^{-1}x .$$

So the two say the same. The $g$ has gone, because it stood on the left of both names.
:::

Then it is an action: $e$ moves nothing, and to move by $b$ and then by $a$ is to move by $ab$. It has a single orbit, for $x$ carries the coset $H$ to $xH$. One says that the action is *transitive*.

And which $g$ leave the coset $xH$ in its place? We need $gxH = xH$, that is, $x^{-1}gx$ must lie in $H$. So $g$ must lie in $xHx^{-1}$.

:::atom grp.actions.left-coset-action-transitive | A group moves its cosets
Let $H$ be a subgroup of $G$. The rule

$$g \cdot xH = gxH$$

does not depend on the name $x$. It is a transitive action of $G$ on the set $G/H$ of left cosets.

The stabiliser of the coset $xH$ is $xHx^{-1}$. In particular, the stabiliser of the coset $H$ is $H$.
:::

::check check-03

Again this agrees with the piles. The coset $(1\,3)H$ stands over $1$, and what leaves it in its place is what leaves $1$ in its place.

## When two actions are the same

Every subgroup gives a transitive action. We ask the converse: does every transitive action come from a subgroup?

Taken word for word, the answer is no. A face of a cube is not a set of rotations, and the number $1$ is not a pile. But they behave alike. What do we mean by this?

We gave each pile a number. That is a map $f$ from the piles to the numbers, and it does not matter whether one first moves a pile and then reads its number, or first reads the number and then moves that. This is the whole of what we noticed, and so we make it the definition.

:::atom grp.actions.equivariant-map | A map that respects the action
Let $G$ act on $X$ and on $Y$. A map $f \colon X \to Y$ is *equivariant* if

$$f(g \cdot x) = g \cdot f(x) \qquad \text{for all } g \text{ in } G \text{ and } x \text{ in } X .$$

If $f$ is also a bijection, it is an *isomorphism* of actions. The two actions are then called isomorphic.
:::

Is this the right definition? Two actions that are called the same should agree in everything that is said about how the points move. An isomorphism does this. It only gives each point $x$ the new name $f(x)$. If $g$ carries $x$ to $y$, then $g$ carries $f(x)$ to $f(y)$. And the way back, from $f(x)$ to $x$, respects the action too, since $g \cdot f(x)$ is $f(g \cdot x)$ and goes back to $g \cdot x$.

In particular, whatever leaves $x$ in its place leaves $f(x)$ in its place. This is true for every equivariant map. If $f$ is an isomorphism, one can argue backwards as well, and $x$ and $f(x)$ have the same stabiliser.

A map need not be a bijection to respect the action. Send each corner of the cube to the diagonal that ends there. If a rotation moves the corner, the diagonal goes along.

:::pause
Three faces meet at each corner. Can one choose one of them for each corner, so that the choice respects all rotations?
+++
No. Turn the cube by a third about the diagonal through the corner. The corner stays, but its three faces change places. The chosen face would have to stay too.
:::

::check check-04

## Every transitive action

Let $G$ act transitively on $X$. Choose any point $x$, and let $G_x$ be its stabiliser. The elements that carry $x$ to one given point form one coset $gG_x$. So we have a bijection from the cosets to the points:

$$\varphi(gG_x) = g \cdot x .$$

So far it matches two sets. Does it also respect the action?

:::pause
Move the coset $gG_x$ by an element $k$, and then apply $\varphi$. Compare this with what $k$ does to $\varphi(gG_x)$.
+++
Moving the coset gives $kgG_x$, and $\varphi$ sends this to $(kg) \cdot x$. On the other side stands $k \cdot (g \cdot x)$. The two are equal, because this is what we ask of every action.
:::

:::atom grp.actions.transitive-is-coset-action | Every transitive action is an action on cosets
Let $G$ act transitively on $X$, and let $x$ be a point of $X$. Then

$$G/G_x \longrightarrow X, \qquad gG_x \longmapsto g \cdot x$$

is an isomorphism of actions.
:::

So a transitive action is known, up to the names of its points, as soon as one stabiliser is known. If somebody gives you the group of the cube, and in it the right three subgroups, you have the three pictures.

:::atom grp.actions.eg-cube-and-its-coset-spaces | Three subgroups, three pictures
Let $G$ be the group of the $24$ rotations.

- The rotations about the line through the centre of the cube and the centre of a face form a cyclic subgroup $F$ of order $4$. The action on the faces is the action on $G/F$.
- The rotations about a long diagonal form a subgroup $V$ of order $3$. The action on the corners is the action on $G/V$.
- The rotations that carry this diagonal to itself form a subgroup $D$ of order $6$. The action on the diagonals is the action on $G/D$.
:::

Here $V$ is contained in $D$. Whatever leaves the corner in its place leaves its diagonal in place. So there is the map from corners to diagonals again: it sends the coset $gV$ to the coset $gD$.

We were free to choose the point $x$. In the next exercise a group moves the corners of a square, and $x$ is the corner $2$.

::check check-06

With the corner $1$ we would have found the subgroup $\lbrace e, (2\,4) \rbrace$ and other cosets. So one action can come from several subgroups. The coset $gG_x$ has the stabiliser $gG_xg^{-1}$, and the isomorphism carries this over to the point $g \cdot x$.

## Finding the subgroup

To use the theorem, choose a point and ask what leaves it where it is.

::check check-07

Each of the three subgroups of order four in this exercise gives an action on six points, and only one of them is the action on the pairs. The number of points alone does not decide which action one has.

:::atom grp.actions.eg-lines-in-the-plane | Lines in a finite plane
Let $p$ be a prime. The invertible $2 \times 2$ matrices over the field $\mathbb{F}_p$ form a group $G$ with $(p^2 - 1)(p^2 - p)$ elements: the first column is any column but $0$, and the second is any column that is not a multiple of the first. Matrices are multiplied with columns, and so they move the lines through $0$ in the plane $\mathbb{F}_p^2$. Any line can be carried to any other, since any column but $0$ is the first column of some invertible matrix.

Each line has $p - 1$ points besides $0$, so there are $(p^2 - 1)/(p - 1) = p + 1$ lines.

Let $e_1$ be the column with entries $1$ and $0$. The line $\langle e_1 \rangle$ of its multiples is carried to itself by the matrices that have $0$ in the lower left corner. They form a subgroup $B$. So the action on the lines is the action on $G/B$.
:::

::check check-08

## And the right cosets?

We have used left cosets throughout. Would the right cosets $Ha$ do as well? It is natural to let $g$ carry $Ha$ to $Hga$.

:::atom grp.actions.false-left-multiplication-on-right-cosets.witness | A rule that depends on the name
In $S_3$ let $H = \lbrace e, (1\,2) \rbrace$ and $g = (1\,3)$. The coset $H$ has the names $He$ and $H(1\,2)$. By the first name it would go to

$$H(1\,3) = \lbrace (1\,3), (1\,3\,2) \rbrace ,$$

and by the second to

$$H(1\,3)(1\,2) = \lbrace (1\,2\,3), (2\,3) \rbrace .$$
:::

:::pause
For left cosets the $g$ went away when we compared two names. What happens to it here? Two names $a$ and $b$ give the same right coset when $ab^{-1}$ lies in $H$.
+++
Now $(ga)(gb)^{-1} = g(ab^{-1})g^{-1}$ has to lie in $H$. The $g$ stands outside and does not go away. A conjugate of an element of $H$ need not lie in $H$.
:::

So $g$ should be written on the other side. But there is a second thing to look out for.

::check check-09

:::atom grp.actions.right-cosets-need-the-inverse | How a group moves its right cosets
The rule $g \cdot Ha = Hag^{-1}$ is an action of $G$ on the right cosets of $H$. The map

$$aH \longmapsto Ha^{-1}$$

is an isomorphism from the action on left cosets to this one.

Left multiplication, $Ha \mapsto Hga$, is well defined for all $g$ only if $H$ is normal.
:::

:::pause
Check that the map $aH \mapsto Ha^{-1}$ respects the two actions. Why does it not depend on the name $a$?
+++
The coset $aH$ consists of all $ah$, and their inverses are all $h^{-1}a^{-1}$. These form $Ha^{-1}$. So the map takes the inverse of every element, and no name is needed.

Moving first gives $gaH$, which goes to $H(ga)^{-1} = Ha^{-1}g^{-1}$. This is what $g$ makes of $Ha^{-1}$.
:::

So right cosets give the same actions as left cosets, and nothing new.

## What to take with you

- To describe an action with a single orbit, choose one point and find what leaves it in its place. The group and this subgroup determine the rest.
- When a rule is written with a name, ask whether another name would give another result.
- When a group moves two sets, ask of a map between them whether it respects the movement. If something leaves a point in its place and moves the image, the answer is no.

## Problems

::problem x.grp.actions.actions-on-cosets.06

::problem x.grp.actions.actions-on-cosets.16
