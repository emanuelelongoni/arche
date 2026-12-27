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
mathematics: dev.grp.actions.coset-action.every-transitive-action/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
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

Suppose now that somebody gives you the group alone: $24$ elements and the rule by which they are multiplied. There is no cube. Can you find the three pictures again? What else would you have to be told?

:::pause
Begin with what the cube tells you. How many of the $24$ rotations leave a given face in its place? How many a given corner, and how many a given diagonal?
+++
Any face can be carried to any other, so the faces form one orbit. The rotations are shared out equally among the six places to which a face can go. So $24 / 6 = 4$ of them leave it where it is. Any corner can be carried to any other as well, and any diagonal to any other. For a corner there are $24 / 8 = 3$.

For a diagonal there are $24 / 4 = 6$: three leave both ends in place, and three exchange them.
:::

So choose one point in each picture. It picks out a subgroup, its stabiliser. And the points of the picture correspond to the cosets of this subgroup. The cosets are there without a cube. What is missing is the movement.

:::write guess line
Suppose that you have the group alone, and in it the stabiliser of one corner. Guess what can be found again: only how many corners there are, or also which rotation carries which corner where?
:::

## Cosets that move

Take a smaller case. The group $S_3$ moves the numbers $1, 2, 3$. We read products from right to left, so $(1\,3)(1\,2)$ applies $(1\,2)$ first. Sort its elements [by where they send $3$][^piles]. This gives three piles. The elements that leave $3$ in its place form the subgroup $H = \lbrace e, (1\,2) \rbrace$, and the piles are its left cosets.

[^piles]: ![piles]
  Under each pile stands the number to which its elements send $3$.

Now multiply every element on the left by $(1\,2\,3)$. What becomes of the piles?

::drills piles-move

No pile is broken up. And the piles move as the numbers under them: $3$ goes to $1$, $1$ goes to $2$, and $2$ goes to $3$. There is a reason. If $x$ sends $3$ to $i$, then $gx$ sends $3$ to $g(i)$.

In any group $G$ with a subgroup $H$ we can do the same. Let $g$ carry the coset $xH$ to the coset $gxH$. But here one has to be careful. The coset is named by $x$, but any other element of it names it too. We have used one of these names.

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

:::aloud
$G/H$ | G mod H, the set of the left cosets of H
$g \cdot xH = gxH$ | g carries the coset x H to the coset g x H
:::

The elements of $H$ leave the coset $H$ in its place. That $x$ stands on both sides of $H$ in the other stabilisers has a simple reason: from $xH$ go back to $H$ by $x^{-1}$, apply an element of $H$, and return by $x$.

::drills stabilisers

::live grp-actions/own-cosets

Again this agrees with the piles. The coset $(1\,3)H$ stands over $1$, and what leaves it in its place is what leaves $1$ in its place.

[^either]: ![either-way]
  From the pile over $3$ to the number $1$ there are two ways, and they agree.

## When two actions are the same

Every subgroup gives a transitive action. We ask the converse: does every transitive action come from a subgroup?

Taken word for word, the answer is no. A face of a cube is not a set of rotations, and the number $1$ is not a pile. But they behave alike. What do we mean by this?

We gave each pile a number. That is a map $f$ from the piles to the numbers, and [it does not matter][^either] whether one first moves a pile and then reads its number, or first reads the number and then moves that. This is the whole of what we noticed, and so we make it the definition.

:::atom grp.actions.equivariant-map | A map that respects the action
Let $G$ act on $X$ and on $Y$. A map $f \colon X \to Y$ is *equivariant* if

$$f(g \cdot x) = g \cdot f(x) \qquad \text{for all } g \text{ in } G \text{ and } x \text{ in } X .$$

If $f$ is also a bijection, it is an *isomorphism* of actions. The two actions are then called isomorphic.
:::

Is this the right definition? Two actions that are called the same should agree in everything that is said about how the points move. An isomorphism does this. It only gives each point $x$ the new name $f(x)$. If $g$ carries $x$ to $y$, then $g$ carries $f(x)$ to $f(y)$. And the way back, from $f(x)$ to $x$, respects the action too, since $g \cdot f(x)$ is $f(g \cdot x)$ and goes back to $g \cdot x$.

In particular, whatever leaves $x$ in its place leaves $f(x)$ in its place. This is true for every equivariant map. If $f$ is an isomorphism, one can argue backwards as well, and $x$ and $f(x)$ have the same stabiliser.

A map need not be a bijection to respect the action. Send each corner of the cube to the diagonal that ends there. Whatever a rotation does to the corner, the diagonal at the new corner is the one to which the old diagonal has been carried.

:::pause
Three faces meet at each corner. Can one choose one of them for each corner, so that the choice respects all rotations?
+++
No. Turn the cube by a third about the diagonal through the corner. The corner stays, but [its three faces change places][^turn]. The chosen face would have to stay too.
:::

[^turn]: ![turn]
  The cube, seen along the diagonal through the dark corner. A third of a turn carries $A$ to $B$, $B$ to $C$ and $C$ to $A$.

::drills respects

## Every transitive action

Let $G$ act transitively on $X$. Choose any point $x$, and let $G_x$ be its stabiliser. The elements that carry $x$ to one given point form one coset $gG_x$. Every point is reached, because the action is transitive. So we have a bijection from the cosets to the points:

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

So a transitive action is known, up to the names of its points, as soon as one stabiliser is known. If somebody gives you the group of the cube, and in it the right three subgroups, you have the three pictures: not the shape of a corner or a face, but every rotation and what it does.

:::recall guess
This was your guess. Would you now say more?
:::

:::atom grp.actions.eg-cube-and-its-coset-spaces | Three subgroups, three pictures
Let $G$ be the group of the $24$ rotations.

- The rotations about the line through the centre of the cube and the centre of a face form a cyclic subgroup $F$ of order $4$. The action on the faces is isomorphic to that on $G/F$.
- The rotations about a long diagonal form a subgroup $V$ of order $3$. The action on the corners is isomorphic to that on $G/V$.
- The rotations that carry this diagonal to itself form a subgroup $D$ of order $6$. The action on the diagonals is isomorphic to that on $G/D$.
:::

Here $V$ is contained in $D$. Whatever leaves the corner in its place leaves its diagonal in place. So there is the map from corners to diagonals again: it [sends the coset $gV$ to the coset $gD$][^ends].

[^ends]: ![ends]
  The upper dots are the eight cosets of $V$, one for each corner. The lower dots are the four cosets of $D$, one for each diagonal. Each coset of $D$ consists of two cosets of $V$.

We were free to choose the point $x$. What if somebody chooses another?

::drills names-for-points

The eight symmetries of a square move the corners $1, 2, 3, 4$, numbered in order. The corner $2$ has the stabiliser $\lbrace e, (1\,3) \rbrace$. With the corner $1$ we find the subgroup $\lbrace e, (2\,4) \rbrace$ and other cosets. So one action can come from several subgroups. The coset $gG_x$ has the stabiliser $gG_xg^{-1}$, and the isomorphism carries this over to the point $g \cdot x$.

## Finding the subgroup

To use the theorem, choose a point and ask what leaves it where it is.

::drills find-the-subgroup

The number of points alone does not decide which action one has. In $S_4$ there are several subgroups of order four. Each gives an action on six points. But when $S_4$ moves the six pairs $\lbrace i, j \rbrace$ of numbers, the stabiliser of $\lbrace 1, 2 \rbrace$ is $\lbrace e, (1\,2), (3\,4), (1\,2)(3\,4) \rbrace$. It contains $(1\,2)$, which moves only two numbers. The subgroup generated by $(1\,2\,3\,4)$ contains no such element, and neither does any of its conjugates. So in the action on its cosets no point has the stabiliser that we found for $\lbrace 1, 2 \rbrace$, and this is another action.

:::atom grp.actions.eg-lines-in-the-plane | Lines in a finite plane
Let $p$ be a prime. The invertible $2 \times 2$ matrices over the field $\mathbb{F}_p$ of the residues modulo $p$ form a group $G$ with $(p^2 - 1)(p^2 - p)$ elements: the first column is any column but $0$, and the second is any column that is not a multiple of the first. Matrices are multiplied with columns, and $A(cv) = c(Av)$. So they move the lines through $0$ in the plane $\mathbb{F}_p^2$ of all columns. No other lines are meant here.

Let $e_1$ be the column with entries $1$ and $0$. A matrix carries it to its first column. Any column but $0$ is the first column of some invertible matrix. So the line $\langle e_1 \rangle$ of the multiples of $e_1$ can be carried to any line, and hence any line to any other.

Each line has $p - 1$ points besides $0$, and every point besides $0$ lies on exactly one line. So there are $(p^2 - 1)/(p - 1) = p + 1$ [lines][^four].

The line $\langle e_1 \rangle$ is carried to itself by exactly those matrices that have $0$ in the lower left corner. They form a subgroup $B$. So the action on the lines is isomorphic to that on $G/B$.
:::

[^four]: ![four-lines]
  The nine points of $\mathbb{F}_3^2$, with both coordinates among $-1, 0, 1$. The hollow point is $0$. The four lines through $0$ have two more points each. The red one is $\langle e_1 \rangle$.

::drills columns

## And the right cosets?

We have used left cosets throughout. Would the right cosets $Ha$ do as well? It is natural to let $g$ carry $Ha$ to $Hga$.

:::atom grp.actions.false-left-multiplication-on-right-cosets.witness | A rule that depends on the name
In $S_3$ let $H = \lbrace e, (1\,2) \rbrace$ and $g = (1\,3)$. The coset $H$ has the names $He$ and $H(1\,2)$. By the first name it would go to

$$H(1\,3) = \lbrace (1\,3), (1\,3\,2) \rbrace ,$$

and by the second to

$$H(1\,3)(1\,2) = \lbrace (1\,2\,3), (2\,3) \rbrace .$$

These are different cosets. So the rule is not well defined.
:::

:::pause
For left cosets the $g$ went away when we compared two names. What happens to it here? Two names $a$ and $b$ give the same right coset exactly when $ab^{-1}$ lies in $H$.
+++
Now $(ga)(gb)^{-1} = g(ab^{-1})g^{-1}$ has to lie in $H$. The $g$ stands outside and does not go away. A conjugate of an element of $H$ need not lie in $H$.
:::

::live grp-actions/own-cosets show=right

So $g$ should be written on the other side. But there is a second thing to look out for.

::drills other-side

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

Moving first gives $gaH$, which goes to $H(ga)^{-1} = Ha^{-1}g^{-1}$. This is what $g$ makes of $Ha^{-1}$. And whoever takes inverses twice is back at the beginning, so the map is a bijection.

The last sentence of the statement can be seen in the same way. The cosets $He$ and $Hh$ are equal for $h$ in $H$. If $Hge = Hgh$, then $ghg^{-1}$ lies in $H$. If this holds for all $g$ and $h$, then $H$ is normal.
:::

So right cosets give the same actions as left cosets, and nothing new.

## What to take with you

- To describe an action with a single orbit, choose one point and find what leaves it in its place. The group and this subgroup determine the rest, up to the names of the points.
- When a rule is written with a name, ask whether another name would give another result.
- When a group moves two sets, ask of a map between them whether it respects the movement. If something leaves a point in its place and moves the image, the answer is no.

:::write whole-proof proof | The theorem from memory
Let $G$ act transitively on $X$, and let $x$ be a point with stabiliser $G_x$. Prove that $gG_x \mapsto g \cdot x$ is an isomorphism of actions from $G/G_x$ to $X$.
+++ hint
There are four things to show: the rule does not depend on the name $g$, different cosets go to different points, every point is reached, and the map respects the action. Two of them are one calculation, read in two directions.
+++
For $g$ and $k$ in $G$ the following say the same: $gG_x = kG_x$; $k^{-1}g$ lies in $G_x$; $k^{-1}g \cdot x = x$; $g \cdot x = k \cdot x$. Read from left to right, this shows that the value does not depend on the name of the coset. Read from right to left, it shows that different cosets go to different points.

Every point is some $g \cdot x$, because the action is transitive. So the map is a bijection.

For $k$ in $G$, the coset $k \cdot gG_x = kgG_x$ goes to $kg \cdot x = k \cdot (g \cdot x)$. So the map respects the action.
:::

## Problems

::problem x.grp.actions.actions-on-cosets.06

::problem x.grp.actions.actions-on-cosets.16
