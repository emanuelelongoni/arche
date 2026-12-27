---
id: dev.grp.actions.torsors.fibre-of-multiplication
title: What is left of a group if we keep only how it moves itself?
status: draft
commission: origin in docs/proposals/levels/designs/fibres.yaml
checks: dev.grp.actions.torsors.fibre-of-multiplication/checks/
purpose: >-
  For a reader who knows that the ways of writing one element of HK are matched with H ∩ K once one of them is
  chosen, and was left uneasy by the choice: the set without a chosen point, what one can and cannot do in it, where
  such sets have appeared before, and what it means to choose a point in every fibre at once.
raised: 2026-12-27
mathematics-changed: no
assumes:
  - {atom: grp.cosets.product-fibre-inverse, capability: apply}
  - {atom: grp.actions.transporter-is-coset, capability: apply}
  - {atom: grp.cosets.product-fibres, capability: state}
---

Let $H$ and $K$ be subgroups of a group, and let $g$ be an element of $HK$. In how many ways can $g$ be written as $hk$? In as many as there are elements in $H \cap K$. To see it, one chooses one way $(h, k)$. Every other way is then $(hx, x^{-1}k)$ for exactly one $x$ in $H \cap K$, and we may call $x$ its label.

But who chose the first way?

::drills three-origins

Each of the three calls itself $e$, and gives other labels to the others. None is the first by right. And yet the three together are more than three loose things. From wherever one looks, one sees a copy of $H \cap K$.

Let $F_g$ be the set of all ways $(h, k)$ to write $g$. It lies in the group of pairs $H \times K$, where one multiplies in each coordinate. We know sets that look like a subgroup and are not one: the cosets that do not contain $e$. So perhaps $F_g$ is a coset.

:::pause
Begin with $g = e$. The ways to write $e$ are the pairs $(x, x^{-1})$ with $x$ in $H \cap K$, and $(e, e)$ is one of them. Do they form a subgroup of $H \times K$?
+++
The product of $(x, x^{-1})$ and $(y, y^{-1})$ is $(xy, x^{-1}y^{-1})$. This is a way to write $e$ only if $x^{-1}y^{-1}$ is the inverse of $xy$, and that is $y^{-1}x^{-1}$. So $x$ and $y$ have to commute.
:::

It is the same [over every other $g$][^over].

[^over]: Fix one way $(h, k)$. Then $F_g$ is $(h, k)S$, where $S$ consists of the pairs $u_x = (x, k^{-1}x^{-1}k)$ with $x$ in $H \cap K$. It contains $u_e$, the identity. So if $F_g$ is a coset, then $S$ is a coset that contains the identity, and hence a subgroup. The product $u_x u_y$ is $(xy, k^{-1}x^{-1}y^{-1}k)$, which lies in $S$ exactly when $xy = yx$. And if all $x$ and $y$ commute, $S$ is a subgroup, for the inverse of $u_x$ is $u_{x^{-1}}$.

:::atom grp.actions.product-fibre-is-a-coset-iff-abelian-overlap | When the fibre is a coset
The set $F_g$ is a coset of some subgroup of $H \times K$ exactly when $H \cap K$ is abelian.
:::

If $H \cap K$ is not abelian, the multiplication of pairs does not explain why $F_g$ looks like a group. We need another explanation.

## Not labels, but moves

Look at the rule again. From $(h, k)$ and $x$ we made $(hx, x^{-1}k)$. For this we do not need a first way. It can be done to any way, with any $x$ in $H \cap K$. So $x$ is not the name of a place in $F_g$. It is a move.

Do these moves form an action of the group $H \cap K$? If $y$ moves first and then $x$, the result should be what $xy$ does.

::drills which-moves

The first rule puts them together in the wrong order. So we write the inverse on the other side, and let $x$ carry $(h, k)$ to $(hx^{-1}, xk)$. From any way one can get to any other by such a move, and [only one move will do][^one]. This is what was hidden behind the labels, and it has a name.

[^one]: To get from $(h, k)$ to $(h', k')$ one needs $hx^{-1} = h'$, and so $x = h'^{-1}h$. Since $hk = h'k'$, this lies in both $H$ and $K$, and it takes $k$ to $k'$ as well.

:::atom grp.actions.torsor | A torsor
Let $G$ be a group. A *$G$-torsor* is a set $X$ that is not empty, on which $G$ acts so that for all $x$ and $y$ in $X$ there is exactly one $g$ in $G$ with

$$g \cdot x = y .$$
:::

:::atom grp.actions.eg-expressions-of-a-product-form-a-torsor | The ways to write an element
Let $x$ in $H \cap K$ carry $(h, k)$ to $(hx^{-1}, xk)$. With this action, $F_g$ is a torsor for $H \cap K$. The group $H \cap K$ need not be abelian.
:::

The simplest torsor is a group $G$ itself. Forget how its elements are multiplied, and remember only how each $g$ moves them all, by $x \mapsto gx$. There is exactly one $g$ that carries $x$ to $y$, namely $yx^{-1}$. In this set the element $e$ is a point like any other.

::drills two-definitions

::drills is-it-a-torsor

## Differences without positions

The action does not tell us how to multiply two points of a torsor. But it gives them a *difference*. Write $\delta(y, x)$ for the one element of $G$ that carries $x$ to $y$. We count it as an element of the group that moves, not as one of the points that are moved.

You know this from time. Two moments cannot be added. What would three o'clock plus five o'clock be? But from one moment to another there passes a certain time, forwards or backwards, and such times can be added. They form a group, and the moments are a torsor for it.

:::atom grp.actions.torsor-difference-laws | How differences are combined
Go from $x$ to $y$, and then from $y$ to $z$:

$$\delta(z, y)\,\delta(y, x) = \delta(z, x) .$$

Go back: $\delta(x, y) = \delta(y, x)^{-1}$.
:::

:::aloud
$\delta(y, x)$ | delta of y and x, what carries x to y
:::

::drills differences

To give each moment a number one must first say which is zero. In the same way, choose a point $x_0$ of a torsor $X$. Then every point is $g \cdot x_0$ for exactly one $g$. Call this $g$ the *coordinate* of the point. The [chosen point is the origin][^origin], and it has the coordinate $e$. What becomes of the coordinates if someone else chooses another origin?

[^origin]: ![origin]
  The same points, moved about by the integers. The two filled ones are the origins. Above, the coordinates from one origin, and below, from another. They differ by the same number everywhere.

::drills new-origin

:::atom grp.actions.torsor-choice-of-origin | What an origin does
Let $X$ be a $G$-torsor.

- For every point $x_0$ the map $g \mapsto g \cdot x_0$ is a bijection from $G$ to $X$. It carries $e$ to $x_0$, and it carries the moves $x \mapsto gx$ of $G$ to the moves of $X$.
- If $x_1 = a \cdot x_0$, then the point with the coordinate $g$ from $x_1$ has the coordinate $ga$ from $x_0$.
:::

::live grp-actions/orders

So with an origin a torsor is the group again. Two people with different origins disagree about every coordinate, but always by the same factor $a$ on the right, which is the difference of their origins.

Could a torsor have a point that is better than the others, if one looked closely enough? The action does not show one. After an origin is chosen, take any $b$ in $G$ and send the point with the coordinate $g$ to the point with the coordinate $gb$. This map [respects all the moves][^respects], since $(g'g)b = g'(gb)$. And with a suitable $b$ it carries the origin wherever we like. What the action says of one point, it says of all.

[^respects]: One may first move a point by $g'$ and then apply the map, or the other way round. The maps that respect the moves in this way form [a group too](/atom/grp.actions.equivariant-automorphisms-act-regularly), if one does them one after another. It acts on $X$, and exactly one of its maps carries any given point to any other. So $X$ is a torsor for this group as well. If $G$ is abelian, these maps are the moves of $G$ themselves, and nothing new appears.

## Where you have met them

Let a group act on some set, and let $h$ carry $x$ to $y$. All the elements that do so form the coset $hG_x$. Any one of them could have been taken as $h$.

::drills who-moves

So the elements that carry $x$ to $y$ form a torsor for $G_y$, which moves them by $g \mapsto ag$. They form one for $G_x$ as well, by $g \mapsto gb^{-1}$. One group moves after arriving, the other before setting out.

:::atom grp.actions.eg-linear-equation-as-a-torsor | The solutions of a linear equation
Let $f$ be a linear map and let $b$ be one of its values. The solutions of $f(v) = b$ form a torsor for the vectors $u$ with $f(u) = 0$, which move the solutions by addition.

For $x + y = 1$ in the real plane, both $(0, 1)$ and $(1, 0)$ can be taken as origin [on the line of solutions][^line].
:::

[^line]: ![line]
  The solutions of $x + y = 1$ do not contain $0$. Those of $x + y = 0$, on the broken line, do. Added to a solution, they move it along its line.

To find a particular solution is to choose an origin. No solution is more particular than another.

:::atom grp.linear.ordered-bases-are-a-torsor | The ordered bases of a space
Let $F$ be a field and $n \ge 1$. The invertible matrices move the ordered bases of $F^n$ by

$$g \cdot (v_1, \dots, v_n) = (gv_1, \dots, gv_n) .$$

For any two ordered bases there is exactly one $g$ that carries the first to the second. So the ordered bases form a torsor for $GL_n(F)$.
:::

In $F^n$ there is a basis that everyone would take as origin. That is because $F^n$ is made of lists of numbers. The action does not single this basis out.

## An origin in every fibre

We began with the ways to write one element $g$ of $HK$. But every element of $HK$ has its own set $F_g$, and the same group $H \cap K$ moves them all.

:::atom grp.actions.family-of-torsors | A family of torsors
Let $p \colon E \to B$ be a map that reaches every point of $B$, and let a group $D$ act on $E$. If each fibre of $p$ is a torsor for $D$ by this action, one speaks of a *family of $D$-torsors* over $B$.

A *section* is a map $s \colon B \to E$ that chooses one point in each fibre: $p(s(b)) = b$.
:::

This is why fibres can be alike. They are torsors for one group. If $H$ is a subgroup of $G$, let $x$ in $H$ move the elements of $G$ by $g \mapsto gx^{-1}$. This cuts $G$ into the left cosets of $H$, and each is a torsor for $H$. If everything is finite, it follows that $|E| = |B| \cdot |D|$.

It is tempting to say more, that $E$ is the set of pairs $B \times D$. But to turn one fibre into $D$ we need an origin in it. To do it for all of them, we need a section.

:::atom grp.actions.eg-free-not-transitive | Whole part and remainder
Let the integers move the real numbers by $n \cdot t = t + n$. Two real numbers lie in one fibre if they differ by an integer. Each fibre $t + \mathbb{Z}$ is a torsor for $\mathbb{Z}$.

Choose in each fibre the number that lies in $[0, 1)$. Now every real number is given by two things: its fibre, and the integer that leads to it from the chosen point. For $-0.3$ the chosen point is $0.7$, and the integer is $-1$.
:::

One could as well have chosen the numbers from $-\frac12$ up to, but not including, $\frac12$. Then $0.7$ would be written as $1 - 0.3$.

:::atom grp.actions.sections-of-a-family-of-torsors | What a section gives
Let $p \colon E \to B$ be a family of $D$-torsors, and let $s$ be a section.

- The map $(b, x) \mapsto x \cdot s(b)$ is a bijection from $B \times D$ to $E$.
- Every other section is $b \mapsto c(b) \cdot s(b)$ for exactly one function $c \colon B \to D$.
:::

The second statement is the change of origin, made in each fibre separately. For the cosets of a subgroup, a section chooses one element from every coset.

::drills sections

The sections are themselves alike in the way we began with. Two sections have a difference, and it is a function from $B$ to $D$. Such functions can be multiplied value by value, so they form a group. The sections, as soon as there is one, are a torsor for it. We wanted to choose an origin in every fibre, and if there is more than one way to do this, the action again does not single one out.

## What to take with you

- Keep of a group only how it moves its own elements, and you have a torsor: points, and exactly one move from any point to any other. When no point is the first, ask what moves them.
- In a torsor, differences come first. A position is a difference from an origin, and somebody has chosen the origin.
- When someone says "choose a representative" or "take a particular solution", ask what changes if the choice does.

:::write whole-proof proof | An origin, with nothing in front of you
Let $X$ be a torsor for a group $G$, and let $x_0$ be a point of $X$. Prove that $g \mapsto g \cdot x_0$ is a bijection from $G$ to $X$. Then let $x_1 = a \cdot x_0$ be another origin, and find how the coordinate of a point from $x_1$ gives its coordinate from $x_0$.
+++ hint
For the first part read the definition with $x_0$ in the place of $x$.
+++
Let $y$ be a point. By the definition of a torsor there is exactly one $g$ with $g \cdot x_0 = y$. That there is one says that the map reaches $y$. That there is only one says that it takes the value $y$ once. So the map is a bijection.

Let $y$ have the coordinate $g$ from $x_1$. Then

$$y = g \cdot x_1 = g \cdot (a \cdot x_0) = (ga) \cdot x_0 .$$

So its coordinate from $x_0$ is $ga$. The factor $a$ is the same for all points, and it stands on the right.
:::

## Problems

::problem x.grp.actions.transitive-and-regular.10

::problem x.grp.cosets.cosets.12

::problem x.grp.cosets.cosets.16

::problem x.grp.cosets.cosets.07
