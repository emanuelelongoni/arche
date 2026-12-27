---
id: dev.lin.dual.transpose.all-lamps-on
title: What does a map become among the measurements?
status: draft
commission: the reading "what-map-becomes-among-measurements" of the inquiry "dual" in docs/proposals/levels (issue 1297)
checks: dev.lin.dual.transpose.all-lamps-on/checks/
mathematics: dev.lin.dual.transpose.all-lamps-on/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Lamps stand in a hall, each with a button. Some pairs of lamps are neighbours. A button switches its own lamp and all neighbours of this lamp: those that are on go off, and those that are off go on. At the beginning all lamps are off. Can one reach the state in which *all* are on?

If three lamps stand in a row, one presses the button in the middle. For four in a row one presses the first and the last. Now take [nine lamps in a square][^square], where neighbours are those next to each other in a row or a column.

[^square]: ![square]
  Nine lamps. The button in the middle, with a ring round it, switches the five dark ones.

::live lin-dual/hall

:::write guess line
Find a way for the square of nine. Then guess: does it work for *every* number of lamps and every arrangement of neighbours? If not, how would you convince somebody that it is impossible?
:::

## First the map, then the measurement

Let $T : V \to Y$ be a linear map between vector spaces over a field $K$. Suppose that somebody can measure in $Y$, with a [linear functional](/read/dev.lin.dual.basis.three-heights) $g : Y \to K$. Then you can measure in $V$: first apply $T$, then $g$.

A bakery gives an example. An order $v$ says how many loaves and how many cakes are wanted. The map $T$ turns it into the ingredients that are needed, so many kilograms of flour, so many eggs. A price list $g$ for the *ingredients* gives a number for every collection of ingredients. So it also gives a price for every *order*, and a price list for loaves and cakes. (We suppose that every loaf needs the same ingredients, and every cake too, whatever else is ordered, and that nothing is cheaper in large amounts. And we allow all numbers, also negative ones.) The orders go forward to the ingredients, and the prices come back from the ingredients to the orders.

:::atom cat.bidual.pull | The dual map
Let $T : V \to Y$ be a linear map between vector spaces over a field $K$. The *dual map* $T^* : Y^* \to V^*$ is defined by

$$T^*(g) = g \circ T \qquad \text{for } g \in Y^* .$$

It is linear, and it goes in the opposite direction.
:::

:::aloud
$T^*$ | T star, or: the dual of T
$g \circ T$ | g after T
$A^{\mathsf T}$ | A transposed
:::

It is linear because $(g + h) \circ T = g \circ T + h \circ T$, and in the same way for multiples.

What does it look like in coordinates? Let $b_1, \dots, b_n$ be a basis of $V$ and $c_1, \dots, c_m$ one of $Y$, and let $A = (a_{ij})$ be [the matrix of $T$](/read/dev.lin.bases.matrix.two-tables), so $T(b_j) = \sum_i a_{ij}\,c_i$. In $V^*$ and $Y^*$ take the dual bases, $b_1^*, \dots, b_n^*$ and $c_1^*, \dots, c_m^*$. The coefficient of a functional at $b_j^*$ is its value at $b_j$. So the coefficient of $T^*(c_i^*)$ at $b_j^*$ is

$$c_i^*(T(b_j)) = a_{ij} .$$

In the matrix of $T$ this number stands in row $i$ and column $j$. In the matrix of $T^*$ it stands in column $i$ and row $j$. So the matrix is the *transposed* one, $A^{\mathsf T}$, with rows and columns exchanged. This is what the exchange of rows and columns *means*: one passes from the vectors to the measurements.

::live lin-dual/bakery

::drills pull

## What the dual map sends to zero

When is $T^*(g) = 0$? When $g(T(v)) = 0$ for all $v$. So the measurement $g$ must vanish on everything that $T$ reaches. In the language of [annihilators](/read/dev.lin.dual.annihilator.equations-of-a-subspace):

:::atom lin.maps.dual-kernel | Kernel of the dual map
Let $T : V \to Y$ be a linear map of vector spaces over a field, and $T^* : Y^* \to V^*$ its dual map. Then

$$\ker T^* = (\operatorname{im} T)^0 .$$

The dimensions of $V$ and $Y$ may be infinite.
:::

This looks harmless. But a subspace is known from its annihilator: a vector $y$ lies in $\operatorname{im} T$ exactly if every functional that vanishes on $\operatorname{im} T$ vanishes at $y$ too. Put the two together.

*The equation $T(v) = y$ has a solution exactly if $g(y) = 0$ for every $g$ with $g \circ T = 0$.*

For a system $Ax = b$ with $m$ equations, a functional on $K^m$ is a row $(y_1, \dots, y_m)$. It takes $y_1$ times the first equation, $y_2$ times the second, and so on, and adds. So the statement says: $Ax = b$ has *no* solution exactly if some combination of the equations has $0$ on the left side and something other than $0$ on the right. We met this as [the only obstruction](/read/dev.lin.systems.obstruction.no-solution), and proved it there. With functionals in the place of combinations of equations it holds for linear maps between spaces of any dimension.

:::pause
How can one use this to show that there *is* a solution, without finding one?
+++
Show that $g(y) = 0$ for *every* $g$ with $g \circ T = 0$. Then nothing speaks against a solution, and so there is one.
:::

::drills solvable

## The lamps

A state of $n$ lamps is a list of $n$ numbers: $1$ for on, $0$ for off. We calculate in the field with two elements, where $1 + 1 = 0$. To switch a lamp is to add $1$.

Pressing a button twice changes nothing, and the order does not matter. So a plan is also a list $x$ of zeros and ones: $x_j = 1$ if the button $j$ is pressed. Let $a_{ij} = 1$ if the button $j$ switches the lamp $i$, and $a_{ij} = 0$ otherwise. The lamp $i$ is switched $\sum_j a_{ij}x_j$ times, and it matters only whether this number is even or odd. So after the plan $x$ the state is $Ax$, calculated in our field. The question is whether $Ax = u$ has a solution, where $u = (1, 1, \dots, 1)$.

What do we know about $A$? Not much, since the arrangement can be anything. But:

- each button switches its own lamp, so $a_{ii} = 1$;
- if $i$ is a neighbour of $j$, then $j$ is a neighbour of $i$, so $a_{ij} = a_{ji}$.

:::pause
Look for an obstruction. Let $y$ be a list with $yA = 0$, that is, $\sum_i y_i a_{ij} = 0$ for every $j$. Show that $y_1 + \dots + y_n = 0$. Hint: look at the sum of all $y_i a_{ij} y_j$.
+++
Let $q = \sum_{i,j} y_i a_{ij} y_j$. For each $j$ the sum over $i$ is $0$, so $q = 0$.

Now add in another order. For $i \ne j$ the terms $y_i a_{ij} y_j$ and $y_j a_{ji} y_i$ are equal, and in our field two equal terms add up to $0$. So only the terms with $i = j$ remain, $y_i a_{ii} y_i = y_i^2$. And $y_i^2 = y_i$, for $0$ and for $1$. So $q = y_1 + \dots + y_n$.

Both together: $y_1 + \dots + y_n = 0$.
:::

So every $y$ with $yA = 0$ has the value $y_1 + \dots + y_n = 0$ at $u$. There is no obstruction, and so there is a solution. *All lamps can be switched on, for every number of lamps and every arrangement.*

Look at what happened. We were asked for a plan. We did not find one, and the proof does not say which buttons to press. It only shows that nothing stands in the way. [For the square of nine][^five] you have to look for yourself, or solve nine equations.

[^five]: ![five]
  One way: the four corners and the middle, with a ring round them. Each lamp is switched once or three times.

::live lin-dual/hall show=own

## What the dual map reaches

:::atom lin.dual.image | Image and kernel of the dual map
Let $T : V \to Y$ be a linear map between vector spaces over a field, of any dimension, and let $T^* : Y^* \to V^*$ be its dual map.

- $\operatorname{im} T^* = (\ker T)^0$. So a functional on $V$ has the form $g \circ T$ if and only if it is zero on $\ker T$.
- $T^*$ is surjective if and only if $T$ is injective.
- $T^*$ is injective if and only if $T$ is surjective.
:::

The first part we know: a functional $f$ [can be computed from $T$](/read/dev.lin.rank.factor.from-what-you-know), with some $g$ on the whole of $Y$, exactly if it is $0$ on $\ker T$. For the second part: $\ker T = \{0\}$ exactly if every functional on $V$ vanishes on it, that is, if $(\ker T)^0 = V^*$. For the third: $\operatorname{im} T = Y$ exactly if only the functional $0$ vanishes on it. And we saw that $\ker T^* = (\operatorname{im} T)^0$.

So passing to the measurements [turns everything round][^arrows]: the direction of the map, kernel and image, injective and surjective.

[^arrows]: ![arrows]
  In the upper half the map $T$, in the lower half its dual map $T^*$. On the right $\ker T^*$ is the annihilator of $\operatorname{im} T$, and on the left $\operatorname{im} T^*$ is the annihilator of $\ker T$.

::drills image

## Measuring a part, and measuring a quotient

Two maps come with every subspace $W$ of $V$. The *inclusion* $W \to V$ is injective. The *projection* $\pi : V \to V/W$ sends $v$ to its class. It is surjective. What are their dual maps?

:::pause
The dual map of the inclusion takes a functional on $V$ and gives one on $W$. Which one? And what does the dual map of the projection do?
+++
The first *restricts* the functional: it is only asked about vectors of $W$. The second takes a functional $g$ on $V/W$ to $g \circ \pi$. This is a functional on $V$ that is $0$ on $W$.
:::

:::atom lin.dual.quotient | Measuring a subspace and measuring a quotient
Let $W$ be a subspace of a vector space $V$ over a field, of any dimension.

- $g \mapsto g \circ \pi$, with the projection $\pi : V \to V/W$, is an isomorphism $(V/W)^* \to W^0$.
- Restricting functionals from $V$ to $W$ is a surjective linear map $V^* \to W^*$ with kernel $W^0$. So $V^*/W^0 \cong W^*$.
:::

Both are cases of the statement on image and kernel. The projection is surjective, so its dual map is injective, and it reaches the functionals that are $0$ on $\ker \pi = W$. The inclusion is injective, so its dual map is surjective: *every measurement of a part can be extended to a measurement of the whole*. And it sends to $0$ exactly those that are $0$ on $W$.

So the measurements of a quotient of $V$ form a subspace of $V^*$, and the measurements of a subspace of $V$ form a quotient of $V^*$, up to isomorphism.

:::write whole-proof proof | Nothing in the way
Let $T : V \to Y$ be linear and $y \in Y$. Suppose that $g(y) = 0$ for every functional $g$ on $Y$ with $g \circ T = 0$. Prove without looking back that $T(v) = y$ has a solution. Then prove that all lamps can be switched on.
+++ hint
Suppose that $y$ is not in $\operatorname{im} T$. Which functional shows it?
+++
Suppose that $y$ is not in $W = \operatorname{im} T$. A basis of $W$ together with $y$ is independent, and it can be completed to a basis of $Y$. Let $g$ be the functional with the value $1$ at $y$ and $0$ at the other members. It is $0$ on $W$, so $g \circ T = 0$. But $g(y) = 1$. This contradicts the assumption.

For the lamps calculate in the field with two elements. Let $a_{ij} = 1$ if the button $j$ switches the lamp $i$, and $0$ otherwise. We look for $x$ with $Ax = u$, where all entries of $u$ are $1$. A functional on the lists has the form $z \mapsto \sum y_i z_i$, and it vanishes on all $Ax$ exactly if $\sum_i y_i a_{ij} = 0$ for every $j$. Let this be so. Then $0 = \sum_{i,j} y_i a_{ij} y_j$. Since $a_{ij} = a_{ji}$, the terms with $i \ne j$ cancel in pairs. The others are $y_i a_{ii} y_i = y_i$, since $a_{ii} = 1$ and $y_i^2 = y_i$. So $\sum y_i = 0$. This is the value of the functional at $u$. So there is a solution.
:::

:::recall guess
This was your guess about the lamps:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The dual map measures after the map. It goes in the other direction, and in the dual bases its matrix is the transposed one.
- $T^*$ sends to $0$ the measurements that vanish on the image of $T$, and it reaches those that vanish on the kernel of $T$. Injective and surjective change places.
- $T(v) = y$ has a solution exactly if no measurement speaks against it. To prove that there is a solution, it is enough to show that every $g$ with $g \circ T = 0$ is $0$ at $y$.
- Every measurement of a subspace extends to the whole space.
:::

## Problems

:::write lamp-ring proof | Which patterns can be reached?
Now ask for more than "all on". Take $n \ge 3$ lamps in a ring, each with two neighbours, and all of them off. Let $a_{ij} = 1$ if the button $j$ switches the lamp $i$, and $a_{ij} = 0$ otherwise. We calculate in the field with two elements.

(a) Show that a pattern $p$ of lamps can be reached exactly if $\sum y_i p_i = 0$ for all lists $y$ with $yA = 0$.

(b) Find all $y$ with $yA = 0$. For which $n$ is there one other than $0$?

(c) For which $n$ can *every* pattern be reached? For the other $n$, how many patterns can be reached?
+++ hint
For (b): the condition is $y_{j-1} + y_j + y_{j+1} = 0$ all round the ring. So two entries that stand next to each other decide the following one.
+++
(a) A plan $x$ leads to the pattern $Ax$. So $p$ can be reached exactly if every functional that vanishes on all $Ax$ vanishes at $p$. A functional has the form $z \mapsto \sum y_i z_i$, and it vanishes on all $Ax$ exactly if $yA = 0$.

(b) In the field with two elements the condition says $y_{j+1} = y_j + y_{j-1}$. So a list is decided by two entries that stand next to each other. Beginning with $0, 1$ one gets $0, 1, 1, 0, 1, 1, \dots$, and in the same way for $1, 0$ and $1, 1$. All these lists repeat after $3$ steps, and they do not repeat after $1$ step. On the ring the list must close after $n$ steps. If $3$ divides $n$, this is so, and there are $4$ lists: $0$, and $0, 1, 1$ and $1, 0, 1$ and $1, 1, 0$, each repeated all round. If $3$ does not divide $n$, then $n + 1$ or $n - 1$ is a multiple of $3$. So a list that repeats after $3$ and after $n$ steps repeats after $1$ step. So it is constant, and $y + y + y = y = 0$. Only $0$ is left.

(c) If $3$ does not divide $n$, then nothing speaks against any pattern, and all $2^n$ can be reached. If $3$ divides $n$, then the $y$ form a space of dimension $2$. The patterns that can be reached are the solutions of two independent equations, [and each of these takes away one dimension](/read/dev.lin.dual.annihilator.equations-of-a-subspace). So they form a space of dimension $n - 2$, and there are $2^{n-2}$ of them, a quarter of all.
:::

:::write heat-ring proof | Heat on a ring
A thin ring is divided into $n \ge 3$ pieces. The temperatures $t_1, \dots, t_n$ are real numbers. Into piece $i$ flows heat from its two neighbours, in proportion to the differences. We choose the units so that the factor is $1$. With a heater of strength $h_i$ at piece $i$ (negative for a cooler) the temperatures do not change any more if

$$(t_{i+1} - t_i) + (t_{i-1} - t_i) + h_i = 0 \quad \text{for all } i .$$

The indices go round the ring. For which $h$ are there such temperatures? Are they the only ones?
+++ hint
Write the equations as $Lt = h$, with a matrix $L$. It is symmetric. Which $t$ belong to $h = 0$? Look at a piece where the temperature is greatest.
+++
Let $(Lt)_i = 2t_i - t_{i-1} - t_{i+1}$. We ask when $Lt = h$ has a solution. The matrix of $L$ is symmetric. So the rows $y$ with $yL = 0$ are the lists with $Ly = 0$.

Let $Ly = 0$. Then each $y_i$ is the mean of its two neighbours. Let $y_i$ be the greatest entry. Neither neighbour is greater, and their mean is $y_i$. So both are equal to it, and so are their neighbours, all round the ring. So $y$ is constant. Conversely every constant list satisfies $Ly = 0$.

So up to a factor there is only one obstruction, $y = (1, \dots, 1)$: $Lt = h$ has a solution exactly if $h_1 + \dots + h_n = 0$. This is plausible: what the heaters give, the coolers must take away. If there is a solution, it is never the only one. Two solutions differ by a list $y$ with $Ly = 0$, so by a constant, and every constant may be added. The ring can be warmer or colder as a whole.

If one divides a ring into finer and finer pieces, and divides $Lt$ by the square of the width of a piece, one comes to the equation $-t'' = h$ for functions on a circle. There the same is true, and we state it without proof: for a continuous $h$ it has a solution exactly if the mean of $h$ is $0$. A functional on functions is no longer given by a list, so our way to find *all* obstructions is gone. But one knows what to look for.
:::
