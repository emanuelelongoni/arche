---
id: dev.lin.bases.maps.any-values
title: What may a linear map do on a basis?
status: draft
commission: the reading "what-may-map-on-basis" of the inquiry "basis" in docs/proposals/levels (issue 1297)
checks: dev.lin.bases.maps.any-values/checks/
mathematics: dev.lin.bases.maps.any-values/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Look for a function $f$ on the real numbers with

$$f(x + y) = f(x) + f(y) \quad \text{for all } x \text{ and } y .$$

Every $f(x) = cx$ is one. Are there others? Let us ask for something that no $cx$ can do: $f(1) = 1$ and $f(\sqrt2) = 0$.

Then many values are already decided. For whole numbers $m$ and $n$, negative ones too, we get $f(m + n\sqrt2) = m \cdot 1 + n \cdot 0 = m$.

:::live lin-bases/strange-said
So $f(7 - 5\sqrt2) = 7$. But $7 - 5\sqrt2$ is about $-0.071$.
:::

And $99 - 70\sqrt2$ is about $0.005$, and has the value $99$. [As near to $0$ as you like, there are numbers with values as large as you like][^wild].

[^wild]: ![wild]
  Some points of the graph, for numbers $m + n\sqrt2$ between $-2$ and $2$. The height is $m$, drawn on a much smaller scale. The dark points belong to $0$, $1$ and $\sqrt2$.

Nobody can draw this function. Is there one at all, defined for *every* real number?

:::write guess line
Is there such a function, or do the demands contradict each other somewhere? Guess, and say why in one line.
:::

## What the demand means

Let $f$ respect sums. Then [it respects multiples by rational numbers too](/read/dev.lin.spaces.solutions.one-and-all): $f(rx) = r\,f(x)$ for all rational $r$. So let the scalars be the rational numbers only. The real numbers are a vector space over them, a very large one. And our $f$ is nothing but a linear map from this space to itself.

In this space $1$ and $\sqrt2$ are independent. For let $r + s\sqrt2 = 0$ with rational $r$ and $s$. If $s$ were not $0$, then $\sqrt2 = -\frac rs$ would be rational. So $s = 0$, and then $r = 0$. So neither of the two numbers can be reached from the other. This is why the two demands $f(1) = 1$ and $f(\sqrt2) = 0$ do not contradict each other. But how do we get values for all the other numbers?

## Choose the values on a basis

Let $V$ be any vector space with a [basis](/read/dev.lin.bases.basis.one-name) $(b_i)$. Suppose that we know the values $T(b_i)$ of a linear map. Each vector has exactly one name $v = \sum a_i b_i$, a finite sum, and so

$$T(v) = \sum a_i\,T(b_i) .$$

So the values on the basis decide everything.

:::atom lin.maps.agreement | Two linear maps that agree on a basis are equal
Let $(b_i)$ be a basis of $V$, and let $S, T : V \to Y$ be linear maps with $S(b_i) = T(b_i)$ for all $i$. Then $S = T$.
:::

Now turn it round. Let $Y$ be another space with the same scalars. We *want* certain values: for each $i$ choose any vector $w_i$ of $Y$. Define $T(v) = \sum a_i w_i$, where the $a_i$ are the coordinates of $v$. This makes sense, because $v$ has a name, and has only one. It is linear, because one adds vectors by adding their coordinates, and multiplies a vector by a scalar by multiplying its coordinates. And $T(b_i) = w_i$.

:::atom lin.maps.extension | A linear map is given by its values on a basis
Let $(b_i)$ be a basis of $V$. For every choice of vectors $w_i$ in $Y$, one for each $i$, there is [exactly one linear map $T : V \to Y$ with $T(b_i) = w_i$ for all $i$][^grid].
:::

[^grid]: ![grid]
  Send the two basis vectors anywhere you like. The rest of the net follows.

::live lin-bases/own-net

So on a basis a linear map may do *anything*. No choice is forbidden, and no choice leaves anything open.

Now the strange function is there. The numbers $1$ and $\sqrt2$ are independent over the rational numbers. [So they can be completed to a basis of $\mathbb{R}$](/read/dev.lin.bases.existence.always-a-basis). On this basis choose the value $1$ at $1$, the value $0$ at $\sqrt2$, and at all other members whatever you like, for example $0$.

:::atom lin.bases.additive-not-linear | A map of the real numbers that respects sums and is not linear over them
There is a map $f : \mathbb{R} \to \mathbb{R}$ with $f(x + y) = f(x) + f(y)$ for all $x$ and $y$, and with $f(1) = 1$ and $f(\sqrt2) = 0$. So it is not of the form $f(x) = cx$.
:::

What is $f(\pi)$? [The two demands do not decide it][^pi]. We could choose this value too, and many more. But whatever we fix in this way, we know only that there is a function, and we have none in our hands.

[^pi]: The number $\pi$ is not of the form $r + s\sqrt2$ with rational $r$ and $s$. This is known, but not easy to prove. So its value depends on how the basis is completed, and on the values chosen at its other members. If one demands that the function be continuous, the strange functions disappear. A function that respects sums and is *continuous* has the form $cx$: it is $f(1) \cdot r$ at every rational $r$, and the rational numbers come near to every real number.

::drills values

## And on other families?

Can one choose values on any family? Try it with a family that spans, but is not independent.

:::atom lin.maps.false-spanning | Can values be prescribed on any spanning list?
Let $v_1, v_2, v_3$ span the space $\mathbb{Q}^2$, and let $r_1, r_2, r_3$ be any rational numbers. Then there is a linear map $T : \mathbb{Q}^2 \to \mathbb{Q}$ with $T(v_i) = r_i$ for $i = 1, 2, 3$.
:::

:::pause
This is false. Find three vectors and three values for which it goes wrong. What must the values satisfy so that it goes right?
+++
Take $(1, 0), (0, 1), (1, 1)$ and the values $2, 3, 6$. The third vector is the sum of the other two, so its value has to be $5$. In general every relation $\sum c_i v_i = 0$ must hold for the values too, $\sum c_i r_i = 0$. If it does, there is a map: the names of a vector differ by names of $0$, and all of them lead to the same value.
:::

So there are two different ways to fail. Let $Y$ contain more than the vector $0$; for example let $Y$ be the scalars.

- If the family is not independent, then *some choices of values are impossible*.
- If it does not span, then *some choices leave the map open*. For example let only the value at $(1, 0)$ be given, in the plane. Then the value at $(0, 1)$ can still be anything.

::live lin-bases/three-values

A basis is a family for which neither happens. This is so exact that one can recognise a basis by it, without looking at names at all.

:::atom lin.bases.free | Linear maps are the same as free choices on a basis
Let $(b_i)$ be a family in $V$. It is a basis of $V$ if and only if for every space $Y$ and every choice of vectors $w_i$ in $Y$ there is exactly one linear map $T : V \to Y$ with $T(b_i) = w_i$ for all $i$.
:::

One direction is done. For the other let every choice belong to exactly one map.

*The family is independent.* Let $\sum c_i b_i = 0$. For each $k$ choose the value $1$ at $b_k$ and $0$ at the others, and let $T$ be the map to the scalars that belongs to this choice. Apply it to the relation: $c_k = 0$.

*The family spans.* Let $U$ be its span. The projection from $V$ to [the quotient $V/U$](/read/dev.lin.spaces.quotient.make-it-zero) is $0$ on all $b_i$. The zero map is too. So the two are equal, and this means $U = V$.

A space with a basis is *free* on it. This means: to give a linear map out of it is the same as to give a mere function on the basis, without any condition. [There are free objects among other structures too][^free], and there the word means the same.

[^free]: Compare [products](/read/dev.cat.products.comparison.known-by-arrows), which are known by the maps *into* them. A space with a basis is known by the maps *out of* it. With other scalars than a field one speaks of [free modules](/read/dev.mod.free.basis.exactly-one-way).

::drills free

## What the values tell about the map

If the values on a basis decide the map, they must also tell whether it is injective, and what it reaches.

:::atom lin.bases.map-on-basis | What the images of a basis say about a map
Let $T : V \to Y$ be linear, and let $(b_i)$ be a basis of $V$.

- $T$ is injective if and only if the family of the $T(b_i)$ is independent.
- $T$ is surjective if and only if this family spans $Y$.
- $T$ is an isomorphism if and only if this family is a basis of $Y$.
:::

The reason is one line, $T(\sum a_i b_i) = \sum a_i T(b_i)$. The left side runs through all values of $T$, and the right side through all combinations of the $T(b_i)$. So $T$ is surjective exactly when they span. And $T$ is injective exactly when $T(v) = 0$ only for $v = 0$, that is, when the right side is $0$ only if all $a_i$ are.

::live lin-bases/own-net show=tells

For example let $T$ be the derivative, on the space of all polynomials with rational coefficients. It sends $1, x, x^2, x^3, \dots$ to $0, 1, 2x, 3x^2, \dots$. This family spans, but it is dependent, since it contains $0$. So every polynomial is a derivative, and the derivative does not decide the polynomial.

:::pause
Find a linear map from the space of all polynomials to itself that is injective and not surjective. Can one be found for which infinitely many of the powers $x^n$ are not reached?
+++
Send $x^n$ to $x^{n+1}$. These are independent, and they do not reach $1$. For the second question send $x^n$ to $x^{2n}$. Then none of $x, x^3, x^5, \dots$ is reached. One only has to choose an independent family, and the map is there.
:::

::drills images

:::write whole-proof proof | Free choice
Let $(b_i)$ be a basis of $V$, and let a vector $w_i$ of $Y$ be chosen for each $i$. Prove without looking back that there is exactly one linear map $T : V \to Y$ with $T(b_i) = w_i$ for all $i$. Say where you use that the family spans, and where you use that it is independent. Then prove that $T$ is injective if and only if the family of the $w_i$ is independent.
+++ hint
The value $T(v)$ is forced. Write down what it must be.
+++
Each $v$ in $V$ has a name $v = \sum a_i b_i$, *because the family spans*. If $T$ is linear with $T(b_i) = w_i$, then $T(v) = \sum a_i w_i$. So there is at most one such map.

Define $T(v) = \sum a_i w_i$. This is one well-defined value, *because the family is independent* and so $v$ has only one name. If $v = \sum a_i b_i$ and $v' = \sum a_i' b_i$, then $v + rv' = \sum (a_i + ra_i')\,b_i$. So $T(v + rv') = \sum (a_i + ra_i')\,w_i = T(v) + r\,T(v')$, and $T$ is linear. The name of $b_k$ has the number $1$ at $k$ and $0$ elsewhere, so $T(b_k) = w_k$.

The map $T$ is injective if and only if $T(v) = 0$ only for $v = 0$. In terms of names: $\sum a_i w_i = 0$ only if all $a_i = 0$. This says that the $w_i$ are independent.
:::

:::recall guess
This was your guess about the strange function:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To define a linear map, choose its values on a basis. Every choice is allowed, and it decides the map.
- On a dependent family the values must satisfy every relation that the vectors satisfy.
- To know whether a map is injective or surjective, look at the images of a basis: are they independent, do they span?
- A function on the real numbers that respects sums is a linear map over the rational numbers. So a basis over them tells what such functions can do.
- A basis can be recognised from outside, by the maps out of the space.
:::

## Problems

:::note
![cut]
A rectangle with the sides $3$ and $2$, cut into three squares. The dotted line prolongs a side.
:::

:::write squares-do-not-fit proof | Squares that do not fit
Show that one cannot cut a rectangle with the sides $1$ and $\sqrt2$ into finitely many squares. The squares may have different sizes, and their sides are parallel to the sides of the rectangle.
+++ hint
Take a function $f$ that respects sums, with $f(1) = 1$ and $f(\sqrt2) = -1$. Give to each rectangle with sides $a$ and $b$ the number $f(a) \cdot f(b)$ instead of its area $a \cdot b$.
+++ hint
Why do these numbers add up when a rectangle is cut? Prolong all sides of all squares through the whole rectangle.
+++ hint
What is the number of a square, and what is the number of the whole rectangle?
+++
The numbers $1$ and $\sqrt2$ are independent over the rational numbers, so they belong to a basis of $\mathbb{R}$ over them. So there is an $f : \mathbb{R} \to \mathbb{R}$ that respects sums, with $f(1) = 1$ and $f(\sqrt2) = -1$. For a rectangle with sides $a$ and $b$ let $F = f(a)\,f(b)$.

*$F$ adds up.* First cut a rectangle by lines that go all the way through, some upright and some level. Then $a = a_1 + \dots + a_k$ and $b = b_1 + \dots + b_l$, and $f(a)\,f(b) = \sum_{i,j} f(a_i)\,f(b_j)$, since $f$ respects sums. So $F$ of the whole is the sum over all the small rectangles.

Now let the rectangle be cut into squares in any way. Prolong all sides of the squares through the whole rectangle. They cut it into small rectangles, and each square is cut into some of these, again by lines that go all the way through it. So $F$ of the whole is the sum over all small rectangles, and this is the sum of the $F$ of the squares.

*The contradiction.* A square with side $s$ has $F = f(s)^2 \ge 0$. So the sum over the squares is at least $0$. But the whole rectangle has $F = f(1)\,f(\sqrt2) = -1$.

Nothing in the question speaks of a function that respects sums, and yet it answers the question. The theorem is due to Max Dehn, who [proved in 1903](https://doi.org/10.1007/BF01444289) which rectangles can be cut into squares: exactly those whose sides have a rational ratio. His own proof was another one. This one is younger.
:::
