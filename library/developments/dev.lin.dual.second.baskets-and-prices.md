---
id: dev.lin.dual.second.baskets-and-prices
title: Why does only the second dual come for free?
status: draft
commission: the reading "why-only-second-dual-come" of the inquiry "dual" in docs/proposals/levels (issue 1297)
checks: dev.lin.dual.second.baskets-and-prices/checks/
mathematics: dev.lin.dual.second.baskets-and-prices/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

In a basket are $2$ kilograms of flour and $3$ kilograms of sugar. A price list says what a kilogram of each costs. The two together give a number, the price of the basket.

Can one turn a basket into a price list? It is easy: copy the numbers. Flour gets the price $2$ for a kilogram, and sugar the price $3$.

Now somebody counts in grams. The same basket holds $2000$ grams of flour, and this person copies: flour gets the price $2000$ for a *gram*. That is $2\,000\,000$ for a kilogram. The basket was the same, and the two price lists differ by the factor of a million.

:::write guess line
Is there a better way to turn baskets into price lists? It should be linear, it should not forget anything about the basket, and it should give the same result whichever units are used, without preferring one of them. Guess yes or no, and say why in one line.
:::

## Copying needs a basis

The baskets form a vector space $V$. (Let us allow negative amounts too, as debts.) A price list is a linear functional on it, a [measurement](/read/dev.lin.dual.basis.three-heights). So the price lists form the dual space $V^*$. A choice of units gives a basis $b_1, \dots, b_n$ of $V$, such as "a kilogram of flour, a kilogram of sugar". And to copy the numbers means to send $\sum a_i b_i$ to $\sum a_i b_i^*$.

:::atom cat.bidual.matching | A basis matches a space with its dual
Let $V$ be a vector space over a field, with a finite basis $B = (b_1, \dots, b_n)$. The linear map $J_B : V \to V^*$ with $J_B(b_i) = b_i^*$ for all $i$ is an isomorphism.
:::

For $J_B$ sends a basis to a basis. So in finite dimension $V$ and $V^*$ are isomorphic. But this isomorphism was made with a basis, and another basis may give another one. The million shows it: [the copied number is a thousand times as large, and it is the price of a thousandth of the amount][^million].

[^million]: Let $c_i = \frac1{1000}\,b_i$. Then $c_i^* = 1000\,b_i^*$. The matching for the new basis sends $b_i = 1000\,c_i$ to $1000\,c_i^* = 1\,000\,000\,b_i^*$.

## Measuring the measurements

A price list gives a number for every basket. But look at it from the other side: *a basket gives a number for every price list*, namely what it costs there. Somebody who compares shops does just this. The basket stays the same, and the price lists change.

So a vector $v$ is a measurement of measurements. For this one needs no units and no basis.

:::atom cat.bidual.evaluation | Evaluation at a vector
Let $V$ be a vector space over a field $K$. For $v \in V$ let $E_V(v)$ be the map $V^* \to K$ with

$$E_V(v)(f) = f(v) \qquad \text{for } f \in V^* .$$
:::

:::atom cat.bidual.linear | Evaluation is linear
Let $V$ be a vector space over a field $K$, of any dimension. For every $v \in V$ the map $E_V(v)$ is linear, so it is in the *second dual* $V^{**} = (V^*)^*$. And the map $E_V : V \to V^{**}$ is linear.
:::

:::aloud
$V^{**}$ | V star star, or: the second dual of V
$E_V(v)(f)$ | E V of v, taken at f
:::

:::pause
Two things are claimed here. Which equation shows that $E_V(v)$ is linear, and which that $E_V$ is linear? Which of the two uses that the elements of $V^*$ are linear?
+++
That $E_V(v)$ is linear means $(f + g)(v) = f(v) + g(v)$ and $(af)(v) = a\,f(v)$. This is how the sum and the multiples of functionals are *defined*.

That $E_V$ is linear means $f(v + w) = f(v) + f(w)$ and $f(av) = a\,f(v)$ for every $f$. This holds because each $f$ is linear.
:::

Does one lose anything? If $E_V(v) = 0$, then every functional is $0$ at $v$. But [for every $v \ne 0$ some functional is not $0$ at $v$](/read/dev.lin.dual.annihilator.equations-of-a-subspace). So $v = 0$, and $E_V$ is injective, in every dimension.

Now let $V$ have finite dimension. Then $\dim V^{**} = \dim V^* = \dim V$. [An injective linear map between spaces of the same finite dimension is an isomorphism](/read/dev.lin.dimension.equal.two-for-one).

:::atom cat.bidual.invertible | A finite-dimensional space is its own second dual
Let $V$ be a vector space of finite dimension over a field. Then the evaluation $E_V : V \to V^{**}$ is an isomorphism. If $B$ is a basis of $V$ and $B^*$ its dual basis, then $E_V = J_{B^*} \circ J_B$.
:::

For the last line compare both sides at $b_i$. Each gives the functional on $V^*$ with the value $1$ at $b_i^*$ and $0$ at the other $b_j^*$.

This line is a small wonder. Copy a basket into a price list, with some units. Copy this price list again, with the units that belong to it. Each step depends on the units, and the result does not. The million of the first step is undone by a millionth in the second.

::live lin-dual/copy

::drills evaluate

## What it means to fit

Evaluation seems to need no choice. Can one say this so that it can be proved, or refuted?

From now on let $f : V \to W$ be a linear map. Its [dual map](/read/dev.lin.dual.transpose.all-lamps-on) $f^*$ goes back, from $W^*$ to $V^*$. The dual map of $f^*$ goes forward again, $f^{**} : V^{**} \to W^{**}$. So there are [two ways from $V$ to $W^{**}$][^square]: first $f$ and then evaluate, or first evaluate and then $f^{**}$. We say that evaluation *fits* $f$ if both ways give the same.

[^square]: ![square]
  Two ways from the upper left to the lower right corner. They always agree.

:::atom cat.bidual.square | Evaluation fits every linear map
Let $f : V \to W$ be a linear map between vector spaces over a field, of any dimension. Then

$$E_W \circ f = f^{**} \circ E_V .$$
:::

To prove it one tests with a $k \in W^*$. The first way gives $E_W(f(v))(k) = k(f(v))$. The second gives $f^{**}(E_V(v))(k) = E_V(v)(f^*(k)) = f^*(k)(v) = k(f(v))$. It is the same number.

So one has a whole family of maps, one $E_V$ for every space, and it fits *all* linear maps at once. Such a family is called *natural*. This is what "without a choice" should mean. A choice made in one space must agree with the choices in all other spaces, along every linear map, and also along the maps from the space to itself.

## The same test for the first dual

Now test the first dual in the same way. Suppose that for each real space $V$ of finite dimension an isomorphism $\varphi_V : V \to V^*$ has been chosen. What does it mean that this family fits $f : V \to W$? The map $f^*$ goes backwards. So [there is only one way round][^round]: from $V$ by $f$ to $W$, by $\varphi_W$ to $W^*$, and by $f^*$ back to $V^*$. The matching fits $f$ if this gives the same as $\varphi_V$.

[^round]: ![round]
  The same square for the first dual. The arrow below points to the left. The way round from $V$ to $V^*$ should equal $\varphi_V$.

:::atom cat.bidual.detour | Can all spaces be matched with their duals at once?
For every finite-dimensional real vector space $V$ one can choose an isomorphism $\varphi_V : V \to V^*$ in such a way that $f^* \circ \varphi_W \circ f = \varphi_V$ for every linear map $f : V \to W$ between such spaces.
:::

:::aloud
$\varphi_V$ | phi V
$f^* \circ \varphi_W \circ f$ | first f, then phi W, then f star
:::

:::pause
This is false. Find a very simple map that no matching fits.
+++
One such map is the zero map from $\mathbb{R}$ to $\mathbb{R}$. On the left stands $f^* \circ \varphi \circ f = 0$. On the right stands an isomorphism, and it is not $0$, since $\mathbb{R} \ne \{0\}$.
:::

One may object that the zero map is unfair, since it destroys everything. What must a map satisfy so that a matching can fit it?

:::atom cat.bidual.split | Only injective maps can be fitted
Let $V$ and $W$ be vector spaces over a field, and let $\varphi_V : V \to V^*$ and $\varphi_W : W \to W^*$ be isomorphisms. Let $f : V \to W$ be linear with

$$f^* \circ \varphi_W \circ f = \varphi_V .$$

Then there is a linear map $r : W \to V$ with $r \circ f = \mathrm{id}_V$. In particular $f$ is injective.
:::

For apply $\varphi_V^{-1}$ on the left: $(\varphi_V^{-1} \circ f^* \circ \varphi_W) \circ f = \mathrm{id}_V$. So every map that is not injective refutes the claim.

:::pause
Be generous, and ask only that the matching fit the *isomorphisms* from $\mathbb{R}$ to $\mathbb{R}$. Test it with $f(x) = 2x$.
+++
We have $f^*(\varphi(f(x))) = f^*(\varphi(2x)) = 2\,f^*(\varphi(x))$. And $f^*(g) = g \circ f = 2g$ for every functional $g$ on $\mathbb{R}$. So the left side is $4\varphi(x)$, and this is not $\varphi(x)$ for $x \ne 0$. The map $x \mapsto 2x$ is a change of units. Here the factor is $2 \cdot 2$, and with grams it was $1000 \cdot 1000$.
:::

So this is the answer to the question about the baskets. If the unit becomes smaller, the numbers in a basket grow and the numbers in a price list shrink. No choice of isomorphisms $V \to V^*$ for all real spaces of finite dimension can overcome this. (The rule that turns every basket into the price list $0$ does fit, but it forgets the basket.) But turn round twice, and the numbers grow again. So evaluation does not depend on the units.

::drills fit

## In infinite dimension

The evaluation is injective in every dimension. Is it always an isomorphism?

:::atom lin.further.false-double-dual | Is every space its own double dual?
For every vector space $V$ over a field $K$ the evaluation map $V \to V^{**}$ that sends $v$ to the functional $f \mapsto f(v)$ on $V^*$ is an isomorphism.
:::

This is false for *every* space with an infinite basis $(b_i)$. We know that the functional $s$ with the value $1$ at every $b_i$ is no combination of the $b_i^*$. So the $b_i^*$ and $s$ together are independent, and they can be [completed to a basis of $V^*$](/read/dev.lin.bases.existence.always-a-basis). So there is a functional $\Phi$ on $V^*$ with

$$\Phi(b_i^*) = 0 \text{ for all } i, \qquad \Phi(s) = 1 .$$

If $\Phi$ were the evaluation at some $v$, then all coordinates $b_i^*(v)$ would be $0$. So $v = 0$, and then $\Phi(s) = s(0) = 0$. But $\Phi(s) = 1$.

So in infinite dimension there are measurements of measurements that belong to no vector. Our proof [does not write one down][^zorn]. It only shows that they are there.

[^zorn]: The proof completes an independent family to a basis, and for this it uses that infinitely many choices can be made. For the polynomials with rational coefficients there is also a proof by counting: there are only countably many polynomials, and uncountably many functionals on the dual space. But that there are so many is again shown with a basis of the dual space, so with the same choices.

::drills infinite

:::write whole-proof proof | The evaluation
Let $V$ be a vector space over a field.

(a) Define $E_V : V \to V^{**}$, and prove without looking back that $E_V$ is linear and injective, and that it is an isomorphism if $V$ has finite dimension.

(b) Prove that $E_W \circ f = f^{**} \circ E_V$ for every linear map $f : V \to W$.
+++ hint
For "injective": let $v \ne 0$. Which functional is not $0$ at $v$?
+++
(a) For $v \in V$ let $E_V(v)(f) = f(v)$. This is linear in $f$, because functionals are added and multiplied by their values. So $E_V(v) \in V^{**}$. For every $f$ we have $f(v + aw) = f(v) + a\,f(w)$, so $E_V(v + aw) = E_V(v) + a\,E_V(w)$. So $E_V$ is linear.

Let $v \ne 0$. The family with the one member $v$ is independent and can be completed to a basis of $V$. Let $f$ have the value $1$ at $v$ and $0$ at the other members. Then $E_V(v)(f) = 1$, so $E_V(v) \ne 0$. So $E_V$ is injective.

If $V$ has finite dimension, then a space and its dual have the same dimension. So $\dim V^{**} = \dim V^* = \dim V$, and the injective map $E_V$ is an isomorphism.

(b) Let $v \in V$ and $k \in W^*$. Then $E_W(f(v))(k) = k(f(v))$. And $f^{**}(E_V(v))(k) = E_V(v)(f^*(k)) = E_V(v)(k \circ f) = k(f(v))$. Both functionals on $W^*$ have the same value at every $k$, so they are equal.
:::

:::recall guess
This was your guess about the baskets and the price lists:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A vector is a measurement of measurements: $v$ sends $f$ to $f(v)$. No basis is needed.
- In finite dimension these are all measurements of measurements, and a space is its own second dual. In infinite dimension there are others.
- In finite dimension a basis matches a space with its first dual. Another basis may give another matching.
- "Without a choice" can be made exact: the maps must fit all linear maps. Evaluation does. No family of matchings of all real spaces of finite dimension with their first duals does.
:::

## Problems

:::write exception proof | A surprising exception
Let $V$ be a space of finite dimension over a field $K$, and let $\varphi : V \to V^*$ be an isomorphism that fits all isomorphisms $f : V \to V$. So $f^* \circ \varphi \circ f = \varphi$. In other words, for all $v, w \in V$

$$\varphi(f(v))(f(w)) = \varphi(v)(w) .$$

(a) Let $V \ne \{0\}$. Show that there is no such $\varphi$ if $K$ has an element $c$ with $c \ne 0$ and $c^2 \ne 1$.

(b) Let $K$ be the field with two elements, and let $V$ have dimension $2$, so that $V$ has the four elements $0, a, b, a + b$. Put $\varphi(v)(w) = 1$ if $v$ and $w$ are different and both are not $0$, and $\varphi(v)(w) = 0$ otherwise. Show that this is an isomorphism $V \to V^*$ that fits all isomorphisms of $V$.

(c) Show that over the field with two elements there is no such $\varphi$ if $\dim V \ge 3$.
+++ hint
For (b): the description of $\varphi$ does not mention $a$ and $b$. What remains to be shown?
+++ hint
For (c): fix $v \ne 0$. For any two vectors $w$ and $w'$ outside of $\{0, v\}$ there is an isomorphism that keeps $v$ and sends $w$ to $w'$.
+++
(a) Take $f(v) = cv$. Then $\varphi(cv)(cw) = c^2\varphi(v)(w)$, and this is to be equal to $\varphi(v)(w)$. Since $c^2 \ne 1$, all $\varphi(v)(w)$ are $0$, and $\varphi = 0$. For $V \ne \{0\}$ this is no isomorphism.

(b) First, $\varphi(v)$ is linear. For $v = 0$ it is $0$. For $v \ne 0$ it is $0$ at $0$ and $v$, and $1$ at the other two vectors, whose sum is $v$. So it is the functional with the value $0$ at $v$ and $1$ at a second basis vector. Since $\varphi(v)(w) = \varphi(w)(v)$, it is linear in $v$ too. If $v \ne 0$, then $\varphi(v) \ne 0$. So $\varphi$ is injective, and both spaces have dimension $2$. An isomorphism $f$ sends different vectors to different ones and only $0$ to $0$. So $\varphi(f(v))(f(w)) = \varphi(v)(w)$.

(c) Let $\varphi$ fit all isomorphisms, and let $v \ne 0$. If $w$ and $w'$ are not in $\{0, v\}$, then $v, w$ are independent, and so are $v, w'$. Complete both pairs to bases, and let $f$ send the one to the other, with $f(v) = v$ and $f(w) = w'$. So $\varphi(v)(w) = \varphi(v)(w')$. So $\varphi(v)$ has the same value $c$ at all vectors outside of $\{0, v\}$. Since $\dim V \ge 3$, there are independent $v, w, w'$. Then $w$, $w'$ and $w + w'$ are outside of $\{0, v\}$, and $c = c + c = 0$. And $v = (v + w) + w$ is a sum of two vectors outside, so $\varphi(v)(v) = 0$ too. So $\varphi(v) = 0$, and $\varphi$ is not injective.

There are more exceptions. For $V = \{0\}$ the zero map fits, over every field. In dimension $1$ take $\varphi(x)(y) = xy$ on $V = K$. The isomorphisms are the maps $x \mapsto cx$ with $c \ne 0$, and over the fields with two and with three elements every such $c$ satisfies $c^2 = 1$.
:::

:::write points proof | Points and functions
Let $X$ be a finite set, not empty, and let $A$ be the space of all functions from $X$ to a field $K$. Functions can be added and scaled, and also multiplied: $(fg)(x) = f(x)g(x)$. Each point $x$ gives the functional $e_x(f) = f(x)$ on $A$.

(a) Show that $e_x$ respects products and sends the constant function $1$ to $1$.

(b) Not every functional on $A$ is an $e_x$: the functional $0$ is none, since $e_x$ has the value $1$ at the constant function $1$. Show that the functionals that respect products and send the constant function $1$ to $1$ are exactly the $e_x$.

(c) What does this tell you: can the set $X$ be found again from $A$, with the sums, multiples and products of functions?
+++ hint
For (b): let $\delta_x$ be the function that is $1$ at $x$ and $0$ elsewhere. What is $\delta_x\delta_y$, and what is the sum of all $\delta_x$? Apply the functional.
+++
(a) $e_x(fg) = (fg)(x) = f(x)g(x) = e_x(f)\,e_x(g)$, and the constant function $1$ has the value $1$ at $x$.

(b) Let $\Phi$ be such a functional. From $\delta_x\delta_x = \delta_x$ follows $\Phi(\delta_x)^2 = \Phi(\delta_x)$, so $\Phi(\delta_x)$ is $0$ or $1$. The sum of all $\delta_x$ is the constant function $1$, so the sum of all $\Phi(\delta_x)$ is $1$. So at least one of them is not $0$. For $x \ne y$ we have $\delta_x\delta_y = 0$, so $\Phi(\delta_x)\,\Phi(\delta_y) = 0$. So exactly one is not $0$, say $\Phi(\delta_z) = 1$. Every function is $f = \sum_x f(x)\,\delta_x$. So $\Phi(f) = \sum_x f(x)\,\Phi(\delta_x) = f(z)$, and $\Phi = e_z$.

(c) Yes. The points of $X$ correspond to the functionals on $A$ that respect products and send $1$ to $1$. Different points give different functionals, since $\delta_x$ tells $x$ from the others. (Without the products only the dimension of $A$ would be left, that is, the number of points.)

Here a point is a measurement of functions, just as a vector is a measurement of measurements. The idea to find a space again from the functions on it goes far beyond finite sets. A large part of geometry is built on it.
:::
