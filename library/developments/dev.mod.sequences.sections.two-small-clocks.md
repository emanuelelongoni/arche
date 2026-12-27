---
id: dev.mod.sequences.sections.two-small-clocks
title: When does the middle fall apart into the two ends?
status: draft
commission: the reading "a-way-back" of the inquiry "sequences" in docs/proposals/levels (lane algebra of docs/commissions/first-readings)
checks: dev.mod.sequences.sections.two-small-clocks/checks/
mathematics: dev.mod.sequences.sections.two-small-clocks/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Somebody has a clock with twelve hours, $0$ to $11$, and breaks it. In the shop there are only two small clocks, one with four hours and one with three. "Take both," says the shopkeeper. "Let each of them go one step every hour. Together they tell the time."

This is true. If the first shows $3$ and the second shows $2$, it is $11$ o'clock, and [no other hour fits][^table].

The next customer has a clock with eight hours. The shopkeeper brings one with four hours and one with two.

[^table]: ![table]
  The twelve hours, sorted by what the two small clocks show: above the one with four hours, at the side the one with three. Each place is taken once.

:::write guess line
Can the second customer tell the time with these two clocks? What makes the difference between twelve and eight? Guess.
:::

## Look for a way back

Let us take the clock with twelve hours apart. In $\mathbb{Z}/12$ lies the part $\{0, 3, 6, 9\}$, a clock with four hours. If we divide by it, each hour is only known by its remainder modulo $3$. This is a [short exact sequence][^short]

$$0 \to \mathbb{Z}/4 \xrightarrow{3} \mathbb{Z}/12 \to \mathbb{Z}/3 \to 0 .$$

[^short]: A sequence $0 \to A \xrightarrow{f} B \xrightarrow{g} C \to 0$ of linear maps is *exact* if $f$ is injective, $g$ is surjective, and $g$ kills exactly $f(A)$. The ends $A$ and $C$ do not determine the middle. [More about short sequences](/read/dev.mod.sequences.short.lock-and-counter).

Is there also a clock with three hours *inside*, one that shows the three classes? We need an hour over $1$, that is, one with the remainder $1$ modulo $3$, and added three times it must give $0$. Such an hour is $4$. So $0, 4, 8$ do it, one for each class.

:::pause
Write $11$ and $7$ as the sum of an hour from $\{0, 3, 6, 9\}$ and an hour from $\{0, 4, 8\}$. In how many ways can you do it?
+++
$11 = 3 + 8$ and $7 = 3 + 4$. The second summand must have the right remainder modulo $3$, so there is only one choice, and then the first summand is known too.
:::

Now the eight hours. The part is $\{0, 2, 4, 6\}$, and the classes are the even and the odd hours. A small clock with two hours inside would need an *odd* hour $b$ with $b + b = 0$. But only $0$ and $4$ satisfy $2b = 0$.

:::recall guess
The second customer cannot tell the time. When the clock with four hours shows $1$, the other one shows $1$ as well. It tells nothing new. At $0$ and at $4$ o'clock both clocks show $0$.
:::

## Three ways to say it

:::atom mod.exact.split | When a sequence splits
For a short exact sequence $0 \to A \xrightarrow{f} B \xrightarrow{g} C \to 0$ of modules the following say the same:

- There is a linear map $s : C \to B$ with $g(s(c)) = c$ for all $c$. It is called a *section*.
- There is a linear map $r : B \to A$ with $r(f(a)) = a$ for all $a$. It is called a *retraction*.
- There is an isomorphism from $B$ to $A \oplus C$, the module of the pairs, that sends $f(a)$ to $(a, 0)$, and such that $g(b)$ is the second entry of the pair of $b$.

If this is so, one says that the sequence *splits*.
:::

:::aloud
$A \oplus C$ | the direct sum of A and C
$g(s(c)) = c$ | g of s of c is c
:::

A section is a way back from the right, and a retraction is a way back to the left. A section always picks *one element from each class*. Without the word "linear" there would be nothing to do, one could pick as one likes. The art is to pick them so that sums go to sums.

Why does one way back give the other? Let $s$ be a section, and let $b$ be any element of $B$. Then $s(g(b))$ is the chosen element of its class. So $b$ and $s(g(b))$ differ only by something from $A$.

:::pause
Make this precise: find a retraction $r$, if $s$ is given. For the twelve hours calculate $r(11)$.
+++
$g$ kills $b - s(g(b))$, for $g(s(g(b))) = g(b)$. So there is exactly one $a$ in $A$ with $f(a) = b - s(g(b))$. Call it $r(b)$. The map $r$ is linear, because $f$, $g$ and $s$ are linear and $f$ is injective. For $b = f(a)$ we have $g(b) = 0$, so $f(r(b)) = f(a)$ and $r(f(a)) = a$.

For $b = 11$ the chosen element is $8$, and $11 - 8 = 3 = f(1)$. So $r(11) = 1$.
:::

And with both maps one has the pairs: send $b$ to $(r(b), g(b))$. The element $b = f(r(b)) + s(g(b))$ can be found again from its pair. And every pair $(a, c)$ occurs, for $b = f(a) + s(c)$.

Conversely let $r$ be a retraction. The map $b \mapsto b - f(r(b))$ sends each $f(a)$ to $0$. So its value depends only on the class of $b$, that is, on $g(b)$. Call it $s(g(b))$. This $s$ is linear, and $g(s(g(b))) = g(b)$, since $g$ kills $f(r(b))$. So it is a section. And from the pairs one gets both maps back: $r(b)$ is the first entry, and $s(c)$ is the element with the pair $(0, c)$.

::drills section

## Clocks in general

Let $m$ and $n$ be positive integers. In the clock with $mn$ hours the multiples of $n$ form a clock with $m$ hours, and the remainders modulo $n$ are the classes.

:::atom mod.sequences.coprime | When a clock comes apart
The sequence $0 \to \mathbb{Z}/m \xrightarrow{n} \mathbb{Z}/mn \to \mathbb{Z}/n \to 0$ is exact. It splits exactly when $m$ and $n$ have no common factor except $1$.
:::

:::pause
Prove it. For a section, which hour $b$ can stand over $1$? It must satisfy two conditions.
+++
The sequence is exact: $nx$ is a multiple of $mn$ only if $x$ is a multiple of $m$, every remainder occurs, and exactly the multiples of $n$ have the remainder $0$.

The hour $b$ must have the remainder $1$ modulo $n$. And $n \cdot 1 = 0$ in $\mathbb{Z}/n$, so $nb$ must be $0$ in $\mathbb{Z}/mn$. This says that $m$ divides $b$. Conversely, if $b$ satisfies both conditions, then $c \mapsto cb$ is a section.

So one looks for integers $k$ and $l$ with $mk = b = 1 + nl$, that is, $mk - nl = 1$. A common factor of $m$ and $n$ would divide $1$. And if there is none, such $k$ and $l$ exist, by Euclid's algorithm.
:::

The same question appears under [several names](/read/dev.ring.crt.pair.which-remainders-occur). Which pairs of remainders occur? All of them, if there is no common factor. For groups that need not be commutative one asks for [a way back](/read/dev.grp.products.complement.homomorphic-section) too. But there a section need not give the pairs of the two ends. In the group $S_3$ of all rearrangements of three things the three rotations form the part $A$, and an exchange of two things gives a section. Yet $S_3$ is not commutative, and the group of the pairs is.

::drills clocks

::live mod-seq/two-clocks

## How many ways back?

Sometimes there are many. Take the plane $\mathbb{R}^2$, let $g(x, y) = x$, and let $A$ be the vertical axis. The classes are the vertical lines. A section picks one point on each vertical line, so that sums go to sums and multiples to multiples. What does it look like? [A line through the origin][^lines], any one that is not vertical.

[^lines]: ![lines]
  The vertical lines are the classes. Two sections, not to scale. Red: their difference. It is vertical over each point, and it grows in proportion.

Take two of these lines, $y = 2x$ and $y = 5x$. Over $x$ they differ by $(0, 3x)$. This is a linear map from the horizontal axis to the vertical one. It is always so.

:::atom mod.sequences.sections | All sections from one
Let $0 \to A \xrightarrow{f} B \xrightarrow{g} C \to 0$ be a short exact sequence of modules.

- If $s$ is a section, then all sections are the maps $s + f h$, where $h$ is a linear map from $C$ to $A$, and different $h$ give different sections.
- If $C$ has a basis, the sequence splits. (In a *basis* one can write each element as a combination in exactly one way.)
:::

:::pause
Prove the first claim. Let $s$ and $s'$ be sections. What does $g$ do with $s'(c) - s(c)$?
+++
It kills it, for $c - c = 0$. So $s'(c) - s(c) = f(h(c))$ for exactly one $h(c)$ in $A$. The map $h$ is linear, since $f$, $s$ and $s'$ are and $f$ is injective. Conversely $g(s(c) + f(h(c))) = c + 0 = c$ for every linear $h$.
:::

So no section is better than another, but the *difference* of two is a well-known thing. It is like [points and arrows](/read/dev.grp.actions.torsor.points-without-origin), or like the solutions of a linear equation: one of them, plus all solutions of the equation with $0$.

::live mod-seq/two-ways

For the second claim choose for each basis element $c_i$ any $b_i$ with $g(b_i) = c_i$. A linear map can be [prescribed on a basis](/read/dev.mod.free.basis.exactly-one-way), so there is one with $s(c_i) = b_i$. The maps $c \mapsto g(s(c))$ and $c \mapsto c$ agree on the basis, so they agree everywhere.

This explains why nobody speaks of carrying in linear algebra. Every vector space has a basis. So over a field *every* short exact sequence splits, and up to isomorphism a space is always known from a subspace and its quotient. In $\mathbb{Z}/3$, as a commutative group, there is no basis, since $3x = 0$ for every $x$. There one must look for a way back, and one needs luck.

::drills many

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A section picks one element from each class, in such a way that it is linear.
- A section, a retraction and an isomorphism to the pairs that fits the two maps: from one of them one gets the others.
- The sequence $0 \to \mathbb{Z}/m \to \mathbb{Z}/mn \to \mathbb{Z}/n \to 0$ of the clocks splits exactly when $m$ and $n$ have no common factor except $1$.
- To test a section on a clock, look for an element over $1$ that becomes $0$ early enough.
- Two sections differ by a linear map from $C$ to $A$.
- If $C$ has a basis, there is always a section.
:::

:::write whole-proof proof | From a section to the pairs, from memory
Let $0 \to A \xrightarrow{f} B \xrightarrow{g} C \to 0$ be exact, and let $s : C \to B$ be a section. Show that $(a, c) \mapsto f(a) + s(c)$ is an isomorphism from $A \oplus C$ to $B$.
+++ hint
For injectivity apply $g$. For surjectivity begin with $b - s(g(b))$.
+++
The map is linear, because $f$ and $s$ are.

Let $f(a) + s(c) = 0$. Apply $g$: $0 + c = 0$. So $c = 0$ and $f(a) = 0$. As $f$ is injective, $a = 0$. So the map is injective.

Let $b$ be in $B$, and $c = g(b)$. Then $g(b - s(c)) = c - c = 0$. By exactness $b - s(c) = f(a)$ for some $a$. So $b = f(a) + s(c)$.
:::

## Problems

::problem x.mod.sequences.split

:::write antiderivative proof | A way back from the derivative
Let $S$ be the vector space of all functions $\mathbb{R} \to \mathbb{R}$ that can be differentiated as often as one likes. The sequence $0 \to \mathbb{R} \to S \xrightarrow{D} S \to 0$ is exact, where $D$ is the derivative and $\mathbb{R}$ goes to the constant functions.

1. Give a section. What is the retraction that belongs to it?
2. Describe all sections. Give one that does not come from an integral with a fixed lower limit.
3. For a number $a$ let $T_a$ be the shift: $(T_a u)(x) = u(x + a)$. The derivative respects shifts, $D(T_a u) = T_a(D u)$. Is there a section $s$ that respects them too, $s(T_a u) = T_a(s(u))$ for all $u$ and $a$?
+++ hint
For the third part take for $u$ the constant function $1$.
+++
1. For $u$ in $S$ let $s(u)$ be the function $x \mapsto \int_0^x u(t)\, dt$. It is linear in $u$, and its derivative is $u$. The retraction satisfies $r(u) = u - s(D u)$, that is, $u(x) - (u(x) - u(0)) = u(0)$. It is the value at $0$.
2. All sections are $u \mapsto s(u) + h(u)$, where $h : S \to \mathbb{R}$ is any linear map. The integral from $c$ belongs to $h(u) = -\int_0^c u(t)\,dt$. Another one is $h(u) = u'(0)$, the derivative at $0$. It does not come from an integral: for $u(x) = x$ one gets $s(u)(x) + 1 = \frac{x^2}{2} + 1$, and this is nowhere $0$, but $\int_c^x t\,dt$ is $0$ at $x = c$.
3. No. The function $1$ satisfies $T_a 1 = 1$. So $s(1) = T_a(s(1))$ for all $a$. But $s(1)$ has the derivative $1$, so it is $x + k$ with a constant $k$, and shifted by $a \neq 0$ it is $x + a + k$. The sequence splits, but not if the shifts are to be respected.
:::
